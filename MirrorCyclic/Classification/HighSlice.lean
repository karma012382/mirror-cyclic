import MirrorCyclic.Classification.Layers
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r s : ℕ}
theorem HighFlat.sliceRatio (u : HighFlat f g m) (z : ZMod n) (hx : Live f x) (h2 : 1<v 2 (dropF m x)) :
    ft (slice g m z) (dropF m x)=ft (slice f m z) (dropF m x)*ratio f g x := by
  rw [project,project,sum_mul]
  apply sum_congr rfl
  intro i _
  split
  next eq =>
    by_cases h : Live f i
    · rw [← u.pair i x h hx eq (by rw [show dropF m i=dropF m x from eq];exact h2),mul_right_comm,ratio,mul_div_cancel₀ _ h]
    rw [not_ne_iff.mp h,not_ne_iff.mp (mt u.norm.rev.live h),zero_mul,zero_mul]
  rw [zero_mul]
theorem HighFlat.sliceNorm (u : HighFlat f g m) (z : ZMod n) : TopNorm (slice f m z) (slice g m z) := by
  intro k big
  by_cases h : Live (slice f m z) k
  · obtain ⟨x,hx,rfl⟩ := preimage h
    change ft _ (dropF m x) * ft _ (-(dropF m x))=ft _ (dropF m x)*ft _ (-(dropF m x))
    rw [← dropNeg,u.sliceRatio _ hx big,u.sliceRatio _ (negLive hx) (by rw [dropNeg,vneg];exact big),mul_mul_mul_comm (ft (slice f _ _) _),
      u.norm.inv hx,mul_one]
  have q : ¬ Live (slice g m z) k := by
    intro t
    obtain ⟨x,hx,rfl⟩ := preimage t
    exact t ((u.sliceRatio z (u.norm.rev.live hx) big).trans (by rw [dropF,not_ne_iff.mp h,zero_mul]))
  rw [not_ne_iff.mp h,not_ne_iff.mp q,zero_mul,zero_mul]



theorem overSlice (od : Odd m) (_bk : b<j) (bj : j=b+1)
    (top : ∀ k, Live f k → v 2 k≤r)
    (gap : ∀ k, Live f k → v 2 k≠j)
    (pure : ∀ k, Live f k → j<v 2 k → axis 2 (dropF m k))
    (z : ZMod n) : Limited (slice f (m*2^b) z) (r-b) := by
  intro x hx
  obtain ⟨k,hk,rfl⟩ := preimage hx
  rw [show (↑(m*2^b:ℕ):ZMod n)*k=dropF (2^b) (dropF m k) by unfold dropF;push_cast;ring,
    dropSelf Nat.prime_two,dropDy od]
  have := top k hk;have := gap k hk
  refine ⟨by omega,by omega,?_⟩
  intro hi s pr ne;rw [dropPow Nat.prime_two _ ne,pure _ hk (by omega) s pr ne]

theorem smallHigh (d : Fail f h 2 j y) (P : Pass f (slide h z) m) (od : Odd m)
    (bf : Binary f) (bh : Binary h) (cap : n.factorization 2≤4)
    (gap : ∀ k, Live f k → v 2 k≠j)
    (pure : ∀ k, Live f k → j<v 2 k → axis 2 (dropF m k))
    (pair : ∀ k l, Live f k → Live f l → k+l=y → j<v 2 k) : j=1 := by
  by_contra! ne
  have jp := d.pos
  obtain ⟨u,w,_,_,lu,lw,_,_,eq,_⟩ := d.bad.witness
  obtain ⟨r,⟨k,hk,kr⟩,up⟩ := peaksOf lu 2
  have jr := (pair _ _ lu lw eq).trans_le (up _ lu)
  have rk := (vbound k 2).trans cap
  let b := j-1
  have bj : j=b+1 := by unfold b;omega
  obtain ⟨s,Q,F⟩ := jointPass d P od ⟨k,hk,by omega⟩
  have HF := highJoint Q F od
  let L := m*2^b
  have mix (x : ZMod n) : dropF L x=dropF (2^b) (dropF m x) := by
    unfold dropF L;push_cast;ring
  have mx (x : ZMod n) : v 2 (dropF L x)=v 2 x-b := by rw [mix,dropSelf Nat.prime_two,dropDy od]
  have ok : O (dropF m k)=2^r := pureOrd Nat.prime_two (pure _ hk (by omega)) ((dropDy od _).trans kr)
  have cut : O (dropF L k)=2^(r-b) := by
    refine pureOrd Nat.prime_two ?_ (by rw [mx,kr])
    intro a pr a2
    rw [mix,dropPow Nat.prime_two _ a2,pure k hk (by omega) a pr a2]
  obtain ⟨c,lc⟩ := occurs L hk
  have Hf := overSlice od (show b<j by omega) bj up gap pure c
  have Hg := overSlice od (show b<j by omega) bj (fun k l => up _ (Q.norm.rev.live l))
    (fun k l => gap _ (Q.norm.rev.live l)) (fun k l => pure _ (Q.norm.rev.live l)) c
  obtain ⟨t,fit⟩ := weakFit (fun _ => bf _) (fun _ => bh _) (HF.sliceNorm c) Hf Hg (by omega) (by omega) cut
  have high : 1<v 2 (dropF L k) := by rw [mx];omega
  have val : ratio f (slide h s) k=E (dropF m k*((↑(2^b:ℕ):ZMod n)*t)) := by
    have step : ratio f (slide h s) k=E (dropF L k*t) :=
      mul_left_cancel₀ lc ((HF.sliceRatio c hk high).symm.trans fit)
    rw [step,mix];congr 1;unfold dropF;ring
  have all (w : ZMod n) (l : Live f w) (hi : j<v 2 w) :
      ratio f (slide h s) w=E (dropF m w*((↑(2^b:ℕ):ZMod n)*t)) :=
    Q.matchTop hk l ok ((va Nat.prime_two).mpr ⟨pure w l hi,(dropDy od _).le.trans (up _ l)⟩) val
  apply d.bad.slideBad s
  intro i l a c li ll la lc il ac
  rw [all i li (pair _ _ li ll il),all l ll (pair _ _ ll li ((add_comm ..).trans il)),
    all a la (pair _ _ la lc ac),all c lc (pair _ _ lc la ((add_comm ..).trans ac)),
    ← Eadd,← Eadd,← add_mul,← add_mul,← dropAdd,← dropAdd,il,ac]

end Classification
