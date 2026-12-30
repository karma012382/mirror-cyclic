import MirrorCyclic.Classification.Active
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r : ℕ}
structure Flat (f g : Word n) (m : ℕ) : Prop where
  norm : Norm f g
  pair : ∀ x y, Live f x → Live f y → dropF m x=dropF m y → ratio f g x=ratio f g y
theorem Flat.sliceRatio (u : Flat f g m) (z : ZMod n) (hx : Live f x) :
    ft (slice g m z) (dropF m x)=ft (slice f m z) (dropF m x)*ratio f g x := by
  rw [project,project,sum_mul]
  apply sum_congr rfl
  intro i _
  split
  next eq =>
    by_cases h : Live f i
    · rw [← u.pair i x h hx eq,mul_right_comm,ratio,mul_div_cancel₀ _ h]
    rw [not_ne_iff.mp h,not_ne_iff.mp (mt u.norm.rev.live h),zero_mul,zero_mul]
  rw [zero_mul]
theorem Flat.sliceNorm (u : Flat f g m) (z : ZMod n) : Norm (slice f m z) (slice g m z) := by
  intro k
  by_cases h : Live (slice f m z) k
  · obtain ⟨x,hx,rfl⟩ := preimage h
    change ft _ (dropF m x) * ft _ (-(dropF m x))=ft _ (dropF m x)*ft _ (-(dropF m x))
    rw [← dropNeg,u.sliceRatio _ hx,u.sliceRatio _ (negLive hx),mul_mul_mul_comm (ft (slice f _ _) _),
      u.norm.inv hx,mul_one]
  have q : ¬ Live (slice g m z) k := by
    intro t
    obtain ⟨x,hx,rfl⟩ := preimage t
    exact t ((u.sliceRatio z (u.norm.rev.live hx)).trans (by rw [dropF,not_ne_iff.mp h,zero_mul]))
  rw [not_ne_iff.mp h,not_ne_iff.mp q,zero_mul,zero_mul]


theorem Flat.fromSlice (u : Flat f g m) (hx : Live f x)
    (v : Live (slice f m z) (dropF m x))
    (fit : ft (slice g m z) (dropF m x)=ft (slice f m z) (dropF m x)*E (dropF m x*t)) :
    ratio f g x=E (dropF m x*t) :=
  mul_left_cancel₀ v ((u.sliceRatio z hx).symm.trans fit)

theorem adjustDy (e : Norm f g) (good : ∀ z, O z ∣ 2^i → Fixed f g z)
    (path : ∃ h, O h=2^i ∧ ∀ k, O k ∣ 2^i → ∃ z, Live f z ∧ Live f (z+h) ∧ Live f (z+h+k)) :
    ∃ a : ℕ, ∀ x y, Live f x → Live f y → O (x-y) ∣ 2^i →
      ratio f g x=ratio f g y * E ((x-y)*(a:ZMod n)) := by
  obtain ⟨h,eh,w⟩ := path
  have d (j : ℕ) : O (h*(j:ZMod n)) ∣ 2^i := by
    rw [ord_dvd,mul_right_comm,(ord_dvd ..).mp (dvd_of_eq eh),zero_mul]
  have l : Fixed f g h := good h (dvd_of_eq eh)
  obtain ⟨z,hz,zh,_⟩ := w _ (d 0)
  let r := ratio f g (z+h)/ratio f g z
  have a := edgeOf e l hz zh r (mul_div_cancel₀ _ (e.nz hz)).symm
  have step (j : ℕ) : Edge f g (h*(j:ZMod n)) (r^j) := by
    induction j with
    | zero => intro x _ _; simp
    | succ j ih =>
      obtain ⟨x,hx,xh,xk⟩ := w _ (d j)
      rw [Nat.cast_succ,mul_add,mul_one,add_comm (h*_)]
      rw [add_assoc] at xk
      apply edgeOf e (good _ (by simpa [mul_add,add_comm] using d (j+1))) hx xk
      rw [← add_assoc,ih _ xh (by rwa [add_assoc]),a x hx xh,pow_succ',mul_assoc]
  have dr := (ord_dvd ..).mp (dvd_of_eq eh)
  have root := step (2^i) z hz (by rwa [dr,add_zero])
  rw [dr,add_zero] at root
  have hr : r^(2^i)=1 := mul_left_cancel₀ (e.nz hz) (root.symm.trans (mul_one _).symm)
  have rn : r^n=1 := by
    obtain ⟨m,hm⟩ := dvd_trans (dvd_of_eq eh.symm) (on h)
    change r^(id n)=1
    rw [show id n=2^i*m from hm,pow_mul,hr,one_pow]
  obtain ⟨a,_,ha⟩ := (zeta_spec n ℚ (K n)).eq_pow_of_pow_eq_one rn
  rw [← Ecast (n:=n)] at ha
  have dh : O (a:ZMod n) ∣ O h := by
    rw [eh,ord_dvd,← Eone,Ep,ha,hr]
  obtain ⟨t,ht⟩ := span dh
  refine ⟨t.val,fun x y hx hy d => ?_⟩
  obtain ⟨k,hk⟩ := span (x:=h) (d.trans (dvd_of_eq eh.symm))
  have sk := step k.val
  rw [ZMod.natCast_zmod_val,← hk,← ha,← Ep,ht,ZMod.natCast_zmod_val,mul_right_comm,← hk] at sk
  simpa using sk y hy (by simpa using hx)


theorem Pass.shifted (P : Pass f g m) (t : ZMod n) : Pass f (slide g ((m:ZMod n)*t)) m := by
  refine ⟨slideNorm P.norm _,?_,?_⟩
  · intro a b l r e
    rw [slideRatio,slideRatio,P.pair _ _ l r e]
    congr 2
    unfold dropF at e
    linear_combination -t*e
  intro a b c l r k e
  rw [slideRatio,slideRatio,slideRatio,mul_mul_mul_comm,P.tri _ _ _ l r k e,← Eadd]
  congr 2
  unfold dropF at e
  linear_combination -t*e

theorem flatExists (d : Fail f h 2 j y) (P : Pass f h 1) (hi : ∃ k, Live f k ∧ j<v 2 k) :
    ∃ s, Pass f (slide h s) 1 ∧ Flat f (slide h s) (2^(j-1)) := by
  obtain ⟨k,hk,vk⟩ := hi
  obtain ⟨a,A⟩ := peaksOf hk 2
  have ja := vk.trans_le (A.2 k hk)
  obtain ⟨s,t⟩ := adjustDy P.norm (i:=j-1) (fun z dz =>
    d.low z ((va Nat.prime_two).mp dz).1 (by have := ((va Nat.prime_two).mp dz).2;have := d.pos;omega))
    (smallWalk Nat.prime_two A (by omega) (by omega))
  refine ⟨s,by simpa using P.shifted s,slideNorm P.norm _,?_⟩
  intro l r hl hr eq
  have dv : O (l-r) ∣ 2^(j-1) := drop0.mp (by rw [dropSub,eq,sub_self])
  rw [slideRatio,slideRatio,t l r hl hr dv,mul_assoc,← Eadd,show
    (l-r)*(s:ZMod n)+l* -s=r* -s by ring]

end Classification
