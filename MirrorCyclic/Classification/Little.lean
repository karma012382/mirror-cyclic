import MirrorCyclic.Classification.Half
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
def Little (f : Word n) (q : ℕ) := ∀ k, Live f k → 0<v q k → O k=2*q
theorem littleRow (qq : q.Prime) (sq : n.factorization q=1)
    (bf : Binary f) (small : Little f q) (hk : Live f k) (vk : 0<v q k) :
    Period f (2*q) ∧ ∀ z, f z+f (z+q)=1 := by
  let M := n/q
  have cop : q.Coprime M := qq.coprime_iff_not_dvd.mpr (by
    have h := Nat.not_dvd_ordCompl qq (NeZero.ne n)
    simpa [sq] using h)
  have mn := qq.coprime_iff_not_dvd.mp cop
  have kd : q ∣ O k := by rw [small k hk vk];exact dvd_mul_left .. 
  have non : ¬Period f M := fun p => mn (kd.trans ((spectral M).mp p k hk))
  unfold Period at non
  push Not at non
  obtain ⟨z,ne⟩ := non
  have oth (s : ZMod n) (a : Live f s) : O s ∣ M ∨ O s=2*q := by
    by_cases u : 0<v q s
    · exact .inr (small s a u)
    have d : q ∣ n := kd.trans (on k)
    have cp : q.Coprime (O s) := qq.coprime_iff_not_dvd.mpr (by
      intro h
      exact u ((qq.dvd_iff_one_le_factorization (op _).ne').mp h))
    exact .inl (cp.symm.dvd_of_dvd_mul_left (by unfold M;rw [Nat.mul_div_cancel' d];exact on s))
  have sum : Period (plus f (slide f q)) M := by
    apply (spectral M).mpr
    intro s l
    rw [Live,ft_plus,ft_sl] at l
    have a : Live f s := fun h => l (by rw [h,zero_mul,add_zero])
    rcases oth s a with d|d
    · exact d
    have sqr : E (s* -(q:ZMod n)) ^ 2=1 := by
      rw [← Ep,show s* -(q:ZMod n)*(↑(2:ℕ):ZMod n)= -(s*(↑(2*q:ℕ):ZMod n)) by push_cast;ring,(ord_dvd ..).mp (dvd_of_eq d),neg_zero,E0]
    have neg : E (s* -(q:ZMod n)) ≠ 1 := by
      rw [Ne,Eone,mul_neg,neg_eq_zero,← ord_dvd,d]
      exact fun t => absurd (Nat.le_of_dvd qq.pos t) (by have := qq.pos;omega)
    have m1 := (sq_eq_one_iff.mp sqr).resolve_left neg
    exact (l (by rw [m1,mul_neg_one,add_neg_cancel])).elim
  have rect (x a b : ZMod n) :
      f x+f (x+M*a+(↑(2*q:ℕ):ZMod n)*b)=f (x+M*a)+f (x+(↑(2*q:ℕ):ZMod n)*b) := by
    apply rectangle
    intro s hs
    exact (oth s hs).imp (fun t => by rw [← mul_assoc,(ord_dvd ..).mp t,zero_mul])
      (fun t => by rw [← mul_assoc,(ord_dvd ..).mp (dvd_of_eq t),zero_mul])
  have flat (b : ZMod n) : f (z+(↑(2*q:ℕ):ZMod n)*b)=f z := by
    have h := rect z 1 b
    rw [mul_one] at h
    exact by_contra fun l => bitgrid (bf _) (bf _) (bf _) (bf _) h ne (Ne.symm l)
  have far (b : ZMod n) : f (z+(↑(2*q:ℕ):ZMod n)*b)+f (z+(↑(2*q:ℕ):ZMod n)*b+q)=1 := by
    let x := z+(↑(2*q:ℕ):ZMod n)*b
    have v := rect z 1 b
    rw [mul_one,flat,add_right_comm z] at v
    have n : f x≠f (x+M) := by unfold x;rw [flat];omega
    have t := sum x
    simp only [plus,slide] at t
    have := bf x;have := bf (x+M);have := bf (x+q);have := bf (x+M+q)
    change f x+f (x+q)=1
    omega
  have start (x : ZMod n) (s : ℕ) (w : x=z+(q:ZMod n)*s) :
      f x+f (x+q)=1 ∧ f x=f (x+↑(2*q:ℕ)) := by
    obtain ⟨b,e⟩ : ∃ b : ℕ, s=2*b ∨ s=2*b+1 := ⟨s/2,by omega⟩
    have u := far b
    have v := far ((b:ZMod n)+1)
    rw [flat] at u v
    let B := (↑(2*q:ℕ):ZMod n)
    rcases e with rfl|rfl
    · rw [show x=z+B*b by rw [w];unfold B;push_cast;ring,show z+B*b+B=z+B*(b+1) by ring,flat,flat]
      exact ⟨u,rfl⟩
    rw [show x=z+B*b+q by rw [w];unfold B;push_cast;ring,
      show z+B*b+q+q=z+B*(b+1) by unfold B;push_cast;ring,flat,
      show z+B*b+q+B=z+B*(b+1)+q by ring]
    unfold B;omega
  have both (x : ZMod n) : f x+f (x+q)=1 ∧ f x=f (x+↑(2*q:ℕ)) := by
    have bez := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab q M)
    rw [cop.gcd_eq_one] at bez
    push_cast at bez
    let u := (q.gcdA M:ZMod n)*(x-z)
    let w := (q.gcdB M:ZMod n)*(x-z)
    let y := z+(q:ZMod n)*u
    have eq : x=y+M*w := by unfold y u w;linear_combination (x-z)*bez
    have a := start y u.val (by rw [ZMod.natCast_zmod_val])
    have l := periodAdd sum y w.val
    rw [ZMod.natCast_zmod_val,← eq] at l
    simp only [plus,slide] at l
    have b := rect y w 1
    rw [mul_one,← eq] at b
    omega
  exact ⟨fun x => (both x).2,fun x => (both x).1⟩

theorem littleTwo (per : Period f (2*q)) (comp : ∀ z, f z+f (z+q)=1) (odd : Odd q) :
    ∃ k, Live f k ∧ O k=2 := by
  by_contra! miss
  have p : Period (row f q 2) 1 := by
    change Period (row f q (↑(2:ℕ):ZMod n)) 1
    apply missPer per
    intro k hk d
    rw [((Nat.dvd_prime Nat.prime_two).mp d).resolve_right (miss k hk)]
  have t := periodAdd p 0 q
  simp only [Nat.cast_one,one_mul,zero_add] at t
  have h : row f q 2 0+row f q 2 q=q := by
    unfold row
    rw [← sum_add_distrib]
    simp only [zero_add,add_comm (↑q : ZMod n),comp,sum_const,card_range,smul_eq_mul,mul_one]
  have := Nat.odd_iff.mp odd;omega
end Classification
