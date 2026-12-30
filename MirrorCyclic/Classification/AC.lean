import MirrorCyclic.Classification.Four
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {a M : ℕ}
def mix (f g : Word n) (m : ℕ) := plus (scale 2 f) (plus g (slide g m))

theorem mixPer (pf : Period f (2*m)) (pg : Period g (2*m)) : Period (mix f g m) (2*m) := by
  intro x;unfold mix plus scale slide
  rw [add_right_comm x ((↑(2*m:ℕ)):ZMod n),← pf,← pg,← pg]
theorem mixSeq (pg : Period g (2*m)) (r : ℕ) : seqD (mix f g m) m r=2*seqD f m r := by
  have u := pg r
  rw [two_mul,Nat.cast_add,← add_assoc] at u
  unfold seqD mix plus slide scale
  omega

theorem mixCorr (_pf : Period f (2*m)) (pg : Period g (2*m)) (j : ℕ) :
    Corr (mix f g m) m j=4*Corr f m j := by
  unfold Corr
  rw [mul_sum];apply sum_congr rfl
  intro i _;rw [mixSeq pg,mixSeq pg];ring

theorem mixNorm (pf : Period f (2*m)) (pg : Period g (2*m))
    (high : ∀ k, O k ∣ 2*m → ¬ O k ∣ m → ft f k* ft f (-k)=ft g k* ft g (-k)) :
    Norm (mix f g m) (mix g f m) := by
  intro k
  by_cases d : O k ∣ 2*m
  · have s : E (k* -(m:ZMod n))=1 ∨ E (k* -(m:ZMod n))= -1 := by
      apply eq_or_eq_neg_of_sq_eq_sq
      rw [sq,← Eadd,← mul_add,← two_mul,mul_neg,← Nat.cast_ofNat (R:=ZMod n) (n:=2),← Nat.cast_mul,
        mul_neg,(ord_dvd ..).mp d,neg_zero,E0,one_pow]
    have ng : E (-k* -(m:ZMod n))=E (k* -(m:ZMod n)) := by
      apply mul_right_cancel₀ (Enz (k* -(m:ZMod n)))
      rw [← Eadd,← add_mul,neg_add_cancel,zero_mul,E0]
      rcases s with h|h <;> rw [h] <;> ring
    simp only [mix,ft_plus,ft_sc,ft_sl,ng]
    rcases s with h|h
    · rw [h];ring
    have ne : ¬ O k ∣ m := by
      intro t;rw [mul_neg,(ord_dvd ..).mp t,neg_zero,E0] at h
      norm_num at h
    rw [h]
    linear_combination 4 * high k d ne
  have l : ¬Live (mix f g m) k := fun u => d ((spectral _).mp (mixPer pf pg) k u)
  have r : ¬Live (mix g f m) k := fun u => d ((spectral _).mp (mixPer pg pf) k u)
  rw [not_ne_iff.mp l,not_ne_iff.mp r,zero_mul,zero_mul]

theorem weakCorr (pf : Period f (2*m)) (pg : Period g (2*m))
    (high : ∀ k, O k ∣ 2*m → ¬ O k ∣ m → ft f k* ft f (-k)=ft g k* ft g (-k))
    (hm : 0<m) (d : 2*m ∣ n) (j : ℕ) : Corr f m j=Corr g m j := by
  have eq : Corr (mix f g m) m j=Corr (mix g f m) m j :=
    twoCorr (mixNorm pf pg high) (mixPer pf pg) (mixPer pg pf) hm d j
  rw [mixCorr pf pg,mixCorr pg pf] at eq;omega

end Classification
