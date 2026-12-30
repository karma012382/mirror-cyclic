import MirrorCyclic.Classification.Middle
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {a M : ℕ} {T : ZMod n}

theorem dyadicEdge (p : ℕ) (pp : p.Prime) (ne : p≠2) (h : (x-y)*(↑(2^a:ℕ) : ZMod n)=0) :
    v p (x-y)=0 := ((va Nat.prime_two).mp ((ord_dvd ..).mpr h)).1 p pp ne

theorem coefEq (eq : n=2^a*M) (e : Norm f g) (al : Aligned f g t b)
    (x y : ZMod n) :
    coef a M (slide g t) x y=coef a M f x y*(phase f g t x * phase f g t x) := by
  unfold coef
  rw [ft_sl,ft_sl]
  by_cases h : (y-x)*(↑(2^a:ℕ) : ZMod n)=0
  · by_cases hx : Live f x
    · by_cases hy : Live f y
      · have same := al 2 Nat.prime_two y x hy hx ((va Nat.prime_two).mp ((ord_dvd ..).mpr h)).1
          (by rw [dyadicEdge 3 (by decide) (by decide) h];omega)
        have ab (k : ZMod n) (hk : Live f k) : ft g k * E (k* -t) = ft f k * phase f g t k := by
          rw [phaseRatio,ratio,← mul_div_assoc,mul_div_cancel₀ _ hk,
            eq_div_iff (Enz _),mul_assoc,← Eadd,← mul_add,neg_add_cancel,mul_zero,E0,mul_one]
        rw [ab _ hx,ab _ hy,same];ring
      simp [not_ne_iff.mp hy,not_ne_iff.mp (mt e.rev.live hy)]
    simp [not_ne_iff.mp hx,not_ne_iff.mp (mt e.rev.live hx)]
  rw [kzero _ (by rw [mul_assoc,← Nat.cast_mul,← eq,ZMod.natCast_self,mul_zero]) h,mul_zero,mul_zero,zero_mul]

theorem gramEq (eq : n=2^a*M) (e : Norm f g) (good : Good f g) (a3 : Peak f 3 b)
    (al : Aligned f g t (b-1)) (test : ∀ k, k*T=0 ↔ v 3 k≤b-1)
    (x y : ZMod n) :
    gram T (mid a M f) x y=gram T (mid a M (slide g t)) x y := by
  apply Nat.cast_injective (R:=K n)
  apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 n0))
  rw [gramExpansion,gramExpansion]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro r _
  apply sum_congr rfl;intro s _
  rw [coefEq eq e al,coefEq eq e al]
  by_cases ck : coef a M f k l=0
  · simp [ck]
  by_cases cr : coef a M f r s=0
  · simp [cr]
  have usePair (z w : ZMod n) (h : coef a M f z w≠0) : Live f z ∧ Live f w ∧ (w-z)*T=0 := by
    unfold coef at h
    obtain ⟨u,u'⟩ := mul_ne_zero_iff.mp h
    obtain ⟨u1,u2⟩ := mul_ne_zero_iff.mp u
    have q : (w-z)*(↑(2^a:ℕ) : ZMod n)=0 := by
      by_contra neq
      exact u' (kzero _ (by rw [mul_assoc,← Nat.cast_mul,← eq,ZMod.natCast_self,mul_zero]) neq)
    exact ⟨u1,u2,(test _).mpr (by rw [dyadicEdge 3 (by decide) (by decide) q];omega)⟩
  obtain ⟨hk,hl,kl⟩ := usePair _ _ ck
  obtain ⟨hr,hs,rs⟩ := usePair _ _ cr
  have cut (z : ZMod n) (hz : Live f z) : z * -T * (↑(3:ℕ):ZMod n) =0 := by
    rw [mul_right_comm,mul_neg,neg_eq_zero,test,mulV (by decide : Nat.Prime 3)]
    exact Nat.sub_le_sub_right (a3.2 _ hz) _
  by_cases u : (k+l+(r+s))* -T=0
  · rw [mul_neg,neg_eq_zero] at u
    have m : ((k+r)+(k+r))*T=0 := by
      rw [show k+r+(k+r)=k+l+(r+s)-(l-k)-(s-r) by abel,sub_mul,sub_mul,kl,rs,u];simp
    rw [test,vtwice] at m
    rw [mul_mul_mul_comm (coef a M f k l) (_ * _),squarePair e good a3 al hk hr m,mul_one]
  rw [kzero _ (by simp only [add_mul,cut k hk,cut l hl,cut r hr,cut s hs,add_zero]) u,mul_zero,mul_zero,mul_zero]

end Classification
