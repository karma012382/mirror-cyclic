import MirrorCyclic.Classification.Bottom
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {A B C : ZMod n} {a b c M : ℕ}
theorem fourStep (eq : n=2^2*M) (od : Odd M) (h : f x ≠ f (x+A))
    (cut : (∀ k, Live f k → k*A≠0 → 0<v 2 k) ∨ (∀ k, Live f k → k*A≠0 → v 2 k≤1)) :
    ∃ y, f y ≠ f (y+A) ∧ x.val%4≠y.val%4 := by
  have dv : 4 ∣ n := by rw [eq];exact dvd_mul_right ..
  have diff (i : ℕ) (eq : i=1 ∨ i=2 ∨ i=3) : x.val%4≠(x+↑M*i).val%4 := by
    intro same
    have div : 4 ∣ M*i := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul]
      have e : (↑x.val:ZMod 4)=↑(x+↑M*i).val := (ZMod.natCast_eq_natCast_iff ..).mpr same
      let T := ZMod.castHom dv (ZMod 4)
      have u : T x=T (x+↑M*i) := by unfold T;rw [ZMod.castHom_apply,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.cast_eq_val];exact e
      rw [map_add,map_mul,map_natCast,map_natCast] at u
      exact add_left_cancel (u.symm.trans (add_zero _).symm)
    have co : Nat.Coprime 4 M := (Nat.coprime_two_right.mpr od).symm.pow_left 2
    have := co.dvd_of_dvd_mul_left div;omega
  rcases cut with hi|lo
  · have flat : slide (row f 4 M) A=row f 4 M := by
      apply ft_ext;intro k
      rw [ft_sl]
      by_cases ne : k*A=0
      · rw [mul_neg,ne,neg_zero,E0,mul_one]
      by_cases lk : Live f k
      · have nM : k*(M:ZMod n)≠0 := by
          rw [Ne,← ord_dvd];intro d
          have h := (Nat.prime_two.dvd_iff_one_le_factorization (op k).ne').mpr (hi k lk ne)
          exact (Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr (h.trans d))
        rw [ft_kill f 4 nM (by rw [mul_assoc,← Nat.cast_mul,mul_comm M,show 4*M=n by exact eq.symm,ZMod.natCast_self,mul_zero]),zero_mul]
      rw [ft_row,not_ne_iff.mp lk,zero_mul,zero_mul]
    by_contra! no
    have t (i : ℕ) (l : i=1 ∨ i=2 ∨ i=3) : f (x+A+↑M*i)=f (x+↑M*i) := by
      rw [add_right_comm];exact (by_contra fun h => diff i l (no (x+↑M*i) (Ne.symm h)))
    have s := congrFun flat x
    simp only [slide,row,sum_range_succ,t 1 (by decide),t 2 (by decide),t 3 (by decide),Nat.cast_zero,mul_zero,add_zero,range_zero,sum_empty] at s
    omega
  have R := rectangle (f:=f) A ((M:ZMod n)*↑(2:ℕ)) (fun k l => or_iff_not_imp_left.mpr fun ne =>
    by rw [← Nat.cast_mul,mul_comm M,← ord_dvd];exact levelBound eq k 1 (lo _ l ne)) x
  refine ⟨_,?_,diff 2 (by decide)⟩
  rw [add_right_comm];omega

theorem fourEqual (F : Word n) (p : Period F 4) (x y : ZMod n) (e : x.val%4=y.val%4) :
    F x=F y := by
  have u (z : ZMod n) : F z=F (↑(z.val%4)) := by
    have q := periodAdd p (↑(z.val%4):ZMod n) (z.val/4)
    rwa [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val] at q
  rw [u x,u y,e]

end Classification
