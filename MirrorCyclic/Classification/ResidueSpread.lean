import MirrorCyclic.Classification.TopTrio
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {A P k : ZMod n} {M L : ℕ} {F : Word n}
theorem residueSpread (co : M.Coprime L) (per : Period F L)
    (flat : ∀ x, F (x+P)=F x) (lk : Live f k) (ka : k*A≠0) (kp : k*P≠0)
    (cut : ∀ k, Live f k → k*A≠0 → k*P≠0 → O k ∣ 2*M) :
    ∃ x : ZMod n, ∀ y : ZMod n, y.val%2=x.val%2 → ∃ z, f z≠f (z+A) ∧ F z=F y := by
  have u : ∃ x, jU f A P x ≠ jV f A P x := by
    by_contra! no;exact (mixedNe.mpr ⟨lk,ka,kp⟩) (by rw [funext no])
  obtain ⟨x,hx⟩ := u
  refine ⟨x,fun y same => ?_⟩
  obtain ⟨i,hi⟩ : 2 ∣ y.val+2*n-x.val := by omega
  have hy : x+↑(2*i)=y := by
    have v := x.val_lt
    rw [← ZMod.natCast_zmod_val x,← Nat.cast_add,show x.val+2*i=y.val+2*n by omega]
    simp
  obtain ⟨c,cm,cl⟩ := Nat.chineseRemainder co 0 i
  have dv : M ∣ c := Nat.modEq_zero_iff_dvd.mp cm
  have sameF (i : ℕ) : F (x+↑(2*i))=F (x+↑(2*(i%L))) := by
    have w := periodAdd per (x+↑(2*(i%L))) (2*(i/L))
    rw [add_assoc,← Nat.cast_mul,← Nat.cast_add,show 2*(i%L)+L*(2*(i/L))=2*i by
      rw [mul_left_comm L,← mul_add,Nat.mod_add_div]] at w
    exact w
  have he : F (x+↑(2*c))=F y := by rw [sameF c,show c%L=i%L from cl,← sameF i,hy]
  let z := x+↑(2*c)
  have prop : jU f A P z ≠ jV f A P z := by
    let U := jU f A P;let V := jV f A P
    have flat : plus (slide U ↑(2*c)) V=plus U (slide V ↑(2*c)) := by
      apply ft_ext;intro l
      simp only [ft_plus,ft_sl]
      by_cases ne : ft U l=ft V l
      · rw [ne,add_comm]
      obtain ⟨ll,la,lp⟩ := mixedNe.mp ne
      have e := (ord_dvd ..).mp ((cut l ll la lp).trans (Nat.mul_dvd_mul_left 2 dv))
      rw [mul_neg,e,neg_zero,E0,mul_one,mul_one]
    have g := congrFun flat x
    simp only [plus,slide] at g
    unfold z;change U x≠V x at hx;change U (x+↑(2*c))≠V (x+↑(2*c));omega
  by_cases ne : f z=f (z+A)
  · refine ⟨z+P,?_,(flat z).trans he⟩
    have w : jU f A P z ≠ jV f A P z := prop
    simp only [jU,jV,slide,plus,← add_assoc] at w;omega
  exact ⟨z,ne,he⟩


end Classification
