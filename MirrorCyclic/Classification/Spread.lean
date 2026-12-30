import MirrorCyclic.Classification.Joint
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {A P k : ZMod n} {M : ℕ} {F : Word n}
theorem spread (eq : n=2^b*M) (od : Odd M) (per : Period F 8)
    (flat : ∀ x, F (x+P)=F x) (lk : Live f k) (ka : k*A≠0) (kp : k*P≠0)
    (cut : (∀ k, Live f k → k*A≠0 → k*P≠0 → v 2 k≤1) ∨
      (∀ k, Live f k → k*A≠0 → k*P≠0 → v 2 k=2)) :
    ∃ x : ZMod n, ∀ y : ZMod n, y.val%2=x.val%2 → ∃ z, f z≠f (z+A) ∧ F z=F y := by
  have u : ∃ x, jU f A P x ≠ jV f A P x := by
    by_contra! no;exact (mixedNe.mpr ⟨lk,ka,kp⟩) (by rw [funext no])
  obtain ⟨x,hx⟩ := u
  have prop (a : ℕ) : jU f A P (x+↑(2*M*a)) ≠ jV f A P (x+↑(2*M*a)) := by
    induction a with
    | zero => simpa using hx
    | succ a ih => rw [mul_add,mul_one,Nat.cast_add,← add_assoc];exact jointShift eq od cut ih
  refine ⟨x,fun y same => ?_⟩
  obtain ⟨i,hi⟩ : 2 ∣ y.val+2*n-x.val := by omega
  have hy : x+↑(2*i)=y := by
    have v := x.val_lt
    rw [← ZMod.natCast_zmod_val x,← Nat.cast_add,show x.val+2*i=y.val+2*n by omega]
    simp
  obtain ⟨j,w,h⟩ : ∃ j w, 2*M*j=2+8*w := by
    have := Nat.odd_iff.mp od
    by_cases a : M%4=1
    · exact ⟨1,M/4,by omega⟩
    exact ⟨3,(3*M)/4,by omega⟩
  have he : F (x+↑(2*M*(j*i)))=F y := by
    rw [← mul_assoc,h,add_mul,mul_assoc 8,Nat.cast_add,← add_assoc,hy,Nat.cast_mul,periodAdd per]
  let z := x+↑(2*M*(j*i))
  by_cases ne : f z=f (z+A)
  · refine ⟨z+P,?_,(flat z).trans he⟩
    have w : jU f A P z ≠ jV f A P z := prop _
    simp only [jU,jV,slide,plus,← add_assoc] at w;omega
  exact ⟨z,ne,he⟩

end Classification
