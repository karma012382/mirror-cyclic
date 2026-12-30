import MirrorCyclic.Classification.Corner
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

set_option maxHeartbeats 5000000 in
theorem bits (a b c d e f g h i : Fin 2)
    (u : ¬(a≤d ∧ b≤e ∧ c≤f)) (v : ¬(d≤a ∧ e≤b ∧ f≤c))
    (r : ¬(a≤g ∧ b≤h ∧ c≤ i)) (s : ¬(g≤a ∧ h≤b ∧ i≤c))
    (t : ¬(d≤g ∧ e≤h ∧ f≤ i)) (w : ¬(g≤d ∧ h≤e ∧ i≤f)) :
    (a.val+d.val+g.val=2 ∧ b.val+e.val+h.val=2 ∧ c.val+f.val+i.val=2) ∨
    (a.val+d.val+g.val=1 ∧ b.val+e.val+h.val=1 ∧ c.val+f.val+i.val=1 ∧ g.val+h.val+i.val=1) := by
  omega

end Classification
