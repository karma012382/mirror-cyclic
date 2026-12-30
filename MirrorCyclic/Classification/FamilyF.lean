import MirrorCyclic.Classification.ClosingF
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {r s : ℕ}
theorem fStop (e : Exchange f g (bar g)) (a : Fail f g p i x) (d : Fail f (bar g) q j y)
    (D : Trio n 3 r s) (cap : n.factorization 2≤1) (sp : n.factorization 3≤3)
    (sr : n.factorization r≤1) (ss : n.factorization s≤1) (bf : Binary f) (bg : Binary g) : False := by
  have orient {f g : Word n} {p q i j : ℕ} {x y : ZMod n} (e : Exchange f g (bar g))
      (a : Fail f g p i x) (d : Fail f (bar g) q j y) (bf : Binary f)
      (res : p=3 ∧ 2≤ i ∧ i<n.factorization 3 ∧ 7≤q) : False := by
    obtain ⟨rfl,h1,h2,h3⟩ := res
    obtain rfl : i=2 := by omega
    rcases D.two _ d.pr d.dv (by omega) with he|he|he
    · omega
    · subst q;obtain rfl := d.one sr;exact closeF e a d D cap sp sr ss bf
    subst q;obtain rfl := d.one ss;exact closeF e a d D.swap cap sp ss sr bf
  rcases residueTrio e a d D cap sr ss bf bg (barBin bg) with t|t
  · exact orient e a d bf t
  exact orient (g:=bar g) (by rw [barBar];exact e.rev) d (by rw [barBar];exact a) bf t

omit [NeZero n] in
theorem familyF (D : Trio n 3 r s) (cap : n.factorization 2≤1) (sp : n.factorization 3≤3)
    (sr : n.factorization r≤1) (ss : n.factorization s≤1)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_contra bad
  have K := fromWords hn X Y e bad
  have bf := readBin hn X;have bg := readBin hn Y
  have H := exchange K
  obtain ⟨_,_,_,a⟩ := failOf bf bg H.first K.bad
  obtain ⟨_,_,_,d⟩ := failOf bf (barBin bg) H.second K.opp
  exact fStop H a d D cap sp sr ss bf bg

end Classification
