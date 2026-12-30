import MirrorCyclic.Classification.DoubleOdd
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {r s t' M : ℕ}
theorem doubleDyadic (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n s t' r) (sp : n.factorization s≤2) (sq : n.factorization t'≤1)
    (sr : n.factorization r≤1) (cap : n.factorization 2≤2) (bf : Binary f) (bh : Binary h) : False := by
  have aux {p q r i : ℕ} (a : Fail f g p i x) (D : Trio n p q r) (bound : n.factorization p≤ i)
      (sq : n.factorization q≤2) (sr : n.factorization r≤1) : False := by
    have := capTrio e a d D bound sr sq (by omega) bf bh;omega
  rcases D.two _ a.pr a.dv (noSame e a d) with h|h|h
  · subst p
    by_cases ne : i=1
    · subst i;exact highExclude e a d D sq sr sp cap bf bh
    exact aux a D (by have := a.pos;omega) (by omega) sr
  · subst p;exact aux a D.flip (sq.trans a.pos) sp sr
  subst p;exact aux a D.swap.flip (sr.trans a.pos) sp sq

theorem doubleTrio (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n s t' r) (sp : n.factorization s≤2) (sq : n.factorization t'≤1)
    (sr : n.factorization r≤1) (cap : n.factorization 2≤2) (eq : n=2^2*M) (od : Odd M)
    (bf : Binary f) (bg : Binary g) (bh : Binary h) : False := by
  by_cases p2 : p=2
  · subst p;exact doubleDyadic e.rev d a D sp sq sr cap bf bg
  by_cases q2 : q=2
  · subst q;exact doubleDyadic e a d D sp sq sr cap bf bh
  have aux {p q r i j : ℕ} {g h : Word n} {x y : ZMod n}
      (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
      (D : Trio n p q r) (sp : n.factorization p≤2) (sq : n.factorization q≤1)
      (sr : n.factorization r≤1) : False := by
    obtain rfl := d.one sq
    by_cases h : i=1
    · subst i;exact doubleOdd e a d D sp sq sr cap eq od bf
    exact exactThree e a d D (by have := a.pos;omega) sq (.inr sr)
  have ne := noSame e a d
  rcases D.two _ a.pr a.dv p2 with h|h|h <;> subst p <;>
    rcases D.two _ d.pr d.dv q2 with h|h|h <;> subst q <;> try contradiction
  · exact aux e a d D sp sq sr
  · exact aux e a d D.swap sp sr sq
  · exact aux e.rev d a D sp sq sr
  · exact exactThree e a d D.flip.swap (sq.trans a.pos) (sr.trans d.pos) (.inl ⟨a.one sq,d.one sr⟩)
  · exact aux e.rev d a D.swap sp sr sq
  exact exactThree e a d D.swap.flip.swap (sr.trans a.pos) (sq.trans d.pos) (.inl ⟨a.one sr,d.one sq⟩)

omit [NeZero n] in
theorem fourDouble (D : Trio n p q r) (sp : n.factorization p≤2) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (cap : n.factorization 2≤2)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_cases small : n.factorization 2≤1
  · exact doubleThree D sp sq sr small hn X Y e
  obtain ⟨b,M,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have b2 : b=2 := by
    have o := Nat.odd_iff.mp od
    have hf : n.factorization 2=b := by
      rw [eq,Nat.factorization_mul (by positivity) (by omega),Nat.prime_two.factorization_pow,
        add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd (by omega),Nat.add_zero]
    omega
  subst b
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,_,_,bf,bg,bh,E,a,d⟩ := from7 hn X Y e bad
  exact doubleTrio E a d D sp sq sr cap eq od bf bg bh

end Classification
