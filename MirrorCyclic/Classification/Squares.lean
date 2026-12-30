import MirrorCyclic.Classification.SquareSupport
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {r : ℕ}
theorem squareDyadic (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (cap : n.factorization 2≤5) (bf : Binary f) (bh : Binary h) : False := by
  have H := highSquare e a d D sp sq sr
  have J := slotBound H d bf bh (passOne e (p:=p) (x:=x) (by rwa [← a.one sp])) cap
  obtain ⟨u,w,_,_,lu,lw,_,_,eq,_⟩ := d.bad.witness
  have hi := H.pair u w lu lw (by rw [eq];exact d.ax) (by rw [eq];exact d.level)
  obtain ⟨k,hk,_,qk,_⟩ := rival e a d D sp sq sr
  obtain ⟨l,hl,_,rl,_⟩ := rival e a d D.swap sp sr sq
  apply noThree bf D.qq D.rr Nat.prime_two D.rq.symm D.q2 D.r2
    (i:=0) (j:=0) (b:=j-1) ⟨k,hk,by omega⟩ ⟨l,hl,by omega⟩ ⟨u,lu,by omega⟩
  intro z hz
  obtain ⟨ne,qr,p0⟩ := squareSupport e a d D sp sq sr hz
  have jp := d.pos
  have top (s : ℕ) (pr : s.Prime) (s2 : s≠2) (v' : 0<v s z) : v 2 z≤j-1 := by
    by_contra! h
    have := H.ax _ hz (by omega) _ pr s2;omega
  refine ⟨fun h => ⟨(qr h).le,top _ D.qq D.q2 h⟩,top _ D.rr D.r2,?_⟩
  intro q0 r0 z2
  have ax : axis 2 z := by
    intro s pr s2
    by_cases dn : s ∣ n
    · rcases (D.all _ pr dn).resolve_left s2 with t|t|t
      · rw [t,p0 (by omega) (by omega)]
      · rw [t];omega
      rw [t];omega
    exact lacks _ dn
  simpa using (va Nat.prime_two).mpr (show axis 2 z ∧ v 2 z ≤ 1 from ⟨ax,by omega⟩)

theorem squareTrio (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    {s t : ℕ} (D : Trio n s t r) (sp : n.factorization s≤1) (sq : n.factorization t≤1)
    (sr : n.factorization r≤1) (cap : n.factorization 2≤5) (bf : Binary f) (bg : Binary g) (bh : Binary h) :
    False := by
  have dy {g h : Word n} {p i j : ℕ} {x y : ZMod n} (e : Exchange f g h)
      (a : Fail f g p i x) (d : Fail f h 2 j y) (bh : Binary h) : False := by
    rcases D.two _ a.pr a.dv (noSame e a d) with rfl|rfl|rfl
    · exact squareDyadic e a d D sp sq sr cap bf bh
    · exact squareDyadic e a d D.flip sq sp sr cap bf bh
    exact squareDyadic e a d D.swap.flip sr sp sq cap bf bh
  by_cases p2 : p=2
  · subst p;exact dy e.rev d a bg
  by_cases q2 : q=2
  · subst q;exact dy e a d bh
  have ne := noSame e a d
  rcases D.two _ a.pr a.dv p2 with rfl|rfl|rfl <;>
    rcases D.two _ d.pr d.dv q2 with rfl|rfl|rfl <;> try contradiction
  · exact squareOddAll e a d D sp sq sr
  · exact squareOddAll e a d D.swap sp sr sq
  · exact squareOddAll e a d D.flip sq sp sr
  · exact squareOddAll e a d D.flip.swap sq sr sp
  · exact squareOddAll e a d D.swap.flip sr sp sq
  exact squareOddAll e a d D.flip.swap.flip sr sq sp

omit [NeZero n] in
theorem squareThree (D : Trio n p q r) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (cap : n.factorization 2≤5)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,_,_,bf,bg,bh,E,a,d⟩ := from7 hn X Y e bad
  exact squareTrio E a d D sp sq sr cap bf bg bh

end Classification
