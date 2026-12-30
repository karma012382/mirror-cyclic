import MirrorCyclic.Classification.OddNumeric
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

open Construction (Factors OP)
variable {F : Factors}

def LineF (F : Factors) := F.s=1 ∧ F.exceptionF
def LineFour (F : Factors) := (F.s=1 ∨ F.s=2) ∧ F.i=1 ∧ F.l=1 ∧ F.u=0
def LineDouble (F : Factors) := F.s=2 ∧ F.i=2 ∧ F.j=1 ∧ F.k=1 ∧ F.l=0
def LineE (F : Factors) := F.s=3 ∧ F.i=2 ∧ F.E
def LineCube (F : Factors) := F.s=4 ∧ F.i=3 ∧ F.a=3 ∧ F.j=1 ∧ F.k=0
def Boundary (F : Factors) := LineF F ∨ LineFour F ∨ LineDouble F ∨ LineE F ∨ LineCube F

theorem Canonical.two (C : Canonical n F) (h : F.k=0) : Duo n F.a F.b := by
  refine ⟨FourierDeck.prime F.pa,FourierDeck.prime F.pb,F.ab,by have := F.pa.ge;omega,by have := F.pb.ge;omega,?_⟩
  intro s pr dn
  by_contra! ne
  have := C.top2 s (toOP pr ne.1) ne.2.1 ne.2.2
  have := (pr.dvd_iff_one_le_factorization (NeZero.ne n)).mp dn;omega

theorem Canonical.three (C : Canonical n F) (h : F.l=0) : Trio n F.a F.b F.c := by
  refine ⟨FourierDeck.prime F.pa,FourierDeck.prime F.pb,F.ab,by have := F.pa.ge;omega,by have := F.pb.ge;omega,?_,
    FourierDeck.prime F.pc,by have := F.pc.ge;omega,F.ac.symm,F.bc.symm⟩
  intro s pr dn
  exact or_iff_not_imp_left.mpr fun ne => C.labels3 h (toOP pr ne) dn

theorem Canonical.pairBounds (C : Canonical n F) (col : Mirror7Collision n) (k0 : F.k=0) :
    4≤F.s ∧ 1≤F.j ∧ 3≤F.i+F.j ∧ (6≤F.s ∨ 4≤F.i+F.j) := by
  obtain ⟨hn,X,Y,e,bad⟩ := col
  have D := C.two k0
  have few : Few n := by
    intro p q r pp qq rr pn qn rn p2 q2 r2
    have := (D.all p pp pn).resolve_left p2
    have := (D.all q qq qn).resolve_left q2
    have := (D.all r rr rn).resolve_left r2;omega
  have sort := F.sort
  have one : 1≤F.j := by
    by_contra! t
    apply bad
    apply atMostOne _ hn X Y e
    intro p q pp qq pn qn p2 q2
    have h (s : ℕ) (pr : s.Prime) (dn : s ∣ n) (s2 : s≠2) : s=F.a := by
      by_contra! ne
      have := C.top1 s (toOP pr s2) ne
      have := (pr.dvd_iff_one_le_factorization (NeZero.ne n)).mp dn;omega
    rw [h _ pp pn p2,h _ qq qn q2]
  have cap := C.dy
  have hc : 4≤F.s := by
    by_contra! h
    exact bad (atMostTwo few (by omega) hn X Y e)
  have sum : 3≤F.i+F.j := by
    by_contra! h
    exact bad (simplePair few (fun r pr ne => (C.top0 r (toOP pr ne)).trans (by omega)) hn X Y e)
  refine ⟨hc,one,sum,?_⟩
  by_contra! h
  exact bad (pairFive D (by rw [C.hb];omega) (by rw [C.ha];omega) (by omega) hn X Y e)

theorem Canonical.tripleBounds (C : Canonical n F) (col : Mirror7Collision n)
    (_k1 : 1≤F.k) (l0 : F.l=0) :
    (6≤F.s ∨ 2≤F.i) ∧ (2≤F.s ∨ 3≤F.i ∨ 2≤F.j) := by
  obtain ⟨hn,X,Y,e,bad⟩ := col
  have D := C.three l0
  have sort := F.sort
  have s := C.dy
  constructor
  · by_contra! h
    exact bad (squareThree D (by rw [C.ha];omega) (by rw [C.hb];omega) (by rw [C.hc];omega) (by omega) hn X Y e)
  by_contra! h
  exact bad (doubleThree D (by rw [C.ha];omega) (by rw [C.hb];omega) (by rw [C.hc];omega) (by omega) hn X Y e)

theorem Canonical.thirtyOut (C : Canonical n F) (col : Mirror7Collision n) (one : F.s=1) (E : F.E) :
    False := by
  obtain ⟨l,k,j,sb,sc⟩ := E
  have sort := F.sort
  have ug : F.u=0 := by omega
  have vg : F.v=0 := by omega
  have wg : F.w=0 := by omega
  have stop := F.stop wg
  have ba := F.pa.ge;have bb := F.pb.ge;have bc := F.pc.ge
  have va := F.pa.odd;have vb := F.pb.odd;have vc := F.pc.odd
  have ab := F.ab;have ac := F.ac;have be := F.bc
  have m : n=30*F.a^F.i := by
    rw [← C.num,Construction.Factors.number,one,l,k,j,ug,vg,wg,stop]
    rcases (by omega : F.b=3 ∧ F.c=5 ∨ F.b=5 ∧ F.c=3) with ⟨b,c⟩|⟨b,c⟩ <;> rw [b,c] <;> ring
  obtain ⟨hn,X,Y,e,bad⟩ := col
  exact bad (thirty (FourierDeck.prime F.pa) (by omega) m hn X Y e)

theorem Canonical.outside (C : Canonical n F) (col : Mirror7Collision n) :
    F.positive ∨ Boundary F := by
  have s := F.sort
  by_cases od : F.s=0
  · have o : Odd n := Nat.odd_iff.mpr (by
      have t := Nat.prime_two.dvd_iff_one_le_factorization (NeZero.ne n)
      rw [C.dy,od] at t;omega)
    exact .inl (C.oddTable o ((odd_complete o).mpr col))
  have e : F.s=1 → ¬ F.E := C.thirtyOut col
  have k0 := C.pairBounds col
  have kOne := C.tripleBounds col
  have wt : F.weight=F.i+F.j+F.k+F.l+F.u+F.v+F.w := rfl
  by_cases sk : F.s≥6
  · have jc : 1≤F.j := by by_contra! t;have := k0 (by omega);omega
    have wc : 3≤F.weight := by by_contra! t;have := k0 (by omega);omega
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨sk,jc,wc⟩))))))
  by_cases t : F.k=0
  · have w := k0 t
    have w4 : 4≤F.weight := by omega
    rcases (by omega : F.s=4 ∨ F.s=5) with l|l
    · by_cases h : F.j=1 ∧ F.i=3 ∧ F.a=3
      · exact .inr (.inr (.inr (.inr (.inr ⟨l,h.2.1,h.2.2,h.1,t⟩))))
      exact .inl (.inr (.inr (.inr (.inr (.inl ⟨l,w.2.1,w4,fun v => h v.2⟩)))))
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨l,w.2.1,w4⟩))))))
  have k : 1≤F.k := by omega
  have ge4 : 4≤F.weight := by
    by_contra! h
    have := (kOne k (by omega)).1;omega
  rcases (by omega : F.s=1 ∨ F.s=2 ∨ F.s=3 ∨ F.s=4 ∨ F.s=5) with h|h|h|h|h
  · by_cases f : F.exceptionF
    · exact .inr (.inl ⟨h,f⟩)
    by_cases u : 5≤F.weight
    · exact .inl (.inr (.inl ⟨h,k,u,e h,f⟩))
    have l : 1≤F.l := by
      by_contra! z
      have := (kOne k (by omega)).2;omega
    exact .inr (.inr (.inl ⟨.inl h,by omega,by omega,by omega⟩))
  · by_cases u : 5≤F.weight
    · exact .inl (.inr (.inr (.inl ⟨h,k,u⟩)))
    by_cases z : F.l=0
    · exact .inr (.inr (.inr (.inl ⟨h,by omega,by omega,by omega,z⟩)))
    exact .inr (.inr (.inl ⟨.inr h,by omega,by omega,by omega⟩))
  · by_cases u : F.E ∧ F.i=2
    · exact .inr (.inr (.inr (.inr (.inl ⟨h,u.2,u.1⟩))))
    exact .inl (.inr (.inr (.inr (.inl ⟨h,k,ge4,u⟩))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨h,by omega,ge4,fun e => t e.1⟩)))))
  exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨h,by omega,ge4⟩))))))

end Classification
