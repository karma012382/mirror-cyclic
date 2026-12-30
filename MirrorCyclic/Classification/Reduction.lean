import MirrorCyclic.Classification.FamilyF
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

open Construction (Factors)
variable {F : Factors}
def Line4 (F : Factors) := F.s=2 ∧ F.i=1 ∧ F.l=1 ∧ F.u=0
def Remaining (F : Factors) := Line4 F ∨ LineDouble F ∨ LineE F
def Outstanding (n : ℕ) := ∃ F, Canonical n F ∧ Remaining F

theorem Canonical.reduce (C : Canonical n F) (col : Mirror7Collision n) :
    F.positive ∨ Remaining F := by
  rcases C.outside col with h|h|h|h|h|h
  · exact .inl h
  · obtain ⟨h,l,k,j,i,a⟩ := h
    have D := C.three l;rw [a] at D
    obtain ⟨hn,X,Y,e,bad⟩ := col
    exact (bad (familyF D (by rw [C.dy,h]) (by rw [← a,C.ha,i,a])
      (by rw [C.hb,j]) (by rw [C.hc,k]) hn X Y e)).elim
  · obtain ⟨h|h,i,l,u⟩ := h
    · obtain ⟨hn,X,Y,e,bad⟩ := col
      exact (bad (squareFour (C.quad i u) (by rw [C.dy,h]) hn X Y e)).elim
    exact .inr (.inl ⟨h,i,l,u⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  obtain ⟨h,i,a,j,k⟩ := h
  have D := C.two k;rw [a] at D
  obtain ⟨hn,X,Y,e,bad⟩ := col
  exact (bad (cubePair D (by rw [C.hb,j]) (by rw [← a,C.ha,i,a]) (by rw [C.dy,h]) hn X Y e)).elim

omit [NeZero n] in
theorem exact8 : Mirror7Collision n ↔ Construction.Mirror7 n := by
  constructor
  · rintro ⟨hn,X,Y,e,bad⟩
    exact ⟨hn,X,Y,e,pair8 hn X Y e bad,bad⟩
  rintro ⟨hn,X,Y,e,_,bad⟩
  exact ⟨hn,X,Y,e,bad⟩

omit [NeZero n] in
theorem allOrders (hn : 0<n) (h : Construction.PosTable1 n) : Mirror7Collision n :=
  exact8.mpr (Construction.table1_implies_mirror7_collision hn h)
omit [NeZero n] in
theorem dichotomy (hn : 0<n) (h : Mirror7Collision n) : Construction.PosTable1 n ∨ Outstanding n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨F,C⟩ := canonical hn
  rcases C.reduce h with e|e
  · exact .inl ⟨F,C.num,e⟩
  exact .inr ⟨F,C,e⟩

omit [NeZero n] in
theorem completeOff (hn : 0<n) (no : ¬Outstanding n) : Construction.PosTable1 n ↔ Construction.Mirror7 n :=
  ⟨Construction.table1_implies_mirror7_collision hn,fun h => (dichotomy hn (exact8.mpr h)).resolve_right no⟩

omit [NeZero n] in
theorem oddTableIff (od : Odd n) : Construction.PosTable1 n ↔ Construction.Mirror7 n := by
  have hn : 0<n := by have := Nat.odd_iff.mp od;omega
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨F,C⟩ := canonical hn
  exact ⟨Construction.table1_implies_mirror7_collision hn,fun h => ⟨F,C.num,C.oddTable od ((odd_complete8 od).mpr h)⟩⟩

theorem allReconstruct8 (n : ℕ) : Construction.Reconstructs n 8 := fun hn X Y e => reconstruct8 hn X Y e

theorem combine (left : ∀ n, Outstanding n → ¬ Mirror7Collision n) :
    ∀ n, 0<n → (Construction.PosTable1 n ↔ Construction.Mirror7 n) := by
  intro n hn
  refine ⟨Construction.table1_implies_mirror7_collision hn,fun h => ?_⟩
  have col := exact8.mpr h
  exact (dichotomy hn col).resolve_right fun u => left n u col

end Classification
