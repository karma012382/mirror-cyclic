import MirrorCyclic.Classification.FourAll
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
theorem Canonical.necessary (C : Canonical n F) (col : Mirror7Collision n) : F.positive := by
  rcases C.reduce col with h|h|h|h
  · exact h
  · obtain ⟨h,i,_,u⟩ := h
    obtain ⟨hn,X,Y,e,bad⟩ := col
    exact (bad (fourSquare (C.quad i u) (by rw [C.dy,h]) hn X Y e)).elim
  · obtain ⟨h,i,j,k,l⟩ := h
    obtain ⟨hn,X,Y,e,bad⟩ := col
    exact (bad (fourDouble (C.three l) (by rw [C.ha,i]) (by rw [C.hb,j]) (by rw [C.hc,k])
      (by rw [C.dy,h]) hn X Y e)).elim
  obtain ⟨h,i,l,k,j,b,c⟩ := h
  obtain ⟨hn,X,Y,e,bad⟩ := col
  exact (bad (familyE (C.three l) (by rw [C.ha,i]) (by rw [C.hb,j]) (by rw [C.hc,k])
    (by rw [C.dy,h]) (by have := F.pb.ge;have := F.pb.odd;omega)
    (by have := F.pc.ge;have := F.pc.odd;omega) hn X Y e)).elim

omit [NeZero n] in
theorem necessity (hn : 0<n) (col : Mirror7Collision n) : Construction.PosTable1 n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨F,C⟩ := canonical hn
  exact ⟨F,C.num,C.necessary col⟩

omit [NeZero n] in
theorem evenNecessity (hn : 0<n) (_even : Even n)
    (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) (bad : ¬Construction.Cong hn X Y) : Construction.PosTable1 n :=
  necessity hn ⟨hn,X,Y,e,bad⟩

omit [NeZero n] in
theorem same7Cong (hn : 0<n) (outside : ¬Construction.PosTable1 n)
    (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y :=
  by_contra fun bad => outside (necessity hn ⟨hn,X,Y,e,bad⟩)

omit [NeZero n] in
theorem mirror7Iff (hn : 0<n) : Construction.PosTable1 n ↔ FourierDeck.Mirror7Collision n :=
  ⟨allOrders hn,necessity hn⟩

omit [NeZero n] in
theorem tableIff (hn : 0<n) : Construction.PosTable1 n ↔ Construction.Mirror7 n := by
  rcases Nat.even_or_odd n with h|h
  · exact (mirror7Iff hn).trans exact8
  exact oddTableIff h

omit [NeZero n] in
theorem reconstruct7Iff (hn : 0<n) : Construction.Reconstructs n 7 ↔ ¬Construction.PosTable1 n := by
  refine ⟨fun R p => ?_,fun h _ X Y e => same7Cong hn h X Y e⟩
  obtain ⟨u,X,Y,t,bad⟩ := (mirror7Iff hn).mp p
  exact bad (R u X Y t)

theorem allNatural : ∀ n : ℕ, 1≤n →
    (Construction.PosTable1 n ↔ Construction.Mirror7 n) ∧
    (Construction.PosTable1 n ↔ FourierDeck.Mirror7Collision n) ∧
    (Construction.Reconstructs n 7 ↔ ¬Construction.PosTable1 n) ∧ Construction.Reconstructs n 8 :=
  fun n hn => ⟨tableIff hn,mirror7Iff hn,reconstruct7Iff hn,allReconstruct8 n⟩

end Classification
