import MirrorCyclic.Classification.Reduction
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

omit [NeZero n] in
theorem offTableReconstructs (hn : 0<n) (outside : ¬Construction.PosTable1 n)
    (reduced : ¬Outstanding n) : Construction.Reconstructs n 7 := by
  intro h X Y e
  by_contra bad
  exact outside ((dichotomy hn ⟨h,X,Y,e,bad⟩).resolve_right reduced)

theorem tableSharp (hn : 0<n) (pos : Construction.PosTable1 n) :
    Construction.Reconstructs n 8 ∧ ∀ k, Construction.Reconstructs n k → 8≤k :=
  ⟨allReconstruct8 n,fun _ => Construction.table1_R_ge_eight hn pos⟩

theorem fullIffResidual :
    (∀ n, 0<n → (Construction.PosTable1 n ↔ Construction.Mirror7 n)) ↔
    (∀ n, Outstanding n → FourierDeck.Mirror7Collision n → Construction.PosTable1 n) := by
  constructor
  · intro h n _ c
    exact (h n (by obtain ⟨hn,_⟩ := c;exact hn)).mpr (exact8.mp c)
  intro h n hn
  refine ⟨Construction.table1_implies_mirror7_collision hn,fun m => ?_⟩
  have c := exact8.mpr m
  exact (dichotomy hn c).elim id (fun r => h n r c)

end Classification
