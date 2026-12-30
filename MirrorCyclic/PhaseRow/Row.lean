import MirrorCyclic.CyclePair.Core
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2000000
namespace PhaseRow

def bit (b : Bool) : Nat := if b then 1 else 0

-- An active odd coordinate at a fixed parity excludes every other direction.
theorem rectangle {Q U : Type} (f : Q → U → Bool)
    (sep : ∀ i j u v, bit (f i u) + bit (f j v) = bit (f i v) + bit (f j u))
    (i j : Q) (u : U) (lo : f i u = false) (hi : f j u = true) :
    ∀ t v, f t v = f t u := by
  intro t v
  have h := sep i j u v
  rw [lo,hi] at h
  have z : f i v = false := by
    cases a : f i v with
    | false => rfl
    | true =>
      rw [a] at h
      cases b : f j v <;> rw [b] at h <;> contradiction
  have r := sep i t u v
  rw [lo,z] at r
  cases a : f t v <;> cases b : f t u <;> rw [a,b] at r <;> first | rfl | contradiction

-- The sum of the two parity slices is independent of the odd coordinate.
theorem lock {Q U : Type} (f : Bool → Q → U → Bool)
    (sep : ∀ i j u v, bit (f false i u) + bit (f false j v) =
      bit (f false i v) + bit (f false j u))
    (pair : ∀ i j u, bit (f false i u) + bit (f true i u) =
      bit (f false j u) + bit (f true j u))
    (i j : Q) (u : U) (lo : f false i u = false) (hi : f false j u = true) :
    ∀ t v, f false t v = f false t u ∧ f true t v = !(f false t u) := by
  have w := rectangle (f false) sep i j u lo hi
  intro t v
  refine ⟨w t v, ?_⟩
  have h := pair i j v
  rw [w i v,w j v,lo,hi] at h
  have z : f true i v = true := by
    cases a : f true i v with
    | true => rfl
    | false =>
      rw [a] at h
      cases b : f true j v <;> rw [b] at h <;> contradiction
  have e := pair i t v
  rw [w i v,lo,z,w t v] at e
  cases a : f false t u <;> cases b : f true t v <;> rw [a,b] at e <;>
    first | rfl | contradiction

-- CRT coordinates (parity, residue mod 5). The odd slice is the complement.
abbrev Five := Bool × Bool × Bool × Bool × Bool
def turn (x : Five) : Five :=
  (!x.2.1, !x.2.2.1, !x.2.2.2.1, !x.2.2.2.2, !x.1)
def shift : Nat → Five → Five
  | 0, x => x
  | n+1, x => turn (shift n x)
def both (b c : Bool) : Nat := bit b * bit c + bit (!b) * bit (!c)
def hits (x y : Five) : Nat :=
  both x.1 y.1 + both x.2.1 y.2.1 + both x.2.2.1 y.2.2.1 +
  both x.2.2.2.1 y.2.2.2.1 + both x.2.2.2.2 y.2.2.2.2
def card (x : Five) (i : Nat) := hits x (shift i x)
def canon (i j : Nat) : Five :=
  if i == 0 then (false,false,false,false,false)
  else if i == 4 then (false,false,true,false,true)
  else if j == 1 then (false,false,false,true,true)
  else (false,false,false,false,true)

theorem reduce10 (x : Five) :
    ∃ i, shift i x = canon (card x 1) (card x 2) := by
  obtain ⟨a,b,c,d,e⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact ⟨0,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨9,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨9,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨9,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨1,rfl⟩

theorem twoCards (x y : Five) (h : card x 1 = card y 1)
    (k : card x 2 = card y 2) : ∃ i j, shift i x = shift j y := by
  obtain ⟨i,hi⟩ := reduce10 x
  obtain ⟨j,hj⟩ := reduce10 y
  rw [h,k] at hi
  exact ⟨i,j,hi.trans hj.symm⟩
end PhaseRow
