import MirrorCyclic.Witness121275.Cyclic
import MirrorCyclic.Witness2880.Range
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option genInjectivity false
set_option genCtorIdx false
namespace Witness121275
open FiniteGeometry DeckFiber

-- Split long bounded checks into consecutive intervals of 495.
def blocks (n : Nat) (p : Nat → Bool) :=
  allBelow n fun i => allBelow 495 fun j => p (495*i+j)
theorem rightDiff {u v : Nat} (h : u ≤ v) : ∃ j, v = u+j := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨j+1,congrArg Nat.succ hj⟩
theorem blocksOK {n : Nat} {p : Nat → Bool} (h : blocks n p = true)
    (t : Nat) (ht : t < 495*n) : p t = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ ht)
  | succ n ih =>
    cases Nat.lt_or_ge t (495*n) with
    | inl e => exact ih (band_split h).2 e
    | inr e =>
      obtain ⟨j,eq⟩ := rightDiff e
      rw [eq,Nat.mul_succ] at ht
      rw [eq]
      exact allBelow_sound (band_split h).1 j (Nat.lt_of_add_lt_add_left ht)

open Elementary
def r7 (z : Nat) := z%7
def k99 (z : Nat) := (z/7)%99
def k175 (z : Nat) := (z/7)%175
def mix (i j : Nat) := (7525*i+9801*j)%17325
def dec (r i j : Nat) := 7*mix i j + r

theorem split7 (x : Nat) : x = 7*(x/7)+r7 x := by
  obtain ⟨r,hr,e⟩ := div_spec x 7 (by decide)
  have u : r7 x = r := mod_unique hr e
  rw [u]; exact e

theorem read7 (x q r : Nat) (h : r<7) (e : x=7*q+r) :
    r7 x=r ∧ x/7=q := by
  exact ⟨mod_unique h e,quot_unique (Nat.mod_lt x (by decide : 0<7)) h ((split7 x).symm.trans e)⟩

theorem back (z : Nat) (hz : z<121275) : dec (r7 z) (k99 z) (k175 z) = z := by
  have h : blocks 35 (fun t => mix (t%99) (t%175) == t) = true := rfl
  have lt : z/7 < 17325 := by
    apply Nat.lt_of_not_ge
    intro e
    have le : 121275 ≤ z := Nat.le_trans (Nat.mul_le_mul_left 7 e)
      (Nat.le_trans (Nat.le_add_right _ (r7 z)) (Nat.le_of_eq (split7 z).symm))
    exact Nat.not_lt_of_ge le hz
  unfold dec k99 k175
  rw [Nat.eq_of_beq_eq_true (blocksOK h (z/7) lt)]
  exact (split7 z).symm

theorem forward (r i j : Nat) (hr : r<7) (hi : i<99) (hj : j<175) :
    dec r i j < 121275 ∧ r7 (dec r i j) = r ∧ k99 (dec r i j) = i ∧ k175 (dec r i j) = j := by
  have h : allBelow 99 (fun x => allBelow 175 fun y =>
    (mix x y % 99 == x) && (mix x y % 175 == y)) = true := rfl
  have p := band_split (allBelow_sound (allBelow_sound h i hi) j hj)
  have ee := read7 (dec r i j) (mix i j) r hr rfl
  have less : 7*mix i j + r < 7*(mix i j+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left hr _
  have le : 7*(mix i j+1) ≤ 121275 :=
    Nat.mul_le_mul_left 7 (Nat.mod_lt _ (by decide : 0<17325))
  refine ⟨Nat.lt_of_lt_of_le less le,ee.1,?_,?_⟩
  · unfold k99
    rw [ee.2]
    exact Nat.eq_of_beq_eq_true p.1
  · unfold k175
    rw [ee.2]
    exact Nat.eq_of_beq_eq_true p.2

open Witness2880 (plusTot nullTot switchTot pickTot)
def raw (f : Nat → Nat) (r i j z : Nat) :=
  if dec r i j == z then f z else 0

theorem onDiag (f : Nat → Nat) (r i j : Nat) : raw f r i j (dec r i j) = f (dec r i j) := by
  have e : ∀ n : Nat, (n == n) = true := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  unfold raw
  rw [e]
  rfl

theorem col (f : Nat → Nat) (z : Nat) (hz : z<121275) :
    (tot 7 fun r => tot 99 fun i => tot 175 fun j => raw f r i j z) = f z := by
  have skip : ∀ r i j, r<7 → i<99 → j<175 →
      (r≠r7 z ∨ i≠k99 z ∨ j≠k175 z) → raw f r i j z = 0 := by
    intro r i j hr hi hj ne
    unfold raw
    cases he : (dec r i j == z) with
    | false => rfl
    | true =>
      have a0 := (forward r i j hr hi hj).2
      rw [Nat.eq_of_beq_eq_true he] at a0
      cases ne with
      | inl a1 => exact False.elim (a1 a0.1.symm)
      | inr a1 =>
        cases a1 with
        | inl a2 => exact False.elim (a2 a0.2.1.symm)
        | inr a2 => exact False.elim (a2 a0.2.2.symm)
  have hr : r7 z < 7 := Nat.mod_lt _ (by decide)
  have hi : k99 z < 99 := Nat.mod_lt _ (by decide)
  have hj : k175 z < 175 := Nat.mod_lt _ (by decide)
  rw [pickTot hr]
  · rw [pickTot hi]
    · rw [pickTot hj]
      · have e := onDiag f (r7 z) (k99 z) (k175 z)
        rw [back _ hz] at e
        exact e
      · exact fun j h n => skip _ _ j hr hi h (.inr (.inr n))
    · intro i h n
      exact Eq.trans (totEq (fun j v => skip _ i j hr h v (.inr (.inl n)))) (nullTot _)
  · intro r h n
    refine Eq.trans (totEq ?_) (nullTot _)
    intro i h'
    exact Eq.trans (totEq (fun j v => skip r i j h h' v (.inl n))) (nullTot _)

theorem reindex (f : Nat → Nat) :
    tot 121275 f = tot 7 (fun r => tot 99 fun i => tot 175 fun j => f (dec r i j)) := by
  have row : ∀ r i j, r<7 → i<99 → j<175 → tot 121275 (raw f r i j) = f (dec r i j) := by
    intro r i j hr hi hj
    rw [pickTot (forward r i j hr hi hj).1]
    · exact onDiag f r i j
    · intro z _ ne
      unfold raw
      cases he : (dec r i j == z) with
      | false => rfl
      | true => exact False.elim (ne (Nat.eq_of_beq_eq_true he).symm)
  refine Eq.trans (totEq (fun z hz => (col f z hz).symm)) ?_
  rw [switchTot 121275 7]
  apply totEq
  intro r hr
  rw [switchTot 121275 99]
  apply totEq
  intro i hi
  rw [switchTot 121275 175]
  exact totEq (fun j hj => row r i j hr hi hj)

end Witness121275
