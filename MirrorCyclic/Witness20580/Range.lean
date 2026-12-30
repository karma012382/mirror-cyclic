import MirrorCyclic.Witness20580.Cyclic
import MirrorCyclic.Witness2880.Range
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option genInjectivity false
set_option genCtorIdx false
namespace Witness20580
open FiniteGeometry DeckFiber

-- Split long bounded checks into consecutive intervals of 140.
def blocks (n : Nat) (p : Nat → Bool) :=
  allBelow n fun i => allBelow 140 fun j => p (140*i+j)
theorem rightDiff {u v : Nat} (h : u ≤ v) : ∃ j, v = u+j := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨j+1,congrArg Nat.succ hj⟩
theorem blocksOK {n : Nat} {p : Nat → Bool} (h : blocks n p = true)
    (t : Nat) (ht : t < 140*n) : p t = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ ht)
  | succ n ih =>
    cases Nat.lt_or_ge t (140*n) with
    | inl e => exact ih (band_split h).2 e
    | inr e =>
      obtain ⟨j,eq⟩ := rightDiff e
      rw [eq,Nat.mul_succ] at ht
      rw [eq]
      exact allBelow_sound (band_split h).1 j (Nat.lt_of_add_lt_add_left ht)

def r7 (z : Nat) := z%7
def k147 (z : Nat) := (z/7)%147
def k20 (z : Nat) := (z/7)%20
def dec (r i j : Nat) := r+7*((2500*i+441*j)%2940)

theorem back (z : Nat) (hz : z<20580) : dec (r7 z) (k147 z) (k20 z) = z := by
  have h : blocks 147 (fun t => dec (r7 t) (k147 t) (k20 t) == t) = true := rfl
  exact Nat.eq_of_beq_eq_true (blocksOK h z hz)

theorem forward (r i j : Nat) (hr : r<7) (hi : i<147) (hj : j<20) :
    dec r i j < 20580 ∧ r7 (dec r i j) = r ∧ k147 (dec r i j) = i ∧ k20 (dec r i j) = j := by
  have h : allBelow 7 (fun s => allBelow 147 fun x => allBelow 20 fun y =>
    let t := dec s x y
    (t<20580) && ((r7 t == s) && ((k147 t == x) && (k20 t == y)))) = true := rfl
  have p := band_split (allBelow_sound (allBelow_sound (allBelow_sound h r hr) i hi) j hj)
  have q := band_split p.2
  have v := band_split q.2
  exact ⟨of_decide_eq_true p.1,Nat.eq_of_beq_eq_true q.1,
    Nat.eq_of_beq_eq_true v.1,Nat.eq_of_beq_eq_true v.2⟩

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

theorem col (f : Nat → Nat) (z : Nat) (hz : z<20580) :
    (tot 7 fun r => tot 147 fun i => tot 20 fun j => raw f r i j z) = f z := by
  have skip : ∀ r i j, r<7 → i<147 → j<20 →
      (r≠r7 z ∨ i≠k147 z ∨ j≠k20 z) → raw f r i j z = 0 := by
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
  have hi : k147 z < 147 := Nat.mod_lt _ (by decide)
  have hj : k20 z < 20 := Nat.mod_lt _ (by decide)
  rw [pickTot hr]
  · rw [pickTot hi]
    · rw [pickTot hj]
      · have e := onDiag f (r7 z) (k147 z) (k20 z)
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
    tot 20580 f = tot 7 (fun r => tot 147 fun i => tot 20 fun j => f (dec r i j)) := by
  have row : ∀ r i j, r<7 → i<147 → j<20 → tot 20580 (raw f r i j) = f (dec r i j) := by
    intro r i j hr hi hj
    rw [pickTot (forward r i j hr hi hj).1]
    · exact onDiag f r i j
    · intro z _ ne
      unfold raw
      cases he : (dec r i j == z) with
      | false => rfl
      | true => exact False.elim (ne (Nat.eq_of_beq_eq_true he).symm)
  refine Eq.trans (totEq (fun z hz => (col f z hz).symm)) ?_
  rw [switchTot 20580 7]
  apply totEq
  intro r hr
  rw [switchTot 20580 147]
  apply totEq
  intro i hi
  rw [switchTot 20580 20]
  exact totEq (fun j hj => row r i j hr hi hj)

end Witness20580
