import MirrorCyclic.Witness2880.Cyclic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option genInjectivity false
set_option genCtorIdx false
namespace Witness2880
open FiniteGeometry DeckFiber

def layer4 (z : Nat) := z%4
def k45 (z : Nat) := (z/4)%45
def k16 (z : Nat) := (z/4)%16
def dec (r i j : Nat) := r+4*((496*i+225*j)%720)

theorem back (z : Nat) (hz : z<2880) : dec (layer4 z) (k45 z) (k16 z) = z := by
  have h : allBelow 2880 (fun t => dec (layer4 t) (k45 t) (k16 t) == t) = true := rfl
  exact Nat.eq_of_beq_eq_true (allBelow_sound h z hz)

theorem forward (r i j : Nat) (hr : r<4) (hi : i<45) (hj : j<16) :
    dec r i j < 2880 ∧ layer4 (dec r i j) = r ∧ k45 (dec r i j) = i ∧ k16 (dec r i j) = j := by
  have h : allBelow 4 (fun s => allBelow 45 fun x => allBelow 16 fun y =>
    let t := dec s x y
    (t<2880) && ((layer4 t == s) && ((k45 t == x) && (k16 t == y)))) = true := rfl
  have p := band_split (allBelow_sound (allBelow_sound (allBelow_sound h r hr) i hi) j hj)
  have q := band_split p.2
  have v := band_split q.2
  exact ⟨of_decide_eq_true p.1,Nat.eq_of_beq_eq_true q.1,
    Nat.eq_of_beq_eq_true v.1,Nat.eq_of_beq_eq_true v.2⟩

theorem plusTot (n : Nat) (f g : Nat → Nat) :
    tot n (fun i => f i + g i) = tot n f + tot n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tot,tot,tot,ih,Nat.add_assoc,Nat.add_assoc (f n) (tot n f),Nat.add_left_comm (g n)]

theorem nullTot (n : Nat) : tot n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [tot,ih]

theorem switchTot (m n : Nat) (f : Nat → Nat → Nat) :
    tot m (fun i => tot n (f i)) = tot n (fun j => tot m (fun i => f i j)) := by
  induction m with
  | zero => exact (nullTot n).symm
  | succ m ih =>
    rw [tot,ih]
    exact (plusTot n (f m) (fun j => tot m (fun i => f i j))).symm

theorem pickTot {n k : Nat} {f : Nat → Nat} (hk : k<n)
    (off : ∀ i, i<n → i≠k → f i = 0) : tot n f = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    rw [tot]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl e =>
      have h : tot n f = 0 := Eq.trans
        (totEq (fun i hi => off i (Nat.lt_succ_of_lt hi)
          (fun he => Nat.ne_of_lt hi (he.trans e)))) (nullTot n)
      rw [e,h,Nat.add_zero]
    | inr h =>
      rw [off n (Nat.lt_succ_self _) (Nat.ne_of_gt h), Nat.zero_add]
      exact ih h (fun i hi => off i (Nat.lt_succ_of_lt hi))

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

theorem col (f : Nat → Nat) (z : Nat) (hz : z<2880) :
    (tot 4 fun r => tot 45 fun i => tot 16 fun j => raw f r i j z) = f z := by
  have skip : ∀ r i j, r<4 → i<45 → j<16 →
      (r≠layer4 z ∨ i≠k45 z ∨ j≠k16 z) → raw f r i j z = 0 := by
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
  have hr : layer4 z < 4 := Nat.mod_lt _ (by decide)
  have hi : k45 z < 45 := Nat.mod_lt _ (by decide)
  have hj : k16 z < 16 := Nat.mod_lt _ (by decide)
  rw [pickTot hr]
  · rw [pickTot hi]
    · rw [pickTot hj]
      · have e := onDiag f (layer4 z) (k45 z) (k16 z)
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
    tot 2880 f = tot 4 (fun r => tot 45 fun i => tot 16 fun j => f (dec r i j)) := by
  have row : ∀ r i j, r<4 → i<45 → j<16 → tot 2880 (raw f r i j) = f (dec r i j) := by
    intro r i j hr hi hj
    rw [pickTot (forward r i j hr hi hj).1]
    · exact onDiag f r i j
    · intro z _ ne
      unfold raw
      cases he : (dec r i j == z) with
      | false => rfl
      | true => exact False.elim (ne (Nat.eq_of_beq_eq_true he).symm)
  refine Eq.trans (totEq (fun z hz => (col f z hz).symm)) ?_
  rw [switchTot 2880 4]
  apply totEq
  intro r hr
  rw [switchTot 2880 45]
  apply totEq
  intro i hi
  rw [switchTot 2880 16]
  exact totEq (fun j hj => row r i j hr hi hj)

end Witness2880
