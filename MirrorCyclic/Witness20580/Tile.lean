import MirrorCyclic.DeckFiber.Factor
import MirrorCyclic.Witness2880.Range
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Witness20580
open FiniteGeometry DeckFiber
def tile (x : Nat) : Bool :=
  (x < 10 && x != 2) || x == 12

def turn (v : Bool) (j : Nat) := tile (if v then 19-j else j)
def right (v : Bool) (u i : Nat) :=
  if u < 20 then bit (turn v ((u+i)%20)) else 1

def side (v : Bool) (x : Fin 20) := right v x.val
theorem anti_period : allBelow 10 (fun i => tile (i+10) == !(tile i)) = true := rfl
def prev (x : Nat) := if x == 0 then 19 else if x == 20 then 20 else x-1
theorem prev_lt (x : Nat) (hx : x < 21) : prev x < 21 := by
  have h : allBelow 21 (fun t => decide (prev t < 21)) = true := rfl
  exact of_decide_eq_true (allBelow_sound h _ hx)

theorem rotate (rev : Bool) (x y z : Nat) (hx : x < 21) (hy : y < 21) (hz : z < 21) :
    cub 20 (right rev) x y z = cub 20 (right rev) (prev x) (prev y) (prev z) := by
  have hh : allBelow 21 (fun t => (right rev t 19 == right rev (prev t) 0) &&
    allBelow 19 (fun i => right rev t i == right rev (prev t) (i+1))) = true := by
    cases rev <;> rfl
  have top := fun t ht => Nat.eq_of_beq_eq_true (band_split (allBelow_sound hh t ht)).1
  have next := fun t ht i hi => Nat.eq_of_beq_eq_true
    (allBelow_sound (band_split (allBelow_sound hh t ht)).2 i hi)
  let f := fun i => right rev (prev x) i * (right rev (prev y) i * (right rev (prev z) i * 1))
  change right rev x 19 * (right rev y 19 * (right rev z 19 * 1)) +
      tot 19 (fun i => right rev x i * (right rev y i * (right rev z i * 1))) = f 19 + tot 19 f
  rw [shift 19 f, Nat.add_comm _ (f 0), top x hx, top y hy, top z hz]
  apply congrArg (Nat.add (f 0))
  apply totEq
  intro i hi
  dsimp only [f]
  rw [next x hx i hi, next y hy i hi, next z hz i hi]

def anchors (x : Nat) := allBelow 21 fun y => allBelow 21 fun z =>
  cub 20 (right false) x y z == cub 20 (right true) x y z

theorem anchor0 : anchors 0 = true := rfl
theorem same20 : Same 20 4 (side false) (side true) := by
  apply cubSame 20 20 (right false) (right true) (fun _ => rfl) (fun _ => rfl)
  intro x hx y z hy hz
  induction x generalizing y z with
  | zero => exact Nat.eq_of_beq_eq_true (allBelow_sound (allBelow_sound anchor0 y hy) z hz)
  | succ x ih =>
    have h : allBelow 19 (fun t => prev (t+1) == t) = true := rfl
    have he := Nat.eq_of_beq_eq_true (allBelow_sound h x (Nat.lt_of_succ_lt_succ hx))
    rw [rotate false _ _ _ (Nat.lt_succ_of_lt hx) hy hz,
        rotate true _ _ _ (Nat.lt_succ_of_lt hx) hy hz,he]
    exact ih (Nat.lt_of_succ_lt hx) _ _ (prev_lt _ hy) (prev_lt _ hz)

theorem split20 : moment 20 (right false) [0,1,2,4] = 3 ∧
    moment 20 (right true) [0,1,2,4] = 4 := ⟨rfl,rfl⟩

-- Labels 0..48 and 49..69 are translates. 70 is an empty row.
-- The cubic test pads shorter lists with the unit at 71.
def panel (rev : Bool) (u i : Nat) : Nat :=
  if u < 49 then bit (decide ((u+i+3)%49 < 7))
  else if u < 70 then bit (decide ((u-49+i+3+bit rev)%21 < 7))
  else if u == 70 then 0 else 1
def left (r : Bool) (x : Fin 71) := panel r x.val
theorem appendSum (f : Nat → Nat) (a b : Nat) :
    tot (a+b) f = tot b (fun j => f (a+j)) + tot a f := by
  induction b with
  | zero => exact (Nat.zero_add _).symm
  | succ b ih => rw [Nat.add_succ,tot,ih,tot,Nat.add_assoc]

theorem groupSum (f : Nat → Nat) (n m : Nat) :
    tot (n*m) f = tot n (fun i => tot m fun j => f (n*j+i)) := by
  induction m with
  | zero => rw [Nat.mul_zero]; exact (Witness2880.nullTot n).symm
  | succ m ih =>
    rw [Nat.mul_succ,appendSum,ih,← Witness2880.plusTot]
    rfl

def moving (x : Nat) : Bool := 49 ≤ x && x < 70
def spanA (v : Bool) := if v then 20 else 48
def copies (v : Bool) := if v then 7 else 3
def nextCell (d : Nat) (v : Bool) (i : Nat) :=
  if v then (if i == d then 0 else i+1) else i

theorem spin (f : Nat → Nat) (d : Nat) (v : Bool) :
    tot (d+1) (fun i => f (nextCell d v i)) = tot (d+1) f := by
  cases v with
  | false => rfl
  | true =>
    have w : tot d (fun i => f (nextCell d true i)) = tot d (fun i => f (i+1)) := by
      apply totEq
      intro i hi
      unfold nextCell
      cases e : (i == d) with
      | true => exact False.elim (Nat.ne_of_lt hi (Nat.eq_of_beq_eq_true e))
      | false => rfl
    have hd : ∀ l : Nat, (l == l) = true := by intro l; induction l with
      | zero => rfl
      | succ d ih => exact ih
    rw [tot,tot,w,shift,Nat.add_comm]
    unfold nextCell
    rw [hd]
    rfl

def colSum (v u : Bool) (x i : Nat) :=
  tot (copies v) fun j => panel u x ((spanA v+1)*j+i)
def panelTest (v : Bool) :=
  allBelow 72 fun x => allBelow (spanA v+1) fun i =>
    let k := nextCell (spanA v) v i
    (colSum v true x i == colSum v false x k) &&
    ((moving x != v) || allBelow (copies v) fun j =>
      let a := (spanA v+1)*j
      (panel true x (a+i) == panel false x k) &&
      (panel false x (a+k) == panel false x k))
theorem testPanel (v : Bool) : panelTest v = true := by cases v <;> rfl

theorem majority (v : Bool) (x y z : Nat) (hx : x<72) (hy : y<72) (hz : z<72)
    (ex : moving x = v) (ey : moving y = v) :
    cub 147 (panel false) x y z = cub 147 (panel true) x y z := by
  have sizeA : 147 = (spanA v + 1) * copies v := by cases v <;> rfl
  unfold cub
  rw [sizeA,groupSum,groupSum,← spin _ (spanA v) v]
  apply totEq
  intro i hi
  let k := nextCell (spanA v) v i
  have each : ∀ a, a<72 → moving a = v → ∀ j, j<copies v →
      panel true a ((spanA v+1)*j+i) = panel false a k ∧
      panel false a ((spanA v+1)*j+k) = panel false a k := by
    intro a ha ea j hj
    have h := band_split (allBelow_sound (allBelow_sound (testPanel v) a ha) i hi)
    cases bor_split h.2 with
    | inl bad =>
      rw [ea] at bad
      cases v <;> contradiction
    | inr ok =>
      have e := band_split (allBelow_sound ok j hj)
      exact ⟨Nat.eq_of_beq_eq_true e.1,Nat.eq_of_beq_eq_true e.2⟩
  have hz' := Nat.eq_of_beq_eq_true
    (band_split (allBelow_sound (allBelow_sound (testPanel v) z hz) i hi)).1
  let middle := fun (u : Bool) (l : Nat) => panel false x k * (panel false y k * colSum v u z l)
  have eq : middle false k = middle true i := by unfold middle; rw [hz']
  refine Eq.trans ?_ (Eq.trans eq (Eq.symm ?_))
  · unfold middle colSum
    rw [←totMul,←totMul]
    apply totEq
    intro j hj
    rw [(each x hx ex j hj).2,(each y hy ey j hj).2,Nat.mul_one]
  · unfold middle colSum
    rw [←totMul,←totMul]
    apply totEq
    intro j hj
    rw [(each x hx ex j hj).1,(each y hy ey j hj).1,Nat.mul_one]

theorem cyc3 (u : Bool) (x y z : Nat) :
    cub 147 (panel u) x y z = cub 147 (panel u) y z x := by
  apply totEq
  intro i _
  rw [swapF,swapF (panel u x i)]

theorem testA (x : Nat) (hx : x < 71) (y z : Nat) (hy : y < 72) (hz : z < 72) :
    cub 147 (panel false) x y z = cub 147 (panel true) x y z := by
  have h := Nat.lt_succ_of_lt hx
  have pick : ∀ a b c : Bool, a = b ∨ b = c ∨ c = a := by
    intro a b c
    cases a <;> cases b <;> cases c <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  cases pick (moving x) (moving y) (moving z) with
  | inl e => exact majority _ _ _ _ h hy hz e rfl
  | inr other =>
    rw [cyc3 false,cyc3 true]
    cases other with
    | inl e => exact majority _ _ _ _ hy hz h e rfl
    | inr e =>
      rw [cyc3 false,cyc3 true]
      exact majority _ _ _ _ hz h hy e rfl

theorem same147 : Same 147 4 (left false) (left true) :=
  cubSame 71 147 (panel false) (panel true) (fun _ => rfl) (fun _ => rfl) testA
end Witness20580
