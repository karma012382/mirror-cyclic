import MirrorCyclic.Witness20580.Tile
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Witness121275
open FiniteGeometry DeckFiber
open Witness20580 (groupSum spin nextCell)

namespace A
def panel (rev : Bool) (u i : Nat) : Nat :=
  if u < 9 then bit (decide ((u+i+1)%9 < 3))
  else if u < 42 then bit (decide ((u-9+i+1+bit rev)%33 < 3))
  else if u == 42 then 0 else 1
def left (r : Bool) (x : Fin 43) := panel r x.val
def moving (x : Nat) : Bool := 9 ≤ x && x < 42
def spanA (v : Bool) := if v then 32 else 8
def copies (v : Bool) := if v then 3 else 11
def colSum (v u : Bool) (x i : Nat) :=
  tot (copies v) fun j => panel u x ((spanA v+1)*j+i)
def panelTest (v : Bool) :=
  allBelow 44 fun x => allBelow (spanA v+1) fun i =>
    let k := nextCell (spanA v) v i
    (colSum v true x i == colSum v false x k) &&
    ((moving x != v) || allBelow (copies v) fun j =>
      let a := (spanA v+1)*j
      (panel true x (a+i) == panel false x k) &&
      (panel false x (a+k) == panel false x k))
theorem testPanel (v : Bool) : panelTest v = true := by cases v <;> rfl

theorem majority (v : Bool) (x y z : Nat) (hx : x<44) (hy : y<44) (hz : z<44)
    (ex : moving x = v) (ey : moving y = v) :
    cub 99 (panel false) x y z = cub 99 (panel true) x y z := by
  have sizeA : 99 = (spanA v + 1) * copies v := by cases v <;> rfl
  unfold cub
  rw [sizeA,groupSum,groupSum,← spin _ (spanA v) v]
  apply totEq
  intro i hi
  let k := nextCell (spanA v) v i
  have each : ∀ a, a<44 → moving a = v → ∀ j, j<copies v →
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
    cub 99 (panel u) x y z = cub 99 (panel u) y z x := by
  apply totEq
  intro i _
  rw [swapF,swapF (panel u x i)]

theorem testA (x : Nat) (hx : x < 43) (y z : Nat) (hy : y < 44) (hz : z < 44) :
    cub 99 (panel false) x y z = cub 99 (panel true) x y z := by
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

theorem same99 : Same 99 4 (left false) (left true) :=
  cubSame 43 99 (panel false) (panel true) (fun _ => rfl) (fun _ => rfl) testA
end A

namespace B
def panel (rev : Bool) (u i : Nat) : Nat :=
  if u < 25 then bit (decide ((u+i+15)%25 < 5))
  else if u < 60 then bit (decide ((u-25+i+2+bit rev)%35 < 5))
  else if u == 60 then 0 else 1
def left (r : Bool) (x : Fin 61) := panel r x.val
def moving (x : Nat) : Bool := 25 ≤ x && x < 60
def spanA (v : Bool) := if v then 34 else 24
def copies (v : Bool) := if v then 5 else 7
def colSum (v u : Bool) (x i : Nat) :=
  tot (copies v) fun j => panel u x ((spanA v+1)*j+i)
def panelTest (v : Bool) :=
  allBelow 62 fun x => allBelow (spanA v+1) fun i =>
    let k := nextCell (spanA v) v i
    (colSum v true x i == colSum v false x k) &&
    ((moving x != v) || allBelow (copies v) fun j =>
      let a := (spanA v+1)*j
      (panel true x (a+i) == panel false x k) &&
      (panel false x (a+k) == panel false x k))
theorem testPanel (v : Bool) : panelTest v = true := by cases v <;> rfl

theorem majority (v : Bool) (x y z : Nat) (hx : x<62) (hy : y<62) (hz : z<62)
    (ex : moving x = v) (ey : moving y = v) :
    cub 175 (panel false) x y z = cub 175 (panel true) x y z := by
  have sizeA : 175 = (spanA v + 1) * copies v := by cases v <;> rfl
  unfold cub
  rw [sizeA,groupSum,groupSum,← spin _ (spanA v) v]
  apply totEq
  intro i hi
  let k := nextCell (spanA v) v i
  have each : ∀ a, a<62 → moving a = v → ∀ j, j<copies v →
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
    cub 175 (panel u) x y z = cub 175 (panel u) y z x := by
  apply totEq
  intro i _
  rw [swapF,swapF (panel u x i)]

theorem testA (x : Nat) (hx : x < 61) (y z : Nat) (hy : y < 62) (hz : z < 62) :
    cub 175 (panel false) x y z = cub 175 (panel true) x y z := by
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

theorem same175 : Same 175 4 (left false) (left true) :=
  cubSame 61 175 (panel false) (panel true) (fun _ => rfl) (fun _ => rfl) testA
end B
end Witness121275
