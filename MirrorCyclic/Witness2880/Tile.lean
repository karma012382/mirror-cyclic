import MirrorCyclic.DeckFiber.Factor
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Witness2880
open FiniteGeometry DeckFiber
def tile (x : Nat) : Bool :=
  x == 3 || x == 4 || x == 6 || x == 8 || x == 9 || x == 10 || x == 13 || x == 15

def turn (v : Bool) (j : Nat) := tile (if v then 15-j else j)
def right (v : Bool) (u i : Nat) :=
  if u < 16 then bit (turn v ((u+i)%16)) else 1

def side (v : Bool) (x : Fin 16) := right v x.val
theorem anti_period : allBelow 8 (fun i => tile (i+8) == !(tile i)) = true := rfl
theorem check16 : verify3 17 16 (right false) (right true) = true := rfl
theorem same16 : Same 16 4 (side false) (side true) := by
  apply cubSame 16 16 (right false) (right true) (fun _ => rfl) (fun _ => rfl)
  intro x hx y z hy hz
  exact Nat.eq_of_beq_eq_true (allBelow_sound (allBelow_sound
    (allBelow_sound check16 x (Nat.lt_succ_of_lt hx)) y hy) z hz)

theorem split16 : moment 16 (right false) [0,1,2,4] = 0 ∧
    moment 16 (right true) [0,1,2,4] = 1 := ⟨rfl,rfl⟩
end Witness2880
