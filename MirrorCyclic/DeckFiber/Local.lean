import MirrorCyclic.FiniteGeometry.GF
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option genInjectivity false
set_option genCtorIdx false
namespace DeckFiber
open FiniteGeometry

def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f n + tot n f

def bit (b : Bool) : Nat := if b then 1 else 0
def anti (x : Nat) : Bool :=
  (x < 7 && x != 2) || x == 9
def a (rev : Bool) (u i : Nat) : Nat :=
  if u < 9 then bit (decide ((u+i+1)%9 < 3))
  else if u < 24 then bit (decide ((u-9+i+1+bit rev)%15 < 3))
  else 1
def b (rev : Bool) (u i : Nat) : Nat :=
  if u < 14 then bit (anti (if rev then 13-(u+i)%14 else (u+i)%14))
  else 1

def cub (n : Nat) (f : Nat → Nat → Nat) (x y z : Nat) :=
  tot n (fun i => f x i * (f y i * (f z i * 1)))
def verify3 (m n : Nat) (f g : Nat → Nat → Nat) :=
  allBelow m fun x => allBelow m fun y => allBelow m fun z =>
    cub n f x y z == cub n g x y z

theorem checkB : verify3 15 14 (b false) (b true) = true := rfl

theorem totEq {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    tot n f = tot n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tot,tot,h n (Nat.lt_succ_self n),
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem shift (n : Nat) (f : Nat → Nat) :
    f n + tot n f = tot n (fun i => f (i+1)) + f 0 := by
  induction n with
  | zero => exact Nat.add_comm _ _
  | succ n ih => rw [tot,tot,ih,Nat.add_assoc]

def prev (x : Nat) := if x == 0 then 8 else if x == 9 then 23
  else if x == 24 then 24 else x-1

theorem prev_lt (x : Nat) (hx : x < 25) : prev x < 25 := by
  have h : allBelow 25 (fun t => decide (prev t < 25)) = true := rfl
  exact of_decide_eq_true (allBelow_sound h _ hx)

theorem rotate (rev : Bool) (x y z : Nat) (hx : x < 25) (hy : y < 25) (hz : z < 25) :
    cub 45 (a rev) x y z = cub 45 (a rev) (prev x) (prev y) (prev z) := by
  have hh : allBelow 25 (fun t => (a rev t 44 == a rev (prev t) 0) &&
    allBelow 44 (fun i => a rev t i == a rev (prev t) (i+1))) = true := by
    cases rev <;> rfl
  have top := fun t ht => Nat.eq_of_beq_eq_true (band_split (allBelow_sound hh t ht)).1
  have next := fun t ht i hi => Nat.eq_of_beq_eq_true
    (allBelow_sound (band_split (allBelow_sound hh t ht)).2 i hi)
  let f := fun i => a rev (prev x) i * (a rev (prev y) i * (a rev (prev z) i * 1))
  change a rev x 44 * (a rev y 44 * (a rev z 44 * 1)) +
      tot 44 (fun i => a rev x i * (a rev y i * (a rev z i * 1))) = f 44 + tot 44 f
  rw [shift 44 f, Nat.add_comm _ (f 0), top x hx, top y hy, top z hz]
  apply congrArg (Nat.add (f 0))
  apply totEq
  intro i hi
  dsimp only [f]
  rw [next x hx i hi, next y hy i hi, next z hz i hi]

def anchors (x : Nat) := allBelow 25 fun y => allBelow 25 fun z =>
  cub 45 (a false) x y z == cub 45 (a true) x y z

theorem anchor0 : anchors 0 = true := rfl
theorem anchor9 : anchors 9 = true := rfl
theorem testA (x : Nat) (hx : x < 24) (y z : Nat) (hy : y < 25) (hz : z < 25) :
    cub 45 (a false) x y z = cub 45 (a true) x y z := by
  induction x generalizing y z with
  | zero => exact Nat.eq_of_beq_eq_true (allBelow_sound (allBelow_sound anchor0 y hy) z hz)
  | succ x ih =>
    have h : allBelow 23 (fun t => (t+1 == 9) || (prev (t+1) == t)) = true := rfl
    cases bor_split (allBelow_sound h x (Nat.lt_of_succ_lt_succ hx)) with
    | inl he =>
      rw [Nat.eq_of_beq_eq_true he]
      exact Nat.eq_of_beq_eq_true (allBelow_sound (allBelow_sound anchor9 y hy) z hz)
    | inr he =>
      rw [rotate false _ _ _ (Nat.lt_succ_of_lt hx) hy hz,
          rotate true _ _ _ (Nat.lt_succ_of_lt hx) hy hz,Nat.eq_of_beq_eq_true he]
      exact ih (Nat.lt_of_succ_lt hx) _ _ (prev_lt _ hy) (prev_lt _ hz)
end DeckFiber
