import MirrorCyclic.Witness2880.Tile
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option genInjectivity false
set_option genCtorIdx false
namespace Witness2880
open FiniteGeometry DeckFiber

/- CRT coordinates for the 2880-cycle are
   (r,i,j) ↔ z ≡ r + 4i mod 180, z ≡ r + 4j mod 64.
   In the sums only the 4 * 45 * 16 valid indices are consulted.
   An offset is any natural number of steps in the positive direction. -/
abbrev Mask := Nat → Nat → Nat → Bool
def invR (r : Nat) := (4-r)%4
def negC (m r x : Nat) := (2*m-x-(if r == 0 then 0 else 1))%m
def inv (w : Mask) : Mask := fun r i j =>
  w (invR r) (negC 45 r i) (negC 16 r j)
def step (w : Mask) (q i j z : Nat) : Nat :=
  bit (w ((q+z)%4) ((i + ((q+z)/4)%45)%45) ((j + ((q+z)/4)%16)%16))
def sectionD (w : Mask) (q : Nat) (xs : List Nat) :=
  tot 45 fun i => tot 16 fun j => prod (step w q i j) xs
def deck (w : Mask) (xs : List Nat) :=
  tot 4 fun q => sectionD w q xs + sectionD (inv w) q xs
def Lower2880 (k : Nat) : Prop := ∃ X Y : Mask,
    (∀ xs, xs.length < k → deck X xs = deck Y xs) ∧
    ∃ ys, ys.length = k ∧ deck X ys ≠ deck Y ys

def am (u : Bool) (r i : Nat) : Bool :=
  if r == 0 then decide ((i+1)%9 < 3) else decide ((i+1+bit u)%15 < 3)
def w (u v : Bool) : Mask := fun r i j =>
  if r == 2 then turn v j else am u r i

theorem bool_true {x y : Bool} (h : (x == y) = true) : x = y := by
  cases x <;> cases y
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

theorem invert (u v : Bool) (r i j : Nat) (hr : r<4) (hi : i<45) (hj : j<16) :
    inv (w u v) r i j = w (!u) (!v) r i j := by
  have cr : allBelow 4 (fun t => ((invR t == 2) == (t == 2))) = true := rfl
  have ca : allBelow 4 (fun t => allBelow 45 fun x =>
    am u (invR t) (negC 45 t x) == am (!u) t x) = true := by cases u <;> rfl
  have cb : allBelow 4 (fun t => allBelow 16 fun y =>
    (t != 2) || (turn v (negC 16 t y) == turn (!v) y)) = true := by cases v <;> rfl
  have er := bool_true (allBelow_sound cr r hr)
  have ea := bool_true (allBelow_sound (allBelow_sound ca r hr) i hi)
  have eb := bor_split (allBelow_sound (allBelow_sound cb r hr) j hj)
  unfold inv w
  rw [er,ea]
  cases e : (r == 2) with
  | false => rfl
  | true =>
    cases eb with
    | inl bad =>
      change (!(r == 2)) = true at bad
      rw [e] at bad
      exact Bool.noConfusion bad
    | inr good => exact bool_true good

def labelA (r x : Nat) : Fin 24 :=
  if r == 0 then ⟨x%9,Nat.lt_trans (Nat.mod_lt _ (by decide : 0<9)) (by decide)⟩
  else ⟨9+x%15,Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0<15)) 9⟩
def tag (r x y : Nat) : Sum (Fin 24) (Fin 16) :=
  if r == 2 then .inr ⟨y%16,Nat.mod_lt _ (by decide)⟩ else .inl (labelA r x)
def selectT (q z : Nat) := tag ((q+z)%4) (((q+z)/4)%45) (((q+z)/4)%16)

def aIdent (u : Bool) (r : Nat) := allBelow 45 fun x => allBelow 45 fun i =>
  bit (am u r ((i+x)%45)) == leftA u (labelA r x) i
def bIdent (v : Bool) := allBelow 16 fun y => allBelow 16 fun j =>
  bit (turn v ((j+y)%16)) == right v (y%16) j

theorem tagCorrect (u v : Bool) (r x y i j : Nat)
    (hr : r<4) (hx : x<45) (hy : y<16) (hi : i<45) (hj : j<16) :
    bit (w u v r ((i+x)%45) ((j+y)%16)) =
      look (fun _ : Nat => tag r x y) (leftA u) (side v) i j 0 := by
  have ca : allBelow 4 (aIdent u) = true := by cases u <;> rfl
  have cb : bIdent v = true := by cases v <;> rfl
  have ea := Nat.eq_of_beq_eq_true
    (allBelow_sound (allBelow_sound (allBelow_sound ca r hr) x hx) i hi)
  have eb := Nat.eq_of_beq_eq_true (allBelow_sound (allBelow_sound cb y hy) j hj)
  unfold w look tag
  cases e : (r == 2) with
  | true => exact eb
  | false => exact ea

theorem realize (u v : Bool) (q : Nat) (xs : List Nat) :
    sectionD (w u v) q xs = layer 45 16 (selectT q) (leftA u) (side v) xs := by
  apply totEq
  intro i hi
  apply totEq
  intro j hj
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [prod,prod,ih]
    exact congrArg (fun n => n * _) (tagCorrect u v _ _ _ i j
      (Nat.mod_lt (q+z) (by decide : 0<4))
      (Nat.mod_lt ((q+z)/4) (by decide : 0<45))
      (Nat.mod_lt ((q+z)/4) (by decide : 0<16)) hi hj)

theorem reflectSection (u v : Bool) (q : Nat) (xs : List Nat) :
    sectionD (inv (w u v)) q xs = sectionD (w (!u) (!v)) q xs := by
  apply totEq
  intro i _
  apply totEq
  intro j _
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [prod,prod,ih,step,step,invert u v _ _ _ (Nat.mod_lt _ (by decide : 0<4))
      (Nat.mod_lt _ (by decide : 0<45)) (Nat.mod_lt _ (by decide : 0<16))]

def pieces (u v : Bool) (q : Nat) (xs : List Nat) :=
  moment 45 (leftA u) (lhs (selectT q) xs) * moment 16 (side v) (rhs (selectT q) xs)
def folded (u v : Bool) (xs : List Nat) :=
  tot 4 fun q => pieces u v q xs + pieces (!u) (!v) q xs

theorem bridge (u v : Bool) (xs : List Nat) : deck (w u v) xs = folded u v xs := by
  apply totEq
  intro q _
  rw [reflectSection,realize,realize,factor,factor]
  rfl

def X := w false false
def Y := w true false
theorem agree (xs : List Nat) (h : xs.length < 8) : deck X xs = deck Y xs := by
  apply totEq
  intro q _
  unfold X Y
  rw [reflectSection,reflectSection,realize,realize,realize,realize]
  exact glue _ sameA same16 xs h

def witness : List Nat := [0,4,1,5,2,6,10,18]
theorem split8 : deck X witness = 1 ∧ deck Y witness = 2 := by
  unfold X Y
  rw [bridge,bridge]
  exact ⟨rfl,rfl⟩
theorem counts : deck X [0] = 1776 ∧ deck Y [0] = 1776 := by
  unfold X Y
  rw [bridge,bridge]
  exact ⟨rfl,rfl⟩

theorem R2880 : Lower2880 8 := by
  refine ⟨X,Y,agree,witness,rfl,?_⟩
  rw [split8.1,split8.2]
  exact (by decide : 1 ≠ 2)

end Witness2880
