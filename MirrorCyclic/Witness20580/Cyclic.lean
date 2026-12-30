import MirrorCyclic.Witness20580.Tile
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option genInjectivity false
set_option genCtorIdx false
namespace Witness20580
open FiniteGeometry DeckFiber

/- CRT coordinates for the 20580-cycle are
   (r,i,j) ↔ z ≡ r + 7i mod 1029, z ≡ r + 7j mod 140.
   In the sums only the 7 * 147 * 20 valid indices are consulted.
   An offset is any natural number of steps in the positive direction. -/
abbrev Mask := Nat → Nat → Nat → Bool
def invR (r : Nat) := (7-r)%7
def negC (m r x : Nat) := (2*m-x-(if r == 0 then 0 else 1))%m
def inv (w : Mask) : Mask := fun r i j =>
  w (invR r) (negC 147 r i) (negC 20 r j)
def step (w : Mask) (q i j z : Nat) : Nat :=
  bit (w ((q+z)%7) ((i + ((q+z)/7)%147)%147) ((j + ((q+z)/7)%20)%20))
def sectionD (w : Mask) (q : Nat) (xs : List Nat) :=
  tot 147 fun i => tot 20 fun j => prod (step w q i j) xs
def deck (w : Mask) (xs : List Nat) :=
  tot 7 fun q => sectionD w q xs + sectionD (inv w) q xs
def Lower20580 (k : Nat) : Prop := ∃ X Y : Mask,
    (∀ xs, xs.length < k → deck X xs = deck Y xs) ∧
    ∃ ys, ys.length = k ∧ deck X ys ≠ deck Y ys

def am (u : Bool) (r i : Nat) : Bool :=
  if r == 0 then decide ((i+3)%49 < 7)
  else if r == 1 || r == 6 then decide ((i+3+bit u)%21 < 7) else false
def branch (r : Nat) := r == 2 || r == 5
def w (u v : Bool) : Mask := fun r i j =>
  if branch r then turn v j else am u r i

theorem bool_true {x y : Bool} (h : (x == y) = true) : x = y := by
  cases x <;> cases y
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

theorem invert (u v : Bool) (r i j : Nat) (hr : r<7) (hi : i<147) (hj : j<20) :
    inv (w u v) r i j = w (!u) (!v) r i j := by
  have cr : allBelow 7 (fun t => ((branch (invR t)) == (branch t))) = true := rfl
  have ca : allBelow 7 (fun t => allBelow 147 fun x =>
    am u (invR t) (negC 147 t x) == am (!u) t x) = true := by cases u <;> rfl
  have cb : allBelow 7 (fun t => allBelow 20 fun y =>
    (!(branch t)) || (turn v (negC 20 t y) == turn (!v) y)) = true := by cases v <;> rfl
  have er := bool_true (allBelow_sound cr r hr)
  have ea := bool_true (allBelow_sound (allBelow_sound ca r hr) i hi)
  have eb := bor_split (allBelow_sound (allBelow_sound cb r hr) j hj)
  unfold inv w
  rw [er,ea]
  cases e : (branch r) with
  | false => rfl
  | true =>
    cases eb with
    | inl bad =>
      change (!(branch r)) = true at bad
      rw [e] at bad
      exact Bool.noConfusion bad
    | inr good => exact bool_true good

def labelA (r x : Nat) : Fin 71 :=
  if r == 0 then ⟨x%49,Nat.lt_trans (Nat.mod_lt _ (by decide : 0<49)) (by decide)⟩
  else if r == 1 || r == 6 then
    ⟨49+x%21,Nat.lt_trans (Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0<21)) 49) (by decide)⟩
  else ⟨70,by decide⟩
def tag (r x y : Nat) : Sum (Fin 71) (Fin 20) :=
  if branch r then .inr ⟨y%20,Nat.mod_lt _ (by decide)⟩ else .inl (labelA r x)
def selectT (q z : Nat) := tag ((q+z)%7) (((q+z)/7)%147) (((q+z)/7)%20)

def aIdent (u : Bool) (r : Nat) := allBelow 147 fun x => allBelow 147 fun i =>
  bit (am u r ((i+x)%147)) == left u (labelA r x) i
def bIdent (v : Bool) := allBelow 20 fun y => allBelow 20 fun j =>
  bit (turn v ((j+y)%20)) == right v (y%20) j

theorem tagCorrect (u v : Bool) (r x y i j : Nat)
    (hr : r<7) (hx : x<147) (hy : y<20) (hi : i<147) (hj : j<20) :
    bit (w u v r ((i+x)%147) ((j+y)%20)) =
      look (fun _ : Nat => tag r x y) (left u) (side v) i j 0 := by
  have ca : allBelow 7 (aIdent u) = true := by cases u <;> rfl
  have cb : bIdent v = true := by cases v <;> rfl
  have ea := Nat.eq_of_beq_eq_true
    (allBelow_sound (allBelow_sound (allBelow_sound ca r hr) x hx) i hi)
  have eb := Nat.eq_of_beq_eq_true (allBelow_sound (allBelow_sound cb y hy) j hj)
  unfold w look tag
  cases e : (branch r) with
  | true => exact eb
  | false => exact ea

theorem realize (u v : Bool) (q : Nat) (xs : List Nat) :
    sectionD (w u v) q xs = layer 147 20 (selectT q) (left u) (side v) xs := by
  apply totEq
  intro i hi
  apply totEq
  intro j hj
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [prod,prod,ih]
    exact congrArg (fun n => n * _) (tagCorrect u v _ _ _ i j
      (Nat.mod_lt (q+z) (by decide : 0<7))
      (Nat.mod_lt ((q+z)/7) (by decide : 0<147))
      (Nat.mod_lt ((q+z)/7) (by decide : 0<20)) hi hj)

theorem reflectSection (u v : Bool) (q : Nat) (xs : List Nat) :
    sectionD (inv (w u v)) q xs = sectionD (w (!u) (!v)) q xs := by
  apply totEq
  intro i _
  apply totEq
  intro j _
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [prod,prod,ih,step,step,invert u v _ _ _ (Nat.mod_lt _ (by decide : 0<7))
      (Nat.mod_lt _ (by decide : 0<147)) (Nat.mod_lt _ (by decide : 0<20))]

def pieces (u v : Bool) (q : Nat) (xs : List Nat) :=
  moment 147 (left u) (lhs (selectT q) xs) * moment 20 (side v) (rhs (selectT q) xs)
def folded (u v : Bool) (xs : List Nat) :=
  tot 7 fun q => pieces u v q xs + pieces (!u) (!v) q xs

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
  exact glue _ same147 same20 xs h

def witness : List Nat := [0,7,1,8,2,9,16,30]
theorem split8 : deck X witness = 153 ∧ deck Y witness = 154 := by
  unfold X Y
  rw [bridge,bridge]
  exact ⟨rfl,rfl⟩
theorem counts : deck X [0] = 10640 ∧ deck Y [0] = 10640 := by
  unfold X Y
  rw [bridge,bridge]
  exact ⟨rfl,rfl⟩

theorem R20580 : Lower20580 8 := by
  refine ⟨X,Y,agree,witness,rfl,?_⟩
  rw [split8.1,split8.2]
  exact (by decide : 153 ≠ 154)

end Witness20580
