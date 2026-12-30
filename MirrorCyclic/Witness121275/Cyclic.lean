import MirrorCyclic.Witness121275.Tile
import MirrorCyclic.CyclePair.Core
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option genInjectivity false
set_option genCtorIdx false
namespace Witness121275
open FiniteGeometry DeckFiber

/- CRT coordinates z = r + 7s with i = s mod 99 and j = s mod 175. -/
abbrev Mask := Nat → Nat → Nat → Bool
def invR (r : Nat) := (7-r)%7
def negC (m r x : Nat) := (2*m-x-(if r == 0 then 0 else 1))%m
def inv (w : Mask) : Mask := fun r i j =>
  w (invR r) (negC 99 r i) (negC 175 r j)
def step (w : Mask) (q i j z : Nat) : Nat :=
  bit (w ((q+z)%7) ((i + ((q+z)/7)%99)%99) ((j + ((q+z)/7)%175)%175))
def sectionD (w : Mask) (q : Nat) (xs : List Nat) :=
  tot 99 fun i => tot 175 fun j => prod (step w q i j) xs
def deck (w : Mask) (xs : List Nat) :=
  tot 7 fun q => sectionD w q xs + sectionD (inv w) q xs
def Lower121275 (k : Nat) : Prop := ∃ X Y : Mask,
    (∀ xs, xs.length < k → deck X xs = deck Y xs) ∧
    ∃ ys, ys.length = k ∧ deck X ys ≠ deck Y ys

def am (u : Bool) (r i : Nat) : Bool :=
  if r == 0 then decide ((i+1)%9 < 3)
  else if r == 1 || r == 6 then decide ((i+1+bit u)%33 < 3) else false
def branch (r : Nat) := r == 2 || r == 5 || r == 3 || r == 4
def bm (v : Bool) (r j : Nat) : Bool :=
  if r == 2 || r == 5 then decide ((j+15)%25 < 5)
  else if r == 3 || r == 4 then decide ((j+2+bit v)%35 < 5) else false
def w (u v : Bool) : Mask := fun r i j =>
  if branch r then bm v r j else am u r i

theorem bool_true {x y : Bool} (h : (x == y) = true) : x = y := by
  cases x <;> cases y
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

theorem invert (u v : Bool) (r i j : Nat) (hr : r<7) (hi : i<99) (hj : j<175) :
    inv (w u v) r i j = w (!u) (!v) r i j := by
  have cr : allBelow 7 (fun t => ((branch (invR t)) == (branch t))) = true := rfl
  have ca : allBelow 7 (fun t => allBelow 99 fun x =>
    am u (invR t) (negC 99 t x) == am (!u) t x) = true := by cases u <;> rfl
  have cb : allBelow 7 (fun t => allBelow 175 fun y =>
    (!(branch t)) || (bm v (invR t) (negC 175 t y) == bm (!v) t y)) = true := by cases v <;> rfl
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

def labelA (r x : Nat) : Fin 43 :=
  if r == 0 then ⟨x%9,Nat.lt_trans (Nat.mod_lt _ (by decide : 0<9)) (by decide)⟩
  else if r == 1 || r == 6 then
    ⟨9+x%33,Nat.lt_trans (Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0<33)) 9) (by decide)⟩
  else ⟨42,by decide⟩
def labelB (r x : Nat) : Fin 61 :=
  if r == 2 || r == 5 then ⟨x%25,Nat.lt_trans (Nat.mod_lt _ (by decide : 0<25)) (by decide)⟩
  else if r == 3 || r == 4 then
    ⟨25+x%35,Nat.lt_trans (Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0<35)) 25) (by decide)⟩
  else ⟨60,by decide⟩
def tag (r x y : Nat) : Sum (Fin 43) (Fin 61) :=
  if branch r then .inr (labelB r y) else .inl (labelA r x)
def selectT (q z : Nat) := tag ((q+z)%7) (((q+z)/7)%99) (((q+z)/7)%175)

open Elementary
theorem strip {m : Nat} (hm : 0<m) (q t : Nat) : (m*q+t)%m = t%m := by
  obtain ⟨s,e⟩ := mod_spec t m hm
  exact mod_unique (q:=q+s) (Nat.mod_lt t hm) (by rw [Nat.mul_add,Nat.add_assoc,←e])

theorem reduce {m n : Nat} (hm : 0<m) (hn : 0<n) (d : Nat) (h : n=m*d) (t a : Nat) :
    (t%n+a)%m = (t+a)%m := by
  obtain ⟨q,e⟩ := mod_spec t n hn
  conv => rhs; rw [e, Nat.add_assoc, h, nmul_assoc, strip hm]
  rw [h]

theorem slide {m n : Nat} (hm : 0<m) (hn : 0<n) (d : Nat) (h : n=m*d) (x i a : Nat) :
    ((i+x)%n+a)%m = (x%m+i+a)%m := by
  rw [reduce hm hn d h, Nat.add_assoc (x%m), reduce hm hm 1 (Nat.mul_one m).symm, Nat.add_comm i, Nat.add_assoc]

theorem tagA (u : Bool) (r x i : Nat) :
    bit (am u r ((i+x)%99)) = A.left u (labelA r x) i := by
  unfold am A.left labelA
  by_cases h : (r == 0) = true
  · rw [ite_eq_left h,ite_eq_left h]
    change _ = A.panel u (x%9) i
    unfold A.panel
    rw [ite_eq_left (Nat.mod_lt x (by decide : 0<9)), slide (by decide : 0<9) (by decide : 0<99) 11 rfl]
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases h' : (r == 1 || r == 6) = true
    · rw [ite_eq_left h',ite_eq_left h']
      change _ = A.panel u (9+x%33) i
      unfold A.panel
      rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right 9 (x%33))),
          ite_eq_left (Nat.add_lt_add_left (Nat.mod_lt x (by decide : 0<33)) 9),
          nadd_sub_cancel_left, Nat.add_assoc _ 1 (bit u), Nat.add_assoc (x%33+i) 1 (bit u),
          slide (by decide : 0<33) (by decide : 0<99) 3 rfl]
    · rw [ite_eq_right h',ite_eq_right h']
      rfl

theorem tagB (v : Bool) (r y j : Nat) :
    bit (bm v r ((j+y)%175)) = B.left v (labelB r y) j := by
  unfold bm B.left labelB
  by_cases h : (r == 2 || r == 5) = true
  · rw [ite_eq_left h,ite_eq_left h]
    change _ = B.panel v (y%25) j
    unfold B.panel
    rw [ite_eq_left (Nat.mod_lt y (by decide : 0<25)), slide (by decide : 0<25) (by decide : 0<175) 7 rfl]
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases h' : (r == 3 || r == 4) = true
    · rw [ite_eq_left h',ite_eq_left h']
      change _ = B.panel v (25+y%35) j
      unfold B.panel
      rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right 25 (y%35))),
          ite_eq_left (Nat.add_lt_add_left (Nat.mod_lt y (by decide : 0<35)) 25),
          nadd_sub_cancel_left, Nat.add_assoc _ 2 (bit v), Nat.add_assoc (y%35+j) 2 (bit v),
          slide (by decide : 0<35) (by decide : 0<175) 5 rfl]
    · rw [ite_eq_right h',ite_eq_right h']
      rfl

theorem tagCorrect (u v : Bool) (r x y i j : Nat)
    (_hr : r<7) (_hx : x<99) (_hy : y<175) (_hi : i<99) (_hj : j<175) :
    bit (w u v r ((i+x)%99) ((j+y)%175)) =
      look (fun _ : Nat => tag r x y) (A.left u) (B.left v) i j 0 := by
  unfold w look tag
  cases e : (branch r) with
  | true => exact tagB v r y j
  | false => exact tagA u r x i

theorem realize (u v : Bool) (q : Nat) (xs : List Nat) :
    sectionD (w u v) q xs = layer 99 175 (selectT q) (A.left u) (B.left v) xs := by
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
      (Nat.mod_lt ((q+z)/7) (by decide : 0<99))
      (Nat.mod_lt ((q+z)/7) (by decide : 0<175)) hi hj)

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
      (Nat.mod_lt _ (by decide : 0<99)) (Nat.mod_lt _ (by decide : 0<175))]

def pieces (u v : Bool) (q : Nat) (xs : List Nat) :=
  moment 99 (A.left u) (lhs (selectT q) xs) * moment 175 (B.left v) (rhs (selectT q) xs)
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
  exact glue _ A.same99 B.same175 xs h

def witness : List Nat := [0,7,1,8,2,9,94,101]
theorem split8 : deck X witness = 109 ∧ deck Y witness = 108 := by
  unfold X Y
  rw [bridge,bridge]
  exact ⟨rfl,rfl⟩
theorem counts : deck X [0] = 41610 ∧ deck Y [0] = 41610 := by
  unfold X Y
  rw [bridge,bridge]
  exact ⟨rfl,rfl⟩

theorem R121275 : Lower121275 8 := by
  refine ⟨X,Y,agree,witness,rfl,?_⟩
  rw [split8.1,split8.2]
  exact (by decide : 109 ≠ 108)

end Witness121275
