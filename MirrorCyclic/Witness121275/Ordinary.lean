import MirrorCyclic.Witness121275.Range
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option genInjectivity false
set_option genCtorIdx false
namespace Witness121275
open FiniteGeometry DeckFiber

def liftWord (F : Mask) (t : Nat) := F (r7 t) (k99 t) (k175 t)
open Elementary CyclePair
theorem addRem (c a b : Nat) : (a+b)%(c+1) = (a%(c+1)+b%(c+1))%(c+1) :=
  congrArg Fin.val (zpair (c:=c) a b).symm

theorem offsets (t u : Nat) :
    r7 (t+u) = r7 (r7 t+u) ∧
    k99 (t+u) = (k99 t + k99 (r7 t+u))%99 ∧
    k175 (t+u) = (k175 t + k175 (r7 t+u))%175 := by
  have e : t+u = 7*(t/7+(r7 t+u)/7)+r7 (r7 t+u) := by
    rw [Nat.mul_add, Nat.add_assoc, ← split7, ← Nat.add_assoc, ← split7]
  have d := read7 _ _ _ (Nat.mod_lt _ (by decide : 0<7)) e
  unfold k99 k175
  rw [d.2]
  exact ⟨d.1,addRem 98 _ _,addRem 174 _ _⟩

theorem periodic (x : Nat) :
    r7 (x%121275) = r7 x ∧ k99 (x%121275) = k99 x ∧ k175 (x%121275) = k175 x := by
  obtain ⟨q,h⟩ := mod_spec x 121275 (by decide)
  have e : x = 7*(17325*q + (x%121275)/7)+r7 (x%121275) := by
    rw [Nat.mul_add, Nat.add_assoc, ← split7, ← nmul_assoc]; exact h
  have d := read7 _ _ _ (Nat.mod_lt _ (by decide : 0<7)) e
  unfold k99 k175
  rw [d.2]
  refine ⟨d.1.symm,?_,?_⟩
  · change _ = (99*175*q + _)%99
    rw [nmul_assoc, strip (by decide : 0<99)]
  · change _ = (175*99*q + _)%175
    rw [nmul_assoc 175 99, strip (by decide : 0<175)]

def debt (r : Nat) := if r == 0 then 0 else 1
def negLaw (m : Nat) := allBelow 7 fun r => allBelow m fun i =>
  (i + debt r + negC m r i)%m == 0

theorem quotientNeg (c k l r : Nat) (hr : r<7)
    (hc : 34650%(c+1)=0) (law : negLaw (c+1) = true)
    (e : k + debt r + l = 34650) :
    l%(c+1) = negC (c+1) r (k%(c+1)) := by
  have hi := Nat.mod_lt k (Nat.succ_pos c)
  have u := Nat.eq_of_beq_eq_true (allBelow_sound (allBelow_sound law r hr) _ hi)
  have p : z c (k%(c+1)+debt r) = z c (k+debt r) := zleft k (debt r)
  have v : za (z c (k+debt r)) (z c l) =
      za (z c (k+debt r)) (z c (negC (c+1) r (k%(c+1)))) := by
    rw [zpair,e,←p,zpair]
    apply Fin.ext
    exact hc.trans u.symm
  have small := Nat.mod_lt (2*(c+1)-k%(c+1)-debt r) (Nat.succ_pos c)
  exact (congrArg Fin.val (zcancel v)).trans (zsmall small)

theorem negative (x : Nat) (h : x < 242550) :
    r7 (242550-x) = invR (r7 x) ∧
    k99 (242550-x) = negC 99 (r7 x) (k99 x) ∧
    k175 (242550-x) = negC 175 (r7 x) (k175 x) := by
  let y := 242550-x
  have eq : x+y = 242550 := nadd_sub_of_le (Nat.le_of_lt h)
  have hr : r7 x<7 := Nat.mod_lt _ (by decide)
  have hs : r7 y<7 := Nat.mod_lt _ (by decide)
  have small : allBelow 7 (fun a => allBelow 7 fun b =>
    ((a+b)%7 != 0) || ((b == invR a) && (a+b == 7*debt a))) = true := rfl
  have e : (r7 x+r7 y)%7=0 := (addRem 6 x y).symm.trans (by rw [eq])
  have t := bor_split (allBelow_sound (allBelow_sound small _ hr) _ hs)
  cases t with
  | inl bad =>
    rw [e] at bad
    exact False.elim (Bool.noConfusion bad)
  | inr good =>
    have a := band_split good
    have b := Nat.eq_of_beq_eq_true a.2
    have g : x/7+debt (r7 x)+y/7 = 34650 := by
      apply nmul_left_cancel (by decide : 0<7)
      rw [Nat.mul_add,Nat.mul_add,←b,←Nat.add_assoc,←split7,
          Nat.add_assoc,Nat.add_comm (r7 y),←split7]
      exact eq
    exact ⟨Nat.eq_of_beq_eq_true a.1,quotientNeg 98 _ _ _ hr rfl rfl g,
      quotientNeg 174 _ _ _ hr rfl rfl g⟩

def index (rev : Bool) (x : Nat) := if rev then (242550-x)%121275 else x%121275
def reflW (rev : Bool) (F : Mask) := if rev then inv F else F

theorem atPoint (rev : Bool) (F : Mask) (t z : Nat) (ht : t<121275) (hz : z<121275) :
    bit (liftWord F (index rev (t+z))) = step (reflW rev F) (r7 t) (k99 t) (k175 t) z := by
  have v := offsets t z
  unfold liftWord index
  cases rev with
  | false =>
    have a := periodic (t+z)
    rw [ite_eq_right (by decide : ¬false=true),a.1,a.2.1,a.2.2,v.1,v.2.1,v.2.2]
    rfl
  | true =>
    have a := periodic (242550-(t+z))
    have b := negative (t+z) (Nat.add_lt_add ht hz)
    rw [ite_eq_left (rfl : true=true),a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,v.1,v.2.1,v.2.2]
    rfl

def valid : List Nat → Prop
  | [] => True
  | z :: xs => z < 121275 ∧ valid xs

-- Ordinary binary circular correlations. 242550 is a multiple of the period
-- greater than every t+z in the specified domain.
def oriented (f : Nat → Bool) (rev : Bool) (xs : List Nat) :=
  tot 121275 (fun t => prod (fun z => bit (f (index rev (t+z)))) xs)
def D (f : Nat → Bool) (xs : List Nat) := oriented f false xs + oriented f true xs

theorem oriented_eq (F : Mask) (rev : Bool) (xs : List Nat) (h : valid xs) :
    oriented (liftWord F) rev xs = tot 7 (fun r => sectionD (reflW rev F) r xs) := by
  unfold oriented
  rw [reindex]
  apply totEq
  intro r hr
  apply totEq
  intro i hi
  apply totEq
  intro j hj
  have e := forward r i j hr hi hj
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change z<121275 ∧ valid xs at h
    rw [prod,prod,ih h.2,atPoint rev F _ _ e.1 h.1,e.2.1,e.2.2.1,e.2.2.2]

theorem ordinary_eq (F : Mask) (xs : List Nat) (h : valid xs) :
    D (liftWord F) xs = deck F xs := by
  rw [D,oriented_eq F false xs h,oriented_eq F true xs h,← Witness2880.plusTot]
  rfl

theorem circular8 : ∃ f g : Nat → Bool,
    (∀ xs : List Nat, valid xs → xs.length ≤ 7 → D f xs = D g xs) ∧
    D f [0,7,1,8,2,9,94,101] = 109 ∧ D g [0,7,1,8,2,9,94,101] = 108 := by
  have h : valid witness := by repeat first | exact True.intro | refine And.intro (by decide) ?_
  refine ⟨liftWord X,liftWord Y,?_,?_,?_⟩
  · intro xs hv hl
    rw [ordinary_eq X xs hv,ordinary_eq Y xs hv]
    exact agree xs (Nat.lt_succ_of_le hl)
  · exact (ordinary_eq X witness h).trans split8.1
  · exact (ordinary_eq Y witness h).trans split8.2

end Witness121275
