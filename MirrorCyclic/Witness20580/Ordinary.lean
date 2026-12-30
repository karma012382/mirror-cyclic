import MirrorCyclic.Witness20580.Range
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option genInjectivity false
set_option genCtorIdx false
namespace Witness20580
open FiniteGeometry DeckFiber

def liftWord (F : Mask) (t : Nat) := F (r7 t) (k147 t) (k20 t)
def carry (r : Nat) := if r == 6 then 1 else 0
def plusR (r : Nat) := (r+1)%7

theorem up (x : Nat) (h : x < 41160) :
    r7 (x+1) = plusR (r7 x) ∧
    k147 (x+1) = (k147 x + carry (r7 x))%147 ∧
    k20 (x+1) = (k20 x + carry (r7 x))%20 := by
  have check : blocks 294 (fun t =>
    (r7 (t+1) == plusR (r7 t)) &&
    ((k147 (t+1) == (k147 t + carry (r7 t))%147) &&
     (k20 (t+1) == (k20 t + carry (r7 t))%20))) = true := rfl
  have a0 := band_split (blocksOK check _ h)
  have b0 := band_split a0.2
  exact ⟨Nat.eq_of_beq_eq_true a0.1,Nat.eq_of_beq_eq_true b0.1,Nat.eq_of_beq_eq_true b0.2⟩

def law (n : Nat) := allBelow n fun i => allBelow n fun j => allBelow 7 fun r =>
    ((i+j)%n+carry r)%n == (i+(j+carry r)%n)%n

theorem offsets (t z : Nat) (ht : t<20580) (hz : z<20580) :
    r7 (t+z) = r7 (r7 t+z) ∧
    k147 (t+z) = (k147 t + k147 (r7 t+z))%147 ∧
    k20 (t+z) = (k20 t + k20 (r7 t+z))%20 := by
  induction z with
  | zero =>
    have check : blocks 147 (fun x =>
      (r7 x == r7 (r7 x)) && ((k147 x == (k147 x + k147 (r7 x))%147) &&
      (k20 x == (k20 x + k20 (r7 x))%20))) = true := rfl
    have a0 := band_split (blocksOK check _ ht)
    have b0 := band_split a0.2
    exact ⟨Nat.eq_of_beq_eq_true a0.1,Nat.eq_of_beq_eq_true b0.1,Nat.eq_of_beq_eq_true b0.2⟩
  | succ z ih =>
    have old := ih (Nat.lt_of_succ_lt hz)
    have h1 := up (t+z) (Nat.add_lt_add ht (Nat.lt_of_succ_lt hz))
    have h2 := up (r7 t+z) (Nat.add_lt_add
      (Nat.lt_trans (Nat.mod_lt t (by decide : 0<7)) (by decide : 7<20580))
      (Nat.lt_of_succ_lt hz))
    have h45 : law 147 = true := rfl
    have h16 : law 20 = true := rfl
    have hr : r7 (r7 t+z)<7 := Nat.mod_lt _ (by decide)
    rw [Nat.add_succ,Nat.add_succ,h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2,old.1,old.2.1,old.2.2]
    refine ⟨rfl,?_,?_⟩
    · exact Nat.eq_of_beq_eq_true (allBelow_sound (allBelow_sound
        (allBelow_sound h45 (k147 t) (Nat.mod_lt _ (by decide)))
          (k147 (r7 t+z)) (Nat.mod_lt _ (by decide))) _ hr)
    · exact Nat.eq_of_beq_eq_true (allBelow_sound (allBelow_sound
        (allBelow_sound h16 (k20 t) (Nat.mod_lt _ (by decide)))
          (k20 (r7 t+z)) (Nat.mod_lt _ (by decide))) _ hr)

def index (rev : Bool) (x : Nat) := if rev then (41160-x)%20580 else x%20580
def reflW (rev : Bool) (F : Mask) := if rev then inv F else F
def indexOK (rev : Bool) := blocks 294 fun x =>
  let t := index rev x
  (r7 t == (if rev then invR (r7 x) else r7 x)) &&
  ((k147 t == (if rev then negC 147 (r7 x) (k147 x) else k147 x)) &&
   (k20 t == (if rev then negC 20 (r7 x) (k20 x) else k20 x)))

theorem atPoint (rev : Bool) (F : Mask) (t z : Nat) (ht : t<20580) (hz : z<20580) :
    bit (liftWord F (index rev (t+z))) = step (reflW rev F) (r7 t) (k147 t) (k20 t) z := by
  have test : indexOK rev = true := by cases rev <;> rfl
  have bound : t+z < 41160 := Nat.add_lt_add ht hz
  have aa := band_split (blocksOK test (t+z) bound)
  have bb := band_split aa.2
  have v := offsets t z ht hz
  unfold liftWord
  rw [Nat.eq_of_beq_eq_true aa.1,Nat.eq_of_beq_eq_true bb.1,Nat.eq_of_beq_eq_true bb.2,
    v.1,v.2.1,v.2.2]
  cases rev <;> rfl

def valid : List Nat → Prop
  | [] => True
  | z :: xs => z < 20580 ∧ valid xs

-- Ordinary binary circular correlations. 41160 is a multiple of the period
-- greater than every t+z in the specified domain.
def oriented (f : Nat → Bool) (rev : Bool) (xs : List Nat) :=
  tot 20580 (fun t => prod (fun z => bit (f (index rev (t+z)))) xs)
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
    change z<20580 ∧ valid xs at h
    rw [prod,prod,ih h.2,atPoint rev F _ _ e.1 h.1,e.2.1,e.2.2.1,e.2.2.2]

theorem ordinary_eq (F : Mask) (xs : List Nat) (h : valid xs) :
    D (liftWord F) xs = deck F xs := by
  rw [D,oriented_eq F false xs h,oriented_eq F true xs h,← Witness2880.plusTot]
  rfl

theorem circular8 : ∃ f g : Nat → Bool,
    (∀ xs : List Nat, valid xs → xs.length ≤ 7 → D f xs = D g xs) ∧
    D f [0,7,1,8,2,9,16,30] = 153 ∧ D g [0,7,1,8,2,9,16,30] = 154 := by
  have h : valid witness := by repeat first | exact True.intro | refine And.intro (by decide) ?_
  refine ⟨liftWord X,liftWord Y,?_,?_,?_⟩
  · intro xs hv hl
    rw [ordinary_eq X xs hv,ordinary_eq Y xs hv]
    exact agree xs (Nat.lt_succ_of_le hl)
  · exact (ordinary_eq X witness h).trans split8.1
  · exact (ordinary_eq Y witness h).trans split8.2

end Witness20580
