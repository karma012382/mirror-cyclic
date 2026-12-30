import MirrorCyclic.Construction.Even
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {n m k : Nat}
abbrev ZMod (n : Nat) := Fin n
def bitSet (f : Nat → Nat) (x : ZMod n) := decide (f x.val = 1)
def Binary (f : Nat → Nat) := ∀ i, f i=0 ∨ f i=1
def read (hn : 0<n) (X : ZMod n → Bool) (i : Nat) : Nat :=
  if X ⟨i%n,Nat.mod_lt i hn⟩ then 1 else 0
def D (n : Nat) (f : Nat → Nat) (p : List Nat) := met n f p + met n (flip n f) p
def deck (hn : 0<n) (X : ZMod n → Bool) (p : List Nat) := D n (read hn X) p
def Cong (hn : 0<n) (X Y : ZMod n → Bool) : Prop :=
  ∃ t : Nat, (∀ i, read hn X i=read hn Y (i+t)) ∨
    (∀ i, read hn X i=flip n (read hn Y) (i+t))
def Mirror7 (n : Nat) : Prop :=
  ∃ (hn : 0<n) (X Y : ZMod n → Bool),
    (∀ p, p.length ≤ 7 → deck hn X p=deck hn Y p) ∧
    (∃ p, p.length=8 ∧ deck hn X p≠deck hn Y p) ∧ ¬Cong hn X Y

theorem rd (hn : 0<n) {f : Nat → Nat} (p : Per n f) (b : Binary f) : read hn (bitSet f)=f := by
  funext i
  unfold read bitSet
  dsimp only
  rw [p]
  rcases b i with h|h <;> rw [h] <;> rfl

theorem readPer (hn : 0<n) (X : ZMod n → Bool) : Per n (read hn X) := by
  intro i
  have e : (⟨i%n%n,Nat.mod_lt _ hn⟩ : Fin n)=⟨i%n,Nat.mod_lt _ hn⟩ := Fin.ext (Nat.mod_mod ..)
  unfold read
  rw [e]

theorem mirrorMove (hn : 0<n) {f g : Nat → Nat} (_pf : Per n f) (pg : Per n g)
    (c : Nat) (h : ∀ x y, (x+y)%n=c%n → f x=g y) (p : List Nat) :
    met n (flip n f) p = met n g p := by
  have w (i : Nat) : flip n f i = g (i+(c+1)) := by
    apply h
    rw [←Nat.add_assoc,Nat.add_comm (rev _ _),←Nat.mod_add_mod,revSum hn]
    rw [show n-1+(c+1)=c+n by omega,Nat.add_mod_right]
  rw [show flip n f=(fun i => g (i+(c+1))) from funext w]
  unfold met moment
  rw [←rotate hn (metPer pg p) (c+1)]
  apply totEq
  intro i _
  simp only [Nat.add_right_comm i (c+1)]

theorem shiftMet (hn : 0<n) {f : Nat → Nat} (pf : Per n f) (t : Nat) (p : List Nat) :
    met n (fun i => f (i+t)) p=met n f p := by
  unfold met moment
  rw [←rotate hn (metPer pf p) t]
  apply totEq
  intro i _
  simp only [Nat.add_right_comm i t]

theorem doubleFlip (hn : 0<n) {f : Nat → Nat} (pf : Per n f) : flip n (flip n f)=f := by
  funext i
  unfold flip
  rw [←pf i]
  have e : rev n (rev n i)=i%n := by
    have h := Nat.mod_lt i hn
    have k := revLt hn i
    unfold rev at *
    rw [Nat.mod_eq_of_lt k]
    omega
  rw [e]

theorem shiftD (hn : 0<n) {f : Nat → Nat} (pf : Per n f) (t : Nat) (p : List Nat) :
    D n (fun i => f (i+t)) p = D n f p := by
  have w : flip n (fun i => f (i+t)) = fun i => flip n f (i+(n-t%n)) := by
    funext i
    unfold flip
    apply extmod pf
    apply addCancel hn (z:=i+(n-t%n))
    rw [Nat.add_comm (rev n (i+_)),revSum hn]
    rw [show rev n i+t+(i+(n-t%n)) = (i+rev n i)+(t+(n-t%n)) by omega,←Nat.add_mod_mod,
        ←Nat.mod_add_mod t,Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt t hn)),
        Nat.add_mod_mod,Nat.add_mod_right,revSum hn]
  unfold D
  rw [shiftMet hn pf,w,shiftMet hn (flipP _ _)]

theorem congD (hn : 0<n) {X Y : ZMod n → Bool} (h : Cong hn X Y) (p : List Nat) :
    deck hn X p = deck hn Y p := by
  obtain ⟨t,v|v⟩ := h
  · unfold deck; rw [funext v,shiftD hn (readPer hn Y)]
  · unfold deck; rw [funext v,shiftD hn (flipP _ _)]
    unfold D; rw [doubleFlip hn (readPer hn Y),Nat.add_comm]

theorem finish (hn : 0<n) {f g : Nat → Nat} (pf : Per n f) (pg : Per n g)
    (bf : Binary f) (bg : Binary g)
    (short : ∀ p : List Nat, p.length ≤ 7 → D n f p=D n g p)
    (long : (∀ p : List Nat, p.length=8 → D n f p=D n g p) → False) : Mirror7 n := by
  have v : ∃ p : List Nat, p.length=8 ∧ D n f p≠D n g p := by
    apply Classical.byContradiction
    intro h
    exact long fun p hp => Classical.byContradiction fun ne => h ⟨p,hp,ne⟩
  obtain ⟨p,hp,ne⟩ := v
  have d : deck hn (bitSet f) p ≠ deck hn (bitSet g) p := by
    unfold deck; rw [rd hn pf bf,rd hn pg bg]; exact ne
  refine ⟨hn,bitSet f,bitSet g,?_,⟨p,hp,d⟩,fun h => d (congD hn h p)⟩
  intro q hq
  unfold deck
  rw [rd hn pf bf,rd hn pg bg]
  exact short q hq

theorem sumSmall {x y z : Nat} (_hn : 0<n) (hx : x<n) (hy : y<n) (hz : z<n)
    (e : (x+y)%n=z%n) : x+y=z ∨ x+y=z+n := by
  rw [Nat.mod_eq_of_lt hz] at e
  by_cases h : x+y<n
  · rw [Nat.mod_eq_of_lt h] at e; omega
  · rw [Nat.mod_eq_sub_mod (by omega : x+y≥n),Nat.mod_eq_of_lt (by omega)] at e; omega

theorem windowFlip (hg : 0<m) (hn : m<n) {x y : Nat} (h : (x+y)%n=(m-1)%n) :
    window n m x=window n m y := by
  have z : 0<n := by omega
  rw [Nat.add_mod x y] at h
  have k := sumSmall z (Nat.mod_lt _ z) (Nat.mod_lt _ z) (by omega : m-1<n) h
  have hx := Nat.mod_lt x z; have hy := Nat.mod_lt y z
  unfold window; split <;> split <;> omega

theorem reduceEq {x y : Nat} (d : m ∣ n) (h : x%n=y%n) : x%m=y%m := by
  rw [←Nat.mod_mod_of_dvd x d,←Nat.mod_mod_of_dvd y d,h]
theorem plusEq {x y : Nat} (h : x%n=y%n) (t : Nat) : (t+x)%n=(t+y)%n := by
  rw [←Nat.add_mod_mod,h,Nat.add_mod_mod]

theorem lowHigh {x y t : Nat} (hm : 0<m) (_hn : 0<n) (h : (x+y)%(m*n)=(m*t)%(m*n)) :
    (x%m=0 ∧ y%m=0 ∧ (x/m+y/m)%n=t%n) ∨
    (x%m≠0 ∧ y%m≠0 ∧ x%m+y%m=m ∧ (x/m+y/m+1)%n=t%n) := by
  have a := Nat.mod_lt x hm; have b := Nat.mod_lt y hm
  have e := reduceEq (Nat.dvd_mul_right m n) h
  rw [Nat.mul_mod_right,Nat.add_mod] at e
  have s := sumSmall hm a b hm (e.trans (Nat.zero_mod m).symm)
  have u : x+y=x%m+y%m+m*(x/m+y/m) := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div x m; have := Nat.mod_add_div y m
    omega
  rcases s with w|w
  · left
    rw [u,w,Nat.zero_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
    exact ⟨by omega,by omega,Nat.eq_of_mul_eq_mul_left hm h⟩
  · right
    rw [u,w,Nat.zero_add,Nat.add_comm m,←Nat.mul_succ,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
    exact ⟨by omega,by omega,by omega,Nat.eq_of_mul_eq_mul_left hm h⟩

end Construction
