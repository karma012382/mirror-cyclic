import MirrorCyclic.Witness121275.Phase
import MirrorCyclic.AnchoredDeck.Deck
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {X Y L : Type}
def Constant {T S : Type} (f : T → S) := ∀ x y, f x=f y

theorem canR {m a b : Nat} (h : a+m=b+m) : a=b := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih (Nat.succ.inj h)

theorem canL {m a b : Nat} (h : m+a=m+b) : a=b := by
  rw [Nat.add_comm m a,Nat.add_comm m b] at h
  exact canR h

theorem rectangle (A : X → Nat) (B : Y → Nat) (F : X → Y → Bool) (c : Nat)
    (e : ∀ x y, bit (F x y)+c=A x+B y) :
    (¬Constant A) → Constant B := by
  intro h y y'
  by_cases hb : B y=B y'
  · exact hb
  apply False.elim
  apply h
  intro x x'
  by_cases ha : A x=A x'
  · exact ha
  have row : F x y≠F x y' := by
    intro eq
    apply hb
    exact canL ((e x y).symm.trans (eq ▸ e x y'))
  have col : F x y≠F x' y := by
    intro eq
    apply ha
    exact canR ((e x y).symm.trans (eq ▸ e x' y))
  apply False.elim
  refine Witness121275.noRectangle _ _ _ (F x' y') ?_ row col
  apply canR (m:=c+c)
  rw [Nat.add_add_add_comm _ _ c c,Nat.add_add_add_comm (bit (F x y')) _ c c,
    e,e,e,e,Nat.add_add_add_comm,Nat.add_add_add_comm (A x) (B y'),Nat.add_comm (B y)]

theorem crt_exclusion {U V : Type} (A : U → X → Nat) (B : V → Y → Nat)
    (N : U → V → Nat) (F : U → V → X → Y → Bool)
    (e : ∀ u v x y, bit (F u v x y)+N u v=A u x+B v y)
    (ha : ∃ u, ¬Constant (A u)) (hb : ∃ v, ¬Constant (B v)) : False := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact hv (rectangle _ _ _ _ (e u v) hu)

theorem nontrivial_fraction {a b r s : Nat} (ha : 0<a) (hb : a<r)
    (cancel : ∀ y, r ∣ y*s → r ∣ y) (same : a*s=b*r) : False := by
  have dvd := cancel a (by rw [same]; exact Nat.dvd_mul_left _ _)
  obtain ⟨t,et⟩ := dvd
  cases t with
  | zero => rw [et,Nat.mul_zero] at ha; exact Nat.not_lt_zero _ ha
  | succ t =>
    rw [et,Nat.mul_succ,Nat.add_comm] at hb
    exact Nat.not_lt_of_ge (Nat.le_add_right _ _) hb

def labelSet (m s : Nat) (A : Nat → Prop) :=
  (∃ x, x<m ∧ A x) ∧ ∀ x, x<m → A x → A (Witness121275.partner m s x)

theorem representative {m s : Nat} {A : Nat → Prop} (h : labelSet m s A) :
    ∃ x, x<m ∧ A (Witness121275.orbit m s x) := by
  obtain ⟨⟨x,hx,w⟩,v⟩ := h
  refine ⟨x,hx,?_⟩
  unfold Witness121275.orbit
  by_cases e : x < Witness121275.partner m s x
  · rw [ite_eq_left e]; exact w
  rw [ite_eq_right e]
  exact v x hx w

def disj (A B : Nat → Prop) := ∀ x, A x → B x → False

theorem sep_ne {A B : Nat → Prop} {x y : Nat} (d : disj A B) (h : A x) (k : B y) :
    (x != y)=true := by
  cases e : (x == y) with
  | false => change (!(x == y))=true; rw [e]; rfl
  | true =>
    have eq := Nat.eq_of_beq_eq_true e
    exact False.elim (d y (eq ▸ h) k)

theorem layer_limit {m s : Nat} {A B C D : Nat → Prop}
    (size : m=1 ∨ m=3 ∨ m=5) (hs : s<m)
    (a : labelSet m s A) (b : labelSet m s B) (c : labelSet m s C) (d : labelSet m s D)
    (ab : disj A B) (ac : disj A C) (ad : disj A D)
    (bc : disj B C) (bd : disj B D) (cd : disj C D) : False := by
  obtain ⟨i,hi,ai⟩ := representative a
  obtain ⟨j,hj,bj⟩ := representative b
  obtain ⟨k,hk,ck⟩ := representative c
  obtain ⟨l,hl,dl⟩ := representative d
  apply Witness121275.fewLabels m s i j k l size hs hi hj hk hl
  unfold Witness121275.distinct4
  rw [sep_ne ab ai bj,sep_ne ac ai ck,sep_ne ad ai dl,sep_ne bc bj ck,sep_ne bd bj dl,sep_ne cd ck dl]
  rfl

open AnchoredDeck CyclePair
open BinaryGroup (hit fsEq)
theorem inc_hit {c d k : Nat} (hk : 0<k) (hd : d+1=k*(c+1)) (A : Z c → Bool)
    (b : Bool) (x : Z c) (P : List (Z c)) :
    hit (fun p => extend k A (za (inc d k x) (sign b p))) (P.map (inc d k)) =
    hit (fun p => A (za x (sign b p))) P := by
  induction P with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,hit,hit]
    rw [ih,sign_inc hk hd,←add_inc hk hd,on_image hk hd]

theorem inc_card {c d k : Nat} (hk : 0<k) (hd : d+1=k*(c+1)) (A : Z c → Bool)
    (P : List (Z c)) : AnchoredDeck.deck (extend k A) (P.map (inc d k))=AnchoredDeck.deck A P := by
  have step (b : Bool) : AnchoredDeck.count (extend k A) b (P.map (inc d k))=AnchoredDeck.count A b P := by
    rw [restrict_count hk hd]
    apply fsEq
    intro x
    rw [inc_hit hk hd]
    rfl
  unfold AnchoredDeck.deck
  rw [step,step]

end Construction
