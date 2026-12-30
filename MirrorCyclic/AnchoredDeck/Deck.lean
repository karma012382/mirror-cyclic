import MirrorCyclic.AnchoredDeck.Embed
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace AnchoredDeck
open CyclePair
open BinaryGroup (fsum fsEq fsNull bit hit)
variable {c d k : Nat}

def sign (b : Bool) (x : Z c) := if b then zn x else x
-- An order j+1 card is anchored at 0 and has j additional offsets.
def card (A : Z c → Bool) (b : Bool) (P : List (Z c)) (x : Z c) : Nat :=
  bit (A x && hit (fun p => A (za x (sign b p))) P)
def count (A : Z c → Bool) (b : Bool) (P : List (Z c)) :=
  fsum (c+1) (card A b P)
def deck (A : Z c → Bool) (P : List (Z c)) :=
  count A false P + count A true P
def agreeDeck (l : Nat) (A B : Z c → Bool) :=
  ∀ P, List.length P + 1 ≤ l → deck A P = deck B P
def congr (A B : Z c → Bool) :=
  ∃ (b : Bool) (t : Z c), ∀ x, A x = B (za t (sign b x))
def collision (c l : Nat) :=
  ∃ A B : Z c → Bool, (∃ u, A u = true) ∧ agreeDeck l A B ∧ ¬congr A B

theorem outside {x : Z d} (h : ¬Supported c k x) (A : Z c → Bool) :
    extend k A x = false := ite_eq_right h

variable (hk : 0 < k) (hd : d+1=k*(c+1))
include hk hd
theorem sign_inc (b : Bool) (x : Z c) :
    sign b (inc d k x) = inc d k (sign b x) := by
  cases b
  · rfl
  · exact (neg_inc hk hd x).symm

theorem sign_support (b : Bool) (y : Z d) (h : Supported c k (sign b y)) :
    Supported c k y := by
  have e : sign b (sign b y) = y := by
    cases b
    · rfl
    · exact zinv y
  have eq := (sign_inc hk hd b (dec c k (sign b y))).symm
  unfold Supported at h
  rw [h,e] at eq
  exact eq ▸ in_image hk hd _

theorem reduce_offsets (P : List (Z d)) :
    (∃ Q : List (Z c), Q.length = P.length ∧ ∀ (A : Z c → Bool) b (x : Z c),
      hit (fun p => extend k A (za (inc d k x) (sign b p))) P =
      hit (fun q => A (za x (sign b q))) Q) ∨
    (∀ (A : Z c → Bool) b (x : Z c),
      hit (fun p => extend k A (za (inc d k x) (sign b p))) P = false) := by
  induction P with
  | nil => exact Or.inl ⟨[],rfl,fun _ _ _ => rfl⟩
  | cons p P ih =>
    by_cases h : inc d k (dec c k p) = p
    · cases ih with
      | inl hp =>
        obtain ⟨Q,len,e⟩ := hp
        refine Or.inl ⟨dec c k p::Q,congrArg Nat.succ len,?_⟩
        intro A b x
        rw [hit,hit,e]
        have j : extend k A (za (inc d k x) (sign b p)) =
            A (za x (sign b (dec c k p))) := by
          have w := on_image hk hd (za x (sign b (dec c k p))) A
          rw [add_inc hk hd,←sign_inc hk hd,h] at w
          exact w
        rw [j]
      | inr hp =>
        refine Or.inr ?_
        intro A b x
        rw [hit,hp]
        cases extend k A (za (inc d k x) (sign b p)) <;> rfl
    · refine Or.inr ?_
      intro A b x
      have miss : ¬Supported c k (za (inc d k x) (sign b p)) :=
        fun e => h (sign_support hk hd b p (diff_image hk hd _ _ (in_image hk hd x) e))
      rw [hit,outside miss]; rfl

theorem restrict_count (A : Z c → Bool) (b : Bool) (P : List (Z d)) :
    count (extend k A) b P =
    fsum (c+1) (fun x => bit (A x && hit
      (fun p => extend k A (za (inc d k x) (sign b p))) P)) := by
  unfold count
  rw [sum_image hk hd _ (by intro y hy; unfold card; rw [outside hy]; rfl)]
  apply fsEq
  intro x
  unfold card
  rw [on_image hk hd]

theorem lift_agreeDeck {l : Nat} {A B : Z c → Bool} (h : agreeDeck l A B) :
    agreeDeck (c:=d) l (extend k A) (extend k B) := by
  intro P len
  cases reduce_offsets hk hd P with
  | inl e =>
    obtain ⟨Q,eq,w⟩ := e
    have map (F : Z c → Bool) (b : Bool) :
        count (extend k F) b P = count F b Q := by
      rw [restrict_count hk hd]
      apply fsEq
      intro x
      rw [w]; rfl
    unfold deck
    rw [map,map,map,map]
    exact h Q (by rw [eq]; exact len)
  | inr e =>
    have empty (F : Z c → Bool) (b : Bool) : count (extend k F) b P = 0 := by
      rw [restrict_count hk hd]
      refine Eq.trans (fsEq (g:=fun _ => 0) ?_) (fsNull _)
      intro x
      rw [e]
      cases F x <;> rfl
    unfold deck
    rw [empty,empty,empty,empty]

theorem reflect_congr {A B : Z c → Bool} (ha : ∃ u, A u = true)
    (h : congr (c:=d) (extend k A) (extend k B)) : congr A B := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨b,t,w⟩ := h
  have w' (x : Z c) : A x = extend k B (za (inc d k (sign b x)) t) := by
    have e := w (inc d k x)
    rw [on_image hk hd,sign_inc hk hd,zcomm t] at e
    exact e
  have hst : Supported c k (za (inc d k (sign b u)) t) := by
    by_cases hs : inc d k (dec c k (za (inc d k (sign b u)) t)) = za (inc d k (sign b u)) t
    · exact hs
    · have e := w' u
      rw [hu,outside (c:=c) hs] at e
      cases e
  have ht := diff_image hk hd _ _ (in_image hk hd _) hst
  unfold Supported at ht
  refine ⟨b,dec c k t,?_⟩
  intro x
  have e := on_image hk hd (za (dec c k t) (sign b x)) B
  rw [add_inc hk hd,ht,zcomm t] at e
  exact (w' x).trans e

theorem subgroup_monotone {l : Nat} (w : collision c l) : collision d l := by
  obtain ⟨A,B,ha,hm,hc⟩ := w
  refine ⟨extend k A,extend k B,?_,lift_agreeDeck hk hd hm,
    fun e => hc (reflect_congr hk hd ha e)⟩
  obtain ⟨u,hu⟩ := ha
  exact ⟨inc d k u,(on_image hk hd u A).trans hu⟩
end AnchoredDeck
