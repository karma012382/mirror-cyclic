import MirrorCyclic.Construction.Arithmetic
import MirrorCyclic.Construction.Dyadic
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {n p r s : Nat}

theorem binary_axes {I J : Type} (f : I → J → Bool)
    (A : I → Int) (B : J → Int) (h : ∀ i j, (bit (f i j) : Int) = A i + B j) :
    Constant A ∨ Constant B := by
  by_cases c : Constant A
  · exact .inl c
  right
  intro j k
  by_cases eq : B j=B k
  · exact eq
  exfalso
  apply c
  intro x y
  have a := h x j; have b := h x k; have d := h y j; have e := h y k
  by_cases t : f x j=f x k
  · rw [t] at a; omega
  by_cases u : f x j=f y j
  · rw [u] at a; omega
  exact False.elim (Witness121275.noRectangle _ _ _ (f y k) (by omega) t u)

-- A varying binary string has strictly between zero and n occupied positions.
theorem bitCount (f : Nat → Bool) (a b : Nat) (ha : a<n) (hb : b<n) (ne : f a≠f b) :
    0 < tot n (fun i => bit (f i)) ∧ tot n (fun i => bit (f i))<n := by
  have lo (i : Nat) (_ : i<n) := Nat.zero_le (bit (f i))
  have hi (i : Nat) (_ : i<n) : bit (f i)≤1 := by cases f i <;> decide
  have eqb : bit (f a)≠bit (f b) := by
    revert ne
    cases f a <;> cases f b <;> decide
  have l := sumLe lo
  have u := sumLe hi
  have w := nullTot n; have v := oneSum n
  constructor
  · by_cases e : tot n (fun i => bit (f i))=0
    · exact False.elim (eqb ((sumEqPt lo (w.trans e.symm) a ha).symm.trans (sumEqPt lo (w.trans e.symm) b hb)))
    omega
  by_cases e : tot n (fun i => bit (f i))=n
  · exact False.elim (eqb ((sumEqPt hi (e.trans v.symm) a ha).trans (sumEqPt hi (e.trans v.symm) b hb).symm))
  omega

theorem common_mean (co : Nat.Coprime r s) (f g : Nat → Bool) (a b : Nat)
    (ha : a<r) (hb : b<r) (v : f a≠f b)
    (same : tot r (fun i => bit (f i))*s = tot s (fun j => bit (g j))*r) : False := by
  have q := bitCount f a b ha hb v
  exact nontrivial_fraction q.1 q.2 (fun _ h => co.dvd_of_dvd_mul_right h) same

-- A ternary additive grid can have two varying axes, but they have unit span.
theorem ternary_width (a b c d : Nat) (e : a+d=b+c) (dTwo : d≤2) (b1 : a<b) (c1 : a<c) :
    a=0 ∧ b=1 ∧ c=1 ∧ d=2 := by omega

theorem odd_small_layers (gate : Gate7to3 n) (h : 0<n) (X Y : ZMod n → Bool)
    (e : Same7 h X Y) (bad : ¬Cong h X Y) (size : p=3 ∨ p=5)
    (rows : Directed3 h X Y → Separate h X ∨ Layers p) : False := by
  rcases rows (gate h X Y e bad) with w|w
  · exact noSeparate w
  · exact noLayers (.inr size) w

def AtLeast2 (M : Nat) := ∃ a b, OP a ∧ OP b ∧ a≠b ∧ a*b ∣ M
def Weight3 (M : Nat) := ∃ a b c, OP a ∧ OP b ∧ OP c ∧ a*b*c ∣ M

def EvenBounds (t M : Nat) :=
  AtLeast2 M ∧ Weight3 M ∧ (t≤3 → AtLeast3 M) ∧ (t≤5 → Weight4 M) ∧
    (t≤2 → Weight5 M) ∧ (t=1 → ∀ p, OP p → ∀ e, M≠15*p^e) ∧
    (t=1 → ∀ u v, OP u → OP v → M≠27*u*v) ∧
    (t=3 → ∀ p, OP p → M≠15*p^2) ∧ (t=4 → ∀ p, OP p → M≠27*p)

theorem even_bounds {t M : Nat} (gate : Gate7to3 (2^t*M)) (h : 0<2^t*M)
    (X Y : ZMod (2^t*M) → Bool) (e : Same7 h X Y) (bad : ¬Cong h X Y)
    (extract : Directed3 h X Y → ∃ i j s r g a b, i+j=t ∧ Allocation i j M s r g a b) :
    EvenBounds t M := by
  obtain ⟨i,j,s,r,g,a,b,rfl,A⟩ := extract (gate h X Y e bad)
  have div : a*b ∣ M := Nat.dvd_trans (by rw [Nat.mul_assoc]; exact Nat.dvd_mul_left _ _) (coreDiv A)
  exact ⟨⟨a,b,A.pa,A.pb,A.ab,div⟩,⟨g,a,b,A.pg,A.pa,A.pb,coreDiv A⟩,
    d3 A,w4 A,w5 A,fun h _ pp e => exE1 A pp e h,fun h _ _ u v => exF A u v h,
    fun h _ pp => ex15 A pp h,fun h _ pp => ex27 A pp h⟩


end Construction
