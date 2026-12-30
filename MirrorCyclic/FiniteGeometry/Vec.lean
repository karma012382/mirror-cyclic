/-
  The coordinate vector space `F^n`.
  * `Vec F n` is a tuple of `n` elements of `F`, that is `F × (F × … × Unit)`. As a tuple it has
    coordinatewise equality and needs no function extensionality.
  * Addition, scalar multiplication, zero, the module laws, decidable equality, closure of `Span`.
-/
import MirrorCyclic.FiniteGeometry.Field
set_option genInjectivity false
set_option genCtorIdx false
set_option autoImplicit false

namespace FiniteGeometry

/-- `F^n` -/
def Vec (F : Type) : Nat → Type
  | 0 => Unit
  | n+1 => F × Vec F n

/-- Prepend one coordinate. -/
def vcons {F : Type} {n : Nat} (x : F) (v : Vec F n) : Vec F (n+1) := (x, v)
/-- The first coordinate. -/
def vhead {F : Type} {n : Nat} (v : Vec F (n+1)) : F := Prod.fst (α := F) (β := Vec F n) v
/-- The remaining coordinates. -/
def vtail {F : Type} {n : Nat} (v : Vec F (n+1)) : Vec F n := Prod.snd (α := F) (β := Vec F n) v

theorem vcons_eta {F : Type} {n : Nat} (v : Vec F (n+1)) : vcons (vhead v) (vtail v) = v := rfl
theorem vhead_cons {F : Type} {n : Nat} (x : F) (v : Vec F n) : vhead (vcons x v) = x := rfl
theorem vtail_cons {F : Type} {n : Nat} (x : F) (v : Vec F n) : vtail (vcons x v) = v := rfl

theorem vcons_congr {F : Type} {n : Nat} {x y : F} {u v : Vec F n} (h1 : x = y) (h2 : u = v) :
    vcons x u = vcons y v := by rw [h1, h2]

theorem vcons_inj {F : Type} {n : Nat} {x y : F} {u v : Vec F n} (h : vcons x u = vcons y v) :
    x = y ∧ u = v := ⟨congrArg vhead h, congrArg vtail h⟩

/-- There is only one vector of length 0. -/
theorem vec0_eq {F : Type} (u v : Vec F 0) : u = v := rfl

section
variable {F : Type} [Fld F]

/-- The zero vector. -/
def vzero : (n : Nat) → Vec F n
  | 0 => ()
  | n+1 => vcons (0 : F) (vzero n)

/-- Vector addition. -/
def vadd : (n : Nat) → Vec F n → Vec F n → Vec F n
  | 0, _, _ => ()
  | n+1, u, v => vcons (vhead u + vhead v) (vadd n (vtail u) (vtail v))

/-- Scalar multiplication. -/
def vsmul : (n : Nat) → F → Vec F n → Vec F n
  | 0, _, _ => ()
  | n+1, c, u => vcons (c * vhead u) (vsmul n c (vtail u))

instance instAddVec {n : Nat} : Add (Vec F n) := ⟨vadd n⟩
instance instSMulVec {n : Nat} : HSMul F (Vec F n) (Vec F n) := ⟨vsmul n⟩
instance instZeroVec {n : Nat} : OfNat (Vec F n) 0 := ⟨vzero n⟩

theorem vzero_succ (n : Nat) : (0 : Vec F (n+1)) = vcons (0 : F) (0 : Vec F n) := rfl
theorem vadd_cons {n : Nat} (x y : F) (u v : Vec F n) :
    vcons x u + vcons y v = vcons (x + y) (u + v) := rfl
theorem vsmul_cons {n : Nat} (c x : F) (u : Vec F n) :
    c • vcons x u = vcons (c * x) (c • u) := rfl
theorem vadd_def {n : Nat} (u v : Vec F (n+1)) :
    u + v = vcons (vhead u + vhead v) (vtail u + vtail v) := rfl
theorem vsmul_def {n : Nat} (c : F) (u : Vec F (n+1)) :
    c • u = vcons (c * vhead u) (c • vtail u) := rfl

theorem vadd_comm : ∀ {n : Nat} (u v : Vec F n), u + v = v + u
  | 0, _, _ => rfl
  | n+1, u, v => by
    rw [vadd_def u v, vadd_def v u, fadd_comm (vhead u) (vhead v), vadd_comm (vtail u) (vtail v)]

theorem vadd_assoc : ∀ {n : Nat} (u v w : Vec F n), u + v + w = u + (v + w)
  | 0, _, _, _ => rfl
  | n+1, u, v, w => by
    show vcons (vhead u + vhead v + vhead w) (vtail u + vtail v + vtail w)
       = vcons (vhead u + (vhead v + vhead w)) (vtail u + (vtail v + vtail w))
    rw [fadd_assoc, vadd_assoc (vtail u) (vtail v) (vtail w)]

theorem vadd_zero : ∀ {n : Nat} (u : Vec F n), u + 0 = u
  | 0, _ => rfl
  | n+1, u => by
    show vcons (vhead u + 0) (vtail u + 0) = u
    rw [fadd_zero, vadd_zero (vtail u)]; rfl

theorem vzero_add {n : Nat} (u : Vec F n) : 0 + u = u := by rw [vadd_comm]; exact vadd_zero u

theorem vsmul_add : ∀ {n : Nat} (c : F) (u v : Vec F n), c • (u + v) = c • u + c • v
  | 0, _, _, _ => rfl
  | n+1, c, u, v => by
    show vcons (c * (vhead u + vhead v)) (c • (vtail u + vtail v))
       = vcons (c * vhead u + c * vhead v) (c • vtail u + c • vtail v)
    rw [fmul_add, vsmul_add c (vtail u) (vtail v)]

theorem vadd_smul : ∀ {n : Nat} (a b : F) (u : Vec F n), (a + b) • u = a • u + b • u
  | 0, _, _, _ => rfl
  | n+1, a, b, u => by
    show vcons ((a + b) * vhead u) ((a + b) • vtail u)
       = vcons (a * vhead u + b * vhead u) (a • vtail u + b • vtail u)
    rw [fadd_mul, vadd_smul a b (vtail u)]

theorem vsmul_smul : ∀ {n : Nat} (a b : F) (u : Vec F n), a • (b • u) = (a * b) • u
  | 0, _, _, _ => rfl
  | n+1, a, b, u => by
    show vcons (a * (b * vhead u)) (a • (b • vtail u)) = vcons (a * b * vhead u) ((a * b) • vtail u)
    rw [fmul_assoc, vsmul_smul a b (vtail u)]

theorem vone_smul : ∀ {n : Nat} (u : Vec F n), (1 : F) • u = u
  | 0, _ => rfl
  | n+1, u => by
    show vcons (1 * vhead u) ((1 : F) • vtail u) = u
    rw [fone_mul, vone_smul (vtail u)]; rfl

theorem vzero_smul : ∀ {n : Nat} (u : Vec F n), (0 : F) • u = 0
  | 0, _ => rfl
  | n+1, u => by
    show vcons (0 * vhead u) ((0 : F) • vtail u) = vcons (0 : F) (0 : Vec F n)
    rw [fzero_mul, vzero_smul (vtail u)]

theorem vsmul_zero : ∀ {n : Nat} (c : F), c • (0 : Vec F n) = 0
  | 0, _ => rfl
  | n+1, c => by
    show vcons (c * 0) (c • (0 : Vec F n)) = vcons (0 : F) (0 : Vec F n)
    rw [fmul_zero, vsmul_zero c]

/-- A nonzero scalar sends nonzero vectors to nonzero vectors. -/
theorem vsmul_eq_zero : ∀ {n : Nat} {c : F} {u : Vec F n}, c ≠ 0 → c • u = 0 → u = 0
  | 0, _, _, _, _ => rfl
  | n+1, c, u, hc, h => by
    have h' : vcons (c * vhead u) (c • vtail u) = vcons (0 : F) (0 : Vec F n) := h
    have h1 := fmul_eq_zero hc (vcons_inj h').1
    have h2 := vsmul_eq_zero hc (vcons_inj h').2
    show vcons (vhead u) (vtail u) = vcons (0 : F) (0 : Vec F n)
    rw [h1, h2]

theorem vsmul_ne_zero {n : Nat} {c : F} {u : Vec F n} (hc : c ≠ 0) (hu : u ≠ 0) : c • u ≠ 0 :=
  fun h => hu (vsmul_eq_zero hc h)

/-- Rearranging four terms. -/
theorem vadd4 {n : Nat} (p q r s : Vec F n) : (p + q) + (r + s) = (p + r) + (q + s) := by
  rw [vadd_assoc p q (r + s), ← vadd_assoc q r s, vadd_comm q r, vadd_assoc r q s, ← vadd_assoc p r (q + s)]

/-- Left cancellation. -/
theorem vadd_left_cancel : ∀ {n : Nat} {u v w : Vec F n}, u + v = u + w → v = w
  | 0, _, _, _, _ => rfl
  | n+1, u, v, w, h => by
    have h' : vcons (vhead u + vhead v) (vtail u + vtail v)
            = vcons (vhead u + vhead w) (vtail u + vtail w) := h
    have h1 := fadd_left_cancel (vcons_inj h').1
    have h2 := vadd_left_cancel (vcons_inj h').2
    show vcons (vhead v) (vtail v) = vcons (vhead w) (vtail w)
    rw [h1, h2]

/-- A vector with a nonzero first coordinate is nonzero. -/
theorem vcons_ne_zero_of_head {n : Nat} {x : F} (hx : x ≠ 0) (v : Vec F n) : vcons x v ≠ 0 :=
  fun h => hx (vcons_inj (h : vcons x v = vcons (0 : F) (0 : Vec F n))).1

theorem vcons_ne_zero_of_tail {n : Nat} (x : F) {v : Vec F n} (hv : v ≠ 0) : vcons x v ≠ 0 :=
  fun h => hv (vcons_inj (h : vcons x v = vcons (0 : F) (0 : Vec F n))).2

theorem vcons_zero_zero (n : Nat) : vcons (0 : F) (0 : Vec F n) = 0 := rfl

end

/-- Decidable equality of vectors. -/
def vecDecEq {F : Type} [DecidableEq F] : (n : Nat) → (u v : Vec F n) → Decidable (u = v)
  | 0, _, _ => isTrue rfl
  | n+1, u, v =>
    if h1 : vhead u = vhead v then
      (match vecDecEq n (vtail u) (vtail v) with
        | isTrue h2 => isTrue (by
            show vcons (vhead u) (vtail u) = vcons (vhead v) (vtail v)
            rw [h1, h2])
        | isFalse h2 => isFalse (fun h => h2 (congrArg vtail h)))
    else isFalse (fun h => h1 (congrArg vhead h))

instance instDecEqVec {F : Type} [DecidableEq F] {n : Nat} : DecidableEq (Vec F n) := vecDecEq n

section
variable {F : Type} [Fld F]

/-- `x` is a linear combination of `u` and `v`. -/
def Span {n : Nat} (u v x : Vec F n) : Prop := ∃ a b : F, x = a • u + b • v

theorem span_left {n : Nat} (u v : Vec F n) : Span u v u :=
  ⟨1, 0, by rw [vone_smul, vzero_smul, vadd_zero]⟩

theorem span_right {n : Nat} (u v : Vec F n) : Span u v v :=
  ⟨0, 1, by rw [vone_smul, vzero_smul, vzero_add]⟩

theorem span_add {n : Nat} {u v x y : Vec F n} (hx : Span u v x) (hy : Span u v y) :
    Span u v (x + y) := by
  cases hx with
  | intro a hx => cases hx with
    | intro b hx => cases hy with
      | intro a' hy => cases hy with
        | intro b' hy =>
          refine ⟨a + a', b + b', ?_⟩
          rw [hx, hy, vadd4, ← vadd_smul, ← vadd_smul]

theorem span_smul {n : Nat} {u v x : Vec F n} (s : F) (hx : Span u v x) : Span u v (s • x) := by
  cases hx with
  | intro a hx => cases hx with
    | intro b hx =>
      refine ⟨s * a, s * b, ?_⟩
      rw [hx, vsmul_add, vsmul_smul, vsmul_smul]

theorem span_swap {n : Nat} {u v x : Vec F n} (hx : Span u v x) : Span v u x := by
  cases hx with
  | intro a hx => cases hx with
    | intro b hx => exact ⟨b, a, by rw [hx, vadd_comm]⟩

end

end FiniteGeometry
