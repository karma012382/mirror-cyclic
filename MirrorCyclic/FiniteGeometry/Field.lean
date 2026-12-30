/-
  Field laws and basic lemmas, without imports.
  * `Fld F` has the operations 0, 1, + and * with the field laws. Inverses are stated by existence.
  * Consequences: cancellation, `a * 0 = 0`, no zero divisors, distributivity on the other side.
-/
set_option genInjectivity false
set_option genCtorIdx false
set_option autoImplicit false

namespace FiniteGeometry

/-- A field. The laws are assumptions of the structure. -/
class Fld (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  add_comm : ∀ a b : F, add a b = add b a
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_zero : ∀ a : F, add a zero = a
  exists_neg : ∀ a : F, ∃ b : F, add a b = zero
  mul_comm : ∀ a b : F, mul a b = mul b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a : F, mul a one = a
  mul_add : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  exists_inv : ∀ a : F, a ≠ zero → ∃ b : F, mul a b = one
  one_ne_zero : one ≠ zero

instance instAddFld {F : Type} [Fld F] : Add F := ⟨Fld.add⟩
instance instMulFld {F : Type} [Fld F] : Mul F := ⟨Fld.mul⟩
instance instZeroFld {F : Type} [Fld F] : OfNat F 0 := ⟨Fld.zero⟩
instance instOneFld {F : Type} [Fld F] : OfNat F 1 := ⟨Fld.one⟩

section
variable {F : Type} [Fld F]

theorem fadd_comm (a b : F) : a + b = b + a := Fld.add_comm a b
theorem fadd_assoc (a b c : F) : a + b + c = a + (b + c) := Fld.add_assoc a b c
theorem fadd_zero (a : F) : a + 0 = a := Fld.add_zero a
theorem fmul_comm (a b : F) : a * b = b * a := Fld.mul_comm a b
theorem fmul_assoc (a b c : F) : a * b * c = a * (b * c) := Fld.mul_assoc a b c
theorem fmul_one (a : F) : a * 1 = a := Fld.mul_one a
theorem fmul_add (a b c : F) : a * (b + c) = a * b + a * c := Fld.mul_add a b c
theorem fone_ne_zero : (1 : F) ≠ 0 := Fld.one_ne_zero
theorem fexists_neg (a : F) : ∃ b : F, a + b = 0 := Fld.exists_neg a
theorem fexists_inv {a : F} (h : a ≠ 0) : ∃ b : F, a * b = 1 := Fld.exists_inv a h

theorem fzero_add (a : F) : 0 + a = a := by rw [fadd_comm]; exact fadd_zero a
theorem fone_mul (a : F) : 1 * a = a := by rw [fmul_comm]; exact fmul_one a
theorem fadd_mul (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [fmul_comm (a + b) c, fmul_add, fmul_comm c a, fmul_comm c b]

/-- Left cancellation. -/
theorem fadd_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  cases fexists_neg a with
  | intro m hm =>
    have e : ∀ x : F, m + (a + x) = x := fun x => by
      rw [← fadd_assoc, fadd_comm m a, hm, fzero_add]
    rw [← e b, h, e c]

theorem fmul_zero (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← fmul_add, fadd_zero, fadd_zero]
  exact fadd_left_cancel h

theorem fzero_mul (a : F) : 0 * a = 0 := by rw [fmul_comm]; exact fmul_zero a

/-- There are no zero divisors. -/
theorem fmul_eq_zero {a b : F} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  cases fexists_inv ha with
  | intro a' ha' =>
    have e : a' * (a * b) = b := by
      rw [← fmul_assoc, fmul_comm a' a, ha', fone_mul]
    rw [← e, h, fmul_zero]

theorem fmul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => hb (fmul_eq_zero ha h)

/-- An inverse is nonzero. -/
theorem finv_ne_zero {a b : F} (h : a * b = 1) : b ≠ 0 := by
  intro e
  rw [e, fmul_zero] at h
  exact fone_ne_zero h.symm

/-- Transport of additive inverses. If `a + m = 0` then `m * b` is the inverse of `a * b`. -/
theorem fneg_mul {a m : F} (h : a + m = 0) (b : F) : a * b + m * b = 0 := by
  rw [← fadd_mul, h, fzero_mul]

end

end FiniteGeometry
