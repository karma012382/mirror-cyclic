/-
  Projective lines and colorings without a monochromatic line.
  * `Indep u v`: `u` and `v` are linearly independent and span a projective line.
  * `OnLine u v x`: `x` is a point of that line, a nonzero linear combination.
  * `LineFree F n k`: the nonzero vectors of `F^n` are colored with `k` colors, scalar multiples get equal colors
    and every line has two points of different colors. This is a `k`-coloring of `PG(n-1, F)` without a monochromatic line.
  * `dep_or_indep`: two vectors are dependent or independent, by inverses and decidable equality.
-/
import MirrorCyclic.FiniteGeometry.Vec
set_option genInjectivity false
set_option genCtorIdx false
set_option autoImplicit false

namespace FiniteGeometry

section
variable {F : Type} [Fld F]

/-- Linear independence. -/
def Indep {n : Nat} (u v : Vec F n) : Prop :=
  ∀ a b : F, a • u + b • v = 0 → a = 0 ∧ b = 0

/-- Linear dependence. Some coefficients, not both zero, give the zero vector. -/
def Dep {n : Nat} (u v : Vec F n) : Prop :=
  ∃ a b : F, ¬ (a = 0 ∧ b = 0) ∧ a • u + b • v = 0

/-- `x` is a projective point on the line spanned by `u` and `v`. -/
def OnLine {n : Nat} (u v x : Vec F n) : Prop :=
  x ≠ 0 ∧ ∃ a b : F, x = a • u + b • v

/-- `c` colors the points of `PG(n-1, F)` with `k` colors and has no monochromatic line. -/
def IsLineFreeColoring {n : Nat} (k : Nat) (c : Vec F n → Nat) : Prop :=
  (∀ v : Vec F n, v ≠ 0 → c v < k) ∧
  (∀ (a : F) (v : Vec F n), a ≠ 0 → c (a • v) = c v) ∧
  (∀ u v : Vec F n, Indep u v → ∃ x y : Vec F n, OnLine u v x ∧ OnLine u v y ∧ c x ≠ c y)

end

/-- The points of `PG(n-1, F)` can be colored with `k` colors without a monochromatic line (`χ_F(n) ≤ k`). -/
def LineFree (F : Type) [Fld F] (n k : Nat) : Prop :=
  ∃ c : Vec F n → Nat, IsLineFreeColoring k c

section
variable {F : Type} [Fld F]

theorem indep_swap {n : Nat} {u v : Vec F n} (h : Indep u v) : Indep v u :=
  fun a b e => by
    have := h b a (by rw [vadd_comm]; exact e)
    exact ⟨this.2, this.1⟩

theorem onLine_swap {n : Nat} {u v x : Vec F n} (h : OnLine u v x) : OnLine v u x :=
  ⟨h.1, span_swap h.2⟩

theorem indep_left_ne_zero {n : Nat} {u v : Vec F n} (h : Indep u v) : u ≠ 0 := by
  intro e
  have := h 1 0 (by rw [e, vsmul_zero, vzero_smul, vadd_zero])
  exact fone_ne_zero this.1

/-- A combination of independent vectors with coefficients not both zero is nonzero. -/
theorem indep_comb_ne_zero {n : Nat} {u v : Vec F n} (h : Indep u v) {a b : F}
    (hab : ¬ (a = 0 ∧ b = 0)) : a • u + b • v ≠ 0 :=
  fun e => hab (h a b e)

/-- In length 0 there is no independent pair. -/
theorem not_indep_zero (u v : Vec F 0) : ¬ Indep u v :=
  fun h => fone_ne_zero (h 1 0 rfl).1

/-- If both first coordinates vanish, the tails are independent. -/
theorem indep_tail {n : Nat} {u v : Vec F n} (h : Indep (vcons (0 : F) u) (vcons (0 : F) v)) :
    Indep u v := fun a b e => h a b (by
      show vcons (a * 0 + b * 0) (a • u + b • v) = vcons (0 : F) (0 : Vec F n)
      rw [fmul_zero, fmul_zero, fadd_zero, e])

theorem indep_cons_zero {n : Nat} {u v : Vec F n} (h : Indep u v) :
    Indep (vcons (0 : F) u) (vcons (0 : F) v) := fun a b e =>
      h a b (vcons_inj (e : vcons (a * 0 + b * 0) (a • u + b • v) = vcons (0 : F) (0 : Vec F n))).2

end

section
variable {F : Type} [Fld F] [DecidableEq F]

/-- For `x ≠ 0`, either `y` is a scalar multiple of `x` or no scalar multiple of `x` equals `y`. -/
theorem multiple_or_not : ∀ {n : Nat} (x y : Vec F n), x ≠ 0 →
    (∃ t : F, y = t • x) ∨ (∀ t : F, y ≠ t • x)
  | 0, _, _, hx => absurd rfl hx
  | n+1, x, y, hx => by
    cases (inferInstance : Decidable (vhead x = 0)) with
    | isTrue h0 =>
      -- The first coordinate is 0, so the tail is nonzero.
      have hx' : vtail x ≠ 0 := fun e => hx (by
        show vcons (vhead x) (vtail x) = vcons (0 : F) (0 : Vec F n)
        rw [h0, e])
      cases (inferInstance : Decidable (vhead y = 0)) with
      | isFalse hy0 =>
        exact Or.inr (fun t e => hy0 (by
          have := congrArg vhead e
          have e2 : vhead y = t * vhead x := this
          rw [e2, h0, fmul_zero]))
      | isTrue hy0 =>
        cases multiple_or_not (vtail x) (vtail y) hx' with
        | inl h =>
          cases h with
          | intro t ht =>
            exact Or.inl ⟨t, by
              show vcons (vhead y) (vtail y) = vcons (t * vhead x) (t • vtail x)
              rw [hy0, h0, fmul_zero, ht]⟩
        | inr h => exact Or.inr (fun t e => h t (congrArg vtail e))
    | isFalse h0 =>
      cases fexists_inv h0 with
      | intro i hi =>
        -- The only possible multiplier is `t0 = y₀ / x₀`.
        cases (inferInstance : Decidable (vtail y = (vhead y * i) • vtail x)) with
        | isTrue ht =>
          exact Or.inl ⟨vhead y * i, by
            show vcons (vhead y) (vtail y) = vcons (vhead y * i * vhead x) ((vhead y * i) • vtail x)
            rw [← ht, fmul_assoc, fmul_comm i (vhead x), hi, fmul_one]⟩
        | isFalse ht =>
          exact Or.inr (fun t e => ht (by
            have e1 : vhead y = t * vhead x := congrArg vhead e
            have e2 : vtail y = t • vtail x := congrArg vtail e
            have e3 : vhead y * i = t := by rw [e1, fmul_assoc, hi, fmul_one]
            rw [e3]; exact e2))

/-- Two vectors are linearly dependent or linearly independent. -/
theorem dep_or_indep {n : Nat} (x y : Vec F n) : Dep x y ∨ Indep x y := by
  cases (inferInstance : Decidable (x = 0)) with
  | isTrue hx =>
    exact Or.inl ⟨1, 0, fun h => fone_ne_zero h.1, by rw [hx, vsmul_zero, vzero_smul, vadd_zero]⟩
  | isFalse hx =>
    cases multiple_or_not x y hx with
    | inl h =>
      cases h with
      | intro t ht =>
        cases fexists_neg (1 : F) with
        | intro m hm =>
          refine Or.inl ⟨t, m, fun h => ?_, ?_⟩
          · have h1 : (1 : F) + m = 1 := by rw [h.2, fadd_zero]
            exact fone_ne_zero (h1.symm.trans hm)
          · rw [← ht]
            have e : y + m • y = (1 + m) • y := by rw [vadd_smul, vone_smul]
            rw [e, hm, vzero_smul]
    | inr h =>
      refine Or.inr (fun a b e => ?_)
      cases (inferInstance : Decidable (b = 0)) with
      | isTrue hb =>
        rw [hb, vzero_smul, vadd_zero] at e
        cases (inferInstance : Decidable (a = 0)) with
        | isTrue ha => exact ⟨ha, hb⟩
        | isFalse ha => exact absurd (vsmul_eq_zero ha e) hx
      | isFalse hb =>
        exfalso
        cases fexists_inv hb with
        | intro i hi =>
          cases fexists_neg (i * a) with
          | intro m hm =>
            -- `i • (a x + b y) = (i a) x + y = 0` and `(i a) x + m x = 0`, so `y = m x`.
            have e1 : (i * a) • x + y = 0 := by
              have := congrArg (fun w => i • w) e
              have e' : i • (a • x + b • y) = i • (0 : Vec F n) := this
              rw [vsmul_add, vsmul_smul, vsmul_smul, fmul_comm i b, hi, vone_smul, vsmul_zero] at e'
              exact e'
            have e2 : (i * a) • x + m • x = 0 := by rw [← vadd_smul, hm, vzero_smul]
            exact h m (vadd_left_cancel (e1.trans e2.symm))

end

end FiniteGeometry
