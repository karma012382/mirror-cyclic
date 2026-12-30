/-
  The standard model `GF q` of a finite field and the predicate `HasValidLineFreeColoring`.
  * The elements are the natural numbers `0 … q-1`. The operations are
      q = 4 : F_2[x]/(x²+x+1),  a = a₀ + 2a₁
      q = 8 : F_2[x]/(x³+x+1),  a = a₀ + 2a₁ + 4a₂
      q = 9 : F_3[x]/(x²+1),    a = a₀ + 3a₁
      other : integers mod q (a field when q is prime)
  * `IsFieldOrder q`: these operations satisfy every field law on `{0,…,q-1}`.
    `fieldCheck q` is the finite test and `fieldCheck_sound` connects the two.
  * `HasValidLineFreeColoring q n k`: `GF q` is a field and the points of `PG(n-1, q)` have a `k`-coloring without a monochromatic line.
-/
import MirrorCyclic.FiniteGeometry.Split
set_option genInjectivity false
set_option genCtorIdx false
set_option autoImplicit false

namespace FiniteGeometry

/-- Addition in the standard model. -/
def gfAdd (q a b : Nat) : Nat :=
  if q = 4 then (a + b) % 2 + 2 * ((a / 2 + b / 2) % 2)
  else if q = 8 then (a + b) % 2 + 2 * ((a / 2 + b / 2) % 2) + 4 * ((a / 4 + b / 4) % 2)
  else if q = 9 then (a + b) % 3 + 3 * ((a / 3 + b / 3) % 3)
  else (a + b) % q

/-- Multiplication in the standard model. -/
def gfMul (q a b : Nat) : Nat :=
  if q = 4 then
    (a % 2 * (b % 2) + a / 2 * (b / 2)) % 2
      + 2 * ((a % 2 * (b / 2) + a / 2 * (b % 2) + a / 2 * (b / 2)) % 2)
  else if q = 8 then
    (a % 2 * (b % 2) + (a / 2 % 2 * (b / 4) + a / 4 * (b / 2 % 2))) % 2
      + 2 * ((a % 2 * (b / 2 % 2) + a / 2 % 2 * (b % 2)
              + (a / 2 % 2 * (b / 4) + a / 4 * (b / 2 % 2)) + a / 4 * (b / 4)) % 2)
      + 4 * ((a % 2 * (b / 4) + a / 2 % 2 * (b / 2 % 2) + a / 4 * (b % 2) + a / 4 * (b / 4)) % 2)
  else if q = 9 then
    (a % 3 * (b % 3) + 2 * (a / 3 * (b / 3))) % 3 + 3 * ((a % 3 * (b / 3) + a / 3 * (b % 3)) % 3)
  else (a * b) % q

/-- `gfAdd q` and `gfMul q` satisfy the field laws on `{0,…,q-1}`. -/
structure IsFieldOrder (q : Nat) : Prop where
  one_lt : 1 < q
  add_lt : ∀ a b : Nat, a < q → b < q → gfAdd q a b < q
  mul_lt : ∀ a b : Nat, a < q → b < q → gfMul q a b < q
  add_comm : ∀ a b : Nat, a < q → b < q → gfAdd q a b = gfAdd q b a
  mul_comm : ∀ a b : Nat, a < q → b < q → gfMul q a b = gfMul q b a
  add_assoc : ∀ a b c : Nat, a < q → b < q → c < q →
    gfAdd q (gfAdd q a b) c = gfAdd q a (gfAdd q b c)
  mul_assoc : ∀ a b c : Nat, a < q → b < q → c < q →
    gfMul q (gfMul q a b) c = gfMul q a (gfMul q b c)
  mul_add : ∀ a b c : Nat, a < q → b < q → c < q →
    gfMul q a (gfAdd q b c) = gfAdd q (gfMul q a b) (gfMul q a c)
  add_zero : ∀ a : Nat, a < q → gfAdd q a 0 = a
  mul_one : ∀ a : Nat, a < q → gfMul q a 1 = a
  exists_neg : ∀ a : Nat, a < q → ∃ b : Nat, b < q ∧ gfAdd q a b = 0
  exists_inv : ∀ a : Nat, a < q → a ≠ 0 → ∃ b : Nat, b < q ∧ gfMul q a b = 1

/-! ### Finite tests -/

theorem band_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem bor_split {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | false => exact Or.inr h
  | true => exact Or.inl rfl

/-- True at every `i` with `i < n`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allBelow n f

/-- True at some `i` with `i < n`. -/
def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n+1, f => f n || anyBelow n f

theorem allBelow_sound : ∀ {n : Nat} {f : Nat → Bool}, allBelow n f = true →
    ∀ i : Nat, i < n → f i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n+1, f, h, i, hi => by
    have h' : (f n && allBelow n f) = true := h
    cases Nat.lt_or_ge i n with
    | inl hlt => exact allBelow_sound (band_split h').2 i hlt
    | inr hge =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      rw [e]; exact (band_split h').1

theorem anyBelow_sound : ∀ {n : Nat} {f : Nat → Bool}, anyBelow n f = true →
    ∃ i : Nat, i < n ∧ f i = true
  | 0, _, h => Bool.noConfusion h
  | n+1, f, h => by
    have h' : (f n || anyBelow n f) = true := h
    cases bor_split h' with
    | inl h1 => exact ⟨n, Nat.lt_succ_self n, h1⟩
    | inr h2 =>
      cases anyBelow_sound h2 with
      | intro i hi => exact ⟨i, Nat.lt_succ_of_lt hi.1, hi.2⟩

/-- The finite test of the field laws. -/
def fieldCheck (q : Nat) : Bool :=
  decide (1 < q) &&
  (allBelow q (fun a => allBelow q (fun b =>
      decide (gfAdd q a b < q) && (decide (gfMul q a b < q) &&
      (decide (gfAdd q a b = gfAdd q b a) && decide (gfMul q a b = gfMul q b a))))) &&
  (allBelow q (fun a => allBelow q (fun b => allBelow q (fun c =>
      decide (gfAdd q (gfAdd q a b) c = gfAdd q a (gfAdd q b c)) &&
      (decide (gfMul q (gfMul q a b) c = gfMul q a (gfMul q b c)) &&
       decide (gfMul q a (gfAdd q b c) = gfAdd q (gfMul q a b) (gfMul q a c)))))) &&
   allBelow q (fun a =>
      decide (gfAdd q a 0 = a) && (decide (gfMul q a 1 = a) &&
      (anyBelow q (fun b => decide (gfAdd q a b = 0)) &&
       (decide (a = 0) || anyBelow q (fun b => decide (gfMul q a b = 1))))))))

theorem fieldCheck_sound {q : Nat} (h : fieldCheck q = true) : IsFieldOrder q := by
  have h1 := (band_split h).1
  have r1 := (band_split h).2
  have h2 := (band_split r1).1
  have r2 := (band_split r1).2
  have h3 := (band_split r2).1
  have h4 := (band_split r2).2
  have p2 := fun (a b : Nat) (ha : a < q) (hb : b < q) => allBelow_sound (allBelow_sound h2 a ha) b hb
  have p3 := fun (a b c : Nat) (ha : a < q) (hb : b < q) (hc : c < q) =>
    allBelow_sound (allBelow_sound (allBelow_sound h3 a ha) b hb) c hc
  have p4 := fun (a : Nat) (ha : a < q) => allBelow_sound h4 a ha
  exact {
    one_lt := of_decide_eq_true h1
    add_lt := fun a b ha hb => of_decide_eq_true (band_split (p2 a b ha hb)).1
    mul_lt := fun a b ha hb => of_decide_eq_true (band_split (band_split (p2 a b ha hb)).2).1
    add_comm := fun a b ha hb =>
      of_decide_eq_true (band_split (band_split (band_split (p2 a b ha hb)).2).2).1
    mul_comm := fun a b ha hb =>
      of_decide_eq_true (band_split (band_split (band_split (p2 a b ha hb)).2).2).2
    add_assoc := fun a b c ha hb hc => of_decide_eq_true (band_split (p3 a b c ha hb hc)).1
    mul_assoc := fun a b c ha hb hc =>
      of_decide_eq_true (band_split (band_split (p3 a b c ha hb hc)).2).1
    mul_add := fun a b c ha hb hc =>
      of_decide_eq_true (band_split (band_split (p3 a b c ha hb hc)).2).2
    add_zero := fun a ha => of_decide_eq_true (band_split (p4 a ha)).1
    mul_one := fun a ha => of_decide_eq_true (band_split (band_split (p4 a ha)).2).1
    exists_neg := fun a ha => by
      cases anyBelow_sound (band_split (band_split (band_split (p4 a ha)).2).2).1 with
      | intro b hb => exact ⟨b, hb.1, of_decide_eq_true hb.2⟩
    exists_inv := fun a ha ha0 => by
      cases bor_split (band_split (band_split (band_split (p4 a ha)).2).2).2 with
      | inl h0 => exact absurd (of_decide_eq_true h0) ha0
      | inr h1 =>
        cases anyBelow_sound h1 with
        | intro b hb => exact ⟨b, hb.1, of_decide_eq_true hb.2⟩ }

/-! ### The field `GF q` -/

/-- An element of `GF q` is a natural number less than `q`. -/
structure GF (q : Nat) where
  val : Nat
  lt : val < q

theorem GF.ext {q : Nat} : ∀ {x y : GF q}, x.val = y.val → x = y
  | ⟨a, ha⟩, ⟨b, hb⟩, h => by
    have h' : a = b := h
    cases h'
    rfl

instance instDecEqGF {q : Nat} : DecidableEq (GF q) := fun x y =>
  if h : x.val = y.val then isTrue (GF.ext h) else isFalse (fun e => h (congrArg GF.val e))

/-- `GF q` is a field whenever the laws hold for `q`. -/
@[instance_reducible] def GF.fld (q : Nat) (h : IsFieldOrder q) : Fld (GF q) where
  zero := ⟨0, Nat.lt_trans Nat.zero_lt_one h.one_lt⟩
  one := ⟨1, h.one_lt⟩
  add := fun x y => ⟨gfAdd q x.val y.val, h.add_lt _ _ x.lt y.lt⟩
  mul := fun x y => ⟨gfMul q x.val y.val, h.mul_lt _ _ x.lt y.lt⟩
  add_comm := fun x y => GF.ext (h.add_comm _ _ x.lt y.lt)
  add_assoc := fun x y z => GF.ext (h.add_assoc _ _ _ x.lt y.lt z.lt)
  add_zero := fun x => GF.ext (h.add_zero _ x.lt)
  exists_neg := fun x => by
    cases h.exists_neg _ x.lt with
    | intro b hb => exact ⟨⟨b, hb.1⟩, GF.ext hb.2⟩
  mul_comm := fun x y => GF.ext (h.mul_comm _ _ x.lt y.lt)
  mul_assoc := fun x y z => GF.ext (h.mul_assoc _ _ _ x.lt y.lt z.lt)
  mul_one := fun x => GF.ext (h.mul_one _ x.lt)
  mul_add := fun x y z => GF.ext (h.mul_add _ _ _ x.lt y.lt z.lt)
  exists_inv := fun x hx => by
    cases h.exists_inv _ x.lt (fun e => hx (GF.ext e)) with
    | intro b hb => exact ⟨⟨b, hb.1⟩, GF.ext hb.2⟩
  one_ne_zero := fun e => Nat.noConfusion (congrArg GF.val e)

/-- `GF q` is a field and the points of `PG(n-1, q)` can be colored with `k` colors without a monochromatic line.
    In other words `χ_q(n) ≤ k`, or `R_q(2; k) > n`. -/
def HasValidLineFreeColoring (q n k : Nat) : Prop :=
  ∃ h : IsFieldOrder q, @LineFree (GF q) (GF.fld q h) n k

end FiniteGeometry
