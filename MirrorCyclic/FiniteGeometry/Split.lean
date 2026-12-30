/-
  The recurrence for splitting a vector space, over any field.
  * `lineFree_of_maps`: for linear maps `f : F^n → F^d` and `g : F^n → F^m` that are jointly injective,
    `χ(d) ≤ kOne` and `χ(m) ≤ kTwo` give `χ(n) ≤ kOne + kTwo`.
    Colors: `c1 (f v)` if `f v ≠ 0`, otherwise `kOne + c2 (g v)`. Colors on the kernel are shifted by `kOne`.
  * `lineFree_split`: the case `F^(m+d) = F^d ⊕ F^m`.
  * `lineFree_split_sub`: the form with `0 < d < n` and `n - d`.
  * Monotonicity in the dimension and in the number of colors, `χ(0) ≤ 0`, `χ(1) ≤ 1`, `χ(n) ≤ n`.
-/
import MirrorCyclic.FiniteGeometry.Line
set_option genInjectivity false
set_option genCtorIdx false
set_option autoImplicit false

namespace FiniteGeometry

theorem nat_add_left_cancel : ∀ (k : Nat) {a b : Nat}, k + a = k + b → a = b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k+1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_add_left_cancel k (Nat.succ.inj h)

theorem nat_sub_add_cancel : ∀ (d n : Nat), d ≤ n → n - d + d = n
  | 0, _, _ => rfl
  | d+1, 0, h => absurd h (Nat.not_succ_le_zero d)
  | d+1, n+1, h => by
    show (n + 1 - (d + 1)) + d + 1 = n + 1
    rw [Nat.succ_sub_succ, nat_sub_add_cancel d n (Nat.le_of_succ_le_succ h)]

theorem ite_pos' {c : Prop} [h : Decidable c] {α : Type} (hc : c) (a b : α) :
    (if c then a else b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hc hn

theorem ite_neg' {c : Prop} [h : Decidable c] {α : Type} (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  cases h with
  | isTrue hp => exact absurd hp hc
  | isFalse _ => rfl

section
variable {F : Type} [Fld F]

/-- Linear maps. -/
structure Lin {n m : Nat} (f : Vec F n → Vec F m) : Prop where
  add : ∀ u v : Vec F n, f (u + v) = f u + f v
  smul : ∀ (a : F) (v : Vec F n), f (a • v) = a • f v

theorem Lin.zero {n m : Nat} {f : Vec F n → Vec F m} (hf : Lin f) : f 0 = 0 := by
  have h := hf.smul 0 0
  rw [vzero_smul, vzero_smul] at h
  exact h

theorem Lin.comb {n m : Nat} {f : Vec F n → Vec F m} (hf : Lin f) (a b : F) (u v : Vec F n) :
    f (a • u + b • v) = a • f u + b • f v := by
  rw [hf.add, hf.smul, hf.smul]

theorem Lin.ne_zero {n m : Nat} {f : Vec F n → Vec F m} (hf : Lin f) {v : Vec F n} (h : f v ≠ 0) :
    v ≠ 0 := fun e => h (by rw [e]; exact hf.zero)

end

section
variable {F : Type} [Fld F] [DecidableEq F]

/-- The split coloring. Use the first coloring if `f v ≠ 0` and shift the second by `kOne` on the kernel. -/
def splitCol {n d m : Nat} (f : Vec F n → Vec F d) (g : Vec F n → Vec F m) (kOne : Nat)
    (c1 : Vec F d → Nat) (c2 : Vec F m → Nat) (v : Vec F n) : Nat :=
  if f v = 0 then kOne + c2 (g v) else c1 (f v)

theorem splitCol_ker {n d m : Nat} (f : Vec F n → Vec F d) (g : Vec F n → Vec F m) (kOne : Nat)
    (c1 : Vec F d → Nat) (c2 : Vec F m → Nat) {v : Vec F n} (h : f v = 0) :
    splitCol f g kOne c1 c2 v = kOne + c2 (g v) := ite_pos' h _ _

theorem splitCol_off {n d m : Nat} (f : Vec F n → Vec F d) (g : Vec F n → Vec F m) (kOne : Nat)
    (c1 : Vec F d → Nat) (c2 : Vec F m → Nat) {v : Vec F n} (h : f v ≠ 0) :
    splitCol f g kOne c1 c2 v = c1 (f v) := ite_neg' h _ _

/-- The core of the recurrence, for two jointly injective linear maps. -/
theorem lineFree_of_maps {n d m kOne kTwo : Nat}
    (f : Vec F n → Vec F d) (g : Vec F n → Vec F m) (hf : Lin f) (hg : Lin g)
    (hinj : ∀ v : Vec F n, f v = 0 → g v = 0 → v = 0) :
    LineFree F d kOne → LineFree F m kTwo → LineFree F n (kOne + kTwo) := by
  intro h1 h2
  cases h1 with
  | intro c1 h1 => cases h2 with
    | intro c2 h2 =>
      have b1 := h1.1; have s1 := h1.2.1; have l1 := h1.2.2
      have b2 := h2.1; have s2 := h2.2.1; have l2 := h2.2.2
      refine ⟨splitCol f g kOne c1 c2, ?_, ?_, ?_⟩
      · -- range of the colors
        intro v hv
        cases (inferInstance : Decidable (f v = 0)) with
        | isTrue h =>
          rw [splitCol_ker f g kOne c1 c2 h]
          exact Nat.add_lt_add_left (b2 (g v) (fun e => hv (hinj v h e))) kOne
        | isFalse h =>
          rw [splitCol_off f g kOne c1 c2 h]
          exact Nat.lt_of_lt_of_le (b1 (f v) h) (Nat.le_add_right kOne kTwo)
      · -- invariance under scalar multiples
        intro a v ha
        cases (inferInstance : Decidable (f v = 0)) with
        | isTrue h =>
          have h' : f (a • v) = 0 := by rw [hf.smul, h, vsmul_zero]
          rw [splitCol_ker f g kOne c1 c2 h, splitCol_ker f g kOne c1 c2 h', hg.smul, s2 a (g v) ha]
        | isFalse h =>
          have h' : f (a • v) ≠ 0 := by rw [hf.smul]; exact vsmul_ne_zero ha h
          rw [splitCol_off f g kOne c1 c2 h, splitCol_off f g kOne c1 c2 h', hf.smul, s1 a (f v) ha]
      · -- two colors on every line
        intro u v huv
        cases dep_or_indep (f u) (f v) with
        | inr hi =>
          -- The image is a line. Lift two points of the first coloring.
          cases l1 (f u) (f v) hi with
          | intro x1 h => cases h with
            | intro y1 h =>
              have hx := h.1; have hy := h.2.1; have hne := h.2.2
              cases hx.2 with
              | intro a hx2 => cases hx2 with
                | intro b hx2 => cases hy.2 with
                  | intro a' hy2 => cases hy2 with
                    | intro b' hy2 =>
                      have fx : f (a • u + b • v) = x1 := by rw [hf.comb]; exact hx2.symm
                      have fy : f (a' • u + b' • v) = y1 := by rw [hf.comb]; exact hy2.symm
                      have nx : f (a • u + b • v) ≠ 0 := by rw [fx]; exact hx.1
                      have ny : f (a' • u + b' • v) ≠ 0 := by rw [fy]; exact hy.1
                      refine ⟨a • u + b • v, a' • u + b' • v, ⟨hf.ne_zero nx, a, b, rfl⟩,
                        ⟨hf.ne_zero ny, a', b', rfl⟩, ?_⟩
                      rw [splitCol_off f g kOne c1 c2 nx, splitCol_off f g kOne c1 c2 ny, fx, fy]
                      exact hne
        | inl hd =>
          cases hd with
          | intro a hd => cases hd with
            | intro b hd =>
              have hab := hd.1
              have fw : f (a • u + b • v) = 0 := by rw [hf.comb]; exact hd.2
              have wne : a • u + b • v ≠ 0 := indep_comb_ne_zero huv hab
              -- A point `w` of the kernel has a color of at least `kOne`.
              have key : ∀ z : Vec F n, f z ≠ 0 → Span u v z →
                  ∃ x y : Vec F n, OnLine u v x ∧ OnLine u v y ∧
                    splitCol f g kOne c1 c2 x ≠ splitCol f g kOne c1 c2 y := by
                intro z hz hsp
                refine ⟨z, a • u + b • v, ⟨hf.ne_zero hz, hsp⟩, ⟨wne, a, b, rfl⟩, ?_⟩
                rw [splitCol_off f g kOne c1 c2 hz, splitCol_ker f g kOne c1 c2 fw]
                intro e
                have lt := b1 (f z) hz
                rw [e] at lt
                exact Nat.lt_irrefl kOne (Nat.lt_of_le_of_lt (Nat.le_add_right kOne _) lt)
              cases (inferInstance : Decidable (f u = 0)) with
              | isFalse hu => exact key u hu (span_left u v)
              | isTrue hu =>
                cases (inferInstance : Decidable (f v = 0)) with
                | isFalse hv => exact key v hv (span_right u v)
                | isTrue hv =>
                  -- The line lies in the kernel. Lift two points of the second coloring.
                  have fz : ∀ a b : F, f (a • u + b • v) = 0 := fun a b => by
                    rw [hf.comb, hu, hv, vsmul_zero, vsmul_zero, vadd_zero]
                  have gi : Indep (g u) (g v) := fun a b e =>
                    huv a b (hinj _ (fz a b) (by rw [hg.comb]; exact e))
                  cases l2 (g u) (g v) gi with
                  | intro x2 h => cases h with
                    | intro y2 h =>
                      have hx := h.1; have hy := h.2.1; have hne := h.2.2
                      cases hx.2 with
                      | intro a hx2 => cases hx2 with
                        | intro b hx2 => cases hy.2 with
                          | intro a' hy2 => cases hy2 with
                            | intro b' hy2 =>
                              have gx : g (a • u + b • v) = x2 := by rw [hg.comb]; exact hx2.symm
                              have gy : g (a' • u + b' • v) = y2 := by rw [hg.comb]; exact hy2.symm
                              have nx : g (a • u + b • v) ≠ 0 := by rw [gx]; exact hx.1
                              have ny : g (a' • u + b' • v) ≠ 0 := by rw [gy]; exact hy.1
                              refine ⟨a • u + b • v, a' • u + b' • v, ⟨hg.ne_zero nx, a, b, rfl⟩,
                                ⟨hg.ne_zero ny, a', b', rfl⟩, ?_⟩
                              rw [splitCol_ker f g kOne c1 c2 (fz a b),
                                splitCol_ker f g kOne c1 c2 (fz a' b'), gx, gy]
                              exact fun e => hne (nat_add_left_cancel kOne e)

end

section
variable {F : Type} [Fld F]

/-- The first `d` coordinates. -/
def fstP (m : Nat) : (d : Nat) → Vec F (m + d) → Vec F d
  | 0, _ => ()
  | d+1, v => vcons (vhead (n := m + d) v) (fstP m d (vtail (n := m + d) v))

/-- The last `m` coordinates. -/
def sndP (m : Nat) : (d : Nat) → Vec F (m + d) → Vec F m
  | 0, v => v
  | d+1, v => sndP m d (vtail (n := m + d) v)

theorem fstP_lin (m : Nat) : ∀ d : Nat, Lin (fstP (F := F) m d)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | d+1 => by
    have ih := fstP_lin m d
    refine ⟨fun u v => ?_, fun a v => ?_⟩
    · show vcons (vhead (n := m + d) u + vhead (n := m + d) v)
          (fstP m d (vtail (n := m + d) u + vtail (n := m + d) v)) = _
      rw [ih.add]; rfl
    · show vcons (a * vhead (n := m + d) v) (fstP m d (a • vtail (n := m + d) v)) = _
      rw [ih.smul]; rfl

theorem sndP_lin (m : Nat) : ∀ d : Nat, Lin (sndP (F := F) m d)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | d+1 => by
    have ih := sndP_lin m d
    refine ⟨fun u v => ?_, fun a v => ?_⟩
    · show sndP m d (vtail (n := m + d) u + vtail (n := m + d) v) = _
      rw [ih.add]; rfl
    · show sndP m d (a • vtail (n := m + d) v) = _
      rw [ih.smul]; rfl

theorem fst_snd_inj (m : Nat) : ∀ (d : Nat) (v : Vec F (m + d)),
    fstP m d v = 0 → sndP m d v = 0 → v = 0
  | 0, _, _, h => h
  | d+1, v, h1, h2 => by
    have h1' : vcons (vhead (n := m + d) v) (fstP m d (vtail (n := m + d) v))
        = vcons (0 : F) (0 : Vec F d) := h1
    have e1 := (vcons_inj h1').1
    have e2 := fst_snd_inj m d (vtail (n := m + d) v) (vcons_inj h1').2 h2
    show vcons (vhead (n := m + d) v) (vtail (n := m + d) v) = vcons (0 : F) (0 : Vec F (m + d))
    rw [e1, e2]

end

section
variable {F : Type} [Fld F] [DecidableEq F]

/-- The recurrence, additive form. If `χ(d) ≤ kOne` and `χ(m) ≤ kTwo` then `χ(m + d) ≤ kOne + kTwo`. -/
theorem lineFree_split (d m kOne kTwo : Nat) :
    LineFree F d kOne → LineFree F m kTwo → LineFree F (m + d) (kOne + kTwo) :=
  lineFree_of_maps (fstP m d) (sndP m d) (fstP_lin m d) (sndP_lin m d) (fst_snd_inj m d)

/-- The recurrence, subtractive form. If `d ≤ n`, `χ(d) ≤ kOne` and `χ(n - d) ≤ kTwo` then `χ(n) ≤ kOne + kTwo`. -/
theorem lineFree_split_le (n d kOne kTwo : Nat) (hdn : d ≤ n) :
    LineFree F d kOne → LineFree F (n - d) kTwo → LineFree F n (kOne + kTwo) := by
  intro h1 h2
  have h := lineFree_split d (n - d) kOne kTwo h1 h2
  rw [nat_sub_add_cancel d n hdn] at h
  exact h

/-- The recurrence for `0 < d < n`. -/
theorem lineFree_split_sub (n d kOne kTwo : Nat) (_hd : 0 < d) (hdn : d < n) :
    LineFree F d kOne → LineFree F (n - d) kTwo → LineFree F n (kOne + kTwo) :=
  lineFree_split_le n d kOne kTwo (Nat.le_of_lt hdn)

end

section
variable {F : Type} [Fld F]

/-- Monotonicity in the number of colors. -/
theorem lineFree_mono_colors {n k k' : Nat} (hk : k ≤ k') : LineFree F n k → LineFree F n k' := by
  intro h
  cases h with
  | intro c h => exact ⟨c, fun v hv => Nat.lt_of_lt_of_le (h.1 v hv) hk, h.2.1, h.2.2⟩

/-- Restriction to a hyperplane, `χ(n) ≤ χ(n+1)`. -/
theorem lineFree_restrict {n k : Nat} : LineFree F (n+1) k → LineFree F n k := by
  intro h
  cases h with
  | intro c h =>
    refine ⟨fun v => c (vcons (0 : F) v), ?_, ?_, ?_⟩
    · exact fun v hv => h.1 _ (vcons_ne_zero_of_tail 0 hv)
    · intro a v ha
      have e : a • vcons (0 : F) v = vcons (0 : F) (a • v) := by
        show vcons (a * 0) (a • v) = vcons (0 : F) (a • v)
        rw [fmul_zero]
      show c (vcons (0 : F) (a • v)) = c (vcons (0 : F) v)
      rw [← e]; exact h.2.1 a _ ha
    · intro u v huv
      cases h.2.2 _ _ (indep_cons_zero huv) with
      | intro x hx => cases hx with
        | intro y hy =>
          have comb : ∀ a b : F, a • vcons (0 : F) u + b • vcons (0 : F) v
              = vcons (0 : F) (a • u + b • v) := fun a b => by
            show vcons (a * 0 + b * 0) (a • u + b • v) = vcons (0 : F) (a • u + b • v)
            rw [fmul_zero, fmul_zero, fadd_zero]
          have lift : ∀ z : Vec F (n+1), OnLine (vcons (0 : F) u) (vcons (0 : F) v) z →
              ∃ z' : Vec F n, z = vcons (0 : F) z' ∧ OnLine u v z' := by
            intro z hz
            cases hz.2 with
            | intro a hz2 => cases hz2 with
              | intro b hz2 =>
                have e : z = vcons (0 : F) (a • u + b • v) := hz2.trans (comb a b)
                exact ⟨a • u + b • v, e, fun e0 => hz.1 (by rw [e, e0]; rfl), a, b, rfl⟩
          cases lift x hy.1 with
          | intro x' hx' => cases lift y hy.2.1 with
            | intro y' hy' =>
              refine ⟨x', y', hx'.2, hy'.2, ?_⟩
              have hne := hy.2.2
              rw [hx'.1, hy'.1] at hne
              exact hne

/-- Monotonicity in the dimension. -/
theorem lineFree_mono_dim {k : Nat} : ∀ (j n : Nat), LineFree F (n + j) k → LineFree F n k
  | 0, _, h => h
  | j+1, n, h => lineFree_mono_dim j n (lineFree_restrict h)

/-- `χ(0) ≤ 0`, since there are no points. -/
theorem lineFree_zero : LineFree F 0 0 :=
  ⟨fun _ => 0, fun _ hv => absurd rfl hv, fun _ _ _ => rfl, fun u v h => absurd h (not_indep_zero u v)⟩

/-- `F^1` has no independent pair. -/
theorem not_indep_one (u v : Vec F 1) : ¬ Indep u v := by
  intro h
  cases fexists_neg (vhead u) with
  | intro m hm =>
    have e1 : vhead v • u + m • v = 0 := by
      show vcons (n := 0) (vhead v * vhead u + m * vhead v) (0 : Vec F 0) = vcons (n := 0) (0 : F) (0 : Vec F 0)
      rw [fmul_comm (vhead v) (vhead u), fneg_mul hm]
    have hm0 := (h _ _ e1).2
    have hu0 : vhead u = 0 := by
      rw [hm0, fadd_zero] at hm; exact hm
    have e2 : (1 : F) • u + (0 : F) • v = 0 := by
      show vcons (n := 0) (1 * vhead u + 0 * vhead v) (0 : Vec F 0) = vcons (n := 0) (0 : F) (0 : Vec F 0)
      rw [hu0, fmul_zero, fzero_mul, fadd_zero]
    exact fone_ne_zero (h _ _ e2).1

/-- `χ(1) ≤ 1`, one point and no line. -/
theorem lineFree_one : LineFree F 1 1 :=
  ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun _ _ _ => rfl, fun u v h => absurd h (not_indep_one u v)⟩

end

section
variable {F : Type} [Fld F] [DecidableEq F]

/-- The trivial bound `χ(n) ≤ n`. -/
theorem lineFree_dim : ∀ n : Nat, LineFree F n n
  | 0 => lineFree_zero
  | n+1 => by
    have h := lineFree_split 1 n 1 n lineFree_one (lineFree_dim n)
    rw [Nat.add_comm 1 n] at h
    exact h

end

end FiniteGeometry
