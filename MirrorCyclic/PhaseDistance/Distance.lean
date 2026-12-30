import MirrorCyclic.CyclePair.Core
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2000000
namespace PhaseDistance
open CyclePair
variable {A : Type} {c : Nat} {P : Type} [Mul P] [One P]

def sumZ (q : A → Z c) : List A → Z c
  | [] => z c 0
  | a :: w => za (q a) (sumZ q w)
def weight (f : A → P) : List A → P
  | [] => 1
  | a :: w => f a * weight f w

variable (q : A → Z c)
def agree (f g : A → P) : Prop :=
  ∀ u v, List.length u + List.length v ≤ 7 → sumZ q u = sumZ q v →
    weight f u = weight f v ∨ weight g u = weight g v

def splitAt (f : A → P) (x : Z c) : Prop :=
  ∃ u v, List.length u = 2 ∧ List.length v = 2 ∧ sumZ q u = x ∧ sumZ q v = x ∧
      weight f u ≠ weight f v

theorem length_join (u v : List A) : (u ++ v).length = u.length + v.length := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons a u ih =>
    change (u ++ v).length.succ = u.length.succ + v.length
    rw [ih,Nat.succ_add]

theorem sum_append (u v : List A) : sumZ q (u ++ v) = za (sumZ q u) (sumZ q v) := by
  induction u with
  | nil => exact ((zcomm (z c 0) (sumZ q v)).trans (zzero _)).symm
  | cons a u ih =>
    change za (q a) (sumZ q (u ++ v)) = za (za (q a) (sumZ q u)) (sumZ q v)
    rw [ih,zassoc]
theorem weight_append (f : A → P) (assoc : ∀ x y z : P, (x*y)*z=x*(y*z))
    (unit : ∀ x : P, 1*x=x) (u v : List A) :
    weight f (u ++ v) = weight f u * weight f v := by
  induction u with
  | nil => exact (unit _).symm
  | cons a u ih =>
    change f a * weight f (u ++ v) = (f a * weight f u) * weight f v
    rw [ih,assoc]

variable {f g : A → P} {s t : Z c}
theorem collapse (h : agree q f g) (b : splitAt q g t) :
    ∃ x, ∀ w, List.length w ≤ 5 → sumZ q w = t → weight f w = x := by
  obtain ⟨u,v,du,dv,eu,ev,ne⟩ := b
  have uv : weight f u = weight f v := by
    cases h u v (by rw [du,dv]; decide) (eu.trans ev.symm) with
    | inl e => exact e
    | inr e => exact False.elim (ne e)
  refine ⟨weight f u, ?_⟩
  intro w dw ew
  cases h w u (by rw [du]; exact Nat.add_le_add_right dw 2) (ew.trans eu.symm) with
  | inl e => exact e
  | inr e =>
    cases h w v (by rw [dv]; exact Nat.add_le_add_right dw 2) (ew.trans ev.symm) with
    | inl d => exact d.trans uv.symm
    | inr d => exact False.elim (ne (e.symm.trans d))

theorem transport (h : agree q f g) (b : splitAt q g t)
    (assoc : ∀ x y z : P, (x*y)*z=x*(y*z)) (unit : ∀ x : P, 1*x=x)
    (cancel : ∀ x y z : P, x*z=y*z → x=y)
    (u v r : List A) (hu : u.length+r.length ≤ 5) (hv : v.length+r.length ≤ 5)
    (eu : za (sumZ q u) (sumZ q r) = t) (ev : za (sumZ q v) (sumZ q r) = t) :
    weight f u = weight f v := by
  obtain ⟨x,hx⟩ := collapse q h b
  have a := hx (u++r) (by rw [length_join]; exact hu) ((sum_append q _ _).trans eu)
  have d := hx (v++r) (by rw [length_join]; exact hv) ((sum_append q _ _).trans ev)
  rw [weight_append f assoc unit] at a d
  exact cancel _ _ _ (a.trans d.symm)

theorem distance_four (h : agree q f g) (b : splitAt q g t)
    (assoc : ∀ x y z : P, (x*y)*z=x*(y*z)) (unit : ∀ x : P, 1*x=x)
    (cancel : ∀ x y z : P, x*z=y*z → x=y)
    (a : splitAt q f s) (r : List A) (dr : r.length ≤ 3) : za s (sumZ q r) ≠ t := by
  intro e
  obtain ⟨u,v,du,dv,eu,ev,ne⟩ := a
  exact ne (transport q h b assoc unit cancel u v r
    (by rw [du];exact Nat.add_le_add_left dr 2)
    (by rw [dv];exact Nat.add_le_add_left dr 2)
    (by rw [eu];exact e) (by rw [ev];exact e))

theorem three_transfer (h : agree q f g) (b : splitAt q g t)
    (assoc : ∀ x y z : P, (x*y)*z=x*(y*z)) (unit : ∀ x : P, 1*x=x)
    (cancel : ∀ x y z : P, x*z=y*z → x=y)
    (u v r : List A) (du : u.length ≤ 3) (dv : v.length ≤ 3) (dr : r.length ≤ 2)
    (eu : sumZ q u = s) (ev : sumZ q v = s) (e : za s (sumZ q r) = t) :
    weight f u = weight f v :=
  transport q h b assoc unit cancel u v r (Nat.add_le_add du dr) (Nat.add_le_add dv dr)
    (by rw [eu];exact e) (by rw [ev];exact e)
end PhaseDistance
