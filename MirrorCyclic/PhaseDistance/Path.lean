import MirrorCyclic.PhaseDistance.Distance
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2000000
namespace PhaseDistance
open CyclePair
variable {A P : Type} {c : Nat} [Mul P] [One P]
variable (q : A → Z c) (op : A → A) (f g : A → P)
variable (assoc : ∀ x y z : P, (x*y)*z=x*(y*z)) (comm : ∀ x y : P, x*y=y*x)
    (unit : ∀ x : P, 1*x=x)
    (cancel : ∀ x y z : P, x*z=y*z → x=y)

theorem pair_charge (a b : A) : sumZ q [a,b] = za (q a) (q b) := by
  change za _ (za _ (z c 0)) = _
  rw [zzero]
include unit comm in
theorem pair_score (a b : A) : weight f [a,b] = f a * f b := by
  change f a * (f b * 1) = _
  rw [comm (f b) 1,unit]

theorem difference {a b x y : Z c} (e : za a b = za x y) :
    za a (zn x) = za y (zn b) := by
  apply zcancel (a:=x)
  rw [←zassoc,zcomm x a,zassoc,zopp,zzero,←zassoc,←e,zassoc,zopp,zzero]

include assoc comm unit in
theorem edge_product {a b x y : A}
    (inv : ∀ i, f (op i)*f i = 1)
    (e : f a*f (op x)=f y*f (op b)) : f a*f b=f x*f y := by
  have h := congrArg (fun v => v*(f x*f b)) e
  change (f a*f (op x))*(f x*f b)=(f y*f (op b))*(f x*f b) at h
  rw [assoc,←assoc (f (op x)),inv,unit,comm (f x) (f b),assoc (f y),
      ←assoc (f (op b)),inv,unit,comm (f y)] at h
  exact h

def Link (x y : A × A) : Prop :=
  x = (y.2,y.1) ∨
  (za (q x.1) (q x.2) = za (q y.1) (q y.2) ∧
    ∃ r : List A, r.length ≤ 3 ∧ splitAt q g (za (za (q x.1) (zn (q y.1))) (sumZ q r)))
def Walk (x y : A × A) : Prop :=
  ∀ H : A × A → Prop, H x → (∀ u v, H u → Link q g u v → H v) → H y

include assoc comm unit cancel in
theorem constant_path (h : agree q f g) (iq : ∀ a, q (op a) = zn (q a))
    (inv : ∀ i, f (op i)*f i = 1)
    (x y : A × A) (w : Walk q g x y) : f x.1*f x.2 = f y.1*f y.2 := by
  apply w (fun v => f x.1*f x.2 = f v.1*f v.2) rfl
  intro u v e a
  apply Eq.trans e
  cases a with
  | inl swap => rw [swap];exact comm _ _
  | inr a =>
    obtain ⟨eq,r,dr,b⟩ := a
    have step := transport q h b assoc unit cancel [u.1,op v.1] [v.2,op u.2] r
      (Nat.add_le_add_left dr 2) (Nat.add_le_add_left dr 2)
      (by rw [pair_charge,iq])
      (by rw [pair_charge,iq,←difference eq])
    rw [pair_score f comm unit,pair_score f comm unit] at step
    exact edge_product op f assoc comm unit inv step
end PhaseDistance
