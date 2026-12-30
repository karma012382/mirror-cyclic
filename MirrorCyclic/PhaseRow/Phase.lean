import MirrorCyclic.PhaseRow.Row
import MirrorCyclic.PhaseDistance.Character
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2000000
namespace PhaseRow
open CyclePair PhaseDistance
variable {A P : Type} {c : Nat} [Mul P] [One P]
variable (q : A → Z c) (op : A → A)
variable (f g : A → P)
variable (assoc : ∀ x y z : P, (x*y)*z=x*(y*z))
    (comm : ∀ x y : P, x*y=y*x) (unit : ∀ x : P, 1*x=x)
    (cancel : ∀ x y z : P, x*z=y*z → x=y)
    (iq : ∀ a, q (op a) = zn (q a)) (inv : ∀ a, f (op a)*f a=1)
variable (H : Z c → Prop) (anchor : A) (lift : Z c → A)
    (sectionH : ∀ x, H x → q (lift x) = za x (q anchor))
    {t : Z c} (h : agree q f g) (split : PhaseDistance.splitAt q g t)
    (reach : ∀ x, H x → ∃ r, List.length r ≤ 2 ∧ za x (sumZ q r) = t)

def ratio (x : Z c) := f (lift x) * f (op anchor)

-- One full coset of H suffices, including when H is missing from the support.
include assoc comm unit cancel iq inv sectionH h split reach in
theorem onFiber (x : Z c) (hx : H x) (a b : A) (e : q a = za x (q b)) :
    f a = ratio op f anchor lift x * f b := by
  obtain ⟨r,dr,er⟩ := reach x hx
  have v := three_transfer q h split assoc unit cancel [a,op b] [lift x,op anchor] r
    (by change 2 ≤ 3; decide) (by change 2 ≤ 3; decide) dr
    (by rw [pair_charge,iq,e,zassoc,zopp,zzero])
    (by rw [pair_charge,iq,sectionH x hx,zassoc,zopp,zzero]) er
  rw [pair_score f comm unit,pair_score f comm unit] at v
  unfold ratio
  rw [← v,assoc,inv,comm,unit]

include assoc comm unit cancel iq inv sectionH h split reach in
theorem character (x y : Z c) (hx : H x) (hy : H y) (hxy : H (za x y)) :
    ratio op f anchor lift (za x y) = ratio op f anchor lift x * ratio op f anchor lift y := by
  have v := onFiber q op f g assoc comm unit cancel iq inv H anchor lift sectionH h split reach
    x hx (lift (za x y)) (lift y)
    (by rw [sectionH _ hxy,sectionH _ hy,zassoc])
  unfold ratio
  rw [v,assoc]; rfl

-- The row has the same phase multiplier on the entire projected support.
-- A translation on this one row gives equal products at any equal pair sum.
omit [One P] in
theorem rigidPairs {X : Type} (row : X → Five) (a b : X)
    (one : card (row a) 1 = card (row b) 1)
    (two : card (row a) 2 = card (row b) 2)
    (active : A → Prop) (phi : Nat → Nat → Z c → P)
    (mul : ∀ i j u v, phi i j (za u v) = phi i j u * phi i j v)
    (transfer : ∀ i j, shift i (row a) = shift j (row b) →
      ∀ x, active x → f x = phi i j (q x))
    (u v w z : A) (hu : active u) (hv : active v) (hw : active w) (hz : active z)
    (e : za (q u) (q v) = za (q w) (q z)) :
    f u * f v = f w * f z := by
  obtain ⟨i,j,tie⟩ := twoCards _ _ one two
  have t0 := transfer i j tie
  rw [t0 u hu,t0 v hv,t0 w hw,t0 z hz,←mul,←mul,e]
end PhaseRow
