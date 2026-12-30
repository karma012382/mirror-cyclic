import MirrorCyclic.Witness121275.Ordinary
import MirrorCyclic.PhaseDistance.Distance
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2000000
namespace Witness121275
open CyclePair PhaseDistance
variable {A P : Type} {c : Nat} [One P] [Mul P]
variable (q : A → Z c) (f g : A → P)
variable (assoc : ∀ x y z : P, (x*y)*z=x*(y*z)) (comm : ∀ x y : P, x*y=y*x)
    (unit : ∀ x : P, 1*x=x) (cancel : ∀ x y z : P, x*z=y*z → x=y)

-- A piece of at most m terms whose charge can be raised by t with multiplier a.
def mobile (m : Nat) (x t : Z c) (a : P) : Prop :=
  ∃ u v : List A, u.length ≤ m ∧ v.length ≤ m ∧
    sumZ q u = x ∧ sumZ q v = za x t ∧ weight f v = a * weight f u

def varies (m : Nat) (s : Z c) : Prop :=
  ∃ u v : List A, u.length ≤ m ∧ v.length ≤ m ∧ sumZ q u = s ∧
    sumZ q v = s ∧ weight f u ≠ weight f v

include comm unit in
theorem oneMove (x y : A) (t : Z c) (a : P)
    (sum : q y = za (q x) t) (prod : f y = a*f x) :
    mobile q f 1 (q x) t a := by
  refine ⟨[x],[y],Nat.le_refl 1,Nat.le_refl 1,?_,?_,?_⟩
  · exact zzero _
  · exact (zzero _).trans sum
  · change f y * 1 = a * (f x * 1)
    rw [comm _ 1,unit,comm (f x) 1,unit,prod]

include assoc unit in
theorem addFixed {m : Nat} {x t : Z c} {a : P}
    (h : mobile q f m x t a) (z : A) :
    mobile q f (m+1) (za x (q z)) t a := by
  obtain ⟨u,v,hu,hv,eu,ev,p⟩ := h
  refine ⟨u++[z],v++[z],?_,?_,?_,?_,?_⟩
  · rw [length_join]; exact Nat.succ_le_succ hu
  · rw [length_join]; exact Nat.succ_le_succ hv
  · rw [sum_append,eu]; exact congrArg (za x) (zzero _)
  · rw [sum_append,ev]
    change za (za x t) (za (q z) (CyclePair.z c 0)) = _
    rw [zzero,zassoc,zcomm t,←zassoc]
  · rw [weight_append f assoc unit,weight_append f assoc unit,p,assoc]

-- Exchange which block takes the shift. This turns a character disagreement
-- on one prime power into two products on a single sum.
include assoc comm unit cancel in
theorem exchangeShift {m n : Nat} {x y t : Z c} {a b : P}
    (u : mobile q f m x t a) (v : mobile q f n y t b) (ne : a ≠ b) :
    varies q f (m+n) (za (za x y) t) := by
  obtain ⟨u₀,u₁,du₀,du₁,eu₀,eu₁,pu⟩ := u
  obtain ⟨v₀,v₁,dv₀,dv₁,ev₀,ev₁,pv⟩ := v
  refine ⟨u₁++v₀,u₀++v₁,?_,?_,?_,?_,?_⟩
  · rw [length_join]; exact Nat.add_le_add du₁ dv₀
  · rw [length_join]; exact Nat.add_le_add du₀ dv₁
  · rw [sum_append,eu₁,ev₀,zassoc,zcomm t,←zassoc]
  · rw [sum_append,eu₀,ev₁,zassoc]
  · rw [weight_append f assoc unit,weight_append f assoc unit,pu,pv,
        assoc,←assoc (weight f u₀),comm (weight f u₀) b,assoc]
    exact fun e => ne (cancel _ _ _ e)

theorem threeFour (h : PhaseDistance.agree q f g) {s : Z c}
    (a : varies q f 3 s) (b : varies q g 4 s) : False := by
  obtain ⟨u,v,du,dv,eu,ev,ne⟩ := a
  have uv : weight g u = weight g v := by
    cases h u v (Nat.le_trans (Nat.add_le_add du dv) (by decide)) (eu.trans ev.symm) with
    | inl e => exact False.elim (ne e)
    | inr e => exact e
  have fixed : ∀ l, List.length l ≤ 4 → sumZ q l = s → weight g l = weight g u := by
    intro l dl el
    cases h l u (Nat.add_le_add dl du) (el.trans eu.symm) with
    | inr e => exact e
    | inl e =>
      cases h l v (Nat.add_le_add dl dv) (el.trans ev.symm) with
      | inl e' => exact False.elim (ne (e.symm.trans e'))
      | inr e' => exact e'.trans uv.symm
  obtain ⟨w,z,dw,dz,ew,ez,ne'⟩ := b
  exact ne' ((fixed w dw ew).trans (fixed z dz ez).symm)

include assoc comm unit cancel in
theorem noCover (h : PhaseDistance.agree q f g) {x y z w p r : Z c} {a b d e : P}
    (A₁ : mobile q f 1 x p a) (B₂ : mobile q f 2 y p b)
    (C₂ : mobile q g 2 z r d) (E₂ : mobile q g 2 w r e)
    (ab : a ≠ b) (de : d ≠ e) :
    za (za x y) p ≠ za (za z w) r := by
  intro eq
  have first := exchangeShift q f assoc comm unit cancel A₁ B₂ ab
  have second := exchangeShift q g assoc comm unit cancel C₂ E₂ de
  rw [eq] at first
  exact threeFour q f g h first second

-- An occupied odd orbit covers its whole subgroup by pairs.
def pairRealizes (S : Z c → Prop) (phi : Z c → P) : Prop :=
  ∀ x, S x → ∃ u : List A, u.length ≤ 2 ∧ sumZ q u = x ∧ weight f u = phi x

theorem undo (x t : Z c) : za (za x (zn t)) t = x := by
  rw [zassoc,zcomm (zn t),zopp,zzero]

theorem pairMove (S : Z c → Prop) (phi : Z c → P)
    (pairs : pairRealizes q f S phi) (sub : ∀ x y, S x → S y → S (za x (zn y)))
    (mul : ∀ x y, S x → S y → phi (za x y) = phi y * phi x)
    (x t : Z c) (hx : S x) (ht : S t) :
    mobile q f 2 (za x (zn t)) t (phi t) := by
  have h := sub x t hx ht
  obtain ⟨u,du,eu,pu⟩ := pairs _ h
  obtain ⟨v,dv,ev,pv⟩ := pairs _ hx
  refine ⟨u,v,du,dv,eu,?_,?_⟩
  · rw [undo,ev]
  · rw [pv,pu,←mul _ _ h ht,undo]

-- Given the two shifts, no a-generator lies in B+C+D in the form
-- q(x) + y = z + w with y in B, z in C and w in D.
include assoc comm unit cancel in
theorem privateOrder (h : PhaseDistance.agree q f g)
    (B C D : Z c → Prop) (b d e : Z c → P)
    (pb : pairRealizes q f B b) (pc : pairRealizes q g C d) (pd : pairRealizes q g D e)
    (sb : ∀ x y, B x → B y → B (za x (zn y)))
    (sc : ∀ x y, C x → C y → C (za x (zn y)))
    (sd : ∀ x y, D x → D y → D (za x (zn y)))
    (mb : ∀ x y, B x → B y → b (za x y) = b y * b x)
    (mc : ∀ x y, C x → C y → d (za x y) = d y * d x)
    (md : ∀ x y, D x → D y → e (za x y) = e y * e x)
    (x x' : A) (p r : Z c) (a : P)
    (bp : B p) (cr : C r) (dr : D r)
    (shift : q x' = za (q x) p) (phase : f x' = a * f x)
    (ab : a ≠ b p) (de : d r ≠ e r)
    (y z w : Z c) (hy : B y) (hz : C z) (hw : D w) :
    za (q x) y ≠ za z w := by
  have right := pairMove q g D e pd sd md (za w r) r
    (by
      have t := sd w (zn r) hw (by
        have zero := sd r r dr dr
        rw [zopp] at zero
        have neg := sd _ _ zero dr
        rw [zcomm,zzero] at neg
        exact neg)
      rw [zinv] at t
      exact t) dr
  rw [zassoc,zopp,zzero] at right
  have ne := noCover q f g assoc comm unit cancel h
    (oneMove q f comm unit x x' p a shift phase)
    (pairMove q f B b pb sb mb y p hy bp)
    (pairMove q g C d pc sc mc z r hz cr)
    right ab de
  rw [zassoc,undo,zassoc (za z (zn r)),zcomm w r,←zassoc (za z (zn r)),undo] at ne
  exact ne

-- A binary rectangle with zero mixed difference cannot vary along both axes.
open DeckFiber FiniteGeometry
theorem noRectangle (a b c d : Bool) (h : bit a + bit d = bit b + bit c)
    (hb : a ≠ b) (hc : a ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact hb rfl | exact hc rfl | exact (by decide : ¬ _ ) h

-- A reflection on at most five odd labels has at most three orbits.
def partner (m s i : Nat) := (m+s-i)%m
def orbit (m s i : Nat) := if i < partner m s i then i else partner m s i
def distinct4 (a b c d : Nat) : Bool :=
  (a != b) && (a != c) && (a != d) && (b != c) && (b != d) && (c != d)
def checkLabels (m : Nat) := allBelow m fun s => allBelow m fun a =>
  allBelow m fun b => allBelow m fun c => allBelow m fun d =>
    !(distinct4 (orbit m s a) (orbit m s b) (orbit m s c) (orbit m s d))
theorem fewLabels (m s a b c d : Nat) (size : m=1 ∨ m=3 ∨ m=5)
    (hs : s<m) (ha : a<m) (hb : b<m) (hc : c<m) (hd : d<m) :
    distinct4 (orbit m s a) (orbit m s b) (orbit m s c) (orbit m s d) ≠ true := by
  have e : checkLabels m = true := by
    cases size with
    | inl u => rw [u]; rfl
    | inr o => cases o with
      | inl u => rw [u]; rfl
      | inr u => rw [u]; rfl
  have v := allBelow_sound (allBelow_sound (allBelow_sound
    (allBelow_sound (allBelow_sound e _ hs) _ ha) _ hb) _ hc) _ hd
  intro k
  rw [k] at v
  exact Bool.noConfusion v
end Witness121275
