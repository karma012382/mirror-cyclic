import MirrorCyclic.Witness20580.Ordinary
import MirrorCyclic.PhaseRow.Phase
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2000000
namespace Witness20580
open PhaseDistance CyclePair
variable {A P : Type} {c : Nat} [One P] [Mul P]
variable (q : A → Z c) (f g : A → P)

def fan (s : Z c) : Prop :=
  ∃ u v, List.length u ≤ 3 ∧ List.length v ≤ 3 ∧ sumZ q u = s ∧ sumZ q v = s ∧
    weight f u ≠ weight f v

-- On a fibre of triples, variation in either phase fixes the other phase.
theorem uniqueOther (h : PhaseDistance.agree q f g) {s : Z c} (a : fan q f s) :
    ∃ w, ∀ u, List.length u ≤ 3 → sumZ q u = s → weight g u = w := by
  obtain ⟨u,v,du,dv,eu,ev,ne⟩ := a
  have short : ∀ i j : Nat, i ≤ 3 → j ≤ 3 → i+j ≤ 7 :=
    fun _ _ hi hj => Nat.le_trans (Nat.add_le_add hi hj) (by decide)
  have eq : weight g u = weight g v := by
    cases h u v (short _ _ du dv) (eu.trans ev.symm) with
    | inl e => exact False.elim (ne e)
    | inr e => exact e
  refine ⟨weight g u,?_⟩
  intro z dz ez
  cases h z u (short _ _ dz du) (ez.trans eu.symm) with
  | inr e => exact e
  | inl e =>
    cases h z v (short _ _ dz dv) (ez.trans ev.symm) with
    | inl d => exact False.elim (ne (e.symm.trans d))
    | inr d => exact d.trans eq.symm

theorem crossFan (h : PhaseDistance.agree q f g) (s t : Z c)
    (first : fan q f (za s t)) (second : fan q g (za t s)) : False := by
  rw [zcomm t] at second
  obtain ⟨w,e⟩ := uniqueOther q f g h first
  obtain ⟨u,v,du,dv,eu,ev,ne⟩ := second
  exact ne ((e u du eu).trans (e v dv ev).symm)

omit [One P] in
theorem commonFactor (cancel : ∀ a b z : P, a*z=b*z → a=b)
    (x y t : P) (h : x ≠ y) : x*t ≠ y*t := fun e => h (cancel x y t e)

-- The translating term of a fan can be chosen separately in the two triples.
theorem moveFan (cancel : ∀ a b z : P, a*z=b*z → a=b)
    {s t : Z c} (u v u' v' : List A)
    (du : u'.length ≤ 3) (dv : v'.length ≤ 3)
    (eu : sumZ q u' = za s t) (ev : sumZ q v' = za s t)
    (r : P) (ru : weight f u' = weight f u * r)
    (rv : weight f v' = weight f v * r) (ne : weight f u ≠ weight f v) :
    fan q f (za s t) := by
  refine ⟨u',v',du,dv,eu,ev,?_⟩
  rw [ru,rv]
  exact commonFactor cancel _ _ _ ne

-- Rigid two-coordinate descent, allowing a third point on the anchor orbit.
omit [One P] in
theorem triangle (w : Z c → P)
    (cancel : ∀ a b z : P, a*z=b*z → a=b)
    (assoc : ∀ x y z : P, (x*y)*z=x*(y*z))
    (x y : Z c) (a b d : A)
    (ab : f b = w y * f a) (bd : f d = w x * f b)
    (ad : f d = w (za x y) * f a) :
    w (za x y) = w x * w y := by
  apply cancel _ _ (f a)
  rw [←ad,bd,ab,assoc]

-- Negacyclic differences d_i = f(i)-f(i+4) are ternary.
abbrev Digit := Option Bool
abbrev Four := Digit × Digit × Digit × Digit
def negD : Digit → Digit
  | none => none
  | some a => some (!a)
def sqD : Digit → Nat
  | none => 0
  | some _ => 1
def dotD (u v : Digit) : Nat :=
  match u with
  | none => 1
  | some a => match v with
    | none => 1
    | some b => if a == b then 2 else 0
def normD (x : Four) := sqD x.1 + sqD x.2.1 + sqD x.2.2.1 + sqD x.2.2.2
def lagD (x : Four) := dotD x.1 x.2.1 + dotD x.2.1 x.2.2.1 +
  dotD x.2.2.1 x.2.2.2 + dotD x.2.2.2 (negD x.1)
def rotateD (x : Four) : Four := (x.2.1,x.2.2.1,x.2.2.2,negD x.1)
def stepD : Nat → Four → Four
  | 0,x => x
  | i+1,x => rotateD (stepD i x)
def canonical (n l : Nat) : Four :=
  let m := some false
  let p := some true
  if n == 0 then (none,none,none,none)
  else if n == 2 then
    if l == 4 then (m,none,m,none)
    else if l == 5 then (m,m,none,none)
    else (m,p,none,none)
  else if l == 6 then (m,m,m,m) else (m,m,p,m)
theorem normEven (x : Four) (h : normD x % 2 = 0) :
    ∃ i, stepD i x = canonical (normD x) (lagD x) := by
  have splitD : ∀ d : Digit, d = none ∨ d = some false ∨ d = some true := by
    intro d
    cases d with
    | none => exact .inl rfl
    | some b => cases b <;> first | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  obtain ⟨a,b,c,d⟩ := x
  rcases splitD a with rfl|rfl|rfl <;> rcases splitD b with rfl|rfl|rfl <;>
    rcases splitD c with rfl|rfl|rfl <;> rcases splitD d with rfl|rfl|rfl <;>
    first | contradiction | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ |
      exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩ | exact ⟨7,rfl⟩
theorem row8 (x y : Four) (even : normD x % 2 = 0)
    (a : normD x = normD y) (b : lagD x = lagD y) :
    ∃ i j, stepD i x = stepD j y := by
  obtain ⟨i,u⟩ := normEven x even
  obtain ⟨j,v⟩ := normEven y (by rw [←a]; exact even)
  rw [a,b] at u
  exact ⟨i,j,u.trans v.symm⟩
end Witness20580
