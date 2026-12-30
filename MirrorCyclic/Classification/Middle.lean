import MirrorCyclic.Classification.Join
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {a M : ℕ} {T : ZMod n}
def mid (a M : ℕ) (f : Word n) : Word n :=
  fun x => ∑ i ∈ range M, f (x+(↑(2^a : ℕ) : ZMod n)*i) * f (x-(↑(2^a : ℕ) : ZMod n)*i)

theorem midMod (od : Odd M) (eq : n=2^a*M) (bin : Binary f) (x : ZMod n) :
    mid a M f x ≡ f x [MOD 2] := by
  let H := (↑(2^a : ℕ) : ZMod n)
  have hm := Nat.odd_iff.mp od
  have u : H * (M:ZMod n)=0 := by rw [show H=↑(2^a:ℕ) from rfl,← Nat.cast_mul,← eq,ZMod.natCast_self]
  let r := fun i : ℕ => (↑(f (x+H*i)) : ZMod 2) * ↑(f (x-H*i))
  have h : ∑ i ∈ (range M).erase 0, r i=0 := by
    apply sum_involution (fun i _ => M-i)
    · intro i hi
      have l := (mem_range.mp (mem_erase.mp hi).2).le
      unfold r
      rw [Nat.cast_sub l,mul_sub,u,zero_sub,← sub_eq_add_neg,sub_neg_eq_add,mul_comm (↑(f (x+H*i)) : ZMod 2),
        ← two_mul,show (2 : ZMod 2)=0 by decide,zero_mul]
    · intro i hi _
      simp only [mem_erase,mem_range] at hi
      omega
    · intro i hi
      simp only [mem_erase,mem_range] at hi ⊢
      omega
    · intro i hi
      simp only [mem_erase,mem_range] at hi
      omega
  rw [← ZMod.natCast_eq_natCast_iff,mid,Nat.cast_sum]
  simp only [Nat.cast_mul]
  change (∑ i ∈ range M, r i)=_
  rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0<M)),h,add_zero]
  rcases bin x with e|e <;> simp [r,e]

def plane (k x : ZMod n) := E (k* -x)
def kernel (h : ZMod n) (m : ℕ) := ∑ i ∈ range m, E h ^ i
theorem kzero (h : ZMod n) (hm : h*(m:ZMod n)=0) (ne : h≠0) : kernel h m=0 := by
  have w := geom_sum_mul (E h) m
  rw [← Ep,hm,E0,sub_self] at w
  exact (mul_eq_zero.mp w).resolve_right (sub_ne_zero.mpr (mt Eone.mp ne))

def coef (a M : ℕ) (f : Word n) (k l : ZMod n) :=
  ft f k * ft f l * kernel ((l-k)*(↑(2^a:ℕ) : ZMod n)) M

theorem expansion (a M : ℕ) (f : Word n) (x : ZMod n) :
    (n:K n)^2 * mid a M f x = ∑ k, ∑ l, coef a M f k l * plane (k+l) x := by
  let H := (↑(2^a:ℕ) : ZMod n)
  have atPoint (i : ℕ) : (n:K n)^2 * (↑(f (x+H*i) * f (x-H*i)) : K n) =
      ∑ k, ∑ l, ft f k * ft f l * E ((l-k)*H)^i * plane (k+l) x := by
    rw [Nat.cast_mul,sq,mul_mul_mul_comm,← inv,← inv,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    rw [mul_mul_mul_comm,← Eadd,← Ep,plane,mul_assoc (ft f k * ft f l),← Eadd]
    congr 2
    ring
  rw [mid,Nat.cast_sum,mul_sum]
  unfold H at atPoint
  simp_rw [atPoint]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  simp only [coef,kernel,mul_sum,sum_mul]

theorem planeStep (k l x y T : ZMod n) :
    (∑ j ∈ range 3, plane k (x+T*j) * plane l (y+T*j)) =
      plane k x * plane l y * kernel ((k+l)* -T) 3 := by
  rw [kernel,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [plane,plane,plane,plane,← Ep,← Eadd,← Eadd,← Eadd]
  congr 1; ring

def gram (T : ZMod n) (f : Word n) (x y : ZMod n) :=
  ∑ j ∈ range 3, f (x+T*j)*f (y+T*j)
theorem gramExpansion (a M : ℕ) (T : ZMod n) (f : Word n) (x y : ZMod n) :
    ((n:K n)^2)^2 * gram T (mid a M f) x y =
    ∑ k, ∑ l, ∑ r, ∑ s, coef a M f k l * coef a M f r s *
      (plane (k+l) x * plane (r+s) y * kernel ((k+l+(r+s))* -T) 3) := by
  rw [gram,Nat.cast_sum,mul_sum]
  simp only [Nat.cast_mul, pow_two ((n:K n)^2),mul_mul_mul_comm ((n:K n)^2) ((n:K n)^2),expansion]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← planeStep,mul_sum]
  apply sum_congr rfl
  intro j _
  exact mul_mul_mul_comm ..

end Classification
