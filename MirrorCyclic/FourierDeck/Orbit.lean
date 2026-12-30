import MirrorCyclic.FourierDeck.Deck
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2200
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FourierDeck
open Finset IsCyclotomicExtension DeckFiber Witness2880
variable {n : ℕ} [NeZero n]
attribute [local instance 2000] CyclotomicField.algebra

def aut (u : (ZMod n)ˣ) : K n ≃ₐ[ℚ] K n :=
  (autEquivPow (K n) (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).symm u

theorem autE (u : (ZMod n)ˣ) (x : ZMod n) : aut u (E x) = E (u.val*x) := by
  have eq : aut u (zeta n ℚ (K n)) = zeta n ℚ (K n) ^ u.val.val :=
    autEquivPow_symm_apply_zeta (K n) _ u
  rw [E,map_pow,eq,← pow_mul,← Ecast (n:=n),Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem autF (f : Word n) (u : (ZMod n)ˣ) (x : ZMod n) :
    aut u (ft f x) = ft f (u.val*x) := by
  simp only [ft,map_sum,map_mul,map_natCast,autE,mul_assoc]

def Live (f : Word n) (x : ZMod n) := ft f x ≠ 0
theorem liveU {f : Word n} {x u : ZMod n} (h : Live f x) (hu : IsUnit u) : Live f (u*x) := by
  obtain ⟨v,rfl⟩ := hu
  unfold Live
  rw [← autF]
  exact (map_ne_zero_iff _ (aut v).injective).mpr h
theorem negLive {f : Word n} {x : ZMod n} (h : Live f x) : Live f (-x) := by
  simpa using liveU h (isUnit_one (M:=ZMod n)).neg

theorem liveD {f g : Word n} {x : ZMod n} (h : Dir 3 f g) (hx : Live f x) : Live g x :=
  left_ne_zero_of_mul (show ft g x * ft g (-x) ≠ 0 by rw [← norms h]; exact mul_ne_zero hx (negLive hx))

theorem twoUnits (od : Odd n) (t : ZMod n) : ∃ u : ZMod n, IsUnit u ∧ IsUnit (t+u) := by
  let r := fun p : ℕ => if p ∣ t.val+1 then 2 else 1
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset r id n.primeFactors
    (fun p h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun p hp q hq h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr h)
  have small (p : ℕ) (pp : p.Prime) (pn : p ∣ n) : ¬p ∣ 2 :=
    fun h => pp.not_dvd_one (Nat.dvd_gcd h pn |>.trans (dvd_of_eq (Nat.coprime_two_left.mpr od)))
  have step (p : ℕ) (pp : p.Prime) (pn : p ∣ n) : ¬p ∣ a ∧ ¬p ∣ t.val+a := by
    have e : a ≡ r p [MOD p] := ha p (Nat.mem_primeFactors.mpr ⟨pp,pn,NeZero.ne _⟩)
    rw [e.dvd_iff (dvd_refl p),(e.add_left _).dvd_iff (dvd_refl p)]
    unfold r
    split
    next h =>
      refine ⟨small p pp pn,fun v => pp.not_dvd_one ?_⟩
      simpa using Nat.dvd_sub v h
    next h => exact ⟨pp.not_dvd_one,h⟩
  refine ⟨a,(ZMod.isUnit_iff_coprime a n).mpr (Nat.Coprime.symm (Nat.coprime_of_dvd fun p pp pn =>
    (step p pp pn).1)),?_⟩
  rw [← ZMod.natCast_zmod_val t,← Nat.cast_add,ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.symm (Nat.coprime_of_dvd fun p pp pn => (step p pp pn).2)

def ratio (f g : Word n) (x : ZMod n) := ft g x / ft f x
theorem dbl {f g : Word n} (od : Odd n) (h : Dir 3 f g) {x : ZMod n} (hx : Live f x) :
    ratio f g (2*x) = ratio f g x ^ 2 := by
  have two : IsUnit (2 : ZMod n) := by simpa using (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr od)
  have ht := liveU hx two
  have a : ft f x*(ft f x*ft f (-(2*x))) = ft g x*(ft g x*ft g (-(2*x))) := by
    simpa [W] using h [x,x,-(2*x)] (by simp) (by simp; ring)
  have b := norms h (2*x)
  have u := negLive ht
  have v := liveD h u
  unfold Live at *
  unfold ratio
  rw [div_pow,div_eq_div_iff ht (pow_ne_zero 2 hx)]
  apply mul_right_cancel₀ u
  calc
    _ = ft g (2*x)*(ft f x*(ft f x*ft f (-(2*x)))) := by ring
    _ = _ := by rw [a,mul_assoc (ft g x ^ 2),b]; ring

theorem ratioU (f g : Word n) (u : (ZMod n)ˣ) (x : ZMod n) :
    aut u (ratio f g x) = ratio f g (u.val*x) := by rw [ratio,map_div₀,autF,autF]; rfl

theorem ratioRoot {f g : Word n} (od : Odd n) (h : Dir 3 f g) {x : ZMod n} (hx : Live f x) :
    ∃ t, ratio f g x=E t := by
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr od)
  have u2 : u.val = 2 := by simp [u]
  have rep (k : ℕ) : ratio f g ((u^k).val*x)=ratio f g x ^ (2^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Units.val_mul,u2,mul_assoc,dbl od h (liveU hx (u^k).isUnit),ih,← pow_mul,pow_succ]
  have e := rep (orderOf u)
  rw [pow_orderOf_eq_one,Units.val_one,one_mul] at e
  have a : 1<2^orderOf u := one_lt_pow₀ (by decide) (orderOf_pos u).ne'
  have b : IsOfFinOrder (ratio f g x) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨2^orderOf u-1,by omega,?_⟩
    apply mul_right_cancel₀ (show ratio f g x ≠ 0 from div_ne_zero (liveD h hx) hx)
    rw [← pow_succ,Nat.sub_add_cancel (by omega),one_mul,← e]
  let : @IsCyclotomicExtension {n} ℚ (K n) _ _ DivisionRing.toRatAlgebra := by
    rw [Subsingleton.elim (DivisionRing.toRatAlgebra : Algebra ℚ (K n)) (CyclotomicField.algebra n ℚ)]
    infer_instance
  obtain ⟨r,_,eq⟩ := IsPrimitiveRoot.exists_pow_or_neg_mul_pow_of_isOfFinOrder od (zeta_spec n ℚ (K n)) b
  rw [← Ecast (n:=n)] at eq
  have w := ratioU f g u x
  rw [u2,dbl od h hx] at w
  rcases eq with eq|eq
  · exact ⟨r,eq⟩
  · rw [eq,map_neg,autE,u2,two_mul,Eadd,neg_sq,sq] at w
    exact False.elim (mul_ne_zero (Enz _) (Enz _) (neg_eq_self.mp w))

end FourierDeck
