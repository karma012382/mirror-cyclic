import MirrorCyclic.Construction.Result
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FourierDeck
open Finset IsCyclotomicExtension DeckFiber Witness2880
variable {n : ℕ} [NeZero n]

attribute [local instance 2000] CyclotomicField.algebra
abbrev K (n : ℕ) := CyclotomicField n ℚ
abbrev Word (n : ℕ) := ZMod n → ℕ
def E (x : ZMod n) : K n := zeta n ℚ (K n) ^ x.val
@[simp] theorem E0 : E (0 : ZMod n) = 1 := by simp [E]
theorem Ecast (i : ℕ) : E (i : ZMod n) = zeta n ℚ (K n) ^ i := by
  unfold E
  rw [ZMod.val_natCast, show i%n = i%orderOf (zeta n ℚ (K n)) by exact congrArg (i%·) (zeta_spec n ℚ (K n)).eq_orderOf, pow_mod_orderOf]
theorem Eadd (x y : ZMod n) : E (x+y)=E x*E y := by
  have eq : E ((↑(x.val+y.val)) : ZMod n)=E x*E y := by rw [Ecast,pow_add]; rfl
  simpa using eq
theorem Einj : Function.Injective (E (n:=n)) := fun x y h =>
  ZMod.val_injective n ((zeta_spec n ℚ (K n)).pow_inj x.val_lt y.val_lt h)
@[simp] theorem Eone {x : ZMod n} : E x = 1 ↔ x = 0 := ⟨fun h => Einj (h.trans E0.symm),by rintro rfl; exact E0⟩
theorem Enz (x : ZMod n) : E x ≠ 0 := by
  intro h
  have e := Eadd x (-x)
  simp [h] at e

def ft (f : Word n) (k : ZMod n) : K n := ∑ x, (f x : K n)*E (k*x)
theorem n0 : (n : K n) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
theorem orth (x : ZMod n) : (∑ k, E (k*x)) = if x=0 then (n : K n) else 0 := by
  split
  next h => simp [h,ZMod.card]
  next h =>
    have e := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun k => E (k*x))
    simp only [Equiv.coe_addRight,add_mul,one_mul,Eadd,← sum_mul] at e
    exact (mul_eq_zero.mp (show (∑ k, E (k*x)) * (E x-1) = 0 by rw [mul_sub,mul_one,e,sub_self])).resolve_right
      (sub_ne_zero.mpr (mt Eone.mp h))

theorem inv (f : Word n) (x : ZMod n) :
    (∑ k, ft f k * E (k * -x)) = n * (f x : K n) := by
  simp only [ft,sum_mul,mul_assoc,← Eadd,← mul_add]
  rw [sum_comm]
  simp only [← mul_sum,orth,← sub_eq_add_neg,sub_eq_zero]
  simp [mul_ite,mul_comm]

theorem shift (f : Word n) (k t : ZMod n) :
    (∑ x, (f (t+x) : K n)*E (k*x)) = ft f k * E (k * -t) := by
  unfold ft
  rw [← Equiv.sum_comp (Equiv.addLeft t) (fun x => (f x : K n)*E (k*x)),sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [Equiv.coe_addLeft,mul_assoc,← Eadd,← mul_add,add_right_comm t i,add_neg_cancel,zero_add]

theorem move {f g : Word n} {t : ZMod n} (h : ∀ k, ft g k = ft f k * E (k*t)) :
    ∀ x, f x = g (x+t) := by
  intro x
  apply Nat.cast_injective (R:=K n)
  apply mul_left_cancel₀ n0
  rw [← inv,← inv]
  apply sum_congr rfl
  intro k _
  rw [h,mul_assoc,← Eadd,← mul_add,show t + -(x+t) = -x by abel]

def bar (f : Word n) : Word n := fun i => f (-1-i)
theorem reflect (f : Word n) (k : ZMod n) : ft (bar f) k = ft f (-k)*E (-k) := by
  unfold ft bar
  rw [← (Equiv.subLeft (-1 : ZMod n)).sum_comp (fun x => (f x : K n)*E (-k*x)),sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [Equiv.subLeft_apply,mul_assoc,← Eadd]
  rw [show -k*(-1-i) + -k = k*i by ring]

def raw (f : ℕ → ℕ) : Word n := fun x => f x.val
theorem raw_nat {f : ℕ → ℕ} (h : Construction.Per n f) (i : ℕ) : raw (n:=n) f i = f i := by
  rw [raw,ZMod.val_natCast,h]
theorem raw_bar {f : ℕ → ℕ} (h : Construction.Per n f) : raw (n:=n) (Construction.flip n f)=bar (raw f) := by
  funext i
  have a : ((Construction.rev n i.val : ℕ) : ZMod n) = -1-i := by
    rw [eq_sub_iff_add_eq,eq_neg_iff_add_eq_zero]
    have he : Construction.rev n i.val + i.val + 1 = n := by
      unfold Construction.rev
      rw [Nat.mod_eq_of_lt i.val_lt]
      have := i.val_lt
      omega
    have t := congrArg (Nat.cast : ℕ → ZMod n) he
    simp at t
    exact t
  rw [bar,← a,raw_nat h]
  rfl

theorem tot_range (r : ℕ) (f : ℕ → ℕ) : tot r f = ∑ i ∈ range r, f i := by
  induction r with
  | zero => simp [tot]
  | succ r ih => rw [tot,ih,sum_range_succ,add_comm]
theorem range_mod (f : ℕ → ℕ) : tot n f = ∑ i : ZMod n, f i.val := by
  rw [tot_range]
  exact sum_bij' (fun i _ => (i : ZMod n)) (fun i _ => i.val) (by simp)
    (fun i _ => mem_range.mpr i.val_lt) (fun i hi => by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)])
    (fun i _ => ZMod.natCast_zmod_val i) (fun i hi => by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)])

def card (f : Word n) (P : List (ZMod n)) : K n :=
  ∑ i, (P.map fun x => (f (i+x) : K n)).prod
theorem met_card {f : ℕ → ℕ} (h : Construction.Per n f) (P : List (ZMod n)) :
    (Construction.met n f (P.map ZMod.val) : K n) = card (raw f) P := by
  unfold Construction.met moment card
  rw [range_mod,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  induction P with
  | nil => simp [DeckFiber.prod]
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,DeckFiber.prod,Nat.cast_mul,ih]
    rw [← raw_nat h (i.val+a.val),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

end FourierDeck
