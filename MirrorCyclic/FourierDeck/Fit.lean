import MirrorCyclic.FourierDeck.Allocate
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

variable {M h a : ℕ} {f g : Word n} {k x y : ZMod n}
def Fits (f g : Word n) (h : ℕ) := ∃ t : ZMod n, ∀ k, O k ∣ h → ft g k = ft f k * E (k*t)

theorem pushFT [NeZero M] (d : M ∣ n) (f : Word n) (hk : O k ∣ M) :
    ft f k=∑ i : ZMod M, (push d f i : K n)*E (k*(i.val:ZMod n)) := by
  unfold ft push
  simp only [Nat.cast_sum,sum_mul,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq]
  simp only [mem_univ,↓reduceIte]
  have e : (quotientMap d x).val ≡ x.val [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    exact (show quotientMap d x = (x.val : ZMod M) by
      conv => lhs;arg 2; rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast])
  rw [(modOrd k).mpr (e.of_dvd hk),ZMod.natCast_zmod_val]

theorem fitsOdd [NeZero M] (d : M ∣ n) (t : ZMod M) (e : ∀ i, push d f i = push d g (i+t)) :
    Fits f g M := by
  let s := (t.val : ZMod n)
  have u : quotientMap d s=t := by rw [show s=(t.val : ZMod n) from rfl,map_natCast,ZMod.natCast_zmod_val]
  have v : push d f = push d (slide g s) := by
    funext i
    rw [e]
    unfold push slide
    rw [← Equiv.sum_comp (Equiv.addRight s) (fun x => if quotientMap d x=i+t then g x else 0)]
    simp only [Equiv.coe_addRight,map_add,u,add_left_inj]
  refine ⟨s,fun k hk => ?_⟩
  have a : ft f k=ft (slide g s) k := by rw [pushFT d _ hk,pushFT d (slide g s) hk,v]
  rw [a,ft_sl,mul_assoc,← Eadd,← mul_add,neg_add_cancel,mul_zero,E0,mul_one]

theorem noFit (b : ∀ t, ¬∀ x, f x=g (x+t)) : ¬ Fits f g n := by
  rintro ⟨t,e⟩
  exact b t (move fun k => e k (on k))

theorem firstBreak (u : Fits f g M) (b : ¬Fits f g (2^a*M)) :
    ∃ i<a, Fits f g (2^i*M) ∧ ¬Fits f g (2^(i+1)*M) := by
  induction a with
  | zero => simp [u] at b
  | succ j ih =>
    by_cases l : Fits f g (2^j*M)
    · exact ⟨j,by omega,l,b⟩
    obtain ⟨i,hi,p,q⟩ := ih l
    exact ⟨i,by omega,p,q⟩

def Upper (f : Word n) (h : ℕ) (k : ZMod n) := Live f k ∧ O k ∣ 2*h ∧ ¬O k ∣ h
theorem Upper.sign (u : Upper f h k) : E (k*(h:ZMod n))= -1 := by
  have v := (ord_dvd ..).mp u.2.1
  have s : E (k*(h : ZMod n)) * E (k*(h : ZMod n))=1 := by
    rw [two_mul,Nat.cast_add] at v
    rw [← Eadd,← mul_add,v,E0]
  have l : E (k*(h : ZMod n)) ≠ 1 := fun e => u.2.2 ((ord_dvd ..).mpr (Eone.mp e))
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr l)
  rw [mul_zero]
  linear_combination s

theorem Upper.lower (u : Upper f h x) (v : Upper f h y) : O (x-y) ∣ h := by
  rw [ord_dvd,sub_mul,sub_eq_zero]
  exact Einj (u.sign.trans v.sign.symm)

end FourierDeck
