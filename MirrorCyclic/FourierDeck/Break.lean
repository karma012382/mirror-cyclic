import MirrorCyclic.FourierDeck.Fit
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

variable {h : ℕ} {f g : Word n} {k x y t : ZMod n}
def phase (f g : Word n) (t x : ZMod n) := ft g x / (ft f x*E (x*t))

theorem den (t : ZMod n) (v : Live f x) : ft f x * E (x*t) ≠ 0 := mul_ne_zero v (Enz _)

theorem phaseNeg (d : Dir 3 f g) (t : ZMod n) (v : Live f x) :
    phase f g t x * phase f g t (-x)=1 := by
  rw [phase,phase,div_mul_div_comm,div_eq_iff (mul_ne_zero (den t v) (den t (negLive v))),
    one_mul,mul_mul_mul_comm (ft f x),← Eadd,← add_mul,add_neg_cancel,zero_mul,E0,mul_one,norms d]

theorem phaseJoin (d : Dir 3 f g) (t : ZMod n) (v : Live f x) (w : Live f y)
    (z : Live f (x-y)) (e : ft g (x-y)=ft f (x-y)*E ((x-y)*t)) :
    phase f g t x = phase f g t y := by
  have q : ft f y * (ft f (x-y)*ft f (-x))=ft g y * (ft g (x-y)*ft g (-x)) := by
    simpa [W] using d [y,x-y,-x] (by simp) (by simp;abel)
  rw [e] at q
  have h : ft f y * ft f (-x) = ft g y * E ((x-y)*t)*ft g (-x) := by
    apply mul_left_cancel₀ z
    convert q using 1 <;> ring
  rw [phase,phase,div_eq_div_iff (den t v) (den t w)]
  apply mul_right_cancel₀ (negLive v)
  calc
    _ = ft g x*(ft f y*ft f (-x))*E (y*t) := by ring
    _ = ft g y*(ft g x*ft g (-x))*(E ((x-y)*t)*E (y*t)) := by rw [h];ring
    _ = _ := by rw [← norms d,← Eadd,← add_mul,sub_add_cancel];ring

structure Break (f g : Word n) (h : ℕ) : Prop where
  fit : Fits f g h
  fail : ¬Fits f g (2*h)
  clash : ∃ t, (∀ k, O k ∣ h → ft g k=ft f k * E (k*t)) ∧
    (∃ x, Upper f h x ∧ phase f g t x≠1) ∧ (∃ y, Upper f h y ∧ phase f g t y≠ -1) ∧
    (∃ x y, Upper f h x ∧ Upper f h y ∧ phase f g t x≠phase f g t y ∧ O (x-y) ∣ h ∧ ¬Live f (x-y))

theorem breaks (d : Dir 3 f g) (u : Fits f g h) (v : ¬Fits f g (2*h)) : Break f g h := by
  refine ⟨u,v,?_⟩
  obtain ⟨t,r⟩ := u
  have ex (s : ZMod n) (l : ∀ k, O k ∣ h → ft g k=ft f k * E (k*s)) :
      ∃ k, Upper f h k ∧ ft g k≠ft f k * E (k*s) := by
    by_contra! a
    apply v
    refine ⟨s,fun k hk => ?_⟩
    by_cases z : O k ∣ h
    · exact l k z
    by_cases w : Live f k
    · exact a k ⟨w,hk,z⟩
    simp [not_ne_iff.mp w,not_ne_iff.mp (mt (liveEq d k).mpr w)]
  obtain ⟨x,hx,nx⟩ := ex t r
  obtain ⟨y,hy,ny⟩ := ex (t+h) (fun k e => by rw [mul_add,(ord_dvd ..).mp e,add_zero,r k e])
  have a : phase f g t x≠1 := by rw [phase,Ne,div_eq_iff (den t hx.1),one_mul];exact nx
  have b : phase f g t y≠ -1 := by
    rw [phase,Ne,div_eq_iff (den t hy.1),neg_one_mul]
    rw [mul_add,Eadd,hy.sign,mul_neg_one,mul_neg] at ny
    exact ny
  refine ⟨t,r,⟨x,hx,a⟩,⟨y,hy,b⟩,?_⟩
  have z : ∃ k, Upper f h k ∧ phase f g t x≠phase f g t k := by
    by_contra! e
    have w : Upper f h (-x) := by simpa [Upper,O,negLive hx.1] using And.intro (negLive hx.1) hx.2
    have c := phaseNeg d t hx.1
    rw [← e _ w] at c
    have i : (phase f g t x-1)*(phase f g t x- -1)=0 := by linear_combination c
    exact b ((e _ hy).symm.trans (sub_eq_zero.mp ((mul_eq_zero.mp i).resolve_left (sub_ne_zero.mpr a))))
  obtain ⟨k,hk,ne⟩ := z
  exact ⟨x,k,hx,hk,ne,hx.lower hk,fun j => ne (phaseJoin d t hx.1 hk.1 j (r _ (hx.lower hk)))⟩

end FourierDeck
