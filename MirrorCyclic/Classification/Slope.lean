import MirrorCyclic.Classification.Walk
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

def Norm (f g : Word n) := ∀ k, ft f k * ft f (-k) = ft g k * ft g (-k)
theorem Norm.rev (e : Norm f g) : Norm g f := fun k => (e k).symm
theorem Norm.live (e : Norm f g) (hx : Live f x) : Live g x :=
  left_ne_zero_of_mul (show ft g x * ft g (-x) ≠ 0 by rw [← e];exact mul_ne_zero hx (negLive hx))
theorem Norm.nz (e : Norm f g) (hx : Live f x) : ratio f g x ≠ 0 := div_ne_zero (e.live hx) hx
theorem Norm.inv (e : Norm f g) (hx : Live f x) : ratio f g x * ratio f g (-x)=1 := by
  rw [ratio,ratio,div_mul_div_comm,div_eq_iff (mul_ne_zero hx (negLive hx)),one_mul,e]
theorem Norm.pnz (e : Norm f g) (t : ZMod n) (hx : Live f x) : phase f g t x ≠ 0 :=
  div_ne_zero (e.live hx) (den _ hx)
theorem phaseRatio (t x : ZMod n) (f g : Word n) : phase f g t x = ratio f g x / E (x*t) := by
  rw [phase,ratio,div_mul_eq_div_div]
theorem Norm.pinv (e : Norm f g) (t : ZMod n) (hx : Live f x) :
    phase f g t x * phase f g t (-x)=1 := by
  rw [phaseRatio,phaseRatio,div_mul_div_comm,e.inv hx,← Eadd,← add_mul,add_neg_cancel,zero_mul,E0,div_one]
def Fixed (f g : Word n) (s : ZMod n) :=
  ∀ a b c d, Live f a → Live f b → Live f c → Live f d → a+b=s → c+d=s →
    ratio f g a*ratio f g b = ratio f g c*ratio f g d
def Good (f g : Word n) := ∀ p, Nat.Prime p → ∀ s, axis p s → Fixed f g s
def Edge (f g : Word n) (s : ZMod n) (r : K n) :=
  ∀ x, Live f x → Live f (x+s) → ratio f g (x+s)=ratio f g x*r

theorem edgeOf (e : Norm f g) {s : ZMod n} (h : Fixed f g s)
    (l : Live f x) (u : Live f (x+s)) (r : K n) (w : ratio f g (x+s)=ratio f g x*r) :
    Edge f g s r := by
  intro y a b
  have eq := h _ _ _ _ b (negLive a) u (negLive l) (by abel) (by abel)
  rw [w,mul_comm (ratio f g x),mul_assoc r,e.inv l,mul_one] at eq
  apply mul_right_cancel₀ (e.nz (negLive a))
  rw [eq,mul_comm (ratio f g y),mul_assoc r,e.inv a,mul_one]

theorem localAdjust (e : Norm f g) (pp : p.Prime) (good : Good f g)
    (path : ∃ h, O h=p^i ∧ ∀ k, O k ∣ p^i → ∃ z, Live f z ∧ Live f (z+h) ∧ Live f (z+h+k)) :
    ∃ a : ℕ, ∀ x y, Live f x → Live f y → O (x-y) ∣ p^i →
      ratio f g x=ratio f g y * E ((x-y)*(a:ZMod n)) := by
  obtain ⟨h,eh,w⟩ := path
  have d (j : ℕ) : O (h*(j:ZMod n)) ∣ p^i := by
    rw [ord_dvd,mul_right_comm,(ord_dvd ..).mp (dvd_of_eq eh),zero_mul]
  have l : Fixed f g h := good p pp h ((va pp).mp (dvd_of_eq eh)).1
  obtain ⟨z,hz,zh,_⟩ := w _ (d 0)
  let r := ratio f g (z+h)/ratio f g z
  have a := edgeOf e l hz zh r (mul_div_cancel₀ _ (e.nz hz)).symm
  have step (j : ℕ) : Edge f g (h*(j:ZMod n)) (r^j) := by
    induction j with
    | zero => intro x _ _; simp
    | succ j ih =>
      obtain ⟨x,hx,xh,xk⟩ := w _ (d j)
      rw [Nat.cast_succ,mul_add,mul_one,add_comm (h*_)]
      rw [add_assoc] at xk
      apply edgeOf e (good _ pp _ ((va pp).mp (by simpa [mul_add,add_comm] using d (j+1))).1) hx xk
      rw [← add_assoc,ih _ xh (by rwa [add_assoc]),a x hx xh,pow_succ',mul_assoc]
  have dr := (ord_dvd ..).mp (dvd_of_eq eh)
  have root := step (p^i) z hz (by rwa [dr,add_zero])
  rw [dr,add_zero] at root
  have hr : r^(p^i)=1 := mul_left_cancel₀ (e.nz hz) (root.symm.trans (mul_one _).symm)
  have rn : r^n=1 := by
    obtain ⟨m,hm⟩ := dvd_trans (dvd_of_eq eh.symm) (on h)
    change r^(id n)=1
    rw [show id n=p^i*m from hm,pow_mul,hr,one_pow]
  obtain ⟨a,_,ha⟩ := (zeta_spec n ℚ (K n)).eq_pow_of_pow_eq_one rn
  rw [← Ecast (n:=n)] at ha
  have dh : O (a:ZMod n) ∣ O h := by
    rw [eh,ord_dvd,← Eone,Ep,ha,hr]
  obtain ⟨t,ht⟩ := span dh
  refine ⟨t.val,fun x y hx hy d => ?_⟩
  obtain ⟨k,hk⟩ := span (x:=h) (d.trans (dvd_of_eq eh.symm))
  have sk := step k.val
  rw [ZMod.natCast_zmod_val,← hk,← ha,← Ep,ht,ZMod.natCast_zmod_val,mul_right_comm,← hk] at sk
  simpa using sk y hy (by simpa using hx)

end Classification
