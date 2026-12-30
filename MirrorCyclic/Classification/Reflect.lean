import MirrorCyclic.Classification.HighSlice
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r s : ℕ}
theorem adjustPrime (e : Norm f g) (good : ∀ z, O z ∣ p^i → Fixed f g z)
    (path : ∃ h, O h=p^i ∧ ∀ k, O k ∣ p^i → ∃ z, Live f z ∧ Live f (z+h) ∧ Live f (z+h+k)) :
    ∃ a : ℕ, ∀ x y, Live f x → Live f y → O (x-y) ∣ p^i →
      ratio f g x=ratio f g y * E ((x-y)*(a:ZMod n)) := by
  obtain ⟨h,eh,w⟩ := path
  have d (j : ℕ) : O (h*(j:ZMod n)) ∣ p^i := by
    rw [ord_dvd,mul_right_comm,(ord_dvd ..).mp (dvd_of_eq eh),zero_mul]
  have l : Fixed f g h := good h (dvd_of_eq eh)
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
      apply edgeOf e (good _ (by simpa [mul_add,add_comm] using d (j+1))) hx xk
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



theorem lowFlat (e : Norm f g) (a : Fail f g p i x) :
    ∃ s, Flat f (slide g s) (p^(i-1)) := by
  obtain ⟨k,hk,vk⟩ := a.hit
  obtain ⟨b,B⟩ := peaksOf hk p
  have ja := vk.trans (B.2 k hk)
  obtain ⟨s,t⟩ := adjustPrime e (p:=p) (i:=i-1) (fun z dz =>
    a.low z ((va a.pr).mp dz).1 (by have := ((va a.pr).mp dz).2;have := a.pos;omega))
    (smallWalk a.pr B (by omega) (by have := a.pos;omega))
  refine ⟨s,slideNorm e _,?_⟩
  intro l r hl hr eq
  have dv : O (l-r) ∣ p^(i-1) := drop0.mp (by rw [dropSub,eq,sub_self])
  rw [slideRatio,slideRatio,t l r hl hr dv,mul_assoc,← Eadd,show
    (l-r)*(s:ZMod n)+l* -s=r* -s by ring]

theorem lowEqual (P : Flat f g m) (Q : Pass f h m) (same : ft g 0=ft h 0)
    (l : Live f k) (div : O k ∣ m) : ft f k=ft g k ∧ ft f k=ft h k := by
  have l0 : Live f 0 := by
    by_contra q
    have h : (∑ i, f i)=0 := Nat.cast_injective (R:=K n) (by simpa [Live,ft] using q)
    have z := Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈univ) => Nat.zero_le (f i)) |>.mp h
    apply l
    simp [ft,fun i => z i (mem_univ _)]
  have one : ratio f h 0=1 := by
    have t := Q.tri 0 0 0 l0 l0 l0 (by simp [dropF])
    exact mul_left_cancel₀ (Q.norm.nz l0) (t.trans (mul_one _).symm)
  have e : dropF m k=dropF m 0 := by rw [drop0.mpr div];simp [dropF]
  have g1 : ratio f g k=1 := by rw [P.pair _ _ l l0 e,ratio,same];exact one
  have h1 := (Q.pair _ _ l l0 e).trans one
  exact ⟨((div_eq_one_iff_eq l).mp g1).symm,((div_eq_one_iff_eq l).mp h1).symm⟩

def LowReflection (f : Word n) (m : ℕ) := ∃ s, ∀ k, O k ∣ m → ft f k=ft (slide (bar f) s) k

theorem forcedReflection (e : Exchange f g (bar g)) (a : Fail f g p i x) :
    LowReflection f (p^(i-1)) := by
  obtain ⟨s,P⟩ := lowFlat e.first a
  obtain ⟨t,Q⟩ := lowPass e a
  have eq : ft (slide g s) 0=ft (slide (bar g) t) 0 := by simp [ft_sl,reflect]
  refine ⟨s+t,?_⟩
  intro k d
  have same (w : ZMod n) (dw : O w ∣ p^(i-1)) :
      ft f w=ft (slide g s) w ∧ ft f w=ft (slide (bar g) t) w := by
    by_cases l : Live f w
    · exact lowEqual P Q eq l dw
    rw [not_ne_iff.mp l,not_ne_iff.mp (mt P.norm.rev.live l),not_ne_iff.mp (mt Q.norm.rev.live l)];simp
  have l := (same (-k) (by rw [ord_dvd,neg_mul,(ord_dvd ..).mp d,neg_zero])).1
  rw [(same k d).2,ft_sl,reflect,ft_sl,reflect,l,ft_sl]
  rw [mul_assoc,← Eadd,mul_assoc,mul_assoc,← Eadd,← Eadd]
  congr 2;ring

end Classification
