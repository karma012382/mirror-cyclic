import MirrorCyclic.Classification.Parity
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

theorem cyclicThree {T : ZMod n} (test : ∀ k, k*T=0 ↔ v 3 k≤b-1)
    (top : ∀ k, Live f k → v 3 k ≤ b) (z : ZMod n) : f (z+T+T+T) = f z := by
  have eq : slide f (T+T+T)=f := by
    apply ft_ext
    intro k
    rw [ft_sl]
    by_cases h : Live f k
    · have l : k*(T+T+T)=0 := by
        rw [show T+T+T=(↑(3:ℕ) : ZMod n)*T by push_cast;ring,← mul_assoc,test,mulV (by decide : Nat.Prime 3)]
        exact Nat.sub_le_sub_right (top _ h) _
      rw [mul_neg,l,neg_zero,E0,mul_one]
    rw [not_ne_iff.mp h,zero_mul]
  simpa only [slide,add_assoc] using congrFun eq z

theorem primeTest (bf : Binary f) (bg : Binary g) (e : Norm f g) (good : Good f g) :
    ∃ t, ∀ x, f x=g (x+t) := by
  by_cases active : ∃ x, Live f x
  · obtain ⟨k,hk⟩ := active
    obtain ⟨b,top⟩ := peaksOf hk 3
    obtain ⟨t,al⟩ := alignAll e good top
    obtain ⟨z,_,vz⟩ := top.1
    obtain ⟨T,u⟩ := levelTest (n:=n) (by decide : Nat.Prime 3) (b:=b-1) (by have := vbound z 3;omega)
    obtain ⟨a,M,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
    have gr := gramEq eq e good top al u
    have bs : Binary (slide g t) := fun x => bg _
    have turn : Rows T f (slide g t) := by
      refine ⟨bf,bs,cyclicThree u top.2,cyclicThree u (fun j hj => top.2 j (e.rev.live ?_)),?_,?_⟩
      · rw [Live,ft_sl] at hj
        exact left_ne_zero_of_mul hj
      · intro j
        apply Nat.ModEq.eq_of_lt_of_lt _ (bound3 bf T j) (bound3 bs T j)
        exact (coeffWeight bf od eq T j).symm.trans (by rw [gr];exact coeffWeight bs od eq T j)
      intro x y
      exact (coeffCross bf od eq T x y).symm.trans (by rw [gr]; exact coeffCross bs od eq T x y)
    obtain ⟨s,w⟩ := turn.shift
    exact ⟨s+t,fun x => by rw [w,slide,add_assoc]⟩
  have h : f=g := by
    apply ft_ext
    intro x
    have z : ¬ Live f x := fun hx => active ⟨_,hx⟩
    rw [not_ne_iff.mp z,not_ne_iff.mp (mt e.rev.live z)]
  exact ⟨0,fun x => by rw [h,add_zero]⟩

def Bad (f g : Word n) (z : ZMod n) := ¬ Fixed f g z
theorem primeFail (bf : Binary f) (bg : Binary g) (e : Norm f g)
    (bad : ∀ t, ¬∀ x, f x=g (x+t)) :
    ∃ p : ℕ, p.Prime ∧ ∃ z, axis p z ∧ 0<v p z ∧ Bad f g z := by
  by_contra! no
  apply (not_exists.mpr bad) (primeTest bf bg e ?_)
  intro p pp z az
  by_cases l : 0<v p z
  · exact not_not.mp (no p pp z az l)
  have hz : z=0 := by
    apply zeroV
    intro q hq
    by_cases a : q=p
    · subst q;omega
    exact az _ hq a
  subst z
  intro x y r s hx _ hr _ a c
  rw [eq_neg_of_add_eq_zero_right a,eq_neg_of_add_eq_zero_right c,e.inv hx,e.inv hr]

theorem fourFixed (e : Norm f g) (h : Dir 4 f g) (z : ZMod n) : Fixed f g z := by
  intro a b c d ha hb hc hd hab hcd
  have q := h [a,b,-c,-d] (by simp) (by simp;rw [← add_assoc,hab,← hcd];abel)
  have w : ratio f g a*ratio f g b*(ratio f g (-c)*ratio f g (-d))=1 := by
    rw [ratio,ratio,ratio,ratio,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
      div_eq_iff (mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero (negLive hc) (negLive hd))),one_mul]
    simpa [W,mul_assoc] using q.symm
  apply mul_right_cancel₀ (mul_ne_zero (e.nz (negLive hc)) (e.nz (negLive hd)))
  rw [w,mul_mul_mul_comm,e.inv hc,e.inv hd,one_mul]

theorem directed4 (bf : Binary f) (bg : Binary g) (d : Dir 4 f g) :
    ∃ t, ∀ x, f x=g (x+t) := by
  have e : Norm f g := norms fun l h => d l (by omega)
  exact primeTest bf bg e fun _ _ z _ => fourFixed e d z

theorem barBin (bf : Binary f) : Binary (bar f) := fun x => bf (-1-x)

end Classification
