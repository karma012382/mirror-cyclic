import MirrorCyclic.FourierDeck.Grid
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

variable {f g : Word n} {p r b : ℕ} {z k x y : ZMod n}

def slice (f : Word n) (p : ℕ) (z : ZMod n) : Word n := fun i => f (z+p*i)
theorem project (f : Word n) (p : ℕ) (z k : ZMod n) :
    ft (slice f p z) k =
      ∑ x : ZMod n, if (p : ZMod n)*x=k then ft f x*E (x * -z) else 0 := by
  apply mul_left_cancel₀ n0
  rw [ft,mul_sum]
  simp only [slice,← mul_assoc (n : K n) (↑(f _)),← inv, sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  have e (i : ZMod n) : ft f x*E (x * -(z+(p : ZMod n)*i))*E (k*i) =
      ft f x*E (x * -z)*E (i*(k-(p : ZMod n)*x)) := by
    rw [mul_assoc,mul_assoc (ft f x) (E (x * -z)),← Eadd,← Eadd]
    congr 2;ring
  simp_rw [e,← mul_sum,orth]
  by_cases h : (p : ZMod n)*x=k
  · simp [h,mul_comm]
  simp [h,sub_eq_zero,Ne.symm h]

theorem preimage {p : ℕ} (h : Live (slice f p z) k) :
    ∃ x, Live f x ∧ (p : ZMod n)*x=k := by
  unfold Live at h
  rw [project] at h
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h
  split at hx
  next e => exact ⟨x,left_ne_zero_of_mul hx,e⟩
  exact False.elim (hx rfl)

theorem occurs (p : ℕ) (h : Live f x) : ∃ z, Live (slice f p z) (p*x) := by
  by_contra no
  have zero (z : ZMod n) : ft (slice f p z) (p*x)=0 :=
    Classical.byContradiction fun e => no ⟨z,e⟩
  have eq : (∑ z, ft (slice f p z) (p*x) * E (x*z)) = (n : K n)*ft f x := by
    simp_rw [project,sum_mul]
    rw [sum_comm]
    have term (y : ZMod n) : (∑ z, (if (p : ZMod n)*y=p*x then ft f y*E (y * -z) else 0)*E (x*z)) =
        if y=x then (n : K n)*ft f x else 0 := by
      by_cases e : (p : ZMod n)*y=p*x
      · simp only [ite_eq_left e,mul_assoc,← Eadd,show ∀ z, y * -z + x*z=z*(x-y) by intro;ring,← mul_sum,orth]
        by_cases w : y=x
        · simp [w,mul_comm]
        simp [w,sub_eq_zero,Ne.symm w]
      have ne : y≠x := fun t => e (by rw [t])
      simp [e,ne]
    simp_rw [term]
    simp
  simp_rw [zero,zero_mul,sum_const_zero] at eq
  exact mul_ne_zero n0 h eq.symm

theorem slice_move (pn : p ∣ n) (e : ZMod.castHom pn (ZMod p) z=ZMod.castHom pn (ZMod p) y)
    (v : Live (slice f p z) k) : Live (slice f p y) k := by
  have d : p ∣ (y-z).val := by
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.cast_eq_val,← ZMod.castHom_apply (h:=pn),map_sub,e,sub_self]
  obtain ⟨a,ha⟩ := d
  have eq : y=z+p*a := by
    have u := ZMod.natCast_zmod_val (y-z)
    rw [ha,Nat.cast_mul] at u
    rw [u];abel
  have u : slice f p y=slide (slice f p z) a := by
    funext i
    unfold slice slide
    rw [eq,show z+p*a+p*i=z+p*(i+a) by ring]
  unfold Live
  rw [u,ft_sl]
  exact mul_ne_zero v (Enz _)

theorem slice_same (h : ∀ x, Live f x → (p : ZMod n)*x=k → ft g x=ft f x*E y)
    (null : ∀ x, ¬Live f x → ¬ Live g x) (u : Live (slice f p z) k) :
    Live (slice g p z) k := by
  suffices v : ft (slice g p z) k=ft (slice f p z) k * E y from
    fun e => mul_ne_zero u (Enz y) (v.symm.trans e)
  rw [project,project,sum_mul]
  apply sum_congr rfl
  intro i _
  split
  next e =>
    by_cases hi : Live f i
    · rw [h i hi e,mul_right_comm]
    rw [not_ne_iff.mp hi,not_ne_iff.mp (null _ hi),zero_mul,zero_mul]
  rw [zero_mul]

theorem reflectSlice (h : Live (slice (slide (bar f) b) p z) k) :
    Live (slice f p (-1-b-z)) k := by
  have eq : slice (slide (bar f) b) p z = slide (bar (slice f p (-1-b-z))) (-1) := by
    funext x
    unfold slide slice bar
    apply congrArg f; ring
  unfold Live at h
  rw [eq,ft_sl,reflect] at h
  have u : Live (slice f p (-1-b-z)) (-k) := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  simpa using negLive u

def Color (f : Word n) (p r i : ℕ) : Prop := ∃ k, Live (slice f p i) k ∧ O k=r

theorem label (pn : p ∣ n) [NeZero p] {s : ZMod p} (src : ∃ x, Live f x ∧ L p x=r)
    (h : ∀ z k, Live (slice f p z) k → Live (slice f p (-1-b-z)) k)
    (e : s=ZMod.castHom pn (ZMod p) (-1-(b : ZMod n))) :
    Construction.labelSet p s.val (Color f p r) := by
  constructor
  · obtain ⟨x,l,rfl⟩ := src
    obtain ⟨y,hy⟩ := occurs p l
    let j := ZMod.castHom pn (ZMod p) y
    exact ⟨j.val,j.val_lt,_,slice_move pn (by rw [map_natCast,ZMod.natCast_zmod_val]) hy,rfl⟩
  intro i hi ci
  obtain ⟨k,hk,rfl⟩ := ci
  refine ⟨k,slice_move pn ?_ (h i k hk),rfl⟩
  rw [map_sub,map_natCast,map_natCast,← e,Witness121275.partner]
  rw [show (↑((p+s.val-i)%p) : ZMod p) = ↑(p+s.val-i) by
    rw [← ZMod.val_natCast p,ZMod.natCast_zmod_val],Nat.cast_sub (by omega),Nat.cast_add,
    ZMod.natCast_self,zero_add,ZMod.natCast_zmod_val]

end FourierDeck
