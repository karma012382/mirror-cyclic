import MirrorCyclic.FourierDeck.Orbit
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

abbrev O (x : ZMod n) := addOrderOf x
theorem ord_dvd (x : ZMod n) (a : ℕ) : O x ∣ a ↔ x * a = 0 := by
  rw [O,addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,mul_comm]
theorem on (x : ZMod n) : O x ∣ n := by rw [ord_dvd,ZMod.natCast_self,mul_zero]
theorem op (x : ZMod n) : 0<O x := Nat.pos_of_dvd_of_pos (on x) (NeZero.pos n)
theorem modOrd (x : ZMod n) {a b : ℕ} : x*a=x*b ↔ a ≡ b [MOD O x] := by
  rw [mul_comm,mul_comm x,← nsmul_eq_mul,← nsmul_eq_mul,nsmul_eq_nsmul_iff_modEq]

theorem generator {m : ℕ} (d : m ∣ n) : O ((n/m : ℕ) : ZMod n) = m := by
  have w (b : ℕ) : O ((n/m : ℕ) : ZMod n) ∣ b ↔ m ∣ b := by
    rw [ord_dvd,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    conv => lhs; lhs; rw [← Nat.div_mul_cancel d]
    exact Nat.mul_dvd_mul_iff_left (Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) d)
      (Nat.pos_of_dvd_of_pos d (NeZero.pos _)))
  exact Nat.dvd_antisymm ((w _).mpr (dvd_refl _)) ((w _).mp (dvd_refl _))

theorem span {x y : ZMod n} (h : O y ∣ O x) : ∃ t : ZMod n, y=x*t := by
  obtain ⟨d,hd,u,hu,rfl⟩ := ZMod.eq_unit_mul_divisor x
  have z : O (u*(d : ZMod n)) ∣ n/d := by
    rw [ord_dvd,mul_assoc,← Nat.cast_mul,Nat.mul_div_cancel' hd,ZMod.natCast_self,mul_zero]
  have w := (ord_dvd y _).mp (dvd_trans h z)
  have p : 0<n/d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos _))
  rw [← ZMod.natCast_zmod_val y,← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at w
  have v : d ∣ y.val := Nat.dvd_of_mul_dvd_mul_right p (by rwa [Nat.mul_div_cancel' hd])
  obtain ⟨b,hb⟩ := v
  obtain ⟨u,rfl⟩ := hu
  refine ⟨↑u⁻¹ * b,?_⟩
  calc
    y = (d : ZMod n)*b := by rw [← Nat.cast_mul,← hb,ZMod.natCast_zmod_val]
    _ = _ := by rw [mul_mul_mul_comm (u : ZMod n),Units.mul_inv,one_mul]

abbrev Slope (n : ℕ) := ZMod n → ℕ
def val (t : Slope n) (x : ZMod n) := x * (t x : ZMod n)
def Chart (f g : Word n) (t : Slope n) := ∀ x, Live f x → ∀ u : ZMod n, IsUnit u →
  ft g (u*x)=ft f (u*x)*E (u*x * (t x : ZMod n))

theorem charts {f g : Word n} (od : Odd n) (h : Dir 3 f g) : ∃ t, Chart f g t := by
  have ex (x : ZMod n) : ∃ b : ℕ, Live f x → ∀ u : ZMod n, IsUnit u →
      ft g (u*x)=ft f (u*x)*E (u*x*(b : ZMod n)) := by
    by_cases hx : Live f x
    · obtain ⟨y,hy⟩ := ratioRoot od h hx
      have r (u : ZMod n) (hu : IsUnit u) : ratio f g (u*x)=E (u*y) := by
        obtain ⟨u,rfl⟩ := hu
        rw [← ratioU,hy,autE]
      obtain ⟨u,a,b⟩ := twoUnits od (O x)
      have z : O y ∣ O x := by
        have e := r (O x+u) b
        rw [add_mul,mul_comm (↑(O x)) x,(ord_dvd x _).mp (dvd_refl _),zero_add,r u a] at e
        have j := Einj e
        rw [eq_comm,add_mul,add_eq_right,mul_comm] at j
        exact (ord_dvd _ _).mpr j
      obtain ⟨s,rfl⟩ := span z
      refine ⟨s.val,fun _ u hu => ?_⟩
      have e := r u hu
      rw [ratio,div_eq_iff (liveU hx hu),← mul_assoc,mul_comm (E _)] at e
      rwa [ZMod.natCast_zmod_val]
    exact ⟨0,fun h => False.elim (hx h)⟩
  choose t ht using ex
  exact ⟨t,ht⟩

variable {f g : Word n} {t s : Slope n}
theorem Chart.point (h : Chart f g t) {x : ZMod n} (hx : Live f x) :
    ft g x=ft f x*E (val t x) := by simpa [val] using h x hx 1 isUnit_one
theorem Chart.mul (h : Chart f g t) {x u : ZMod n} (hx : Live f x) (hu : IsUnit u) :
    val t (u*x) = u*x*t x := Einj (mul_left_cancel₀ (show ft f (u*x)≠0 from liveU hx hu)
      ((h.point (liveU hx hu)).symm.trans (h x hx u hu)))
theorem Chart.neg (h : Chart f g t) {x : ZMod n} (hx : Live f x) : val t (-x) = -val t x := by
  simpa [val] using h.mul hx (isUnit_one (M:=ZMod n)).neg

def ok (f : Word n) (l : List (ZMod n)) := ∀ x ∈ l, Live f x
def wt (t : Slope n) (l : List (ZMod n)) := (l.map (val t)).sum
theorem Chart.packet (h : Chart f g t) {l : List (ZMod n)} (a : ok f l) :
    W f l ≠ 0 ∧ W g l=W f l * E (wt t l) := by
  induction l with
  | nil => simp [W,wt]
  | cons x l ih =>
    have hx := a x (by simp)
    have b := ih (fun i hi => a i (List.mem_cons_of_mem _ hi))
    rw [Wcons,Wcons,h.point hx,b.2,show wt t (x::l)=val t x+wt t l by simp [wt],Eadd]
    exact ⟨mul_ne_zero hx b.1,mul_mul_mul_comm ..⟩

theorem Chart.fix (h : Chart f g t) {l : List (ZMod n)} (a : ok f l) (e : W f l=W g l) : wt t l=0 := by
  have b := h.packet a
  exact Eone.mp (mul_left_cancel₀ b.1 ((e.trans b.2).symm.trans (mul_one _).symm))

def Agree (f : Word n) (t s : Slope n) := ∀ l r, ok f l → ok f r → l.length + r.length ≤ 7 →
  l.sum=r.sum → wt t l=wt t r ∨ wt s l=wt s r
theorem Agree.symm (h : Agree f t s) : Agree f s t := fun l r a b k q => (h l r a b k q).symm

theorem agree (d : Data f g) (a : Chart f g t) (b : Chart f (bar g) s) : Agree f t s := by
  intro l r hl hr len eq
  let neg := fun x : ZMod n => -x
  have v : ok f (l++r.map neg) := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hl _ h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact negLive (hr y hy)
  have z (r : List (ZMod n)) : (r.map neg).sum = -r.sum := by
    induction r with
    | nil => simp
    | cons x l ih => simp [neg] at ih ⊢; rw [ih]; abel
  have w {u : Slope n} {j : Word n} (c : Chart f j u) (r : List (ZMod n)) (hr : ok f r) :
      wt u (r.map neg)= -wt u r := by
    induction r with
    | nil => simp [wt]
    | cons x l ih =>
      have q := ih (fun i hi => hr i (List.mem_cons_of_mem _ hi))
      simp only [wt,List.map_cons,List.sum_cons] at q ⊢
      rw [show neg x= -x by rfl,c.neg (hr _ (by simp)),q]; abel
  have step {u : Slope n} {j : Word n} (c : Chart f j u) (e : W f (l++r.map neg)=W j (l++r.map neg)) :
      wt u l=wt u r := by
    have m := c.fix v e
    rw [show wt u (l++r.map neg)=wt u l+wt u (r.map neg) by simp [wt],w c r hr,← sub_eq_add_neg,sub_eq_zero] at m
    exact m
  exact (split d (l:=l++r.map neg) (by simpa) (by rw [List.sum_append,z,eq,add_neg_cancel])).imp (step a) (step b)

end FourierDeck
