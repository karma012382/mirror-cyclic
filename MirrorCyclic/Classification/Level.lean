import MirrorCyclic.FourierDeck.Eight
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

def v (p : ℕ) (x : ZMod n) := (O x).factorization p
def axis (p : ℕ) (x : ZMod n) := ∀ q : ℕ, q.Prime → q ≠ p → v q x = 0
theorem vd (pp : p.Prime) : p^i ∣ O x ↔ i ≤ v p x := pp.pow_dvd_iff_le_factorization (op _).ne'
theorem vord : O x ∣ O y ↔ ∀ p : ℕ, p.Prime → v p x ≤ v p y :=
  (Nat.factorization_prime_le_iff_dvd (op _).ne' (op _).ne').symm
theorem vsame (h : ∀ p : ℕ, p.Prime → v p x = v p y) : O x = O y :=
  Nat.dvd_antisymm (vord.mpr fun p hp => (h p hp).le) (vord.mpr fun p hp => (h p hp).ge)
theorem vbound (x : ZMod n) (p : ℕ) : v p x ≤ n.factorization p :=
  (Nat.factorization_le_iff_dvd (op x).ne' (NeZero.ne n)).mpr (on x) p
@[simp] theorem vzero (p : ℕ) : v p (0 : ZMod n)=0 := by simp [v,O]
@[simp] theorem vneg (p : ℕ) (x : ZMod n) : v p (-x)=v p x := by simp [v,O]
theorem vmul (p : ℕ) (x y : ZMod n) : v p (x*y) ≤ v p x := by
  have e : O (x*y) ∣ O x := by rw [ord_dvd,mul_right_comm,(ord_dvd ..).mp (dvd_refl _),zero_mul]
  exact (Nat.factorization_le_iff_dvd (op _).ne' (op _).ne').mpr e p
theorem vadd (p : ℕ) (x y : ZMod n) : v p (x+y) ≤ max (v p x) (v p y) := by
  have e : O (x+y) ∣ (O x).lcm (O y) := by
    rw [ord_dvd,add_mul,(ord_dvd ..).mp (Nat.dvd_lcm_left ..),(ord_dvd ..).mp (Nat.dvd_lcm_right ..),add_zero]
  have h := (Nat.factorization_le_iff_dvd (op _).ne' (Nat.lcm_pos (op x) (op y)).ne').mpr e p
  rw [Nat.factorization_lcm (op x).ne' (op y).ne', Finsupp.sup_apply] at h
  exact h
theorem vsub (p : ℕ) (x y : ZMod n) : v p (x-y) ≤ max (v p x) (v p y) := by
  simpa [sub_eq_add_neg] using vadd p x (-y)
theorem vleft (h : v p y < v p x) : v p (x+y)=v p x := by
  have t := vsub p (x+y) y
  rw [add_sub_cancel_right] at t
  have := vadd p x y
  omega
theorem vright (h : v p x < v p y) : v p (x+y)=v p y := by rw [add_comm,vleft h]
theorem vstill (h : v p y = 0) : v p (x+y)=v p x := by
  have t := vsub p (x+y) y
  rw [add_sub_cancel_right] at t
  have := vadd p x y
  omega
theorem vdiff (h : v p (x-y)=0) : v p x=v p y := by
  simpa using vstill (x:=y) h
theorem vnat (p a : ℕ) (ha : a≠0) (x : ZMod n) :
    v p (x*(a:ZMod n)) = v p x - a.factorization p := by
  rw [v,mul_comm, O,← nsmul_eq_mul,addOrderOf_nsmul,Nat.factorization_div (Nat.gcd_dvd_left ..),
    Nat.factorization_gcd (op _).ne' ha,Finsupp.tsub_apply,Finsupp.inf_apply]
  unfold v O
  omega

theorem mulV (pp : p.Prime) (x : ZMod n) : v p (x*(p:ZMod n)) = v p x - 1 := by rw [vnat _ _ pp.ne_zero,pp.factorization_self]
theorem va (pp : p.Prime) : O x ∣ p^i ↔ axis p x ∧ v p x ≤ i := by
  rw [← Nat.factorization_prime_le_iff_dvd (op x).ne' (pow_ne_zero _ pp.ne_zero),pp.factorization_pow]
  constructor
  · intro h
    refine ⟨fun q hq ne => ?_,?_⟩
    · simpa [v,Finsupp.single_apply,Ne.symm ne] using h q hq
    simpa [v] using h p pp
  rintro ⟨a,l⟩ q hq
  change v q x ≤ _
  by_cases e : q=p
  · subst q; simpa
  rw [a q hq e]; exact Nat.zero_le _
theorem axis.neg (a : axis p x) : axis p (-x) := fun q hq ne => by rw [vneg,a q hq ne]
theorem axis.mul (a : axis p x) (y : ZMod n) : axis p (x*y) :=
  fun q hq ne => Nat.eq_zero_of_le_zero ((vmul q _ _).trans (a q hq ne).le)
theorem axis.add (a : axis p x) (b : axis p y) : axis p (x+y) := by
  intro q hq ne
  have h := vadd q x y
  rw [a q hq ne,b q hq ne] at h
  exact Nat.eq_zero_of_le_zero h
theorem axis.sub (a : axis p x) (b : axis p y) : axis p (x-y) := by rw [sub_eq_add_neg];exact a.add b.neg

theorem unitSame (eq : O x=O y) : ∃ u : (ZMod n)ˣ, u.val*x=y := by
  have pick (k : ZMod n) : ∃ u : (ZMod n)ˣ, k=u.val*(↑(n/O k):ZMod n) := by
    obtain ⟨d,hd,u,⟨u,rfl⟩,rfl⟩ := ZMod.eq_unit_mul_divisor k
    have h : O (u.val*(d:ZMod n))=n/d := by
      have e (j : ℕ) : O (u.val*(d:ZMod n)) ∣ j ↔ n/d ∣ j := by
        rw [ord_dvd,mul_assoc,Units.mul_right_eq_zero,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
        conv => lhs; lhs; rw [← Nat.mul_div_cancel' hd]
        exact Nat.mul_dvd_mul_iff_left (Nat.pos_of_dvd_of_pos hd (NeZero.pos _))
      exact Nat.dvd_antisymm ((e _).mpr (dvd_refl _)) ((e _).mp (dvd_refl _))
    exact ⟨u,by rw [h,Nat.div_div_self hd (NeZero.ne _)]⟩
  obtain ⟨u,a⟩ := pick x
  obtain ⟨w,b⟩ := pick y
  rw [eq] at a
  refine ⟨w*u⁻¹,?_⟩
  rw [a,Units.val_mul,mul_assoc,← mul_assoc u⁻¹.val,Units.inv_mul,one_mul,← b]

theorem shell (hx : Live f x) (e : O x=O y) : Live f y := by
  obtain ⟨u,rfl⟩ := unitSame e
  exact liveU hx u.isUnit
theorem shiftShell (hx : Live f x) (a : axis p y) (h : v p (x+y)=v p x) : Live f (x+y) := by
  apply shell hx
  apply vsame
  intro q hq
  by_cases e : q=p
  · subst q; exact h.symm
  exact (vstill (a q hq e)).symm

end Classification
