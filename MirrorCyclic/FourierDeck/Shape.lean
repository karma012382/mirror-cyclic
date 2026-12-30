import MirrorCyclic.FourierDeck.Spare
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

open Construction (OP Orders)
variable {p q a b c d A B C D : ℕ}
theorem folded (x : ZMod n) (p m : ℕ) : O ((p : ZMod n)*x) ∣ m ↔ O x ∣ p*m := by
  rw [ord_dvd,ord_dvd,Nat.cast_mul,mul_comm (p : ZMod n) x,mul_assoc]

theorem foldD (x : ZMod n) (pp : p.Prime) :
    O x = O ((p : ZMod n)*x) ∨ O x=p*O ((p : ZMod n)*x) := by
  have e := addOrderOf_nsmul (n:=p) x
  rw [nsmul_eq_mul] at e
  change O ((p : ZMod n)*x) = O x / (O x).gcd p at e
  rcases pp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right (O x) p) with d|d
  · left; rw [e,d,Nat.div_one]
  right
  have l := Nat.mul_div_cancel' (Nat.gcd_dvd_left (O x) p)
  rw [d] at l
  rw [e,d,l]

theorem foldP (x : ZMod n) (pp : p.Prime) :
    p ∣ O ((p : ZMod n)*x) ↔ p^2 ∣ O x := by
  by_cases h : p ∣ O x
  · rw [O,← nsmul_eq_mul,addOrderOf_nsmul,Nat.gcd_eq_right_iff_dvd.mpr h,
      Nat.dvd_div_iff_mul_dvd h,pow_two]
  have w : O ((p : ZMod n)*x) ∣ O x := (folded _ _ _).mpr (dvd_mul_left ..)
  exact ⟨fun d => False.elim (h (dvd_trans d w)),fun d => False.elim (h (dvd_trans (dvd_pow_self _ (by decide)) d))⟩

theorem foldQ (x : ZMod n) (qq : q.Prime) (co : Nat.Coprime p q) :
    q ∣ O ((p : ZMod n)*x) ↔ q ∣ O x := by
  exact ⟨fun d => dvd_trans d ((folded _ _ _).mpr (dvd_mul_left ..)),
    fun d => co.symm.dvd_of_dvd_mul_left (dvd_trans d ((folded _ _ _).mp (dvd_refl _)))⟩

structure Shape (n p q A B C D : ℕ) : Prop where
  pp : OP p
  qq : OP q
  x : OP A
  y : OP B
  z : OP C
  w : OP D
  ab : A≠B
  cd : C≠D
  co : Nat.Coprime (p*A*B) (q*C*D)
  size : n=p^2*q*(A*B*(C*D))

theorem shape (o : Orders n a b c d p q 2 1) (neg : ¬PosOdd n) :
    ∃ A B C D, Shape n p q A B C D ∧
      a=p^2*A ∧ b=p^2*B ∧ (c=q*C ∨ c=p*(q*C)) ∧ (d=q*D ∨ d=p*(q*D)) := by
  obtain ⟨A,B,C,D,h⟩ := peaks o
  have all := h.reserve o (common o)
  have dvd := dvd_trans (Nat.mul_dvd_mul (Nat.dvd_lcm_left (p^2*q^1) (a.gcd c)) (dvd_refl _)) all
  rw [pow_one] at dvd
  obtain ⟨l,e⟩ := dvd
  have eq : l=1 := by
    have r := Construction.oddFactor o.odd (show l ∣ n from ⟨_,e.trans (mul_comm ..)⟩)
    by_contra ne
    exact neg ⟨p,A,B,q,C,D,p*l,o.pn,h.x,h.y,o.qn,h.z,h.w,h.ab,h.cd,h.co,
      (show 7≤3*3 by decide).trans (Nat.mul_le_mul o.pn.ge (by omega)),
      e.trans (by rw [sq]; ac_rfl)⟩
  rw [eq,mul_one] at e
  have co := h.co
  rw [mul_assoc p,mul_assoc q] at co
  have cross := co.coprime_mul_left.coprime_mul_left_right
  have ap := (prime h.x).pos
  have bp := (prime h.y).pos
  have cp := (prime h.z).pos
  have dp := (prime h.w).pos
  have g (x k z : ℕ) (px : 0 < k) (xn : x ∣ n) (kd : k ∣ n/x) (m : n=z*k) : x ∣ z := by
    have j := (Nat.dvd_div_iff_mul_dvd xn).mp kd
    rw [m] at j
    exact Nat.dvd_of_mul_dvd_mul_right px j
  have left (x r : ℕ) (lo : r*p^2 ∣ x) (hi : x ∣ p^2*q*r) (nx : ¬ q^1 ∣ x) :
      x=p^2*r := by
    rw [mul_right_comm] at hi
    rw [pow_one] at nx
    rw [mul_comm] at lo
    exact Nat.dvd_antisymm (((prime o.qn).coprime_iff_not_dvd.mpr nx).symm.dvd_of_dvd_mul_right hi) lo
  have right (x r : ℕ) (pr : 0<r) (lo : r*q^1 ∣ x) (hi : x ∣ p^2*q*r) (nx : ¬p^2 ∣ x) :
      x=q*r ∨ x=p*(q*r) := by
    rw [pow_one,mul_comm] at lo
    obtain ⟨s,rfl⟩ := lo
    rw [mul_assoc (p^2),mul_comm (p^2)] at hi
    have hp := Nat.mul_pos (prime o.qn).pos pr
    have sd := Nat.dvd_of_mul_dvd_mul_left hp hi
    rcases (Nat.dvd_prime_pow (prime o.pn)).mp sd with ⟨k,le,rfl⟩
    rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl
    · simp
    · exact .inr (by rw [pow_one,mul_comm])
    exact False.elim (nx (dvd_mul_left ..))
  have ab := h.x.disjoint h.y h.ab
  have cd := h.z.disjoint h.w h.cd
  refine ⟨A,B,C,D,⟨o.pn,o.qn,h.x,h.y,h.z,h.w,h.ab,h.cd,h.co,e⟩,?_,?_,?_,?_⟩
  · refine left _ _ (h.xa.grows (Nat.dvd_lcm_of_dvd_left o.pb _) o.pa) ?_ o.qa
    apply g _ (B*(C*D)) _ (Nat.mul_pos bp (Nat.mul_pos cp dp)) o.an _ (e.trans (by ac_rfl))
    exact cross.coprime_mul_left.mul_dvd_of_dvd_of_dvd (extra h.yb o.bn o.an (Nat.dvd_lcm_left ..))
      (cd.mul_dvd_of_dvd_of_dvd (extra h.zc o.cn o.an (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_left ..) _))
        (extra h.wd o.dn o.an (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_left ..) _)))
  · refine left _ _ (h.yb.grows (Nat.dvd_lcm_of_dvd_left o.pa _) o.pb) ?_ o.qb
    apply g _ (A*(C*D)) _ (Nat.mul_pos ap (Nat.mul_pos cp dp)) o.bn _ (e.trans (by ac_rfl))
    exact cross.coprime_mul_right.mul_dvd_of_dvd_of_dvd (extra h.xa o.an o.bn (Nat.dvd_lcm_left ..))
      (cd.mul_dvd_of_dvd_of_dvd (extra h.zc o.cn o.bn (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_right ..) _))
        (extra h.wd o.dn o.bn (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_right ..) _)))
  · refine right _ _ cp (h.zc.grows (Nat.dvd_lcm_of_dvd_left o.qd _) o.qc) ?_ o.pc
    apply g _ (A*B*D) _ (Nat.mul_pos (Nat.mul_pos ap bp) dp) o.cn _ (e.trans (by ac_rfl))
    exact cross.coprime_mul_left_right.mul_dvd_of_dvd_of_dvd
      (ab.mul_dvd_of_dvd_of_dvd (extra h.xa o.an o.cn (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_left ..) _))
        (extra h.yb o.bn o.cn (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_left ..) _)))
      (extra h.wd o.dn o.cn (Nat.dvd_lcm_left ..))
  · refine right _ _ dp (h.wd.grows (Nat.dvd_lcm_of_dvd_left o.qc _) o.qd) ?_ o.pd
    apply g _ (A*B*C) _ (Nat.mul_pos (Nat.mul_pos ap bp) cp) o.dn _ (e.trans (by ac_rfl))
    exact cross.coprime_mul_right_right.mul_dvd_of_dvd_of_dvd
      (ab.mul_dvd_of_dvd_of_dvd (extra h.xa o.an o.dn (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_right ..) _))
        (extra h.yb o.bn o.dn (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_right ..) _)))
      (extra h.zc o.cn o.dn (Nat.dvd_lcm_left ..))

end FourierDeck
