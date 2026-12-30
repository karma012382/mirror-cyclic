import MirrorCyclic.FourierDeck.Direct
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
variable {p q a b c d A B C D i j : ℕ}

theorem tightSix (o : Orders n a b c d p q i j) (h : Peaks a b c d p q A B C D)
    (no : ¬Construction.Seven n) : i=1 ∧ j=1 ∧ n=p*q*(A*B*(C*D)) := by
  have all := h.reserve o (common o)
  have dvd := dvd_trans (Nat.mul_dvd_mul (Nat.dvd_lcm_left (p^i*q^j) (a.gcd c)) (dvd_refl _)) all
  have d0 := Nat.mul_dvd_mul (dvd_pow_self p o.pi.ne') (dvd_pow_self q o.qj.ne')
  obtain ⟨l,e⟩ := dvd_trans (Nat.mul_dvd_mul d0 (dvd_refl (A*B*(C*D)))) dvd
  have eq : l=1 := by
    have r := Construction.oddFactor o.odd (show l ∣ n from ⟨_,e.trans (mul_comm ..)⟩)
    by_contra ne
    obtain ⟨z,pz,dz⟩ := Construction.divisorPrime r (by omega)
    apply no
    refine ⟨p,q,A,B,C,D,z,o.pn,o.qn,h.x,h.y,h.z,h.w,pz,?_⟩
    rw [e,show p*q*A*B*C*D*z=p*q*(A*B*(C*D))*z by ac_rfl]
    exact Nat.mul_dvd_mul (dvd_refl _) dz
  rw [eq,mul_one] at e
  have ed : p^i*q^j=p*q := Nat.dvd_antisymm (Nat.dvd_of_mul_dvd_mul_right
    (Nat.mul_pos (Nat.mul_pos (prime h.x).pos (prime h.y).pos) (Nat.mul_pos (prime h.z).pos (prime h.w).pos))
    (by rwa [← e])) d0
  have cut {x y s t : ℕ} (px : x.Prime) (py : y.Prime) (xy : x≠y) (hs : 0 < s)
      (v : x^s*y^t=x*y) : s=1 := by
    have dp := (((Nat.coprime_primes px py).mpr xy).pow_left s).dvd_of_dvd_mul_right
      (show x^s ∣ x*y by rw [← v]; exact dvd_mul_right ..)
    have le := (px.pow_dvd_iff_le_factorization px.ne_zero).mp dp
    rw [px.factorization_self] at le
    omega
  exact ⟨cut (prime o.pn) (prime o.qn) o.pq o.pi ed,
    cut (prime o.qn) (prime o.pn) (Ne.symm o.pq) o.qj (by rw [mul_comm,ed,mul_comm]),e⟩

theorem sixShape (o : Orders n a b c d p q 1 1) (no : ¬Construction.Seven n) :
    ∃ A B C D, OP A ∧ OP B ∧ OP C ∧ OP D ∧ A≠B ∧ C≠D ∧
      Nat.Coprime (p*A*B) (q*C*D) ∧ n=p*q*(A*B*(C*D)) ∧
      a=p*A ∧ b=p*B ∧ c=q*C ∧ d=q*D := by
  obtain ⟨A,B,C,D,h⟩ := peaks o
  have e := (tightSix o h no).2.2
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
  have left (x r : ℕ) (lo : r*p^1 ∣ x) (hi : x ∣ p*q*r) (nx : ¬ q^1 ∣ x) :
      x=p*r := by
    rw [mul_right_comm] at hi
    rw [pow_one] at nx
    rw [pow_one,mul_comm] at lo
    exact Nat.dvd_antisymm (((prime o.qn).coprime_iff_not_dvd.mpr nx).symm.dvd_of_dvd_mul_right hi) lo
  have right (x r : ℕ) (lo : r*q^1 ∣ x) (hi : x ∣ p*q*r) (nx : ¬p^1 ∣ x) :
      x=q*r := by
    rw [mul_assoc] at hi
    rw [pow_one] at nx
    rw [pow_one,mul_comm] at lo
    exact Nat.dvd_antisymm (((prime o.pn).coprime_iff_not_dvd.mpr nx).symm.dvd_of_dvd_mul_left hi) lo
  have ab := h.x.disjoint h.y h.ab
  have cd := h.z.disjoint h.w h.cd
  refine ⟨A,B,C,D,h.x,h.y,h.z,h.w,h.ab,h.cd,h.co,e,?_,?_,?_,?_⟩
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
  · refine right _ _ (h.zc.grows (Nat.dvd_lcm_of_dvd_left o.qd _) o.qc) ?_ o.pc
    apply g _ (A*B*D) _ (Nat.mul_pos (Nat.mul_pos ap bp) dp) o.cn _ (e.trans (by ac_rfl))
    exact cross.coprime_mul_left_right.mul_dvd_of_dvd_of_dvd
      (ab.mul_dvd_of_dvd_of_dvd (extra h.xa o.an o.cn (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_left ..) _))
        (extra h.yb o.bn o.cn (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_left ..) _)))
      (extra h.wd o.dn o.cn (Nat.dvd_lcm_left ..))
  · refine right _ _ (h.wd.grows (Nat.dvd_lcm_of_dvd_left o.qc _) o.qd) ?_ o.pd
    apply g _ (A*B*C) _ (Nat.mul_pos (Nat.mul_pos ap bp) cp) o.dn _ (e.trans (by ac_rfl))
    exact cross.coprime_mul_right_right.mul_dvd_of_dvd_of_dvd
      (ab.mul_dvd_of_dvd_of_dvd (extra h.xa o.an o.dn (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_right ..) _))
        (extra h.yb o.bn o.dn (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_right ..) _)))
      (extra h.zc o.cn o.dn (Nat.dvd_lcm_left ..))


variable {f : Word n} {t s : Slope n} {x y z w : ZMod n}

structure PairShape (f : Word n) (p q A B C D : ℕ) : Prop where
  x : OP A
  y : OP B
  z : OP C
  w : OP D
  ab : A≠B
  cd : C≠D
  co : Nat.Coprime (p*A*B) (q*C*D)
  size : n=p*q*(A*B*(C*D))
  a : ∃ x, Live f x ∧ O x=p*A
  b : ∃ x, Live f x ∧ O x=p*B
  c : ∃ x, Live f x ∧ O x=q*C
  d : ∃ x, Live f x ∧ O x=q*D
  left : ∀ x, Live f x → p ∣ O x → O x=p*A ∨ O x=p*B
  right : ∀ x, Live f x → q ∣ O x → O x=q*C ∨ O x=q*D

theorem pairShape (H : Both f t s) (neg : ¬Construction.Seven n) (pp : p.Prime) (qq : q.Prime)
    {a b c d : ZMod n} (v : Gap f t p a b) (w : Gap f s q c d) :
    ∃ A B C D, PairShape f p q A B C D := by
  have shape {i j k l : ZMod n} (u : Gap f t p i j) (z : Gap f s q k l) :=
    sixShape (H.orders pp qq (by decide : 0<1) (by decide : 0<1)
      (a:=i) (b:=j) (c:=k) (d:=l) (by simpa using u) (by simpa using z)) neg
  obtain ⟨A,B,C,D,ha,hb,hc,hd,ab,cd,co,e,e1,e2,e3,e4⟩ := shape v w
  have mult {i j k l : ZMod n} (u : Gap f t (p) i j) (z : Gap f s q k l) :
      O i*O j*(O k*O l)=p*q*n := by
    obtain ⟨R,S,T,U,_,_,_,_,_,_,_,sz,r,s,t,z⟩ := shape u z
    rw [r,s,t,z,sz]; ac_rfl
  have eq := mult v w
  have pos (x : ZMod n) : 0 < O x := op _
  refine ⟨A,B,C,D,ha,hb,hc,hd,ab,cd,co,e,⟨a,v.left.1,e1⟩,⟨b,v.right.1,e2⟩,⟨c,w.left.1,e3⟩,⟨d,w.right.1,e4⟩,?_,?_⟩
  · intro x hx px
    have ax : Active f (p) x := ⟨hx,px⟩
    by_cases e : t x ≡ t b [MOD p]
    · have g : Gap f t (p) a x := ⟨v.left,ax,fun u => v.diff (u.trans e)⟩
      exact Or.inr ((Nat.eq_of_mul_eq_mul_left (pos a)
        (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pos c) (pos d)) ((mult g w).trans eq.symm))).trans e2)
    have g : Gap f t (p) x b := ⟨ax,v.right,e⟩
    exact Or.inl ((Nat.eq_of_mul_eq_mul_right (pos b)
      (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pos c) (pos d)) ((mult g w).trans eq.symm))).trans e1)
  · intro x hx qx
    have ax : Active f q x := ⟨hx,qx⟩
    by_cases e : s x ≡ s d [MOD q]
    · have g : Gap f s q c x := ⟨w.left,ax,fun u => w.diff (u.trans e)⟩
      exact Or.inr ((Nat.eq_of_mul_eq_mul_left (pos c)
        (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos a) (pos b)) ((mult v g).trans eq.symm))).trans e4)
    have g : Gap f s q x d := ⟨ax,w.right,e⟩
    exact Or.inl ((Nat.eq_of_mul_eq_mul_right (pos d)
      (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos a) (pos b)) ((mult v g).trans eq.symm))).trans e3)


end FourierDeck
