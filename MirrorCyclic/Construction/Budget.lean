import MirrorCyclic.Construction.Order
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {n a b c d p q i j : Nat}

theorem divisorPrime (hn : n%2=1) (h : 1<n) : ∃ p, OP p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases w : ∀ x, x ∣ n → x=1 ∨ x=n
    · exact ⟨n,⟨by omega,hn,w⟩,Nat.dvd_refl _⟩
    have u : ∃ x, x ∣ n ∧ x≠1 ∧ x≠n := by
      apply Classical.byContradiction
      intro z
      apply w
      intro x hx
      by_cases e : x=1
      · exact Or.inl e
      exact Or.inr (Classical.byContradiction fun k => z ⟨x,hx,e,k⟩)
    obtain ⟨x,hx,u,v⟩ := u
    have e := Nat.le_of_dvd (by omega : 0<n) hx
    have t : x%2=1 := by
      apply Nat.mod_two_ne_zero.mp
      intro bad
      have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero bad) hx)
      omega
    obtain ⟨r,hr,rd⟩ := ih x (by omega) t (by omega)
    exact ⟨r,hr,Nat.dvd_trans rd hx⟩

def Pinnacle (a b p : Nat) := p * a.gcd b ∣ a
theorem peak (ha : 0<a) (odd : a%2=1) (h : ¬a ∣ b) : ∃ p, OP p ∧ Pinnacle a b p := by
  have d := Nat.gcd_dvd_left a b
  have z : a/a.gcd b%2=1 := by
    apply Nat.mod_two_ne_zero.mp
    intro bad
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero bad) (Nat.div_dvd_of_dvd d))
    omega
  have u : a/a.gcd b≠1 := by
    intro bad
    have e := Nat.div_mul_cancel d
    rw [bad,Nat.one_mul] at e
    exact h (Nat.gcd_eq_left_iff_dvd.mp e)
  obtain ⟨p,hp,k⟩ := divisorPrime z (by have := Nat.div_gcd_pos_of_pos_left b ha; omega)
  refine ⟨p,hp,?_⟩
  unfold Pinnacle
  rw [Nat.mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd d).mp k

theorem Pinnacle.grows (w : Pinnacle a b p) (e : q ∣ b) (f : q ∣ a) : p*q ∣ a :=
  Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl p) (Nat.dvd_gcd f e)) w
theorem Pinnacle.base (w : Pinnacle a b p) : p ∣ a :=
  Nat.dvd_trans (Nat.dvd_mul_right _ _) w

theorem Pinnacle.power (w : Pinnacle a b p) (h : p^i ∣ b) : p^(i+1) ∣ a := by
  induction i with
  | zero => simpa using w.base
  | succ i ih =>
    have t := ih (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) h)
    rw [Nat.pow_succ,Nat.mul_comm]
    exact w.grows h t

theorem distinct {s t u v : Nat} (hs : 0<s) (hp : OP p)
    (wa : Pinnacle s u p) (wb : Pinnacle t v q) (tu : t ∣ u) (sv : s ∣ v) : p≠q := by
  intro e
  subst q
  have a1 := wa.grows (Nat.dvd_trans (Nat.gcd_dvd_right s t) tu) (Nat.gcd_dvd_left s t)
  have b1 := wb.grows (Nat.dvd_trans (Nat.gcd_dvd_left s t) sv) (Nat.gcd_dvd_right s t)
  have y := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left t hs) (Nat.dvd_gcd a1 b1)
  have x := Nat.mul_le_mul_right (s.gcd t) hp.ge
  have z := Nat.gcd_pos_of_pos_left t hs
  omega

theorem foreign {u : Nat} (wa : Pinnacle a u p) (h : q^i ∣ u) (s : ¬q^i ∣ a) : p≠q := by
  intro e
  subst q
  exact s (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) (wa.power h))

theorem budget3 {u v r s : Nat} (_hp : OP p) (hr : OP r) (hs : OP s) (rs : r≠s)
    (wa : Pinnacle a u r) (wb : Pinnacle b v s)
    (bu : b ∣ u) (av : a ∣ v) (pa : p ∣ a) (pb : p ∣ b)
    (an : a ∣ n) (bn : b ∣ n) : p*r*s ∣ n := by
  have h1 := Nat.dvd_trans (wa.grows (Nat.dvd_trans pb bu) pa) an
  have h2 := Nat.dvd_trans (wb.grows (Nat.dvd_trans pa av) pb) bn
  rw [Nat.mul_comm r p] at h1
  rw [Nat.mul_comm s p] at h2
  have d := Nat.dvd_trans pa an
  rw [Nat.mul_assoc]
  apply (Nat.dvd_div_iff_mul_dvd d).mp
  exact (hr.disjoint hs rs).mul_dvd_of_dvd_of_dvd (Nat.dvd_div_of_mul_dvd h1)
    (Nat.dvd_div_of_mul_dvd h2)

structure Orders (n a b c d p q i j : Nat) : Prop where
  odd : n%2=1
  pn : OP p
  qn : OP q
  pq : p≠q
  pi : 0<i
  qj : 0<j
  an : a ∣ n
  bn : b ∣ n
  cn : c ∣ n
  dn : d ∣ n
  pa : p^i ∣ a
  pb : p^i ∣ b
  qc : q^j ∣ c
  qd : q^j ∣ d
  qa : ¬q^j ∣ a
  qb : ¬q^j ∣ b
  pc : ¬p^i ∣ c
  pd : ¬p^i ∣ d
  one : ¬a ∣ b.lcm (c.lcm d)
  two : ¬b ∣ a.lcm (c.lcm d)
  three : ¬c ∣ d.lcm (a.lcm b)
  four : ¬d ∣ c.lcm (a.lcm b)

def Six (n : Nat) := ∃ p a b q c d, OP p ∧ OP a ∧ OP b ∧ OP q ∧ OP c ∧ OP d ∧
  a≠b ∧ c≠d ∧ Nat.Coprime (p*a*b) (q*c*d) ∧ p*a*b*(q*c*d) ∣ n

theorem oddFactor (hn : n%2=1) (d : a ∣ n) : a%2=1 := by
  apply Nat.mod_two_ne_zero.mp
  intro h
  have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) d)
  omega

theorem private_budget (o : Orders n a b c d p q i j) : Six n := by
  have h := o.odd
  have ap := oddFactor h o.an; have bp := oddFactor h o.bn
  have cp := oddFactor h o.cn; have dp := oddFactor h o.dn
  obtain ⟨A,x,xa⟩ := peak (by omega : 0<a) ap o.one
  obtain ⟨B,y,yb⟩ := peak (by omega : 0<b) bp o.two
  obtain ⟨C,z,zc⟩ := peak (by omega : 0<c) cp o.three
  obtain ⟨D,w,wd⟩ := peak (by omega : 0<d) dp o.four
  have dl (i j k : Nat) := Nat.dvd_trans (Nat.dvd_lcm_left j k) (Nat.dvd_lcm_right i _)
  have dr (i j k : Nat) := Nat.dvd_trans (Nat.dvd_lcm_right j k) (Nat.dvd_lcm_right i _)
  have xy := distinct (by omega : 0<a) x xa yb (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_left ..)
  have zw := distinct (by omega : 0<c) z zc wd (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_left ..)
  have xz := distinct (by omega : 0<a) x xa zc (dl ..) (dl ..)
  have xw := distinct (by omega : 0<a) x xa wd (dr ..) (dl ..)
  have yz := distinct (by omega : 0<b) y yb zc (dl ..) (dr ..)
  have yw := distinct (by omega : 0<b) y yb wd (dr ..) (dr ..)
  have xq := foreign xa (Nat.dvd_trans o.qc (dl ..)) o.qa
  have yq := foreign yb (Nat.dvd_trans o.qc (dl ..)) o.qb
  have zp := foreign zc (Nat.dvd_trans o.pa (dl ..)) o.pc
  have wp := foreign wd (Nat.dvd_trans o.pa (dl ..)) o.pd
  have dpow (r i : Nat) (h : 0<i) : r ∣ r^i := by
    simpa only [Nat.pow_one] using (Nat.pow_dvd_pow r (show 1 ≤ i from h))
  have left := budget3 o.pn x y xy xa yb (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_left ..)
    (Nat.dvd_trans (dpow p i o.pi) o.pa)
    (Nat.dvd_trans (dpow p i o.pi) o.pb) o.an o.bn
  have right := budget3 o.qn z w zw zc wd (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_left ..)
    (Nat.dvd_trans (dpow q j o.qj) o.qc)
    (Nat.dvd_trans (dpow q j o.qj) o.qd) o.cn o.dn
  have co : Nat.Coprime (p*A*B) (q*C*D) :=
    (((o.pn.disjoint o.qn o.pq).mul_right (z.disjoint o.pn zp).symm).mul_right
      (w.disjoint o.pn wp).symm).mul_left
      (((x.disjoint o.qn xq).mul_right (x.disjoint z xz)).mul_right (x.disjoint w xw)) |>.mul_left
      (((y.disjoint o.qn yq).mul_right (y.disjoint z yz)).mul_right (y.disjoint w yw))
  exact ⟨p,A,B,q,C,D,o.pn,x,y,o.qn,z,w,xy,zw,co,co.mul_dvd_of_dvd_of_dvd left right⟩

end Construction
