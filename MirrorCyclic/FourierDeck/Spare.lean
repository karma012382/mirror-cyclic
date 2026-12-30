import MirrorCyclic.FourierDeck.Budget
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
variable {r p q a b c d i j A B C D : ℕ}

theorem big (hr : OP r) (hp : OP p) (hq : OP q) (rp : r≠p) (rq : r≠q) (pq : p≠q) :
    7≤r ∨ 7≤p ∨ 7≤q := by
  have := hr.ge; have := hp.ge; have := hq.ge
  have := hr.odd; have := hp.odd; have := hq.odd
  omega

theorem give (hr : OP r) (hp : OP p) (hb : OP b) (hq : OP q) (hc : OP c) (hd : OP d)
    (rb : r≠b) (rp : r≠p) (co : Nat.Coprime (p*r*b) (q*c*d)) (cd : c≠d)
    (e : n=r*(p*r*b*(q*c*d))) (hi : 7≤q) : PosOdd n := by
  have pr := co.coprime_mul_right
  have pc := pr.coprime_mul_right
  have rc := pr.coprime_mul_left
  by_cases h : 7≤b
  · exact ⟨r,r,p,q,c,d,b,hr,hr,hp,hq,hc,hd,rp,cd,(rc.mul_left rc).mul_left pc,h,e.trans (by ac_rfl)⟩
  by_cases k : 7≤r
  · exact ⟨p,r,b,q,c,d,r,hp,hr,hb,hq,hc,hd,rb,cd,co,k,e⟩
  by_cases u : 7≤p
  · exact ⟨r,r,b,q,c,d,p,hr,hr,hb,hq,hc,hd,rb,cd,
      (rc.mul_left rc).mul_left co.coprime_mul_left,u,e.trans (by ac_rfl)⟩
  have be : b=p := by
    by_contra ne
    rcases big hr hp hb rp rb (Ne.symm ne) with w|w|w <;> omega
  subst b
  have rd := rc.coprime_mul_left_right
  have pc' := pc.coprime_mul_right_right.coprime_mul_left_right
  have rc' := rc.coprime_mul_right_right.coprime_mul_left_right
  have pd := pc.coprime_mul_left_right
  have l := ((hr.disjoint hp rp).mul_right (hr.disjoint hp rp)).mul_right rd
  exact ⟨r,r,c,p,p,d,q,hr,hr,hc,hp,hp,hd,Construction.distinctOfCo hr rc',Construction.distinctOfCo hp pd,
    (l.mul_left l).mul_left ((pc'.symm.mul_right pc'.symm).mul_right (hc.disjoint hd cd)),hi,e.trans (by ac_rfl)⟩

theorem giveQ (hr : OP r) (hp : OP p) (ha : OP a) (hb : OP b) (hq : OP q) (hc : OP c) (hd : OP d)
    (rp : r≠p) (ab : a≠b) (cd : c≠d) (co : Nat.Coprime (p*a*b) (q*c*d))
    (e : n=r*(p*a*b*(q*c*d))) (hi : 7≤q) : PosOdd n := by
  by_cases u : r=a
  · subst a; exact give hr hp hb hq hc hd ab rp co cd e hi
  by_cases v : r=b
  · subst b
    rw [Nat.mul_right_comm p a r] at co e
    exact give hr hp ha hq hc hd u rp co cd e hi
  have k := ((hp.disjoint hr (Ne.symm rp)).mul_left (ha.disjoint hr (Ne.symm u))).mul_left
    (hb.disjoint hr (Ne.symm v))
  exact ⟨p,a,b,r,c,d,q,hp,ha,hb,hr,hc,hd,ab,cd,
    (k.mul_right co.coprime_mul_right_right.coprime_mul_left_right).mul_right co.coprime_mul_left_right,
    hi,e.trans (by ac_rfl)⟩

theorem spare (h : Peaks a b c d p q A B C D) (o : Orders n a b c d p q i j)
    (e : n=r*(p*A*B*(q*C*D))) (neg : ¬PosOdd n) (lo : r≠1) :
    (r=3 ∨ r=5) ∧ (r=p ∨ r=q) := by
  have rd : r ∣ n := ⟨_,e⟩
  have ro := Construction.oddFactor o.odd rd
  have sm : ¬7≤r := fun w => neg ⟨p,A,B,q,C,D,r,o.pn,h.x,h.y,o.qn,h.z,h.w,h.ab,h.cd,h.co,w,e⟩
  have two : r=3 ∨ r=5 := by omega
  have hr : OP r := ⟨by omega,ro,by rcases two with rfl|rfl <;> exact (Nat.prime_def.mp (by decide)).2⟩
  refine ⟨two,?_⟩
  by_contra! no
  rcases big hr o.pn o.qn no.1 no.2 o.pq with w|w|w
  · exact sm w
  · rw [mul_comm (p*A*B)] at e
    exact neg (giveQ hr o.qn h.z h.w o.pn h.x h.y no.2 h.cd h.ab h.co.symm e w)
  exact neg (giveQ hr o.pn h.x h.y o.qn h.z h.w no.1 h.ab h.cd h.co e w)

theorem low (hp : OP p) (hq : OP q) (pq : p≠q) (hi : 0 < i) (hj : 0 < j)
    (v : p^i*q^j ∣ p*q*p) (u : a.gcd c ∣ p*q*p) (bad : ¬a.Coprime c)
    (qa : ¬ q^j ∣ a) (pc : ¬p^i ∣ c) : i=2 ∧ j=1 := by
  have co := hp.disjoint hq pq
  have pp := prime hp
  have qq := prime hq
  rw [mul_right_comm,← sq] at v u
  have qd := (co.symm.pow_left j |>.pow_right 2).dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left _ _) v)
  have pd := (co.pow_left i).dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) v)
  have u1 := (qq.pow_dvd_iff_le_factorization qq.ne_zero).mp qd
  rw [qq.factorization_self] at u1
  have u2 := (pp.pow_dvd_iff_le_factorization (pow_ne_zero 2 pp.ne_zero)).mp pd
  rw [Nat.factorization_pow,smul_apply,pp.factorization_self,smul_eq_mul] at u2
  have je : j=1 := by omega
  subst j
  have ne : i≠1 := by
    rintro rfl
    obtain ⟨z,pz,dz⟩ := Nat.exists_prime_and_dvd (show a.gcd c≠1 from bad)
    rcases pz.dvd_mul.mp (dvd_trans dz u) with t|t
    · have e := (Nat.prime_dvd_prime_iff_eq pz pp).mp (pz.dvd_of_dvd_pow t)
      subst z
      exact pc (by simpa using (dvd_trans dz (Nat.gcd_dvd_right ..)))
    · have e := (Nat.prime_dvd_prime_iff_eq pz qq).mp t
      subst z
      exact qa (by simpa using (dvd_trans dz (Nat.gcd_dvd_left ..)))
  omega


theorem heights (o : Orders n a b c d p q i j) (bad : ¬ Nat.Coprime a c) (neg : ¬PosOdd n) :
    (i=2 ∧ j=1 ∧ (p=3 ∨ p=5)) ∨ (j=2 ∧ i=1 ∧ (q=3 ∨ q=5)) := by
  obtain ⟨A,B,C,D,h⟩ := peaks o
  have u := h.reserve o (common o)
  obtain ⟨r,hr⟩ : p*q ∣ overlap a c p q i j := dvd_trans
    (Nat.mul_dvd_mul (dvd_pow_self _ o.pi.ne') (dvd_pow_self _ o.qj.ne')) (Nat.dvd_lcm_left ..)
  have ne : r≠1 := by
    intro e
    rw [e,mul_one] at hr
    have w : p^i*q^j ∣ p*q := hr ▸ (show p^i*q^j ∣ overlap a c p q i j from Nat.dvd_lcm_left ..)
    have l : p^i ∣ p := (Nat.coprime_pow_primes i 1 (prime o.pn) (prime o.qn) o.pq |>
      fun h => by simpa using h : Nat.Coprime (p^i) q).dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) w)
    have r : q^j ∣ q := (Nat.coprime_pow_primes j 1 (prime o.qn) (prime o.pn) (Ne.symm o.pq) |>
      fun h => by simpa using h : Nat.Coprime (q^j) p).dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left _ _) w)
    have g : a.gcd c ∣ p*q := hr ▸ (show a.gcd c ∣ overlap a c p q i j from Nat.dvd_lcm_right ..)
    obtain ⟨z,pz,dz⟩ := Nat.exists_prime_and_dvd (show a.gcd c≠1 from bad)
    rcases pz.dvd_mul.mp (dvd_trans dz g) with v|v
    · have eq := (Nat.prime_dvd_prime_iff_eq pz (prime o.pn)).mp v
      subst z
      exact o.pc (dvd_trans l (dvd_trans dz (Nat.gcd_dvd_right ..)))
    · have eq := (Nat.prime_dvd_prime_iff_eq pz (prime o.qn)).mp v
      subst z
      exact o.qa (dvd_trans r (dvd_trans dz (Nat.gcd_dvd_left ..)))
  obtain ⟨l,e⟩ := u
  rw [hr] at e
  have le : 0 < l := Nat.pos_of_dvd_of_pos (show l ∣ n from ⟨_,e.trans (mul_comm ..)⟩) (NeZero.pos _)
  have rp := Nat.pos_of_dvd_of_pos (show r ∣ n by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) (NeZero.pos _)
  have ne' : r*l≠1 := fun e => ne (Nat.eq_one_of_dvd_one (e ▸ dvd_mul_right r l))
  have n' : n=r*l*(p*A*B*(q*C*D)) := e.trans (by ac_rfl)
  obtain ⟨sm,eq⟩ := spare h o n' neg ne'
  have l1 : l=1 := by
    have o1 := Construction.oddFactor o.odd (show l ∣ n from ⟨_,e.trans (mul_comm ..)⟩)
    have o2 := Construction.oddFactor o.odd (show r ∣ n by rw [n']; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
    by_contra v
    have := Nat.mul_le_mul (by omega : 3≤r) (by omega : 3≤l)
    omega
  rw [l1,mul_one] at eq sm
  have v : p^i*q^j ∣ p*q*r := hr ▸ (show p^i*q^j ∣ overlap a c p q i j from Nat.dvd_lcm_left ..)
  have u : a.gcd c ∣ p*q*r := hr ▸ (show a.gcd c ∣ overlap a c p q i j from Nat.dvd_lcm_right ..)
  rcases eq with rfl|rfl
  · have t := low o.pn o.qn o.pq o.pi o.qj v u bad o.qa o.pc
    exact .inl ⟨t.1,t.2,sm⟩
  · rw [mul_comm (p^i),mul_comm p] at v
    rw [Nat.gcd_comm,mul_comm p] at u
    have t := low o.qn o.pn (Ne.symm o.pq) o.qj o.pi v u (fun e => bad e.symm) o.pc o.qa
    exact .inr ⟨t.1,t.2,sm⟩

variable {f g : Word n} {t s : Slope n} {x y z w : ZMod n}

theorem Both.height (H : Both f t s) (neg : ¬PosOdd n) (bin : Binary f)
    (pp : p.Prime) (qq : q.Prime) (hi : 0 < i) (hj : 0 < j)
    (v : Gap f t (p^i) x y) (u : Gap f s (q^j) z w) :
    (i=2 ∧ j=1 ∧ (p=3 ∨ p=5)) ∨ (j=2 ∧ i=1 ∧ (q=3 ∨ q=5)) := by
  obtain ⟨a,c,ax,ay,bad⟩ := mixed bin pp qq hi hj v.left u.left
    (fun _ k => H.apart v u k.1 k.2)
  obtain ⟨b,vz⟩ := v.replace ax
  obtain ⟨d,wr⟩ := u.replace ay
  exact heights (H.orders pp qq hi hj vz wr) bad neg

def Plus (t s : Slope n) : Slope n := fun x => t x+s x

theorem mirrorChart (d : Data f g) (a : Chart f g t) (b : Chart f (bar g) s) :
    Chart f (bar f) (Plus t s) := by
  intro x hx u hu
  have l := liveU hx hu
  have v := normProd d.dir [u*x]
  simp only [W,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at v
  rw [a x hx u hu,b x hx u hu] at v
  apply mul_left_cancel₀ (show ft f (u*x)≠0 from l)
  rw [v,Plus,Nat.cast_add,mul_add,Eadd]
  ring

end FourierDeck
