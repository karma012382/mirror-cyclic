import MirrorCyclic.FourierDeck.Physical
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

open Construction (OP Pinnacle Orders)
variable {a b c d p q i j A B C D m k : ℕ}
def PosOdd (n : ℕ) := ∃ p a b q c d r : ℕ,
    OP p ∧ OP a ∧ OP b ∧ OP q ∧ OP c ∧ OP d ∧ a≠b ∧ c≠d ∧
    Nat.Coprime (p*a*b) (q*c*d) ∧ 7≤r ∧ n=r*(p*a*b*(q*c*d))

theorem suff (h : PosOdd n) : Construction.Mirror7 n := by
  obtain ⟨p,a,b,q,c,d,r,hp,ha,hb,hq,hc,hd,ab,cd,co,hr,e⟩ := h
  rw [e]
  exact Construction.oddFamily hr ⟨hp.ge,ha.ge,hb.ge,ha.disjoint hb ab⟩
    ⟨hq.ge,hc.ge,hd.ge,hc.disjoint hd cd⟩ co

theorem prime (v : OP p) : p.Prime := Nat.prime_def.mpr ⟨by have := v.ge;omega,v.prime⟩

structure Peaks (a b c d p q A B C D : ℕ) : Prop where
  x : OP A
  y : OP B
  z : OP C
  w : OP D
  xa : Pinnacle a (b.lcm (c.lcm d)) A
  yb : Pinnacle b (a.lcm (c.lcm d)) B
  zc : Pinnacle c (d.lcm (a.lcm b)) C
  wd : Pinnacle d (c.lcm (a.lcm b)) D
  ab : A≠B
  cd : C≠D
  co : Nat.Coprime (p*A*B) (q*C*D)

theorem peaks (o : Orders n a b c d p q i j) : ∃ A B C D, Peaks a b c d p q A B C D := by
  have h := o.odd
  have ap := Construction.oddFactor h o.an
  have bp := Construction.oddFactor h o.bn
  have cp := Construction.oddFactor h o.cn
  have dp := Construction.oddFactor h o.dn
  obtain ⟨A,x,xa⟩ := Construction.peak (by omega : 0<a) ap o.one
  obtain ⟨B,y,yb⟩ := Construction.peak (by omega : 0<b) bp o.two
  obtain ⟨C,z,zc⟩ := Construction.peak (by omega : 0<c) cp o.three
  obtain ⟨D,w,wd⟩ := Construction.peak (by omega : 0<d) dp o.four
  have dl (i j k : ℕ) := Nat.dvd_trans (Nat.dvd_lcm_left j k) (Nat.dvd_lcm_right i _)
  have dr (i j k : ℕ) := Nat.dvd_trans (Nat.dvd_lcm_right j k) (Nat.dvd_lcm_right i _)
  have xy := Construction.distinct (by omega : 0<a) x xa yb (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_left ..)
  have zw := Construction.distinct (by omega : 0<c) z zc wd (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_left ..)
  have xz := Construction.distinct (by omega : 0<a) x xa zc (dl ..) (dl ..)
  have xw := Construction.distinct (by omega : 0<a) x xa wd (dr ..) (dl ..)
  have yz := Construction.distinct (by omega : 0<b) y yb zc (dl ..) (dr ..)
  have yw := Construction.distinct (by omega : 0<b) y yb wd (dr ..) (dr ..)
  have xq := Construction.foreign xa (Nat.dvd_trans o.qc (dl ..)) o.qa
  have yq := Construction.foreign yb (Nat.dvd_trans o.qc (dl ..)) o.qb
  have zp := Construction.foreign zc (Nat.dvd_trans o.pa (dl ..)) o.pc
  have wp := Construction.foreign wd (Nat.dvd_trans o.pa (dl ..)) o.pd
  refine ⟨A,B,C,D,x,y,z,w,xa,yb,zc,wd,xy,zw,?_⟩
  exact (((o.pn.disjoint o.qn o.pq).mul_right (z.disjoint o.pn zp).symm).mul_right
      (w.disjoint o.pn wp).symm).mul_left
      (((x.disjoint o.qn xq).mul_right (x.disjoint z xz)).mul_right (x.disjoint w xw)) |>.mul_left
      (((y.disjoint o.qn yq).mul_right (y.disjoint z yz)).mul_right (y.disjoint w yw))

theorem extra (v : Pinnacle a b p) (an : a ∣ n) (mn : m ∣ n) (mb : m ∣ b) : p ∣ n/m := by
  have ap := Nat.pos_of_dvd_of_pos an (NeZero.pos n)
  have gp := Nat.gcd_pos_of_pos_left m ap
  have r := v.grows (dvd_trans (Nat.gcd_dvd_right a m) mb) (Nat.gcd_dvd_left a m)
  apply (Nat.dvd_div_iff_mul_dvd mn).mpr
  apply dvd_trans _ (Nat.lcm_dvd an mn)
  apply Nat.dvd_of_mul_dvd_mul_left gp
  rw [Nat.gcd_mul_lcm,show a.gcd m*(m*p)=p*a.gcd m*m by ac_rfl]
  exact Nat.mul_dvd_mul_right r _

def Shared (a b c d m : ℕ) := m ∣ b.lcm (c.lcm d) ∧ m ∣ a.lcm (c.lcm d) ∧
    m ∣ d.lcm (a.lcm b) ∧ m ∣ c.lcm (a.lcm b)

theorem Peaks.reserve (h : Peaks a b c d p q A B C D) (o : Orders n a b c d p q i j)
    (s : Shared a b c d m) : m*(A*B*(C*D)) ∣ n := by
  have mn := dvd_trans s.1 (Nat.lcm_dvd o.bn (Nat.lcm_dvd o.cn o.dn))
  apply (Nat.dvd_div_iff_mul_dvd mn).mp
  have co : (A*B).Coprime (C*D) := by
    have u := h.co
    rw [Nat.mul_assoc p,Nat.mul_assoc q] at u
    exact u.coprime_mul_left.coprime_mul_left_right
  exact co.mul_dvd_of_dvd_of_dvd
    ((h.x.disjoint h.y h.ab).mul_dvd_of_dvd_of_dvd (extra h.xa o.an mn s.1) (extra h.yb o.bn mn s.2.1))
    ((h.z.disjoint h.w h.cd).mul_dvd_of_dvd_of_dvd (extra h.zc o.cn mn s.2.2.1) (extra h.wd o.dn mn s.2.2.2))

def overlap (a c p q i j : ℕ) := (p^i*q^j).lcm (a.gcd c)

theorem common (o : Orders n a b c d p q i j) : Shared a b c d (overlap a c p q i j) := by
  have co := Nat.coprime_pow_primes i j (prime o.pn) (prime o.qn) o.pq
  have h1 (x y z : ℕ) (a : p^i ∣ x) (b : q^j ∣ y) :=
    co.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_of_dvd_left a (y.lcm z))
      (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_of_dvd_left b z) x)
  have h2 (x y z : ℕ) (a : q^j ∣ x) (b : p^i ∣ y) :=
    co.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_of_dvd_right (Nat.dvd_lcm_of_dvd_left b z) x)
      (Nat.dvd_lcm_of_dvd_left a (y.lcm z))
  exact ⟨Nat.lcm_dvd (h1 b c d o.pb o.qc) (Nat.dvd_lcm_of_dvd_right
      (Nat.dvd_lcm_of_dvd_left (Nat.gcd_dvd_right a c) d) b),
    Nat.lcm_dvd (h1 a c d o.pa o.qc) (Nat.dvd_lcm_of_dvd_left (Nat.gcd_dvd_left a c) _),
    Nat.lcm_dvd (h2 d a b o.qd o.pa) (Nat.dvd_lcm_of_dvd_right
      (Nat.dvd_lcm_of_dvd_left (Nat.gcd_dvd_left a c) b) d),
    Nat.lcm_dvd (h2 c a b o.qc o.pa) (Nat.dvd_lcm_of_dvd_left (Nat.gcd_dvd_right a c) _)⟩

theorem seventh (o : Orders n a b c d p q i j) (bad : ¬ Nat.Coprime a c) : Construction.Seven n := by
  obtain ⟨A,B,C,D,h⟩ := peaks o
  have u := h.reserve o (common o)
  have d0 : p*q ∣ overlap a c p q i j := dvd_trans
    (Nat.mul_dvd_mul (dvd_pow_self _ o.pi.ne') (dvd_pow_self _ o.qj.ne')) (Nat.dvd_lcm_left ..)
  obtain ⟨r,hr⟩ := d0
  have rd : r ∣ n := dvd_trans (dvd_trans (show r ∣ overlap a c p q i j by rw [hr]; exact dvd_mul_left _ _)
    (dvd_mul_right _ _)) u
  have rp := Nat.pos_of_dvd_of_pos rd (NeZero.pos n)
  have ro := Construction.oddFactor o.odd rd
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
  obtain ⟨z,pz,dz⟩ := Construction.divisorPrime ro (by omega)
  refine ⟨p,q,A,B,C,D,z,o.pn,o.qn,h.x,h.y,h.z,h.w,pz,?_⟩
  rw [hr] at u
  rw [show p*q*A*B*C*D*z=p*q*z*(A*B*(C*D)) by ac_rfl]
  exact dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) dz) (dvd_refl _)) u

theorem Data.cross {f g : Word n} (u : Data f g) (od : Odd n) (bin : Binary f) :
    ∃ t s p q i j a b c d, Both f t s ∧ Chart f g t ∧ Chart f (bar g) s ∧
      Nat.Prime p ∧ Nat.Prime q ∧ 0 < i ∧ 0 < j ∧
      Gap f t (p^i) a b ∧ Gap f s (q^j) c d ∧ ¬Nat.Coprime (O a) (O c) := by
  obtain ⟨t,s,H,ht,hs,⟨p,i,pp,hi,a,b,v⟩,q,j,qq,hj,c,d,w⟩ := u.both od
  obtain ⟨x,y,ax,ay,bad⟩ := mixed bin pp qq hi hj v.left w.left
    (fun _ k => H.apart v w k.1 k.2)
  obtain ⟨z,vz⟩ := v.replace ax
  obtain ⟨r,wr⟩ := w.replace ay
  exact ⟨t,s,p,q,i,j,x,z,y,r,H,ht,hs,pp,qq,hi,hj,vz,wr,bad⟩

theorem odd_w_le_6_impossible (gate : Construction.Gate7to3 n) (od : Odd n) (hn : 0<n) (X Y : Fin n → Bool)
    (e : Construction.Same7 hn X Y) (bad : ¬ Construction.Cong hn X Y) (small : ¬Construction.Seven n) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,H,_,_,pp,qq,hi,hj,v,w,z⟩ := (extract gate hn X Y e bad).cross od (readBin hn X)
  exact small (seventh (H.orders pp qq hi hj v w) z)

end FourierDeck
