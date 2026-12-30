import MirrorCyclic.FourierDeck.Cut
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

variable {f g h : Word n} {t s : Slope n} {p q i j m k : ℕ} {a b c d x y : ZMod n}

theorem subO (a b : ZMod n) (u : O a ∣ m) (v : O b ∣ m) : O (a-b) ∣ m := by
  rw [ord_dvd,sub_mul,(ord_dvd _ _).mp u,(ord_dvd _ _).mp v,sub_self]
theorem minusO (a : ZMod n) (u : O a ∣ m) : O (-a) ∣ m := by
  rw [ord_dvd,neg_mul,(ord_dvd _ _).mp u,neg_zero]
theorem sumO (hm : 0<m) {x : ZMod n} (u : O x ∣ m.lcm k) :
    ∃ a b : ZMod n, O a ∣ m ∧ O b ∣ k ∧ x=a+b := by
  let r := m/m.gcd k
  let s := k/m.gcd k
  have h : Nat.Coprime r s := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hm)
  have h' : IsCoprime (r : ZMod n) (s : ZMod n) := by
    simpa using h.isCoprime.map (Int.castRingHom (ZMod n))
  obtain ⟨a,b,e⟩ := h'
  have p : m.lcm k=m*s := Nat.mul_div_assoc _ (Nat.gcd_dvd_right ..)
  have q : m.lcm k=k*r := by
    unfold r
    rw [Nat.lcm_comm,Nat.lcm_eq_mul_div,Nat.gcd_comm m k,Nat.mul_div_assoc _ (Nat.gcd_dvd_right ..)]
  have w := (ord_dvd _ _).mp u
  refine ⟨x*(b*s),x*(a*r),?_,?_,?_⟩
  · rw [ord_dvd,show x*(b*s)*m=x*(↑(m*s) : ZMod n)*b by push_cast; ring,← p,w,zero_mul]
  · rw [ord_dvd,show x*(a*r)*k=x*(↑(k*r) : ZMod n)*a by push_cast; ring,← q,w,zero_mul]
  rw [← mul_add,add_comm,e,mul_one]

theorem Gap.witness (v : Gap f t m a b) :
    ∃ z : ZMod n, O z=m ∧ z*t a ≠ z*t b := by
  have d := dvd_trans v.left.2 (on a)
  exact ⟨_,generator d,fun eq => v.diff (by simpa [generator d] using (modOrd _).mp eq)⟩

theorem Gap.two (od : Odd n) (ch : Chart f g t) (v : Gap f t m a b) :
    ∃ z, O z=m ∧ Vary f t 2 z := by
  obtain ⟨z,rfl,e⟩ := v.witness
  exact ⟨z,rfl,_,_,pair od ch v.left.1 v.left.2,pair od ch v.right.1 v.right.2,e⟩

theorem Gap.four (od : Odd n) (ch : Chart f g t) (v : Gap f t m a b)
    (u : O x ∣ (O a).lcm (O b)) : Vary f t 4 x := by
  obtain ⟨z,rfl,e⟩ := v.witness
  obtain ⟨i,j,hi,hj,rfl⟩ := sumO (op a) u
  have l := (pair od ch v.left.1 hi).add (pair od ch v.right.1 hj)
  have r := (pair od ch v.left.1 (subO i z hi v.left.2)).add
    (pair od ch v.right.1 (subO j (-z) hj (minusO _ v.right.2)))
  rw [show i-z+(j- -z)=i+j by abel] at r
  refine ⟨_,_,l,r,fun h => e ?_⟩
  linear_combination h

theorem Gap.three (od : Odd n) (ch : Chart f g t) (v : Gap f t m a b)
    (u : O a ∣ (O b).lcm k) : ∃ x, O x ∣ k ∧ Vary f t 3 x := by
  obtain ⟨z,rfl,e⟩ := v.witness
  obtain ⟨x,xa,p,r⟩ := moveOne od ch v.left.1 v.left.2
  obtain ⟨i,j,hi,hj,eq⟩ := sumO (op b) (dvd_trans xa u)
  have l := p.add (pair od ch v.right.1 (minusO i hi))
  have w := r.add (pair od ch v.right.1 (subO (-i) z (minusO _ hi) v.right.2))
  rw [show x + -i=j by rw [eq]; abel] at l
  rw [show x+z+(-i-z)=j by rw [eq]; abel] at w
  refine ⟨j,hj,_,_,l,w,fun h => e ?_⟩
  linear_combination -h

theorem Vary.lift (od : Odd n) (ch : Chart f g t) (v : Vary f t 2 x)
    (ha : Live f a) (dx : O x ∣ O a) (dy : O y ∣ O a) : Vary f t 4 y := by
  obtain ⟨u,w,l,r,e⟩ := v
  have b := pair od ch ha (subO y x dy dx)
  have i := l.add b
  have j := r.add b
  rw [add_sub_cancel] at i j
  exact ⟨_,_,i,j,fun h => e (add_right_cancel h)⟩

structure Both (f : Word n) (t s : Slope n) : Prop where
  odd : Odd n
  first : ∃ g, Chart f g t
  second : ∃ h, Chart f h s
  agree : Agree f t s

theorem Both.rev (H : Both f t s) : Both f s t := ⟨H.odd,H.second,H.first,H.agree.symm⟩

theorem Both.apart (H : Both f t s) (v : Gap f t m a b) (w : Gap f s k c d)
    (hx : Live f x) (u : m ∣ O x) (r : k ∣ O x) : False := by
  obtain ⟨g,tg⟩ := H.first
  obtain ⟨h,sh⟩ := H.second
  obtain ⟨z,rfl,vz⟩ := v.two H.odd tg
  obtain ⟨y,rfl,wy⟩ := w.two H.odd sh
  exact incompatible H.agree.symm (by decide : 2+4≤7) wy (vz.lift H.odd tg hx u r) (by decide)

theorem Both.priv (H : Both f t s) (v : Gap f t m a b) (w : Gap f s k c d) :
    ¬ O a ∣ (O b).lcm ((O c).lcm (O d)) := by
  intro bad
  obtain ⟨g,tg⟩ := H.first
  obtain ⟨h,sh⟩ := H.second
  obtain ⟨x,hx,z⟩ := v.three H.odd tg bad
  exact incompatible H.agree (by decide : 3+4≤7) z (w.four H.odd sh hx) (by decide)

theorem mkOP (od : Odd n) (pr : Nat.Prime p) (d : p ∣ n) : Construction.OP p := by
  have e := Construction.oddFactor (Nat.odd_iff.mp od) d
  exact ⟨by have := pr.two_le;omega,e,pr.eq_one_or_self_of_dvd⟩

theorem Both.orders (H : Both f t s) (pp : p.Prime) (qq : q.Prime) (hi : 0 < i) (hj : 0 < j)
    (v : Gap f t (p^i) a b) (w : Gap f s (q^j) c d) :
    Construction.Orders n (O a) (O b) (O c) (O d) p q i j := by
  have pq : p≠q := by
    rintro rfl
    rcases le_total i j with le|le
    · exact H.apart v w w.left.1 (dvd_trans (pow_dvd_pow _ le) w.left.2) w.left.2
    · exact H.apart v w v.left.1 v.left.2 (dvd_trans (pow_dvd_pow _ le) v.left.2)
  exact ⟨Nat.odd_iff.mp H.odd,mkOP H.odd pp (dvd_trans (dvd_pow_self _ hi.ne') (dvd_trans v.left.2 (on a))),
    mkOP H.odd qq (dvd_trans (dvd_pow_self _ hj.ne') (dvd_trans w.left.2 (on c))),pq,hi,hj,
    on a,on b,on c,on d,v.left.2,v.right.2,w.left.2,w.right.2,
    H.apart v w v.left.1 v.left.2,H.apart v w v.right.1 v.right.2,
    H.rev.apart w v w.left.1 w.left.2,H.rev.apart w v w.right.1 w.right.2,
    H.priv v w,H.priv v.rev w,H.rev.priv w v,H.rev.priv w.rev v⟩

theorem Data.both (D : Data f g) (od : Odd n) :
    ∃ t s, Both f t s ∧ Chart f g t ∧ Chart f (bar g) s ∧
    (∃ p i, p.Prime ∧ 0 < i ∧ ∃ a b, Gap f t (p^i) a b) ∧
    (∃ q j, q.Prime ∧ 0 < j ∧ ∃ c d, Gap f s (q^j) c d) := by
  obtain ⟨t,ht⟩ := charts od D.dir
  obtain ⟨s,hs⟩ := charts od D.rev
  exact ⟨t,s,⟨od,⟨g,ht⟩,⟨_,hs⟩,agree D ht hs⟩,ht,hs,pureGap ht D.dir D.bad,pureGap hs D.rev D.opp⟩

theorem orders_of_gate (gate : Construction.Gate7to3 n) (od : Odd n) (hn : 0<n) (X Y : Fin n → Bool)
    (e : Construction.Same7 hn X Y) (bad : ¬ Construction.Cong hn X Y) :
    ∃ a b c d p q i j, Construction.Orders n a b c d p q i j := by
  obtain ⟨_,_,H,_,_,⟨p,i,pp,hi,a,b,v⟩,q,j,qq,hj,c,d,w⟩ := (extract gate hn X Y e bad).both od
  exact ⟨_,_,_,_,_,_,_,_,H.orders pp qq hi hj v w⟩

end FourierDeck
