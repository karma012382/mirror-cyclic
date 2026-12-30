import MirrorCyclic.Classification.LittleStop
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r : ℕ}

theorem Trio.flip (D : Trio n p q r) : Trio n q p r where
  pp := D.qq
  qq := D.pp
  pq := D.pq.symm
  p2 := D.q2
  q2 := D.p2
  all := fun s pr dn => by have := D.all s pr dn;tauto
  rr := D.rr
  r2 := D.r2
  rp := D.rq
  rq := D.rp

theorem Fail.one (a : Fail f g p i x) (sq : n.factorization p≤1) : i=1 := by
  have := a.pos;have := a.level;have := vbound x p;omega

structure Tower (f : Word n) (p q r i b : ℕ) : Prop where
  tri : Trio n p q r
  cap : n.factorization 2≤1
  sq : n.factorization q≤1
  anchor : ∃ k, Live f k ∧ i≤v p k ∧ v r k=b
  tall : ∀ k, Live f k → 0<v q k → v r k≤b

theorem towerTop (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (B : Tower f p q r i b) (l : Live f w) (qw : 0<v q w) : v 2 w=1 := by
  have D := B.tri
  have vw : v q w=j := by
    have := (vbound w q).trans B.sq;rw [d.one B.sq];omega
  have up := (vbound w 2).trans B.cap
  by_contra! no
  obtain ⟨k,hk,ik,rk⟩ := B.anchor
  obtain ⟨s,as,es⟩ := component d.pr w
  have bad := d.atLevel as ((vdiff es).symm.trans vw)
  have hq : v q (s-x-w)=0 := by
    rw [show s-x-w= -(w-s)+ -x by abel,vstill (a.ax.neg q d.pr D.pq.symm),vneg,es]
  have h2 : v 2 (s-x-w)=0 := by
    have t := vsub 2 (s-x) w
    have u := vsub 2 s x
    rw [as _ Nat.prime_two D.q2.symm,a.ax _ Nat.prime_two D.p2.symm] at u;omega
  have hp : v p (s-x-w)≤v p k := by
    have t := vsub p (s-x) w
    have u := vsub p s x
    rw [as _ a.pr D.pq,a.level] at u
    have := lt_of_not_ge fun le => separateLevels e a d l le vw.ge
    omega
  have hr : v r (s-x-w)≤v r k := by
    have t := vsub r (s-x) w
    have u := vsub r s x
    rw [as _ D.rr D.rq,a.ax _ D.rr D.rp] at u
    have := B.tall _ l qw;omega
  have reach := doubleCover hk (vord.mp (D.divBy (s-x-w) k (by omega) hp (by omega) hr)) (by omega)
  exact e.separate a.bad bad (by simpa using (oneR l).add reach)

theorem lowShape (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (B : Tower f p q r i b) (l : Live f w) (qw : 0<v q w) :
    v 2 (dropF (p^(i-1)) w)=1 ∧ v p (dropF (p^(i-1)) w)=0 ∧
    v q (dropF (p^(i-1)) w)=1 ∧ v r (dropF (p^(i-1)) w)=v r w := by
  have D := B.tri
  have sq := (vbound w q).trans B.sq
  have cut := lt_of_not_ge fun u => separateLevels e a d l u (by rw [d.one B.sq];omega)
  rw [dropPow a.pr 2 D.p2.symm,dropSelf a.pr,dropPow a.pr q D.pq.symm,dropPow a.pr r D.rp]
  exact ⟨towerTop e a d B l qw,by omega,by omega,rfl⟩

theorem towerStop (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (B : Tower f p q r i b) (tiny : q=3 ∨ q=5) (bf : Binary f) (bh : Binary h)
    (walk : Moves f (p^(i-1)) (r^b)) : False := by
  have D := B.tri
  obtain ⟨k,hk,ik,rk⟩ := B.anchor
  obtain ⟨G,P,bin,bad⟩ := broad (y:=y) e a D.rr D.rp D.r2 D.p2 hk ik rk walk
  have sq : n.factorization q=1 := by have := B.sq;have := d.level;have := d.pos;have := vbound y q;omega
  have qm : ¬ q ∣ r^b*p^(i-1) := by
    intro t
    rcases d.pr.dvd_mul.mp t with u|u
    · exact D.rq ((Nat.prime_dvd_prime_iff_eq d.pr D.rr).mp (d.pr.dvd_of_dvd_pow u)).symm
    exact D.pq ((Nat.prime_dvd_prime_iff_eq d.pr a.pr).mp (d.pr.dvd_of_dvd_pow u)).symm
  apply littleStop P bf (bin bh) d.ax (d.level.trans (d.one B.sq)) (bad d.bad) d.pr sq tiny qm
  intro w l qw
  obtain ⟨dy,p0,q1,vr⟩ := lowShape e a d B l qw
  rw [← dropTwice]
  apply ord2q d.pr D.q2
  · rw [dropPow D.rr 2 D.r2.symm,dy]
  · rw [dropPow D.rr q D.rq.symm,q1]
  intro s pr ne nq
  by_cases dn : s ∣ n
  · rcases (D.all _ pr dn).resolve_left ne with t|t|t
    · subst s;rw [dropPow D.rr p D.rp.symm,p0]
    · contradiction
    subst s;rw [dropSelf D.rr,vr];exact Nat.sub_eq_zero_of_le (B.tall _ l qw)
  exact lacks _ dn

end Classification
