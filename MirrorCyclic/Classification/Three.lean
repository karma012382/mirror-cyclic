import MirrorCyclic.Classification.Tower
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {R : ℕ}
theorem sameFan3 (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q R)
    (c : Context f p i z) (m : Fan f g p i z) (c' : Context f q j w) (m' : Fan f h q j w)
    (dr : v R z=v R w) (dy : v 2 z = v 2 w) : False := by
  obtain ⟨s,as,es⟩ := component a.pr w
  obtain ⟨u,au,eu⟩ := component d.pr z
  have ms := m.move e.first a as (by rw [← vdiff es];exact ctxSmall e.rev d a c')
  have mu := m'.move e.second d au (by rw [← vdiff eu];exact ctxSmall e a d c)
  have ne := noSame e a d
  have eq : O (z+s)=O (w+u) := by
    apply vsame
    intro r pr
    by_cases dn : r ∣ n
    · by_cases k : r=p
      · subst r; rw [add_comm,vstill c.1,vstill (au p pr ne),vdiff es]
      by_cases k' : r=q
      · subst r;rw [vstill (as q pr ne.symm),add_comm w,vstill c'.1,vdiff eu]
      rw [vstill (as _ pr k),vstill (au _ pr k')]
      rcases D.all _ pr dn with t|t|t|t <;> subst r <;> first | contradiction | assumption
    rw [lacks _ dn,lacks _ dn]
  exact e.exclude (ms.orbit eq).flex mu.flex (by decide) (by decide)


theorem simpleResidual (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (B : Tower f p q R i b) (sr : n.factorization R≤1) :
    ∃ k, Live f k ∧ 0<v q k ∧ v R k=0 := by
  have D := B.tri
  obtain ⟨z,c,m⟩ := oddFan e.first a D.p2
  obtain ⟨w,L,M⟩ := oddFan e.second d D.q2
  obtain ⟨qw,k,hk,jk,h⟩ := L
  have L' : Context f q j w := ⟨by assumption,k,hk,jk,h⟩
  have qk := d.pos.trans_le jk
  refine ⟨k,hk,qk,?_⟩
  by_contra! no
  have wk := h R D.rr D.rq
  have zq : v q z=0 := by have := ctxSmall e a d c;rw [d.one B.sq] at this;omega
  have zr : v R z=1 := by
    have := (vbound z R).trans sr
    by_contra! nz
    apply axisHalf e a d D B.cap B.sq m
    intro s pr ne
    by_cases dn : s ∣ n
    · rcases (D.all _ pr dn).resolve_left ne with t|t|t
      · rw [t,c.1]
      · rw [t,zq]
      rw [t];omega
    exact lacks _ dn
  have w2 := (h 2 Nat.prime_two D.q2.symm).trans (towerTop e a d B hk qk)
  have z2 : v 2 z=0 := by
    have := (vbound z 2).trans B.cap
    have := (vbound k R).trans sr
    by_contra! ne
    exact sameFan3 e a d D c m L' M (by omega) (by omega)
  have dy : v 2 (y-z)=0 := by
    have t := vsub 2 y z;rw [d.ax 2 Nat.prime_two D.q2.symm,z2] at t;omega
  have py : v p (y-z)=0 := by
    have t := vsub p y z;rw [d.ax p a.pr D.pq,c.1] at t;omega
  have qy : v q (y-z)≤v q k := by
    have t := vsub q y z;rw [d.level,zq] at t;omega
  have ry : v R (y-z)≤v R k := by have := (vbound (y-z) R).trans sr;omega
  apply m.block e d.bad
  exact doubleCover hk (vord.mp (D.divBy _ k (by omega) (by omega) qy ry)) (by omega)

theorem towerThree (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (B : Tower f p q R i b) (tiny : q=3 ∨ q=5) (bf : Binary f) (bh : Binary h)
    (sr : n.factorization R≤1) : False := by
  have D := B.tri
  obtain ⟨k,hk,qk,rk⟩ := simpleResidual e a d B sr
  by_cases yes : ∃ l, Live f l ∧ 0<v q l ∧ v R l≠0
  · obtain ⟨l,hl,ql,rl⟩ := yes
    have b1 : b=1 := by
      have := B.tall _ hl ql
      obtain ⟨w,_,_,h⟩ := B.anchor
      have := (vbound w R).trans sr;omega
    apply towerStop e a d B tiny bf bh
    rw [b1,pow_one]
    obtain ⟨dy,p0,q1,vr⟩ := lowShape e a d B hk qk
    obtain ⟨dy',p0',q1',vr'⟩ := lowShape e a d B hl ql
    apply mixedMoves D.rr hk hl (vr.trans rk) (by rw [vr'];have := (vbound l R).trans sr;omega)
    intro s pr ne
    by_cases dn : s ∣ n
    · rcases D.all s pr dn with t|t|t|t <;> subst s <;> omega
    rw [lacks _ dn,lacks _ dn]
  push Not at yes
  obtain ⟨s,P⟩ := lowPass e a
  have sq : n.factorization q=1 := by have := B.sq;have := d.level;have := d.pos;have := vbound y q;omega
  have qm : ¬ q ∣ p^(i-1) :=
    fun t => D.pq ((Nat.prime_dvd_prime_iff_eq d.pr a.pr).mp (d.pr.dvd_of_dvd_pow t)).symm
  apply littleStop P bf (fun _ => bh _) d.ax (d.level.trans (d.one B.sq)) (d.bad.slideBad s) d.pr sq tiny qm
  intro l hl ql
  obtain ⟨dy,p0,q1,vr⟩ := lowShape e a d B hl ql
  apply ord2q d.pr D.q2 dy q1
  intro s pr ne nq
  by_cases dn : s ∣ n
  · rcases (D.all _ pr dn).resolve_left ne with t|t|t
    · rw [t,p0]
    · contradiction
    rw [t,vr,yes _ hl ql]
  exact lacks _ dn

end Classification
