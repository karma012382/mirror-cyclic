import MirrorCyclic.Classification.ThreeColors
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w : ZMod n} {r : ℕ}
theorem noCrown3 (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q 1 y)
    (D : Trio n p q r) (cap : n.factorization 2≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (lk : Live f k) (ik : i≤v p k) (rk : v r k=1) :
    ∃ l, Live f l ∧ v p k<v p l := by
  by_contra! peak
  obtain ⟨s,P⟩ := spin (passOne e.rev d) a.pr D.p2 k ik (noSpin e a d D cap sq sr)
  apply a.bad.slideBad s
  have dy (w : ZMod n) : v 2 (dropF 2 w)=0 := by
    rw [dropV _ (by decide : (2:ℕ)≠0),Nat.prime_two.factorization_self];have := vbound w 2;omega
  apply orbitFix P a.ax a.level lk (dy k)
  intro w lw iw
  apply D.divBy
  · rw [dy,dy]
  · rw [dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0)]
    have := peak w lw;omega
  · rw [dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0)]
    have := lt_of_not_ge (separateLevels e a d lw iw);omega
  rw [dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0)]
  have := vbound w r;omega

theorem forkF (e : Exchange f g h) (a : Fail f g p 2 x) (d : Fail f h q 1 y)
    (D : Trio n p q r) (cap : n.factorization 2≤1) (sp : n.factorization p≤3)
    (sq : n.factorization q≤1) (sr : n.factorization r≤1) (lk : Live f k) (ik : 2≤v p k) :
    (v p k=2 ∧ v r k=1 ∨ v p k=3 ∧ v r k=0) ∧ v q k=0 := by
  have kp := (vbound k p).trans sp
  have kr := (vbound k r).trans sr
  have kq := lt_of_not_ge (separateLevels e a d lk ik)
  refine ⟨?_,by omega⟩
  by_cases rk : v r k=1
  · obtain ⟨l,_,h⟩ := noCrown3 e a d D cap sq sr lk ik rk
    have := vbound l p;omega
  by_contra! no
  obtain ⟨z,c,m,R⟩ := exactFan e.first a lk (by omega)
  apply axisHalf e a d D cap sq m
  intro t pr t2
  by_cases dn : t ∣ n
  · rcases D.two _ pr dn t2 with ht|ht|ht
    · rw [ht,c.1]
    · subst t;rw [R _ pr D.pq.symm];omega
    subst t;rw [R _ pr D.rp];omega
  exact lacks _ dn

theorem topParity (e : Exchange f g h) (a : Fail f g p 2 x) (d : Fail f h q 1 y)
    (D : Trio n p q r) (cap : n.factorization 2≤1) (sp : n.factorization p≤3)
    (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (lk : Live f k) (ik : 2<v p k) (ll : Live f l) (il : 2<v p l) :
    v 2 k=v 2 l := by
  obtain ⟨K,qk⟩ := forkF e a d D cap sp sq sr lk ik.le
  obtain ⟨L,ql⟩ := forkF e a d D cap sp sq sr ll il.le
  obtain ⟨w,lw,jw⟩ := d.hit
  have w2 := towerTop e a d (narrowTower e a d D cap sq sr) lw jw
  have wr := noTwoR e a d D cap sq sr lw jw
  have wp := lt_of_not_ge fun le => separateLevels e a d lw le jw
  obtain ⟨u,au,eu⟩ := component d.pr w
  have u1 : v q u=1 := by have := vdiff eu;have := vbound w q;omega
  by_contra ne
  apply e.separate a.bad (d.atLevel au u1)
  have pair : Reach f 2 (u-x-w) := by
    apply twoCover lk ll
    intro t pr
    have B := vsub t (u-x) w
    have C := vsub t u x
    unfold SumAt
    by_cases dn : t ∣ n
    · rcases D.all _ pr dn with h|h|h|h
      · subst t
        have := au _ pr D.q2.symm;have := a.ax _ pr D.p2.symm
        have := (vbound k 2).trans cap;have := (vbound l 2).trans cap
        have R : v 2 (u-x-w)=1 := by rw [sub_eq_add_neg,add_comm,vstill (by omega : v 2 (u-x)=0),vneg,w2]
        omega
      · subst t;have := vbound (u-x-w) p;have := D.p2;omega
      · subst t;rw [sub_right_comm,sub_eq_add_neg,vstill (a.ax.neg _ pr D.pq.symm),← vneg q (u-w),neg_sub,eu]
        omega
      subst t;have := au _ pr D.rq;have := a.ax _ pr D.rp;have := D.r2;omega
    rw [lacks k dn,lacks l dn,lacks (u-x-w) dn];omega
  simpa using pair.add (oneR lw)

end Classification
