import MirrorCyclic.Classification.Exact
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
theorem sideForces (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
    (hk : Live f k) (ik : i≤v p k) : 0<v r k := by
  classical
  have vp : v p k=i := by have := a.pos;have := vbound k p;omega
  have vq : v q k=0 := by have := lt_of_not_ge (separateLevels e a d hk ik);rw [d.one sq] at this;omega
  by_contra! no
  obtain ⟨z,az,ez⟩ := component Nat.prime_two k
  have zk := (vdiff ez).symm
  have rest (s : ℕ) (pr : s.Prime) (s2 : s≠2) (ne : s≠p) : v s k=0 := by
    by_cases dn : s ∣ n
    · rcases ((D.all _ pr dn).resolve_left s2).resolve_left ne with t|t
      · rw [t,vq]
      rw [t];omega
    exact lacks _ dn
  have m : Flex f g 3 z := by
    refine (liftBad e.first a hk vp (az _ a.pr D.p2) ?_).2
    intro s pr ne
    by_cases s2 : s=2
    · subst s;exact zk
    rw [az s pr s2,rest s pr s2 ne]
  have dy : 0<v 2 k := by
    by_contra! h
    have zero : z=0 := zeroV fun s pr => by
      by_cases ne : s=2
      · subst s;omega
      exact az s pr ne
    exact m.block3 e d.bad (by simpa [zero] using d.bad.reach)
  have high (w : ZMod n) (lw : Live f w) (jw : j≤v q w) : v 2 w≤v 2 k := by
    by_contra! gt
    have uy := axisDiv d.ax (d.level.le.trans jw)
    have uz := axisDiv az (zk.le.trans gt.le)
    have l := vsub 2 y z
    rw [d.ax _ Nat.prime_two D.q2.symm] at l
    exact m.block3 e d.bad (doubleCover lw (fun s pr =>
      (vsub _ _ _).trans (max_le (vord.mp uy s pr) (vord.mp uz s pr))) (.inr (by omega)))
  obtain ⟨G,P,bad⟩ := sideFull (y:=y) e a D.p2 hk vp dy az zk rest
  obtain ⟨t,lt,jt⟩ := d.hit
  let S := univ.filter (fun k => Live f k ∧ j≤v q k)
  obtain ⟨w,hw,maxi⟩ := S.exists_max_image (v r) ⟨t,mem_filter.mpr ⟨mem_univ _,lt,jt⟩⟩
  obtain ⟨lw,jw⟩ := (mem_filter.mp hw).2
  have cut (s : ZMod n) (ls : Live f s) (js : j≤v q s) : v p s=0 := by
    have := lt_of_not_ge fun u => separateLevels e a d ls u js
    rw [a.one sp] at this;omega
  apply bad d.bad
  apply chainFix P d.ax d.level lw (by rw [dropSelf Nat.prime_two];exact Nat.sub_eq_zero_of_le (high _ lw jw))
  intro s ls js
  apply D.divBy
  · rw [dropSelf Nat.prime_two,dropSelf Nat.prime_two,Nat.sub_eq_zero_of_le (high _ ls js)];omega
  · rw [dropPow Nat.prime_two p D.p2,cut s ls js];omega
  · rw [dropPow Nat.prime_two q D.q2,dropPow Nat.prime_two q D.q2]
    have := (vbound s q).trans sq;have := d.pos;omega
  rw [dropPow Nat.prime_two r D.r2,dropPow Nat.prime_two r D.r2]
  exact maxi s (mem_filter.mpr ⟨mem_univ _,ls,js⟩)

theorem squareOddAll (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) : False := by
  obtain ⟨z,c,m⟩ := oddFan e.first a D.p2
  obtain ⟨w,l,u⟩ := oddFan e.second d D.q2
  have aux {p q i j : ℕ} {x y z w : ZMod n} {g h : Word n} (e : Exchange f g h)
      (a : Fail f g p i x) (d : Fail f h q j y) (D : Trio n p q r)
      (sp : n.factorization p≤1) (sq : n.factorization q≤1)
      (c : Context f p i z) (m : Fan f g p i z) (l : Context f q j w) :
      v r z=1 ∧ v 2 w≤v 2 z := by
    obtain ⟨pz,k,lk,ik,hk⟩ := c
    obtain ⟨_,t,lt,jt,ht⟩ := l
    have rk := sideForces e a d D sp sq lk ik
    have rt := sideForces e.rev d a D.flip sq sp lt jt
    have vr : v r z=1 := by rw [hk _ D.rr D.rp];have := vbound k r;omega
    refine ⟨vr,?_⟩
    rw [ht _ Nat.prime_two D.q2.symm]
    by_contra! gt
    apply m.block e d.bad
    have zg := D.divBy z t gt.le (by omega) (by rw [hk _ d.pr D.pq.symm];have := lt_of_not_ge (separateLevels e a d lk ik);omega) (by omega)
    have dy := vsub 2 y z;rw [d.ax _ Nat.prime_two D.q2.symm] at dy
    exact doubleCover lt (fun s pr => (vsub ..).trans (max_le
      (vord.mp (axisDiv d.ax (d.level.le.trans jt)) s pr) (vord.mp zg s pr))) (.inr (by omega))
  obtain ⟨oz,le⟩ := aux e a d D sp sq c m l
  obtain ⟨ow,ge⟩ := aux e.rev d a D.flip sq sp l u c
  exact sameFan3 e a d D c m l u (oz.trans ow.symm) (ge.antisymm le)

end Classification
