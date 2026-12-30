import MirrorCyclic.Classification.DyActs
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h G : Word n} {r s M : ℕ} {k l w u c : ZMod n}
theorem noHalfTwin (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Quad n p q r s) (lk : Live f k) (pk : v p k=1) (qk : v q k=0) (rk : v r k=1) (sk : v s k=0)
    (lz : Live f z) (z2 : v 2 z=j) (qz : v q z=1) (rz : v r z=0) (sz : v s z=0)
    (lw : Live f w) (eq : z+w=y) (lc : Live f c) (qc : 0<v q c) (rc : 0<v r c) (sc : v s c=0) : False := by
  have mw := sumAt 2 z w;rw [eq,d.level] at mw;unfold SumAt at mw
  have wz := d.pos;have w2 : v 2 w<j := by omega
  have pz := lt_of_not_ge (fun h => separateLevels e a d lz h z2.ge)
  have := offPair d.ax eq D.pp D.p2;have := offPair d.ax eq D.qq D.q2
  have := offPair d.ax eq D.rr D.r2;have := offPair d.ax eq D.ss D.s2
  have := D.hi c
  have pc : v p c=0 := by
    by_contra! h
    apply directHit e a d lc (by omega) lz z2
    intro t pt t2
    by_cases tp : t=p
    · subst t;omega
    exact D.off _ _ (by omega) (by omega) (by omega) t pt t2 tp
  have k2 := lt_of_not_ge (separateLevels e a d lk pk.ge)
  rcases lt_trichotomy (v 2 c) j with low|mid|hi
  · apply levelHit e a d D.p2 lk lc lz k2 low z2
    intro t pt ne
    by_cases dn : t ∣ n
    · rcases (D.all _ pt dn).resolve_left ne with h|h|h|h
      · subst t;rw [vstill (by omega : v p z=0),a.level];unfold SumAt;omega
      · subst t;rw [add_comm,vstill (a.ax _ pt D.pq.symm)];unfold SumAt;omega
      · subst t;rw [add_comm,vstill (a.ax _ pt D.pr.symm)];unfold SumAt;omega
      subst t;rw [add_comm,vstill (a.ax _ pt D.ps.symm)];unfold SumAt;omega
    rw [lacks _ dn,lacks _ dn,lacks _ dn];unfold SumAt;omega
  · apply levelHit e a d D.p2 lk lw lc k2 w2 mid
    intro t pt ne
    by_cases dn : t ∣ n
    · rcases (D.all _ pt dn).resolve_left ne with h|h|h|h
      · subst t;rw [vstill (by omega : v p c=0),a.level];unfold SumAt;omega
      · subst t;rw [add_comm,vstill (a.ax _ pt D.pq.symm)];unfold SumAt;omega
      · subst t;rw [add_comm,vstill (a.ax _ pt D.pr.symm)];unfold SumAt;omega
      subst t;rw [add_comm,vstill (a.ax _ pt D.ps.symm)];unfold SumAt;omega
    rw [lacks _ dn,lacks _ dn,lacks _ dn];unfold SumAt;omega
  exact topHit e a d lk pk lc hi (D.off _ _ (by omega) (by omega) (by omega))

theorem noTrident (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Quad n p q r s) (cap : n.factorization 2≤2) (bf : Binary f)
    (hn : n=2^2*M) (od : Odd M)
    (F : Fork f G (2^(j-1)) x k l t u)
    (pk : v p k=1) (qk : v q k=0) (rk : v r k=1) (sk : v s k=0)
    (pl : v p l=1) (ql : v q l=0) (rl : v r l=0) (sl : v s l=1)
    (lz : Live f z) (z2 : v 2 z=j) (qz : v q z=1) (rz : v r z=0) (sz : v s z=0)
    (lw : Live f w) (eq : z+w=y) : False := by
  have pz := lt_of_not_ge (fun h => separateLevels e a d lz h z2.ge)
  have sep (c : ZMod n) (lc : Live f c) (pc : 0<v p c) : v q c=0 := by
    by_contra! no
    apply directHit e a d lc pc lz z2
    intro t pt t2
    by_cases tp : t=p
    · subst t;omega
    exact D.off _ _ (by omega) (by omega) (by omega) t pt t2 tp
  have zk := lt_of_not_ge (separateLevels e a d F.lk pk.ge)
  have zl := lt_of_not_ge (separateLevels e a d F.ll pl.ge)
  have := vbound z 2
  apply dyActs D cap bf hn od F.lk pk rk sk F.ll pl sl rl lz qz.ge rz _ _ sep
    (fun c lc pc => by have := lt_of_not_ge (separateLevels e a d lc pc);omega)
  · intro c lc qc
    have := D.hi c
    rcases lt_trichotomy (v r c) (v s c) with lt|eq'|gt
    · exact (noHalfTwin e a d D.turn F.ll pl ql sl rl lz z2 qz sz rz lw eq lc qc (by omega) (by omega)).elim
    · exact eq'
    exact (noHalfTwin e a d D F.lk pk qk rk sk lz z2 qz rz sz lw eq lc qc (by omega) (by omega)).elim
  intro c lc pc
  have := D.hi c;have := sep c lc pc
  let m := 2^(j-1)
  have cut (b w : ZMod n) (lo : v 2 b<j) (pb : v p b≤v p w) (qb : v q b≤v q w)
      (rb : v r b≤v r w) (sb : v s b≤v s w) : O (dropF m b) ∣ O (dropF m w) := by
    unfold m;apply D.divBy
    · rw [dropSelf d.pr];omega
    all_goals rw [dropV _ (by positivity),dropV _ (by positivity)];omega
  have dy := lt_of_not_ge (separateLevels e a d lc pc)
  by_contra! ne
  by_cases lt : v r c=0
  · exact F.noMiddle lc (dropDiv _ (axisDiv a.ax (by rw [a.level];omega)))
      (cut _ _ dy (by omega) (by omega) (by omega) (by omega))
      (cut _ _ dy (by omega) (by omega) (by omega) (by omega))
  exact F.noLarger (dropDiv _ (axisDiv a.ax (a.level.trans pk.symm).le))
    (dropDiv _ (axisDiv a.ax (a.level.trans pl.symm).le)) lc (cutDy e a d lc pc)
    (cut _ _ zk (by omega) (by omega) (by omega) (by omega))
    (cut _ _ zl (by omega) (by omega) (by omega) (by omega))

end Classification
