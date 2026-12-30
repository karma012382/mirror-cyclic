import MirrorCyclic.Classification.ForkHigh
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h G : Word n} {k l u w : ZMod n} {r : ℕ}
theorem Trio.dropped (D : Trio n p q r) (b : ℕ) (x y : ZMod n) (lo : v 2 x≤b)
    (px : v p x≤v p y) (qx : v q x≤v q y) (rx : v r x≤v r y) :
    O (dropF (2^b) x) ∣ O (dropF (2^b) y) := by
  apply D.divBy
  · rw [dropSelf Nat.prime_two];omega
  all_goals rw [dropV _ (by positivity),dropV _ (by positivity)];omega

theorem lowQ (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (_sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (lk : Live f k) (pk : v p k=1) (qk : v q k=1) (rk : v r k=0)
    (lz : Live f z) (lw : Live f w) (eq : z+w=y) (z2 : v 2 z=j) :
    v q z=0 ∧ v r z=1 ∧ v 2 w<j ∧ v p w=0 ∧ v q w=0 ∧ v r w=1 := by
  have pz := lt_of_not_ge (fun h => separateLevels e a d lz h z2.ge)
  have k2 := lt_of_not_ge (separateLevels e a d lk pk.ge)
  have rz := unpaired e a d D lk pk lz lw eq z2
  have qz : ¬(v q k ≤ v q z ∧ v r k ≤ v r z) := fun t =>
    aboveHit e a d lk k2 (fun u au eu => a.atLevel au (eu.trans pk)) lw lz ((add_comm ..).trans eq)
      (D.off _ _ t.1 t.2)
  have H := sumAt 2 z w;rw [eq,d.level] at H;unfold SumAt at H
  have := offPair d.ax eq a.pr D.p2
  have := offPair d.ax eq D.qq D.q2
  have := offPair d.ax eq D.rr D.r2
  have := vbound z r;have := vbound z q;have := d.pos;omega

theorem cleanQ (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (_sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (lk : Live f k) (pk : v p k=1) (qk : v q k=1) (rk : v r k=0)
    (lz : Live f z) (lw : Live f w) (eq : z+w=y) (z2 : v 2 z=j) (lu : Live f u) :
    (0<v p u → v r u=0) ∧ (0<v q u → v r u=0 ∧ v 2 u<j) := by
  obtain ⟨qz,rz,w2,wp,wq,wr⟩ := lowQ e a d D _sq sr lk pk qk rk lz lw eq z2
  have k2 := lt_of_not_ge (separateLevels e a d lk pk.ge)
  have zp := lt_of_not_ge (fun h => separateLevels e a d lz h z2.ge)
  have uq := vbound u q;have ur := vbound u r
  have stop (pu : 0<v p u) : v r u=0 := by
    by_contra! no;apply directHit e a d lu pu lz z2
    exact oddLe D _ _ (by omega) (by omega) (by omega)
  refine ⟨stop,?_⟩
  intro qu
  have val : v 2 u<j := by
    by_contra! no
    have pu := lt_of_not_ge (fun h => separateLevels e a d lu h no)
    rcases no.eq_or_lt with jt|jt
    · by_cases ru : v r u=0
      · exact directHit e a d lk pk.ge lu jt.symm (oddLe D _ _ (by omega) (by omega) (by omega))
      apply levelHit e a d D.p2 lk lw lu k2 w2 jt.symm
      intro s pr ne
      by_cases dn : s ∣ n
      · rcases D.two _ pr dn ne with t|t|t
        · subst s;rw [vstill (by omega : v p u=0),a.level];unfold SumAt;omega
        · subst s;rw [add_comm,vstill (a.ax _ pr D.pq.symm)];unfold SumAt;omega
        subst s;rw [add_comm,vstill (a.ax _ pr D.rp)];unfold SumAt;omega
      rw [lacks _ dn,lacks _ dn,lacks _ dn];exact .inr (.inr ⟨rfl,le_rfl,.inl ne⟩)
    exact topHit e a d lk pk lu jt (D.off _ _ (by omega) (by omega))
  refine ⟨?_,val⟩
  by_contra! no
  have pu : v p u=0 := by by_contra! h;exact no (stop (by omega))
  apply levelHit e a d D.p2 lk lu lz k2 val z2
  intro s pr ne
  by_cases dn : s ∣ n
  · rcases D.two _ pr dn ne with t|t|t
    · subst s;rw [vstill (by omega : v p z=0),a.level];unfold SumAt;omega
    · subst s;rw [add_comm,vstill (a.ax _ pr D.pq.symm)];unfold SumAt;omega
    subst s;rw [add_comm,vstill (a.ax _ pr D.rp)];unfold SumAt;omega
  rw [lacks _ dn,lacks _ dn,lacks _ dn];exact .inr (.inr ⟨rfl,le_rfl,.inl ne⟩)

end Classification
