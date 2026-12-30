import MirrorCyclic.Classification.LowStop
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h G : Word n} {k l w u : ZMod n} {r : ℕ}
theorem lowExclude (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (sp : n.factorization p≤2) (cap : n.factorization 2≤2) (bf : Binary f)
    (lz : Live f z) (lw : Live f w) (eq : z+w=y) (z2 : v 2 z=j) : False := by
  have zp := lt_of_not_ge (fun h => separateLevels e a d lz h z2.ge)
  obtain ⟨G,k,l,t,u,ik,il,F⟩ := forks e a d
  have side {k l t u : ZMod n} {q r : ℕ} (D : Trio n p q r)
      (sq : n.factorization q≤1) (sr : n.factorization r≤1)
      (F : Fork f G (2^(j-1)) x k l t u)
      (ik : 1≤v p k) (il : 1≤v p l) (le : v p k≤v p l) (gt : v q l<v q k) : False := by
    have k2 := lt_of_not_ge (separateLevels e a d F.lk ik)
    have l2 := lt_of_not_ge (separateLevels e a d F.ll il)
    have pk := vbound k p;have qk := vbound k q;have rk := vbound k r
    have pl := vbound l p;have rl := vbound l r;have rz := vbound z r;have qz := vbound z q
    have gone (c : ZMod n) (lc : Live f c) (ic : 1≤v p c) : ¬(v q z≤v q c ∧ v r z≤v r c) :=
      fun h => directHit e a d lc ic lz z2 (oddLe D _ _ (by omega) h.1 h.2)
    have nk := gone k F.lk ik;have nl := gone l F.ll il
    have r0 : v r l=0 := by
      by_contra! no
      apply levelHit e a d D.p2 F.lk F.ll lz k2 l2 z2
      intro s pr ne
      by_cases dn : s ∣ n
      · rcases D.two _ pr dn ne with h|h|h
        · subst s
          rw [vstill (by omega : v p z=0),a.level];unfold SumAt
          have := D.p2
          by_cases el : v p k=v p l
          · omega
          have lp : v p l=2 := by omega
          exact (aboveHit e a d F.lk k2 (fun u au eu => a.atLevel au (by omega)) lw lz
            ((add_comm ..).trans eq) (D.off _ _ (by omega) (by omega))).elim
        · subst s;rw [add_comm,vstill (a.ax _ pr D.pq.symm)];unfold SumAt;omega
        subst s;rw [add_comm,vstill (a.ax _ pr D.rp)];unfold SumAt;omega
      rw [lacks _ dn,lacks _ dn,lacks _ dn];exact .inr (.inr ⟨rfl,le_rfl,.inl ne⟩)
    have np : ¬v p l≤v p k := fun h => F.rev.noMiddle F.ll
      (dropDiv _ (axisDiv a.ax (by rw [a.level];omega))) (dvd_refl _)
      (D.dropped _ _ _ (by omega) h (by omega) (by omega))
    exact lowStop e a d D sq sr sp cap bf F (by omega) (by omega) (by omega)
      (by omega) (by omega) r0 lz lw eq z2
  have both {k l t u : ZMod n} (F : Fork f G (2^(j-1)) x k l t u)
      (ik : 1≤v p k) (il : 1≤v p l) (le : v p k≤v p l) : False := by
    have k2 := lt_of_not_ge (separateLevels e a d F.lk ik)
    by_cases u : v q l<v q k
    · exact side D sq sr F ik il le u
    by_cases v' : v r l<v r k
    · exact side D.swap sr sq F ik il le v'
    exact F.noMiddle F.lk (dropDiv _ (axisDiv a.ax (by rw [a.level];omega))) (dvd_refl _)
      (D.dropped _ _ _ (by omega) le (by omega) (by omega))
  exact (le_total _ _).elim (both F ik il) (both F.rev il ik)

end Classification
