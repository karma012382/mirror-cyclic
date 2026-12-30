import MirrorCyclic.Classification.TallStop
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
theorem tallExclude (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (sp : n.factorization p≤2) (cap : n.factorization 2≤3) (bf : Binary f)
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
    exact tallStop e a d D sq sr sp cap bf F (by omega) (by omega) (by omega)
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

theorem tallOne (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (_sp : n.factorization p≤2) (cap : n.factorization 2≤3) (bf : Binary f) (bh : Binary h) (unit : j=1)
    (pair : ∀ {z w}, Live f z → Live f w → z+w=y → j<v 2 z) : False := by
  obtain ⟨z,w,_,_,lz,lw,_,_,eq,_⟩ := d.bad.witness
  have jp := d.pos;have jz := pair lz lw eq;have := vbound z 2
  obtain ⟨k,l,lk,ll,ik,kl,nk,nl,bad⟩ := liftOne e a d unit
  have k2 := lt_of_not_ge (separateLevels e a d lk ik)
  have l2 := lt_of_not_ge (separateLevels e a d ll (ik.trans kl))
  have p0 (w : ZMod n) (lw : Live f w) (hi : j<v 2 w) : v p w=0 := by
    have := lt_of_not_ge (fun h => separateLevels e a d lw h hi.le);omega
  have side {q r : ℕ} (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
      (qk : v q l<v q k) : False := by
    have q1 := vbound k q
    by_cases rpos : 0<v r k
    · apply oddShort e a d bf bh (by omega) lk ik (by omega) pair
      intro u lu hi;have := p0 u lu hi;have := vbound u q;have := vbound u r
      exact oddLe D _ _ (by omega) (by omega) (by omega)
    have stop (w : ZMod n) (lw : Live f w) (hi : j<v 2 w) : v q w=0 := by
      by_contra! no
      have dx : v 2 (y-w)=v 2 w := by
        rw [sub_eq_add_neg,vright (by rw [d.level,vneg];omega : v 2 y<v 2 (-w)),vneg]
      have same : O (y-w)=O w := by
        apply vsame;intro s pr
        by_cases ne : s=2
        · rwa [ne]
        rw [sub_eq_add_neg,add_comm,vstill (d.ax s pr ne),vneg]
      have ly := shell lw same.symm
      exact aboveHit e a d lk k2 bad ly lw (sub_add_cancel _ _) (D.off _ _ (by omega) (by omega))
    by_cases yes : ∃ t, Live f t ∧ 0<v p t ∧ 0<v r t
    · obtain ⟨t,lt,pt,rt⟩ := yes
      have t2 := lt_of_not_ge (separateLevels e a d lt pt)
      apply oddShort e a d bf bh (by omega) lt pt (by omega) pair
      intro u lu hi;have := p0 u lu hi;have := stop u lu hi;have := vbound u r
      exact oddLe D _ _ (by omega) (by omega) (by omega)
    push Not at yes
    obtain ⟨a',b',⟨la,pa⟩,⟨lb,db⟩,ne⟩ := mixed bf a.pr d.pr (by decide : 0<(1:ℕ)) (by decide : 0<(2:ℕ))
      ⟨lk,(vd a.pr).mpr ik⟩ ⟨lz,(vd d.pr).mpr (by omega)⟩
      (fun _ u t => separateLevels e a d u.1 ((vd a.pr).mp u.2) (by have := (vd d.pr).mp t;omega))
    have ib := (vd d.pr).mp db;have ia := (vd a.pr).mp pa
    have ra := yes a' la ia;have pb := p0 b' lb (by omega);have qb := stop b' lb (by omega)
    have da := lt_of_not_ge (separateLevels e a d la ia)
    apply ne
    apply Nat.coprime_of_dvd
    intro t pt ta tb
    have h1 : 1≤v t a' := (pt.dvd_iff_one_le_factorization (op a').ne').mp ta
    have h2 : 1≤v t b' := (pt.dvd_iff_one_le_factorization (op b').ne').mp tb
    rcases D.all t pt (ta.trans (on a')) with h|h|h|h <;> subst t <;> omega
  by_cases a1 : v q l<v q k
  · exact side D sq sr a1
  by_cases b1 : v r l<v r k
  · exact side D.swap sr sq b1
  exact nk (D.divBy _ _ (by omega) kl (by omega) (by omega))


end Classification
