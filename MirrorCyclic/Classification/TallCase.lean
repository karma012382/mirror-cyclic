import MirrorCyclic.Classification.LiftBoth
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {s k l w u : ZMod n} {r : ℕ}
theorem bothSeen (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 2 y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (bf : Binary f) (bh : Binary h) (cap : n.factorization 2≤3)
    (pair : ∀ {z w}, Live f z → Live f w → z+w=y → 2<v 2 z)
    (F : Fork f (slide g s) (2^(2-1)) x k l t u) (ik : 1≤v p k) (kl : v p k≤v p l)
    (qk : v q k=1) (rk : v r k=1) (big : 5≤q) : False := by
  have P : Pass f (slide h 0) (2^0) := by
    rw [show slide h 0=h by funext x;simp [slide]];exact allThree e a
  have walk : Moves f (2^0) q := by simpa using bigMoves (i:=0) d.pr D.qq D.q2 big F.lk qk
  have dv : q*2^0 ∣ O k := by simpa using (vd D.qq).mpr qk.ge
  obtain ⟨v,Q⟩ := addPower e a D.p2 F.lk ik d.pr D.qq D.q2
    (by simpa using D.qq.odd_of_ne_two D.q2) dv P walk
  rw [pow_zero,mul_one,← pow_one q] at Q
  apply combineHigh e a d D bf bh cap pair F.lk ik qk.ge Q
  · intro w lw hi
    have := lt_of_not_ge (fun u => separateLevels e a d lw u hi.le)
    have := vbound w q;have := vbound w r
    refine ⟨by omega,by omega,by omega,?_⟩
    intro wr;by_contra! ne
    exact highOff e a d F ik kl lw hi (D.off _ _ (by omega) (by omega))
  exact fun _ => ⟨k,F.lk,ik,qk.ge,rk.ge⟩

theorem tallCase (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 2 y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (sp : n.factorization p≤2) (cap : n.factorization 2≤3) (bf : Binary f) (bh : Binary h)
    (pair : ∀ {z w}, Live f z → Live f w → z+w=y → 2<v 2 z)
    (F : Fork f (slide g s) (2^(2-1)) x k l t u) (ik : 1≤v p k) (kl : v p k≤v p l)
    (gt : v q l<v q k) : False := by
  have qk := vbound k q;have rk := vbound k r;have pk := vbound k p;have pl := vbound l p
  by_cases pos : 0<v r k
  · by_cases big : 5≤q
    · exact bothSeen e a d D sq sr bf bh cap pair F ik kl (by omega) (by omega) big
    have := Nat.odd_iff.mp (D.qq.odd_of_ne_two D.q2);have := D.qq.two_le
    have := Nat.odd_iff.mp (D.rr.odd_of_ne_two D.r2);have := D.rr.two_le;have := D.rq
    exact bothSeen e a d D.swap sr sq bf bh cap pair F ik kl (by omega) (by omega) (by omega)
  apply coverHigh e a d D bf bh cap pair F.lk ik (by omega : 0<v q k)
  · intro w lw hi
    have := lt_of_not_ge (fun u => separateLevels e a d lw u hi.le)
    have := vbound w r
    have qw : v q w=0 := by
      by_contra! no
      exact highOff e a d F ik kl lw hi (D.off _ _ (by omega) (by omega))
    exact ⟨by omega,qw.le,by omega,fun _ => qw⟩
  intro _
  by_contra! no
  have pr (w : ZMod n) (lw : Live f w) (pw : 0<v p w) : v r w=0 := by have := no w lw pw (Nat.zero_le _);omega
  have rl := pr l F.ll (by omega)
  have diff : v p k<v p l := by
    by_contra! ne
    have := lt_of_not_ge (separateLevels e a d F.ll (by omega))
    exact F.rev.noMiddle F.ll (dropDiv _ (axisDiv a.ax (by rw [a.level];omega))) (dvd_refl _)
      (D.dropped _ _ _ (by omega) ne (by omega) (by omega))
  exact unseen e a d D sq sr sp cap bf F (by omega) (by omega) (by omega) (by omega) (by omega) rl pr

end Classification
