import MirrorCyclic.Classification.Lift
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
structure Trio (n p q r : ℕ) : Prop where
  pp : p.Prime
  qq : q.Prime
  pq : p≠q
  p2 : p≠2
  q2 : q≠2
  all : ∀ s : ℕ, s.Prime → s ∣ n → s=2 ∨ s=p ∨ s=q ∨ s=r
  rr : r.Prime
  r2 : r≠2
  rp : r≠p
  rq : r≠q

theorem offPair (a : axis p y) (eq : z+w=y) (pr : r.Prime) (ne : r≠p) : v r z=v r w := by
  have h := sumAt r z w
  rw [eq,a _ pr ne] at h
  unfold SumAt at h;omega

theorem noBelow (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (cap : n.factorization 2≤1) (hk : Live f k) (ik : i ≤ v p k)
    (hz : Live f z) (eq : z+w=y) (w2 : v 2 w=0)
    (le : ∀ r : ℕ, r.Prime → r≠2 → v r w≤v r k) : False := by
  have p2 := noSame e a d
  have k2 : v 2 k=0 := by
    have := lt_of_not_ge (fun le => separateLevels e a d hk ik le)
    have := cap1 cap d;omega
  have x2 := a.ax 2 Nat.prime_two p2.symm
  have reach : Reach f 2 (y-x-z) := by
    rw [show y-x-z=w-x by rw [← eq];abel]
    apply doubleCover hk _ (.inl k2)
    intro r pr
    refine (vsub ..).trans (max_le ?_ ?_)
    · by_cases ne : r=2
      · subst r;omega
      exact le _ pr ne
    exact vord.mp (axisDiv a.ax (a.level.le.trans ik)) r pr
  exact e.separate a.bad d.bad (by simpa using (oneR hz).add reach)

theorem noAbove (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (hk : Live f k) (k2 : v 2 k=0) (bad : ∀ u, axis p u → v p u=v p k → Bad f g u)
    (hz : Live f z) (hw : Live f w) (eq : z+w=y)
    (le : ∀ r : ℕ, r.Prime → r≠2 → r≠p → v r k≤v r w) : False := by
  have p2 := noSame e a d
  obtain ⟨s,as,es⟩ := component a.pr k
  have reach : Reach f 2 (y- -s-k) := by
    rw [show y- -s-k=y+ -(k-s) by abel]
    apply twoCover hz hw
    intro r pr
    by_cases ne : r=2
    · subst r
      have u := sumAt 2 z w
      rw [eq] at u
      rwa [vstill (by rw [vneg,sub_eq_add_neg,vstill (as.neg 2 pr p2.symm),k2] : v 2 (-(k-s))=0)]
    rw [add_comm,vstill (d.ax r pr ne),vneg]
    refine .inr (.inr ⟨offPair d.ax eq pr ne,?_,.inl ne⟩)
    rw [offPair d.ax eq pr ne]
    by_cases rp : r=p
    · subst r;rw [es];omega
    rw [sub_eq_add_neg,vstill (as.neg r pr rp)]
    exact le _ pr ne rp
  exact e.separate (bad (-s) as.neg (by rw [vneg,← vdiff es])) d.bad (by simpa using (oneR hk).add reach)

theorem Trio.divBy (D : Trio n p q r) (x y : ZMod n)
    (dy : v 2 x≤v 2 y) (pv : v p x≤v p y) (qv : v q x≤v q y) (rv : v r x≤v r y) :
    O x ∣ O y := by
  apply vord.mpr
  intro s pr
  by_cases dn : s ∣ n
  · rcases D.all s pr dn with w|w|w|w <;> rwa [w]
  rw [lacks x dn];omega


end Classification
