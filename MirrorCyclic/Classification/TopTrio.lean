import MirrorCyclic.Classification.CoverHigh
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {s k l w : ZMod n} {r : ℕ}
theorem topTrio (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (bound : n.factorization p≤ i) (sr : n.factorization r≤1)
    (sq : n.factorization q≤2) (cap : n.factorization 2≤3) (bf : Binary f) (bh : Binary h) (one : i=1 ∨ n.factorization q≤1) : False := by
  have h := capTrio e a d D bound sr sq cap bf bh
  have j2 : j=2 := by omega
  subst j
  obtain ⟨k,l,hk,hl,pk,pl,rk,rl,ql⟩ := lineCut e a d D bound sr
  have pair {z w : ZMod n} (lz : Live f z) (lw : Live f w) (eq : z+w=y) : 2<v 2 z := by
    have no {z w : ZMod n} (lz : Live f z) (lw : Live f w) (eq : z+w=y) (dz : v 2 z=2) : False := by
      have := unpaired e a d D hk pk lz lw eq dz
      have := unpaired e a d D hl pl lz lw eq dz;have := vbound z r;omega
    by_contra! le
    have z2 : v 2 z≠2 := no lz lw eq
    have w2 : v 2 w≠2 := no lw lz ((add_comm ..).trans eq)
    have H := sumAt 2 z w;rw [eq,d.level] at H;unfold SumAt at H;omega
  have hi (u : ZMod n) (lu : Live f u) (ju : 2<v 2 u) :
      v p u< i ∧ v q u<v q k ∧ (v q u<v q l ∨ v r u=0) := by
    have x := lt_of_not_ge (fun le => separateLevels e a d lu le ju.le)
    have y : ¬(v q k≤v q u ∧ v r k≤v r u) := fun t => topHit e a d hk pk lu ju (D.off _ _ t.1 t.2)
    have z : ¬(v q l≤v q u ∧ v r l≤v r u) := fun t => topHit e a d hl pl lu ju (D.off _ _ t.1 t.2)
    omega
  by_cases hl0 : v q l=0
  · rcases one with ip|q1
    · obtain ⟨s,P⟩ := smallPower e a D.p2 hk pk.ge D.qq D.q2 (by omega : v q k-1<v q k)
      apply highDrop e a d bf bh cap hk pk.ge (Odd.pow (D.qq.odd_of_ne_two D.q2))
        ((vd D.qq).mpr (Nat.sub_le (v q k) 1)) P pair
      intro u lu ju t pt ne
      have := hi u lu ju
      by_cases tq : t=q
      · subst t;rw [dropSelf D.qq];omega
      rw [dropPow D.qq _ tq]
      by_cases dn : t ∣ n
      · rcases D.two _ pt dn ne with h|h|h <;> subst t <;> omega
      exact lacks _ dn
    obtain ⟨s,P⟩ := lowPass e a
    apply highDrop e a d bf bh cap hk pk.ge (Odd.pow (D.pp.odd_of_ne_two D.p2))
      ((vd D.pp).mpr (by omega)) P pair
    intro u lu ju t pt ne
    have := hi u lu ju;have := vbound k q
    by_cases tp : t=p
    · subst t;rw [dropSelf D.pp];omega
    rw [dropPow D.pp _ tp]
    by_cases dn : t ∣ n
    · rcases D.two _ pt dn ne with h|h|h <;> subst t <;> omega
    exact lacks _ dn
  have := vbound k q
  apply coverHigh e a d D bf bh cap pair hk pk.ge ql
  · intro u lu du;have := hi u lu du;have := vbound u r;omega
  exact fun _ => ⟨l,hl,pl.ge,le_rfl,rl.ge⟩

end Classification
