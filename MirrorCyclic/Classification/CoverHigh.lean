import MirrorCyclic.Classification.AddPower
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
theorem combineHigh (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 2 y)
    (D : Trio n p q r) (bf : Binary f) (bh : Binary h) (cap : n.factorization 2≤3)
    (pair : ∀ {z w}, Live f z → Live f w → z+w=y → 2<v 2 z)
    (lk : Live f k) (ik : i≤v p k) (bq : b≤v q k) (P : Pass f (slide h s) (q^b))
    (hi : ∀ u, Live f u → 2<v 2 u → v p u=0 ∧ v q u≤b ∧ v r u≤1 ∧ (0<v r u → v q u=0))
    (see : (∃ u, Live f u ∧ 2<v 2 u ∧ 0<v r u) →
      ∃ l, Live f l ∧ i≤v p l ∧ b≤v q l ∧ 1≤v r l) : False := by
  have od := Odd.pow (n:=b) (D.qq.odd_of_ne_two D.q2)
  have off (u : ZMod n) (lu : Live f u) (du : 2<v 2 u) (t : ℕ) (pr : t.Prime) (ne : t≠2) (tr : t≠r) :
      v t (dropF (q^b) u)=0 := by
    obtain ⟨pu,qu,_,_⟩ := hi u lu du
    by_cases tq : t=q
    · subst t;rw [dropSelf D.qq];omega
    rw [dropPow D.qq _ tq]
    by_cases dn : t ∣ n
    · rcases D.two _ pr dn ne with h|h|h <;> subst t <;> omega
    exact lacks _ dn
  by_cases yes : ∃ u, Live f u ∧ 2<v 2 u ∧ 0<v r u
  case neg =>
    push Not at yes
    apply highDrop e a d bf bh cap lk ik od ((vd D.qq).mpr bq) P pair
    intro u lu du t pt ne
    by_cases tr : t=r
    · subst t;rw [dropPow D.qq r D.rq];have := yes u lu du;omega
    exact off u lu du t pt ne tr
  obtain ⟨l,ll,il,ql,rl⟩ := see yes
  obtain ⟨u,lu,du,ru⟩ := yes
  have md : r*q^b ∣ O l := (Nat.Coprime.pow_right _ (Nat.coprime_primes D.rr D.qq |>.mpr D.rq)).mul_dvd_of_dvd_of_dvd
    ((D.rr.dvd_iff_one_le_factorization (op l).ne').mpr rl) ((vd D.qq).mpr ql)
  have walk : Moves f (q^b) r := by
    have r1 : v r u=1 := by have := hi u lu du;omega
    by_cases big : 5≤r
    · simpa using bigMoves (i:=b) D.qq D.rr D.rq big lu r1
    by_cases bare : ∃ w, Live f w ∧ 2<v 2 w ∧ v r w=0
    · obtain ⟨w,lw,dw,rw'⟩ := bare
      apply mixedMoves D.rr lw lu (by rw [dropPow D.qq _ D.rq,rw']) (by rw [dropPow D.qq _ D.rq,r1])
      intro t pr tr
      by_cases ne : t=2
      · subst t;rw [dropDy od,dropDy od];have := vbound u 2;have := vbound w 2;omega
      rw [off w lw dw t pr ne tr,off u lu du t pr ne tr]
    push Not at bare
    exfalso
    apply stop24 d e.second bf bh pair
    have r3 : r=3 := by have := Nat.odd_iff.mp (D.rr.odd_of_ne_two D.r2);have := D.rr.two_le;omega
    subst r
    intro c lc dc
    have := bare c lc dc
    obtain ⟨pc,qc,rc,qr⟩ := hi c lc dc
    have r1 : v 3 c=1 := by omega
    have dTwo : v 2 (dropF (2^1) c)=2 := by rw [dropSelf d.pr];have := vbound c 2;omega
    have h3 : v 3 (dropF (2^1) c)=1 := by rw [dropPow d.pr _ D.r2,r1]
    have div : O (dropF (2^1) c) ∣ 12 := by
      rw [← Nat.factorization_prime_le_iff_dvd (op _).ne' (by decide)]
      intro t pt
      change v t _ ≤ _
      by_cases ne : t=2
      · subst t;rw [dTwo,← Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 12≠0)];decide
      rw [dropPow d.pr _ ne]
      by_cases dn : t ∣ n
      · rcases D.two _ pt dn ne with h|h|h
        · rw [h,pc];omega
        · rw [h,qr (by omega)];omega
        rw [h,r1,← Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 12≠0)];decide
      rw [lacks c dn];omega
    exact Nat.dvd_antisymm div ((show Nat.Coprime (2^2) (3^1) by decide).mul_dvd_of_dvd_of_dvd
      ((vd d.pr).mpr dTwo.ge) ((vd Nat.prime_three).mpr h3.ge))
  have od' := (D.rr.odd_of_ne_two D.r2).mul od
  obtain ⟨t,Q⟩ := addPower e a D.p2 ll il D.qq D.rr D.rq od' md P walk
  apply highDrop e a d bf bh cap ll il od' md Q pair
  intro w lw dw t pt ne
  rw [← dropTwice,← pow_one r,dropV _ (pow_ne_zero 1 D.rr.ne_zero)]
  by_cases tr : t=r
  · subst t;rw [D.rr.factorization_pow,Finsupp.single_eq_same,dropPow D.qq _ D.rq];have := hi w lw dw;omega
  rw [off w lw dw t pt ne tr,Nat.zero_sub]

theorem coverHigh (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 2 y)
    (D : Trio n p q r) (bf : Binary f) (bh : Binary h) (cap : n.factorization 2≤3)
    (pair : ∀ {z w}, Live f z → Live f w → z+w=y → 2<v 2 z)
    (lk : Live f k) (ik : i≤v p k) (bq : b<v q k)
    (hi : ∀ u, Live f u → 2<v 2 u → v p u=0 ∧ v q u≤b ∧ v r u≤1 ∧ (0<v r u → v q u=0))
    (see : (∃ u, Live f u ∧ 2<v 2 u ∧ 0<v r u) →
      ∃ l, Live f l ∧ i≤v p l ∧ b≤v q l ∧ 1≤v r l) : False := by
  obtain ⟨s,P⟩ := smallPower e a D.p2 lk ik D.qq D.q2 bq
  exact combineHigh e a d D bf bh cap pair lk ik bq.le P hi see

end Classification
