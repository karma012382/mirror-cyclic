import MirrorCyclic.Classification.SquareOdd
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
theorem rival (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) : ∃ k, Live f k ∧ v p k=i ∧ v q k=1 ∧ v r k=0 := by
  classical
  by_contra! no
  obtain ⟨t,P⟩ := lowPass e.rev d
  obtain ⟨w,hw,iw⟩ := a.hit
  let S := univ.filter (fun k => Live f k ∧ i≤v p k)
  obtain ⟨k,hk,maxi⟩ := S.exists_max_image (fun k => v q k+v r k)
    ⟨w,mem_filter.mpr ⟨mem_univ _,hw,iw⟩⟩
  obtain ⟨lk,ik⟩ := (mem_filter.mp hk).2
  have ip := a.pos
  have bits (z : ZMod n) (l : Live f z) (iz : i≤v p z) :
      v p z=i ∧ v q z≤v r z ∧ v r z≤1 := by
    have pp := (vbound z p).trans sp
    have qq := (vbound z q).trans sq
    have rr := (vbound z r).trans sr
    have := no z l (by omega)
    omega
  obtain ⟨pk,qk,rk⟩ := bits k lk ik
  apply a.bad.slideBad t
  apply chainFix P a.ax a.level lk (cutDy e a d lk ik)
  intro s ls is'
  obtain ⟨ps,qs,rs⟩ := bits s ls is'
  have := maxi s (mem_filter.mpr ⟨mem_univ _,ls,is'⟩)
  apply D.divBy
  · rw [cutDy e a d ls is'];omega
  · rw [dropPow Nat.prime_two p D.p2,dropPow Nat.prime_two p D.p2];omega
  · rw [dropPow Nat.prime_two q D.q2,dropPow Nat.prime_two q D.q2];omega
  rw [dropPow Nat.prime_two r D.r2,dropPow Nat.prime_two r D.r2];omega

theorem extraGap (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (l : Live f w) :
    (j<v 2 w → v q w=0) ∧ (v 2 w=j → v q w=1) := by
  constructor
  · intro gt
    obtain ⟨k,hk,pk,qk,rk⟩ := rival e a d D sp sq sr
    have low := lt_of_not_ge (fun le => separateLevels e a d hk pk.ge le)
    obtain ⟨z,az,ez⟩ := component a.pr k
    have m := (liftBad e.first a hk pk ez (fun s pr ne => by rw [sub_eq_add_neg,vstill (az.neg _ pr ne)])).2
    have v2 : v 2 (k-z)=v 2 k := by rw [sub_eq_add_neg,vstill (az.neg _ Nat.prime_two D.p2.symm)]
    have vq : v q (k-z)=1 := by rw [sub_eq_add_neg,vstill (az.neg _ D.qq D.pq.symm),qk]
    have vr : v r (k-z)=0 := by rw [sub_eq_add_neg,vstill (az.neg _ D.rr D.rp),rk]
    by_contra! no
    have dy := vsub 2 y (k-z);rw [d.level,v2] at dy
    have dz := D.divBy (k-z) w (by omega) (by omega) (by omega) (by omega)
    apply m.block3 e d.bad
    exact doubleCover l (fun s pr => (vsub ..).trans (max_le
      (vord.mp (axisDiv d.ax (d.level.le.trans gt.le)) s pr) (vord.mp dz s pr))) (.inr (by omega))
  intro eq
  obtain ⟨k,hk,pk,rk,qk⟩ := rival e a d D.swap sp sr sq
  have wp := lt_of_not_ge (fun le => separateLevels e a d l le eq.ge)
  have wq := (vbound w q).trans sq
  have wr := (vbound w r).trans sr
  by_contra! no
  obtain ⟨z,az,ez⟩ := component Nat.prime_two w
  have l' : Live f (w-z+y) := by
    apply shell l
    apply vsame
    intro s pr
    by_cases ne : s=2
    · subst s;rw [add_comm,vstill ez,d.level,eq]
    rw [vstill (d.ax _ pr ne),sub_eq_add_neg,vstill (az.neg _ pr ne)]
  have dy : v 2 (y-x-(w-z+y))=0 := by
    rw [show y-x-(w-z+y)= -(w-z)+ -x by abel,vstill (a.ax.neg _ Nat.prime_two D.p2.symm),vneg,ez]
  have low := lt_of_not_ge (fun le => separateLevels e a d hk pk.ge le)
  have div := D.divBy (w-z) k (by omega)
    (by rw [sub_eq_add_neg,vstill (az.neg _ a.pr D.p2)];omega)
    (by rw [sub_eq_add_neg,vstill (az.neg _ D.qq D.q2)];omega)
    (by rw [sub_eq_add_neg,vstill (az.neg _ D.rr D.r2)];omega)
  have reach : Reach f 2 (y-x-(w-z+y)) := by
    apply doubleCover hk _ (by omega)
    intro s pr
    rw [show y-x-(w-z+y)= -(w-z)+ -x by abel]
    exact (vadd ..).trans (max_le (by rw [vneg];exact vord.mp div _ pr)
      (by rw [vneg];exact vord.mp (axisDiv a.ax (a.level.trans pk.symm).le) _ pr))
  exact e.separate a.bad d.bad (by simpa using (oneR l').add reach)

end Classification
