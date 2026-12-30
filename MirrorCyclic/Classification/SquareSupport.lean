import MirrorCyclic.Classification.Swap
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
theorem levelHit (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (p2 : p≠2) (lk : Live f k) (ll : Live f l) (lw : Live f w)
    (k2 : v 2 k<j) (l2 : v 2 l<j) (w2 : v 2 w=j)
    (test : ∀ s : ℕ, s.Prime → s≠2 → SumAt s (v s k) (v s l) (v s (x+w))) : False := by
  obtain ⟨z,az,ez⟩ := component Nat.prime_two (y-x-w-k-l)
  have x2 := a.ax _ Nat.prime_two p2.symm
  have eq : v 2 (w+z)=j := by
    have t : v 2 (w+z-(y-x-k-l))=0 := by rw [show w+z-(y-x-k-l)= -(y-x-w-k-l-z) by abel,vneg,ez]
    rw [vdiff t,show y-x-k-l=y+ -(x+k+l) by abel,vleft _ ,d.level]
    rw [vneg];have t := vadd 2 x k;have s := vadd 2 (x+k) l;rw [d.level];omega
  have L := shiftShell lw az (eq.trans w2.symm)
  have reach : Reach f 2 (y-x-(w+z)) := by
    apply twoCover lk ll
    intro s pr
    by_cases ne : s=2
    · subst s
      have q : v 2 (y-x-(w+z)-(k+l))=0 := by rw [show y-x-(w+z)-(k+l)=y-x-w-k-l-z by abel,ez]
      rw [vdiff q];exact sumAt 2 k l
    rw [show y-x-(w+z)= -(x+w)+(y-z) by abel,vstill ((d.ax.sub az) _ pr ne),vneg]
    exact test _ pr ne
  exact e.separate a.bad d.bad (by simpa using (oneR L).add reach)

theorem squareSupport (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (lw : Live f w) :
    v 2 w≠j ∧ (0<v q w → v r w=0) ∧ (v q w=0 → v r w=0 → v p w=0) := by
  obtain ⟨G,k,l,t,u,pk,pl,qk,ql,rk,rl,F⟩ := squareFork e a d D sp sq sr
  let m := 2^(j-1)
  have ip := a.one sp
  have k2 := lt_of_not_ge fun h => separateLevels e a d F.lk pk.ge h
  have l2 := lt_of_not_ge fun h => separateLevels e a d F.ll pl.ge h
  have p2 := D.p2
  have pw := (vbound w p).trans sp
  have qw := (vbound w q).trans sq
  have rw := (vbound w r).trans sr
  have dk := dropDiv m (axisDiv a.ax (a.level.trans pk.symm).le)
  have dl := dropDiv m (axisDiv a.ax (a.level.trans pl.symm).le)
  have ow (l : v 2 w<j) : v 2 (dropF m w)=0 := by unfold m;rw [dropSelf Nat.prime_two];omega
  have ne : v 2 w≠j := by
    intro eq
    have q1 := (extraGap e a d D sp sq sr lw).2 eq
    have r1 := (extraGap e a d D.swap sp sr sq lw).2 eq
    have wp := lt_of_not_ge (fun h => separateLevels e a d lw h eq.ge)
    apply levelHit e a d D.p2 F.lk F.ll lw k2 l2 eq
    intro s pr s2
    by_cases dn : s ∣ n
    · rcases (D.all _ pr dn).resolve_left s2 with h|h|h
      · subst s;have := (vbound (x+w) p).trans sp;unfold SumAt;omega
      · subst s;rw [add_comm,vstill (a.ax _ pr D.pq.symm)];unfold SumAt;omega
      subst s;rw [add_comm,vstill (a.ax _ pr D.rp)];unfold SumAt;omega
    rw [lacks _ dn,lacks _ dn,lacks _ dn];unfold SumAt;omega
  have p0 (s : ZMod n) : v p (dropF m s)=v p s := dropPow Nat.prime_two _ D.p2 _
  have q0 (s : ZMod n) : v q (dropF m s)=v q s := dropPow Nat.prime_two _ D.q2 _
  have r0 (s : ZMod n) : v r (dropF m s)=v r s := dropPow Nat.prime_two _ D.r2 _
  have odK : v 2 (dropF m k)=0 := F.od
  have odL : v 2 (dropF m l)=0 := F.od'
  refine ⟨ne,?_,?_⟩
  · intro hw
    by_contra! nz
    have lo : v 2 w<j := by
      by_contra! t
      have := (extraGap e a d D sp sq sr lw).1 (by omega);omega
    have od := ow lo
    by_cases z : v p w=0
    · apply offSwap F lw a.pr D.p2 (by unfold dropF;rw [mul_comm];exact a.ax.mul _)
        (vord.mp dk p a.pr) (by exact (p0 w).trans z)
      intro s pr
      change SumAt s (v s (dropF m k)) (v s (dropF m l)) (v s (dropF m w))
      by_cases dn : s ∣ n
      · rcases D.all _ pr dn with H|H|H|H <;> subst s <;>
          simp only [odK,odL,od,p0,q0,r0,SumAt] <;> first | decide | omega
      rw [lacks _ dn,lacks _ dn,lacks _ dn];unfold SumAt;omega
    apply F.noLarger dk dl lw od
    · exact D.divBy (dropF m k) (dropF m w) (by omega)
        (by rw [p0,p0];omega) (by rw [q0,q0];omega) (by rw [r0,r0];omega)
    exact D.divBy (dropF m l) (dropF m w) (by omega)
      (by rw [p0,p0];omega) (by rw [q0,q0];omega) (by rw [r0,r0];omega)
  intro hq hr
  by_contra! nz
  have od := cutDy e a d lw (by omega)
  change v 2 (dropF m w)=0 at od
  apply F.noMiddle lw (dropDiv m (axisDiv a.ax (by rw [a.level];omega)))
  · exact D.divBy (dropF m w) (dropF m k) (by omega)
      (by rw [p0,p0];omega) (by rw [q0,q0];omega) (by rw [r0,r0];omega)
  exact D.divBy (dropF m w) (dropF m l) (by omega)
    (by rw [p0,p0];omega) (by rw [q0,q0];omega) (by rw [r0,r0];omega)

end Classification
