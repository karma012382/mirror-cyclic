import MirrorCyclic.Classification.Anti
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u c : ZMod n} {r : ℕ}
theorem Trio.off (D : Trio n p q r) (x y : ZMod n)
    (qv : v q x≤v q y) (rv : v r x≤v r y) (s : ℕ) (pr : s.Prime) (s2 : s≠2) (sp : s≠p) :
    v s x≤v s y := by
  by_cases dn : s ∣ n
  · rcases ((D.all s pr dn).resolve_left s2).resolve_left sp with h|h <;> rwa [h]
  rw [lacks x dn];omega

theorem compPair (P : Pass f h m) (hz : Live f z) (hw : Live f w) (hl : Live f l) (hk : Live f k)
    (eq : z+w=y) (eq' : l+k=y) (o : O (dropF m k)=O (dropF m w))
    (q : ℕ) (qq : q.Prime) (ord : O (dropF m w)=q) :
    ratio f h z*ratio f h w=ratio f h l*ratio f h k := by
  by_cases same : dropF m w=dropF m k
  · have same' : dropF m z=dropF m l := by
      have t := congrArg (dropF m) (eq.trans eq'.symm)
      rwa [dropAdd,dropAdd,same,add_left_inj] at t
    rw [P.pair _ _ hz hl same',P.pair _ _ hw hk same]
  have dv : O (dropF m w-dropF m k) ∣ q := by
    rw [← ord]
    exact vord.mpr fun s pr => (vsub ..).trans (max_le le_rfl (vord.mp (dvd_of_eq o) s pr))
  have ee : O (dropF m w)=O (dropF m w-dropF m k) := by
    rcases (Nat.dvd_prime qq).mp dv with u|u
    · apply False.elim
      have t := (ord_dvd ..).mp (dvd_of_eq u)
      exact same (sub_eq_zero.mp (by simpa using t))
    exact ord.trans u.symm
  obtain ⟨t,ht,dt⟩ := liftPoint hw m ee
  have uz := P.tri z t l hz ht hl (by rw [dt,← dropSub,← dropAdd,show z+(w-k)=l by rw [← add_sub_assoc,eq,← eq',add_sub_cancel_right]])
  have uw := P.tri t k w ht hk hw (by rw [dt,sub_add_cancel])
  rw [← uz,← uw,mul_assoc]

theorem pairOrder (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (cap : n.factorization 2≤1)
    (sq : n.factorization q≤1) (either : n.factorization r≤1 ∨ n.factorization p≤1) :
    ∃ b : ℕ, b.Prime ∧ ∀ z w, Live f z → Live f w → z+w=y → v 2 w=0 →
      O (dropF (p^(i-1)) w)=b := by
  obtain ⟨k,l,hk,hl,ik,kl,nk,nl,bad⟩ := taller e a d cap
  have k2 : v 2 k=0 := by
    have := lt_of_not_ge (fun le => separateLevels e a d hk ik le);have := cap1 cap d;omega
  have l2 : v 2 l=0 := by
    have := lt_of_not_ge (fun le => separateLevels e a d hl (ik.trans kl) le);have := cap1 cap d;omega
  have bound (z w : ZMod n) (hz : Live f z) (hw : Live f w) (eq : z+w=y) (w2 : v 2 w=0) :
      (v q k=1 ∧ v q w=0 ∧ v r w=1 ∨ v q k=0 ∧ v q w=1 ∧ v r w=0) ∧ v p w< i := by
    have wlo : v p w< i := by
      have top := vadd 2 z w
      rw [eq,d.level] at top
      rw [← offPair d.ax eq D.pp D.p2]
      exact lt_of_not_ge fun le => separateLevels e a d hz le (by have := d.pos;omega)
    have low (t : ZMod n) (ht : Live f t) (it : i ≤ v p t) : ¬(v q w ≤ v q t ∧ v r w ≤ v r t) := by
      intro H
      apply noBelow e a d cap ht it hz eq w2
      intro s pr s2
      by_cases sp : s=p
      · subst s;omega
      exact D.off w t H.1 H.2 s pr s2 sp
    have b1 := low k hk ik
    have b2 := low l hl (ik.trans kl)
    have b3 : ¬(v q k≤v q w ∧ v r k≤v r w) :=
      fun t => noAbove e a d hk k2 bad hz hw eq (D.off k w t.1 t.2)
    have qk := (vbound k q).trans sq;have qw := (vbound w q).trans sq
    refine ⟨?_,wlo⟩
    rcases either with sr|sp
    · have rk := (vbound k r).trans sr;have rw := (vbound w r).trans sr;omega
    have ip := a.pos;have lp := (vbound l p).trans sp
    have same : v p l=v p k := by omega
    have b4 : ¬(v q l≤v q w ∧ v r l≤v r w) :=
      fun t => noAbove e a d hl l2 (fun u u1 u2 => bad u u1 (u2.trans same)) hz hw eq (D.off l w t.1 t.2)
    have b5 : ¬(v q k≤v q l ∧ v r k≤v r l) :=
      fun t => nk (D.divBy k l (by omega) kl t.1 t.2)
    have b6 : ¬(v q l≤v q k ∧ v r l≤v r k) :=
      fun t => nl (D.divBy l k (by omega) same.le t.1 t.2)
    have ql := (vbound l q).trans sq;omega
  refine ⟨if v q k=1 then r else q,by split;exact D.rr;exact D.qq,?_⟩
  intro z w hz hw eq w2
  obtain ⟨h,pw⟩ := bound z w hz hw eq w2
  have form (s : ℕ) : v s (dropF (p^(i-1)) w)=v s w-(if p=s then i-1 else 0) := by
    rw [dropV _ (pow_ne_zero _ D.pp.ne_zero),D.pp.factorization_pow,Finsupp.single_apply];simp [eq_comm]
  have v0 : v p (dropF (p^(i-1)) w)=0 := by rw [form];simp;omega
  have v2 : v 2 (dropF (p^(i-1)) w)=0 := by rw [form,w2];omega
  have vq : v q (dropF (p^(i-1)) w)=v q w := by rw [form,ite_eq_right D.pq,Nat.sub_zero]
  have vr : v r (dropF (p^(i-1)) w)=v r w := by rw [form,ite_eq_right D.rp.symm,Nat.sub_zero]
  split
  · have ax : axis r (dropF (p^(i-1)) w) := by
      intro s pr ne
      by_cases dn : s ∣ n
      · rcases D.all s pr dn with h|h|h|h <;> subst s <;> omega
      exact lacks _ dn
    simpa using pureOrd D.rr ax (show v r (dropF (p^(i-1)) w)=1 by omega)
  have ax : axis q (dropF (p^(i-1)) w) := by
    intro s pr ne
    by_cases dn : s ∣ n
    · rcases D.all s pr dn with h|h|h|h <;> subst s <;> omega
    exact lacks _ dn
  simpa using pureOrd D.qq ax (show v q (dropF (p^(i-1)) w)=1 by omega)

theorem dyadicTrio (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (cap : n.factorization 2≤1)
    (sq : n.factorization q≤1) (either : n.factorization r≤1 ∨ n.factorization p≤1) : False := by
  obtain ⟨t,P⟩ := lowPass e a
  obtain ⟨b,pr,ord⟩ := pairOrder e a d D cap sq either
  let G := slide h t
  have orient (z w : ZMod n) (hz : Live f z) (hw : Live f w) (eq : z+w=y) :
      ∃ k l, Live f k ∧ Live f l ∧ k+l=y ∧ v 2 l=0 ∧
      ratio f G z*ratio f G w=ratio f G k*ratio f G l := by
    by_cases w2 : v 2 w=0
    · exact ⟨z,w,hz,hw,eq,w2,rfl⟩
    have z2 : v 2 z=0 := by
      have s := sumAt 2 z w
      rw [eq,d.level,cap1 cap d] at s
      have := (vbound z 2).trans cap;have := (vbound w 2).trans cap
      unfold SumAt at s;omega
    exact ⟨w,z,hw,hz,(add_comm ..).trans eq,z2,mul_comm ..⟩
  apply d.bad.slideBad t
  intro z w k l hz hw hk hl eq eq'
  obtain ⟨z,w,hz,hw,eq,w2,rw⟩ := orient z w hz hw eq
  obtain ⟨k,l,hk,hl,eq',l2,rl⟩ := orient k l hk hl eq'
  exact rw.trans ((compPair P hz hw hk hl eq eq' ((ord k l hk hl eq' l2).trans
    (ord z w hz hw eq w2).symm) b pr (ord z w hz hw eq w2)).trans rl.symm)
end Classification
