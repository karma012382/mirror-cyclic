import MirrorCyclic.Classification.Fork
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
theorem offSwap (F : Fork f g m x k l t u) (hw : Live f w) (pp : p.Prime) (p2 : p≠2)
    (ax : axis p (dropF m x)) (le : v p (dropF m x)≤v p (dropF m k))
    (pv : v p (dropF m w)=0)
    (cond : ∀ s : ℕ, s.Prime → SumAt s (v s (dropF m k)) (v s (dropF m l)) (v s (dropF m w))) :
    False := by
  obtain ⟨a,ka,la⟩ := sumShell _ _ _ cond
  obtain ⟨z,az,ez⟩ := component pp a
  have leg : O (dropF m x) ∣ O (z+z) := axisDiv ax (by
    rw [vdouble pp p2,← vdiff ez];unfold v;rw [ka];exact le)
  apply offDiff F hw leg ka la
  · refine Eq.trans (vsame ?_) ka
    intro s pr
    by_cases ne : s=p
    · subst s;rw [show a-(z+z)= -z+(a-z) by abel,vstill ez,vneg,vdiff ez]
    rw [sub_eq_add_neg,vstill ((az.add az).neg s pr ne)]
  refine Eq.trans (vsame ?_) la
  intro s pr
  by_cases ne : s=p
  · subst s
    rw [sub_eq_add_neg,add_comm,vstill pv,vneg,sub_eq_add_neg (dropF m w),add_comm (dropF m w),vstill pv,vneg,
      show a-(z+z)= -z+(a-z) by abel,vstill ez,vneg,vdiff ez]
  rw [show dropF m w-(a-(z+z))=dropF m w-a+(z+z) by abel,vstill ((az.add az) s pr ne)]

theorem Fork.noLarger (F : Fork f g m x k l t u)
    (dk : O (dropF m x) ∣ O (dropF m k)) (dl : O (dropF m x) ∣ O (dropF m l))
    (lw : Live f w) (od : v 2 (dropF m w)=0)
    (ak : O (dropF m k) ∣ O (dropF m w)) (al : O (dropF m l) ∣ O (dropF m w)) : False := by
  obtain ⟨s,fit⟩ := F.pass.oddChart lw od
  have eq (k t : ZMod n) (lk : Live f k) (fk : ratio f g k=E (dropF m k*t))
      (dk : O (dropF m x) ∣ O (dropF m k)) (ak : O (dropF m k) ∣ O (dropF m w)) :
      E (dropF m x*t)=E (dropF m x*s) := by
    obtain ⟨a,h⟩ := span dk
    have z := Einj (fk.symm.trans (F.pass.oddMatch lw lk od ak fit))
    exact congrArg E (by rw [h,mul_right_comm,z,mul_right_comm])
  exact F.dif ((eq _ _ F.lk F.fit dk ak).trans (eq _ _ F.ll F.fit' dl al).symm)

theorem squareFork (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) :
    ∃ G k l t u, v p k=i ∧ v p l=i ∧ v q k=1 ∧ v q l=0 ∧ v r k=0 ∧ v r l=1 ∧
    Fork f G (2^(j-1)) x k l t u := by
  obtain ⟨G,k,l,t,u,ik,il,F⟩ := forks e a d
  have ki : v p k=i := by have := vbound k p;have := a.pos;omega
  have li : v p l=i := by have := vbound l p;have := a.pos;omega
  have pick (w z : ZMod n) (wk : v p w=i) (zk : v p z=i)
      (t u : ZMod n) (F : Fork f G (2^(j-1)) x w z t u) : ¬ (v q w≤v q z ∧ v r w≤v r z) := by
    intro le
    apply F.noMiddle F.lk (dropDiv _ (axisDiv a.ax (a.level.trans wk.symm).le)) (dvd_refl _)
    apply D.divBy
    · rw [F.od];omega
    · rw [dropPow Nat.prime_two p D.p2,dropPow Nat.prime_two p D.p2,wk,zk]
    · rw [dropPow Nat.prime_two q D.q2,dropPow Nat.prime_two q D.q2];exact le.1
    rw [dropPow Nat.prime_two r D.r2,dropPow Nat.prime_two r D.r2];exact le.2
  have n1 := pick k l ki li t u F
  have n2 := pick l k li ki u t F.rev
  have := (vbound k q).trans sq;have := (vbound l q).trans sq
  have := (vbound k r).trans sr;have := (vbound l r).trans sr
  by_cases h : v q k=1
  · exact ⟨_,_,_,_,_,ki,li,h,by omega,by omega,by omega,F⟩
  exact ⟨_,_,_,_,_,li,ki,by omega,by omega,by omega,by omega,F.rev⟩

end Classification
