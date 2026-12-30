import MirrorCyclic.Classification.OddChart
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w : ZMod n}
theorem lowPass (e : Exchange f g h) (a : Fail f g p i x) :
    ∃ t, Pass f (slide h t) (p^(i-1)) := by
  have ip := a.pos
  obtain ⟨k,hk,ik⟩ := a.hit
  have dx : p^(i-1) ∣ O x := (vd a.pr).mpr (by rw [a.level];omega)
  apply quotient e a.bad (dx.trans (on x)) (a:=k)
  · intro z dz
    obtain ⟨ax,le⟩ := (va a.pr).mp dz
    exact shiftShell hk ax (vleft (by omega))
  intro z dz
  obtain ⟨ax,le⟩ := (va a.pr).mp dz
  apply Bad.reach
  apply a.atLevel (a.ax.sub ax)
  rw [sub_eq_add_neg,vleft (by rw [vneg,a.level];omega : v p (-z)<v p x),a.level]

theorem cutDy (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (l : Live f k) (ik : i ≤ v p k) : v 2 (dropF (2^(j-1)) k)=0 := by
  have lt := lt_of_not_ge (fun le => separateLevels e a d l ik le)
  rw [dropV _ (pow_ne_zero _ (by decide)),Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  omega

theorem dominant (a : axis p x) (lev : v p x=i) (r : k+l=x) :
    (i ≤ v p k ∧ O l ∣ O k) ∨ (i ≤ v p l ∧ O k ∣ O l) := by
  have w (s : ℕ) (pr : s.Prime) (ne : s≠p) : v s k=v s l := by
    have t := sumAt s k l
    rw [r,a s pr ne] at t
    unfold SumAt at t;omega
  have t := vadd p k l
  rw [r,lev] at t
  rcases le_total (v p k) (v p l) with z|z
  · exact .inr ⟨by omega,vord.mpr fun s pr => if ne : s=p then ne.symm ▸ z else (w s pr ne).le⟩
  exact .inl ⟨by omega,vord.mpr fun s pr => if ne : s=p then ne.symm ▸ z else (w s pr ne).ge⟩

theorem dropDiv (m : ℕ) (e : O k ∣ O l) : O (dropF m k) ∣ O (dropF m l) := by
  obtain ⟨t,ht⟩ := span e
  rw [ht,show dropF m (l*t)=dropF m l*t by unfold dropF;ring]
  exact vord.mpr fun s _ => vmul s _ _

theorem chainFix (P : Pass f g m) (A : axis p x) (lev : v p x=i)
    (hk : Live f k) (od : v 2 (dropF m k)=0)
    (maxi : ∀ l, Live f l → i ≤ v p l → O (dropF m l) ∣ O (dropF m k)) : Fixed f g x := by
  obtain ⟨t,fit⟩ := P.oddChart hk od
  have each (u w : ZMod n) (a : Live f u) (b : Live f w) (r : u+w=x) :
      ratio f g u*ratio f g w=E (dropF m x*t) := by
    have both : O (dropF m u) ∣ O (dropF m k) ∧ O (dropF m w) ∣ O (dropF m k) := by
      rcases dominant A lev r with ⟨l,d⟩|⟨l,d⟩
      · exact ⟨maxi u a l,(dropDiv _ d).trans (maxi u a l)⟩
      exact ⟨(dropDiv _ d).trans (maxi w b l),maxi w b l⟩
    rw [P.oddMatch hk a od both.1 fit,P.oddMatch hk b od both.2 fit,← Eadd,← add_mul,← dropAdd,r]
  exact fun u w r s a b c d l m => (each u w a b l).trans (each r s c d m).symm

theorem simpleDy (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Duo n p q) (sp : n.factorization p≤1) : False := by
  classical
  obtain ⟨w,hw,iw⟩ := a.hit
  let S := univ.filter (fun k => Live f k ∧ i ≤ v p k)
  obtain ⟨k,hk,maxi⟩ := S.exists_max_image (v q) ⟨w,mem_filter.mpr ⟨mem_univ _,hw,iw⟩⟩
  obtain ⟨lk,ik⟩ := (mem_filter.mp hk).2
  obtain ⟨t,P⟩ := lowPass e.rev d
  apply a.bad.slideBad t
  apply chainFix P a.ax a.level lk (cutDy e a d lk ik)
  intro z l iz
  apply vord.mpr
  intro r pr
  by_cases hr : r=2
  · subst r;rw [cutDy e a d l iz];omega
  rw [dropV _ (pow_ne_zero _ (by decide)),dropV _ (pow_ne_zero _ (by decide))]
  apply Nat.sub_le_sub_right
  by_cases dn : r ∣ n
  · rcases (D.all r pr dn).resolve_left hr with h|h
    · subst r;have := (vbound z p).trans sp;have := a.pos;omega
    subst r;exact maxi z (mem_filter.mpr ⟨mem_univ _,l,iz⟩)
  rw [lacks z dn];omega

omit [NeZero n] in
theorem simplePair (few : Few n) (simple : ∀ r : ℕ, r.Prime → r≠2 → n.factorization r ≤ 1)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  have dy {f g h : Word n} {p i j : ℕ} {x y : ZMod n}
      (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y) : False := by
    by_cases r : ∀ r : ℕ, r.Prime → r ∣ n → r=2 ∨ r=p
    · exact oneOdd e a d r
    push Not at r
    obtain ⟨q,qq,qn,q2,qp⟩ := r
    have p2 := noSame e a d
    apply simpleDy e a d (q:=q) _ (simple p a.pr p2)
    refine ⟨a.pr,qq,qp.symm,p2,q2,fun r pr dn => ?_⟩
    by_cases r2 : r=2
    · exact .inl r2
    exact .inr (((few p q r a.pr qq pr a.dv qn dn p2 q2 r2).resolve_left qp.symm).imp Eq.symm Eq.symm)
  by_contra bad
  obtain ⟨_,_,_,p,q,_,_,_,_,_,_,_,H,a,d⟩ := from7 hn X Y e bad
  by_cases p2 : p=2
  · subst p;exact dy H.rev d a
  by_cases q2 : q=2
  · subst q;exact dy H a d
  apply oddAxes H a d _ p2 q2
  intro r pr dn
  by_cases r2 : r=2
  · exact .inl r2
  exact .inr (((few p q r a.pr d.pr pr a.dv d.dv dn p2 q2 r2).resolve_left (noSame H a d)).imp Eq.symm Eq.symm)

end Classification
