import MirrorCyclic.Classification.DuoFork
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n}
theorem thinHigh (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Duo n p q) (sq : n.factorization q≤1) : High f j ∧ ∀ w, Live f w → v 2 w≠j := by
  obtain ⟨b,B⟩ := barrier e a d D
  have bp := B.bp
  have ne (w : ZMod n) (lw : Live f w) (eq : v 2 w=j) : False := by
    have := (B.gap _ lw eq.ge).2.1 eq;have := vbound w q;omega
  refine ⟨⟨d.pos,?_,fun w lw eq => (ne w lw eq).elim,?_⟩,ne⟩
  · intro k lk gt s pr s2
    have b1 : b≤1 := by obtain ⟨t,_,_,qt⟩ := B.anchor;rw [← qt];exact (vbound _ _).trans sq
    obtain ⟨vp,_,vq⟩ := B.gap k lk gt.le
    have := vq gt
    by_cases dn : s ∣ n
    · rcases (D.all _ pr dn).resolve_left s2 with h|h <;> subst s <;> omega
    exact lacks _ dn
  intro k l lk ll ax vj
  have L := sumAt 2 k l;rw [vj] at L
  have k0 : v 2 k≠j := ne k lk
  have l0 : v 2 l≠j := ne l ll
  rcases L with h|h|h <;> omega

theorem duoFirst (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Duo n p q) (sq : n.factorization q≤1) (cap : n.factorization 2≤5)
    (bf : Binary f) (bh : Binary h) : False := by
  obtain ⟨H,ne⟩ := thinHigh e a d D sq
  have J := slotBound H d bf bh (passOne e a) cap
  obtain ⟨u,w,_,_,lu,lw,_,_,eq,_⟩ := d.bad.witness
  have hi := H.pair u w lu lw (by rw [eq];exact d.ax) (by rw [eq];exact d.level)
  obtain ⟨k,l,hk,hl,ik,kl,qk,ql,sep⟩ := duoFork e a d D sq
  apply noThree bf a.pr D.qq Nat.prime_two D.pq D.p2 D.q2
    (i:=v p k) (j:=0) (b:=j-1) ⟨l,hl,kl⟩ ⟨k,hk,by omega⟩ ⟨u,lu,by omega⟩
  intro z hz
  have jp := d.pos
  have top (s : ℕ) (pr : s.Prime) (s2 : s≠2) (v' : 0<v s z) : v 2 z≤j-1 := by
    by_contra! h
    have := ne z hz;have := H.ax _ hz (by omega) _ pr s2;omega
  refine ⟨fun h => ⟨((sep _ hz (by omega)).mpr h).le,top _ a.pr D.p2 (by omega)⟩,top _ D.qq D.q2,?_⟩
  intro pk q0 z2
  have p0 : v p z=0 := by by_contra! h;have := (sep _ hz (by omega)).mp (by omega);omega
  have ax : axis 2 z := by
    intro s pr s2
    by_cases dn : s ∣ n
    · rcases (D.all _ pr dn).resolve_left s2 with t|t <;> subst s <;> omega
    exact lacks _ dn
  simpa using (va Nat.prime_two).mpr (show axis 2 z ∧ v 2 z ≤ 1 from ⟨ax,by omega⟩)

theorem duoTwo (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Duo n p q) (sq : n.factorization q≤1) (sp : n.factorization p≤2)
    (cap : n.factorization 2≤5) (bf : Binary f) (bh : Binary h) : False := by
  obtain ⟨k,l,_,_,ik,kl,_⟩ := duoFork e a d D sq
  have := vbound l p;have := a.pos
  obtain rfl : i=1 := by omega
  exact duoFirst e a d D sq cap bf bh

theorem Duo.flip (D : Duo n p q) : Duo n q p :=
  ⟨D.qq,D.pp,D.pq.symm,D.q2,D.p2,fun s pr dn => (D.all s pr dn).imp_right Or.symm⟩

omit [NeZero n] in
theorem pairFive (D : Duo n p q) (sq : n.factorization q≤1) (sp : n.factorization p≤2)
    (cap : n.factorization 2≤5)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_contra bad
  obtain ⟨f,g,h,r,s,_,_,_,_,bf,bg,bh,E,a,d⟩ := from7 hn X Y e bad
  have dy {g h : Word n} {r i j : ℕ} {x y : ZMod n} (e : Exchange f g h)
      (a : Fail f g r i x) (d : Fail f h 2 j y) (bh : Binary h) : False := by
    rcases (D.all _ a.pr a.dv).resolve_left (noSame e a d) with t|t
    · subst r;exact duoTwo e a d D sq sp cap bf bh
    subst r;exact simpleDy e a d D.flip sq
  by_cases r2 : r=2
  · subst r;exact dy E.rev d a bg
  by_cases s2 : s=2
  · subst s;exact dy E a d bh
  apply oddAxes E a d _ r2 s2
  intro t pr dn
  have u := (D.all _ a.pr a.dv).resolve_left r2
  have v := (D.all _ d.pr d.dv).resolve_left s2
  have ne := noSame E a d
  have := D.all t pr dn
  omega

end Classification
