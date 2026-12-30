import MirrorCyclic.Classification.QuadOrder
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r s : ℕ}
theorem dyadicQuad (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤1) : False := by
  have P := passOne e a
  obtain ⟨b,pr,ord⟩ := quadOrder e a d D cap
  have orient (z w : ZMod n) (hz : Live f z) (hw : Live f w) (eq : z+w=y) :
      ∃ k l, Live f k ∧ Live f l ∧ k+l=y ∧ v 2 l=0 ∧
      ratio f h z*ratio f h w=ratio f h k*ratio f h l := by
    by_cases w2 : v 2 w=0
    · exact ⟨z,w,hz,hw,eq,w2,rfl⟩
    have z2 : v 2 z=0 := by
      have s := sumAt 2 z w
      rw [eq,d.level,cap1 cap d] at s
      have := (vbound z 2).trans cap;have := (vbound w 2).trans cap
      unfold SumAt at s;omega
    exact ⟨w,z,hw,hz,(add_comm ..).trans eq,z2,mul_comm ..⟩
  apply d.bad
  intro z w k l hz hw hk hl eq eq'
  obtain ⟨z,w,hz,hw,eq,w2,rw⟩ := orient z w hz hw eq
  obtain ⟨k,l,hk,hl,eq',l2,rl⟩ := orient k l hk hl eq'
  exact rw.trans ((compPair P hz hw hk hl eq eq' ((ord k l hk hl eq' l2).trans
    (ord z w hz hw eq w2).symm) b pr (ord z w hz hw eq w2)).trans rl.symm)


theorem Quad.middle (D : Quad n p q r s) : Quad n p r q s :=
  ⟨D.pp,D.rr,D.qq,D.ss,D.p2,D.r2,D.q2,D.s2,D.pr,D.pq,D.ps,D.qr.symm,D.rs,D.qs,
    fun t pr dn => by have := D.all _ pr dn;tauto,D.simple⟩

theorem Quad.second (D : Quad n p q r s) (t : ℕ) (pr : t.Prime) (dn : t ∣ n)
    (t2 : t≠2) (tp : t≠p) : ∃ u w, Quad n p t u w := by
  rcases ((D.all t pr dn).resolve_left t2).resolve_left tp with h|h|h <;> subst t
  · exact ⟨_,_,D⟩
  · exact ⟨_,_,D.middle⟩
  exact ⟨_,_,D.turn.middle⟩

theorem Quad.first (D : Quad n p q r s) (t : ℕ) (pr : t.Prime) (dn : t ∣ n)
    (t2 : t≠2) : ∃ u w v, Quad n t u w v := by
  by_cases tp : t=p
  · subst t;exact ⟨_,_,_,D⟩
  obtain ⟨_,_,K⟩ := D.second _ pr dn t2 tp
  exact ⟨_,_,_,K.flip⟩

theorem quadStop (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    {A B C D : ℕ} (K : Quad n A B C D) (cap : n.factorization 2≤1) (bf : Binary f) : False := by
  have ne := noSame e a d
  by_cases p2 : p=2
  · subst p
    obtain ⟨_,_,_,T⟩ := K.first _ d.pr d.dv ne.symm
    obtain rfl := T.isOne d
    obtain rfl := a.one cap
    exact dyadicQuad e.rev d a T cap
  obtain ⟨_,_,_,T⟩ := K.first _ a.pr a.dv p2
  obtain rfl := T.isOne a
  by_cases q2 : q=2
  · subst q
    obtain rfl := d.one cap
    exact dyadicQuad e a d T cap
  obtain ⟨_,_,U⟩ := T.second _ d.pr d.dv q2 ne.symm
  obtain rfl := U.flip.isOne d
  exact oddQuad e a d U cap bf

theorem squareFour (D : Quad n p q r s) (cap : n.factorization 2≤1)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,_,_,bf,_,_,H,a,d⟩ := from7 hn X Y e bad
  exact quadStop H a d D cap bf

theorem Canonical.quad {F : Construction.Factors} (C : Canonical n F) (hi : F.i=1) (h : F.u=0) :
    Quad n F.a F.b F.c F.d := by
  refine ⟨FourierDeck.prime F.pa,FourierDeck.prime F.pb,FourierDeck.prime F.pc,FourierDeck.prime F.pd,
    by have := F.pa.ge;omega, by have := F.pb.ge;omega, by have := F.pc.ge;omega,
    by have := F.pd.ge;omega,F.ab,F.ac,F.ad,F.bc,F.bd,F.cd,?_,
    fun t pr t2 => (C.top0 t (toOP pr t2)).trans hi.le⟩
  intro t pr dn
  by_contra! ne
  have := C.top4 t (toOP pr ne.1) ne.2.1 ne.2.2.1 ne.2.2.2.1 ne.2.2.2.2
  have := (pr.dvd_iff_one_le_factorization (NeZero.ne n)).mp dn;omega

end Classification
