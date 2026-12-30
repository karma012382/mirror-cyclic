import MirrorCyclic.Classification.Box
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {w k : ZMod n}
theorem Barrier.forceHigh (B : Barrier f p q i j b) (d : Fail f h 2 j y)
    (u : Live f z) (l : Live f w) (e : z+w=y) : j<v 2 z := by
  have pair : v q z=v q w := by
    have t := sumAt q z w
    rw [e,d.ax q B.duo.qq B.duo.q2] at t
    unfold SumAt at t;omega
  by_contra! le
  have w2 : v 2 w ≤ j := by
    by_contra! lt
    have eq := vright (show v 2 z<v 2 w by omega)
    rw [e,d.level] at eq;omega
  have upper := vadd 2 z w
  rw [e,d.level] at upper
  have big : b<v q z := by
    rcases (by omega : v 2 z=j ∨ v 2 w=j) with k|k
    · exact (B.gap _ u k.ge).2.1 k
    rw [pair];exact (B.gap _ l k.ge).2.1 k
  -- A second, larger q-level at the breaking layer is ruled out by the residual fan.
  have low : v 2 z < j ∨ v 2 w < j := by
    by_contra! hh
    have t := lowerTwo (le.antisymm hh.1) (w2.antisymm hh.2) B.jp
    rw [e,d.level] at t;omega
  obtain ⟨t,s,at',vt,vs,ps,qs,ne⟩ := B.deny
  apply ne
  apply twoCover u l
  intro r pr
  by_cases hr : r=2
  · subst r
    rw [sub_eq_add_neg,vleft (by rw [vneg,vt];exact vs : v 2 (-s)<v 2 t),vt]
    have := sumAt 2 z w
    rwa [e,d.level] at this
  have eq := sumAt r z w
  rw [e,d.ax _ pr hr] at eq
  unfold SumAt at eq
  rw [sub_eq_add_neg,add_comm,vstill (at' _ pr hr),vneg]
  refine .inr (.inr ⟨by omega,?_,.inl hr⟩)
  by_cases dn : r ∣ n
  · rcases (B.duo.all r pr dn).resolve_left hr with h|h <;> subst r <;> omega
  rw [lacks _ dn];omega

theorem dyadicShort (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Duo n p q) (cap : n.factorization 2≤3) (bf : Binary f) (bh : Binary h) : False := by
  obtain ⟨b,B⟩ := barrier e a d D
  let m := boxN p q i b
  have od : Odd m := D.oddBox _ _
  obtain ⟨s,u⟩ := BoxPass e a B
  obtain ⟨w,lw,vw⟩ := B.upper
  obtain ⟨r,⟨k,hk,kr⟩,up⟩ := peaksOf lw 2
  have jr := vw.trans_le (up _ lw)
  have bk : O (dropF m k)=2^r := pureOrd Nat.prime_two (B.upperPure hk (by omega)) ((dropDy od _).trans kr)
  obtain ⟨z,l⟩ := occurs m hk
  have hi : ∀ t, Live (slice f m z) t → v 2 t≤r := by
    intro t h
    obtain ⟨c,hc,rfl⟩ := preimage h
    exact (dropDy od c).le.trans (up c hc)
  have miss : ∀ t, Live (slice f m z) t → O t≠2^j := by
    intro t h
    obtain ⟨c,hc,rfl⟩ := preimage h
    exact B.miss hc
  have ax : ∀ t, Live (slice f m z) t → j<v 2 t → axis 2 t := by
    intro t h
    obtain ⟨c,hc,rfl⟩ := preimage h
    exact fun t => B.upperPure hc (t.trans_le (dropDy od c).le)
  obtain ⟨t,vf⟩ := shortFit (fun _ => bf _) (fun _ => bh _) (u.sliceNorm z)
    hi miss ax d.pos jr (kr.ge.trans ((vbound _ _).trans cap)) bk
  have rk := u.fromSlice hk l vf
  have all (c : ZMod n) (hc : Live f c) (l : j<v 2 c) :
      ratio f (slide h s) c=E (dropF m c*t) :=
    u.matchTop hk hc bk ((va Nat.prime_two).mpr ⟨B.upperPure hc l,(dropDy od _).le.trans (up _ hc)⟩) rk
  have each (c r : ZMod n) (hc : Live f c) (hr : Live f r) (eq : c+r=y) :
      ratio f (slide h s) c*ratio f (slide h s) r=E (dropF m y*t) := by
    rw [all c hc (B.forceHigh d hc hr eq),all r hr (B.forceHigh d hr hc ((add_comm ..).trans eq)),
      ← Eadd,← add_mul,← dropAdd,eq]
  apply d.bad.slideBad s
  exact fun c r u w hc hr hu hw l m => (each c r hc hr l).trans (each u w hu hw m).symm

def Few (n : ℕ) := ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ∣ n → q ∣ n → r ∣ n →
  p≠2 → q≠2 → r≠2 → p=q ∨ p=r ∨ q=r
theorem useDyad (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (few : Few n) (cap : n.factorization 2≤3) (bf : Binary f) (bh : Binary h) : False := by
  by_cases r : ∀ r : ℕ, r.Prime → r ∣ n → r=2 ∨ r=p
  · exact oneOdd e a d r
  push Not at r
  obtain ⟨q,qq,qn,q2,qp⟩ := r
  have p2 := noSame e a d
  apply dyadicShort e a d (q:=q) _ cap bf bh
  refine ⟨a.pr,qq,qp.symm,p2,q2,fun r pr dn => ?_⟩
  by_cases r2 : r=2
  · exact .inl r2
  exact .inr (((few p q r a.pr qq pr a.dv qn dn p2 q2 r2).resolve_left qp.symm).imp Eq.symm Eq.symm)

theorem excludeFew (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (few : Few n) (cap : n.factorization 2≤3) (bf : Binary f) (bg : Binary g) (bh : Binary h) : False := by
  by_cases p2 : p=2
  · subst p;exact useDyad e.rev d a few cap bf bg
  by_cases q2 : q=2
  · subst q;exact useDyad e a d few cap bf bh
  apply oddAxes e a d _ p2 q2
  intro r pr dn
  by_cases r2 : r=2
  · exact .inl r2
  exact .inr (((few p q r a.pr d.pr pr a.dv d.dv dn p2 q2 r2).resolve_left (noSame e a d)).imp Eq.symm Eq.symm)

theorem from7 (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) (bad : ¬ Construction.Cong hn X Y) :
    ∃ f g h : Word n, ∃ p q i j x y, Binary f ∧ Binary g ∧ Binary h ∧ Exchange f g h ∧
    Fail f g p i x ∧ Fail f h q j y := by
  have D := fromWords hn X Y e bad
  have bf := readBin hn X; have bg := readBin hn Y
  have H := exchange D
  obtain ⟨p,i,x,a⟩ := failOf bf bg H.first D.bad
  obtain ⟨q,j,y,d⟩ := failOf bf (barBin bg) H.second D.opp
  exact ⟨_,_,_,_,_,_,_,_,_,bf,bg,barBin bg,H,a,d⟩

omit [NeZero n] in
theorem atMostTwo (few : Few n) (cap : n.factorization 2≤3) (hn : 0<n)
    (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,_,_,bf,bg,bh,H,a,d⟩ := from7 hn X Y e bad
  exact excludeFew H a d few cap bf bg bh

omit [NeZero n] in
theorem atMostOne (one : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → p≠2 → q≠2 → p=q)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_contra bad
  obtain ⟨_,_,_,p,q,_,_,_,_,_,_,_,H,a,d⟩ := from7 hn X Y e bad
  by_cases p2 : p=2
  · subst p
    exact oneOdd H.rev d a fun r pr dn => or_iff_not_imp_left.mpr fun h => one _ _ pr d.pr dn d.dv h (noSame H.rev d a)
  by_cases q2 : q=2
  · subst q
    exact oneOdd H a d fun r pr dn => or_iff_not_imp_left.mpr fun h => one _ _ pr a.pr dn a.dv h (noSame H a d)
  exact noSame H a d (one p q a.pr d.pr a.dv d.dv p2 q2)

end Classification
