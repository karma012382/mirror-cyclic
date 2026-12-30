import MirrorCyclic.Classification.ReflectSlots
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {r s : ℕ}
theorem cubeStop (e : Exchange f g (bar g)) (a : Fail f g 3 i x) (d : Fail f (bar g) 2 j y)
    (D : Duo n 3 q) (sq : n.factorization q≤1) (sp : n.factorization 3≤3)
    (cap : n.factorization 2≤4) (bf : Binary f) (bg : Binary g) : False := by
  obtain ⟨k,l,hk,hl,ik,kl,qk,ql,sep⟩ := duoFork e a d D sq
  have hi := vbound l 3
  have ii : i=2 := by
    by_contra! ne
    obtain rfl : i=1 := by have := a.pos;omega
    exact duoFirst e a d D sq (by omega) bf (barBin bg)
  subst i
  have S : LowReflection f 3 := forcedReflection e a
  obtain ⟨b,B⟩ := barrier e a d D
  have b1 : b≤1 := by obtain ⟨t,_,_,qt⟩ := B.anchor;rw [← qt];exact (vbound _ _).trans sq
  have gap (w : ZMod n) (lw : Live f w) (eq : v 2 w=j) : False := by
    have := (B.gap _ lw eq.ge).2.1 eq;have := vbound w q;have := B.bp;omega
  obtain ⟨s,P⟩ := BoxPass e a B
  have jj := smallHigh d P (D.oddBox _ _) bf (barBin bg) cap gap
    (fun _ => B.upperPure) (fun _ _ => B.forceHigh d)
  obtain ⟨u,w,_,_,lu,lw,_,_,eq,_⟩ := d.bad.witness
  have top := B.forceHigh d lu lw eq
  apply reflectedThree S bf a.pr D.qq Nat.prime_two D.pq D.p2 D.q2
    (i:=v 3 k) (j:=0) (b:=0) ⟨l,hl,kl⟩ ⟨k,hk,by omega⟩ ⟨u,lu,by omega⟩
  intro z hz
  have upper : 0<v 2 z → v 3 z<2 ∧ v q z=0 := by
    intro dy
    have ne : v 2 z≠j := gap z hz
    obtain ⟨lo,_,t⟩ := B.gap _ hz (by omega)
    have := t (by omega);omega
  refine ⟨fun h => ⟨((sep _ hz (by omega)).mpr h).le,by by_contra! big;have := upper big;omega⟩,
    fun h => by by_contra! big;have := upper big;omega,?_⟩
  intro pk q0 z2
  have p0 : v 3 z≤1 := by by_contra! h;have := (sep _ hz (by omega)).mp (by omega);omega
  have ax : axis 3 z := by
    intro s pr ne
    by_cases dn : s ∣ n
    · rcases D.all _ pr dn with t|t|t <;> subst s <;> omega
    exact lacks _ dn
  simpa using (va a.pr).mpr (show axis 3 z ∧ v 3 z ≤ 1 from ⟨ax,p0⟩)

omit [NeZero n] in
theorem cubePair (D : Duo n 3 q) (sq : n.factorization q≤1) (sp : n.factorization 3≤3)
    (cap : n.factorization 2≤4) (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) :
    Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_contra bad
  have K := fromWords hn X Y e bad
  have bf := readBin hn X; have bg := readBin hn Y
  have H := exchange K
  obtain ⟨r,i,x,a⟩ := failOf bf bg H.first K.bad
  obtain ⟨s,j,y,d⟩ := failOf bf (barBin bg) H.second K.opp
  have dy {f g : Word n} {r i j : ℕ} {x y : ZMod n} (e : Exchange f g (bar g))
      (a : Fail f g r i x) (d : Fail f (bar g) 2 j y) (bf : Binary f) (bg : Binary g) : False := by
    rcases (D.all _ a.pr a.dv).resolve_left (noSame e a d) with t|t
    · subst r;exact cubeStop e a d D sq sp cap bf bg
    subst r;exact simpleDy e a d D.flip sq
  by_cases r2 : r=2
  · subst r;exact dy (g:=bar _) (by rw [barBar];exact H.rev) d (by rw [barBar];exact a) bf (barBin bg)
  by_cases s2 : s=2
  · subst s;exact dy H a d bf bg
  apply oddAxes H a d _ r2 s2
  intro t pr dn
  have u := (D.all _ a.pr a.dv).resolve_left r2
  have v := (D.all _ d.pr d.dv).resolve_left s2
  have ne := noSame H a d
  have := D.all t pr dn
  omega

end Classification
