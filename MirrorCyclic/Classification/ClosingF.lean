import MirrorCyclic.Classification.PeakF
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {k l w : ZMod n} {r : ℕ}
theorem closeF (e : Exchange f g (bar g)) (a : Fail f g 3 2 x) (d : Fail f (bar g) q 1 y)
    (D : Trio n 3 q r) (cap : n.factorization 2≤1) (sp : n.factorization 3≤3)
    (sq : n.factorization q≤1) (sr : n.factorization r≤1) (bf : Binary f) : False := by
  have B := narrowTower e a d D cap sq sr
  obtain ⟨k,lk,ik,rk⟩ := B.anchor
  obtain ⟨l,ll,il⟩ := noCrown3 e a d D cap sq sr lk ik rk
  obtain ⟨w,lw,jw⟩ := d.hit
  have dp (x : ZMod n) : v 3 (dropF 3 x)=v 3 x-1 := by
    rw [dropV _ (by decide : (3:ℕ)≠0),D.pp.factorization_self]
  have dx (x : ZMod n) (p : ℕ) (ne : p≠3) : v p (dropF 3 x)=v p x := by
    simpa using dropPow (i:=1) D.pp p ne x
  have ux {x t : ZMod n} (eq : O x=L 3 t) (p : ℕ) : v p x=v p (dropF 3 t) := by
    unfold v;rw [eq];rfl
  have sep (i : ℕ) (z : ZMod n) (hz : Live (slice f 3 i) z) :
      (1<v 3 z → v q z=0 ∧ v r z=0 ∧ v 2 z=v 2 (dropF 3 l)) ∧
      (0<v q z → v r z=0 ∧ v 3 z=0 ∧ v 2 z=v 2 (dropF 3 w)) ∧
      (v 3 z≤1 → v q z≤0 → v r z≤0 → O z ∣ 2) := by
    obtain ⟨t,lt,rfl⟩ := preimage hz
    change (1<v 3 (dropF 3 t) → _) ∧ _ ∧ _
    have tq : q≠3 := D.pq.symm
    simp only [show ∀ u : ZMod n, ↑(3:ℕ)*u=dropF 3 u from fun _ => rfl,dp,dx _ _ tq,dx _ _ D.rp,dx _ _ D.p2.symm]
    refine ⟨?_,?_,?_⟩
    · intro h
      have U := forkF e a d D cap sp sq sr lt (by omega)
      exact ⟨U.2,by omega,topParity e a d D cap sp sq sr lt (by omega) ll (by omega)⟩
    · intro h
      have := lt_of_not_ge (fun v => separateLevels e a d lt v h)
      exact ⟨noTwoR e a d D cap sq sr lt h,by omega,(towerTop e a d B lt h).trans (towerTop e a d B lw jw).symm⟩
    intro p0 q0 r0
    have t3 : v 3 t≤1 := by
      by_contra! u
      have := forkF e a d D cap sp sq sr lt (by omega);omega
    have ax : axis 2 (dropF 3 t) := by
      intro s pr ne
      by_cases dn : s ∣ n
      · rcases D.two _ pr dn ne with u|u|u
        · rw [u,dp];omega
        · rw [u,dx _ _ tq];omega
        rw [u,dx _ _ D.rp];omega
      exact lacks _ dn
    simpa using (va Nat.prime_two).mpr (show axis 2 (dropF 3 t) ∧ v 2 (dropF 3 t)≤1 from
      ⟨ax,(vbound _ _).trans cap⟩)
  apply threeColors e a ll lw lk
  · rintro i ⟨u,lu,eu⟩ ⟨v',lv,ev⟩
    have u3 := ux eu 3;rw [dp] at u3
    have vq := ux ev q;rw [dx _ _ D.pq.symm] at vq
    apply noSplit (f:=slice f 3 i) (fun _ => bf _) cap D.pp D.qq D.rr D.pq D.rp.symm
      (i:=1) (j:=0) (b:=0) lu (by omega) lv (by omega)
    intro z hz;obtain ⟨U,V,W⟩ := sep i z hz;have := ux eu 2
    exact ⟨fun h => by have := U h;omega,fun h => (V h).1.le,W⟩
  · rintro i ⟨u,lu,eu⟩ ⟨v',lv,ev⟩
    have u3 := ux eu 3;rw [dp] at u3
    have vr := ux ev r;rw [dx _ _ D.rp] at vr
    apply noSplit (f:=slice f 3 i) (fun _ => bf _) cap D.pp D.rr D.qq D.rp.symm D.pq
      (i:=1) (j:=0) (b:=0) lu (by omega) lv (by omega)
    intro z hz;obtain ⟨U,V,W⟩ := sep i z hz;have := ux eu 2
    exact ⟨fun h => by have := U h;omega,fun h => by by_contra! hq;have := V hq;omega,fun t a b => W t b a⟩
  rintro i ⟨u,lu,eu⟩ ⟨v',lv,ev⟩
  have uq := ux eu q;rw [dx _ _ D.pq.symm] at uq
  have vr := ux ev r;rw [dx _ _ D.rp] at vr
  apply noSplit (f:=slice f 3 i) (fun _ => bf _) cap D.qq D.rr D.pp D.rq.symm D.pq.symm
    (i:=0) (j:=0) (b:=1) lu (by omega) lv (by omega)
  intro z hz;obtain ⟨U,V,W⟩ := sep i z hz;have := ux eu 2
  exact ⟨fun h => by have := V h;omega,fun h => by by_contra! hq;have := U hq;omega,fun t a b => W b t a⟩

end Classification
