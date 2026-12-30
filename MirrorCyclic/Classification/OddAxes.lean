import MirrorCyclic.Classification.Residual
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {w s : ZMod n}
theorem Fail.dv (a : Fail f g p i x) : p ∣ n := dvd_trans (dvd_pow_self _ a.pos.ne')
  (dvd_trans ((vd a.pr).mpr a.level.ge) (on x))
theorem lacks (z : ZMod n) (e : ¬p ∣ n) : v p z=0 :=
  Nat.factorization_eq_zero_of_not_dvd fun d => e (dvd_trans d (on z))

theorem ctxSmall (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (c : Context f p i z) : v q z < j := by
  obtain ⟨_,k,l,u,r⟩ := c
  rw [r q d.pr (noSame e a d).symm]
  exact lt_of_not_ge (separateLevels e a d l u)

theorem unequal (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (pq : ∀ r : ℕ, r.Prime → r ∣ n → r=2 ∨ r=p ∨ r=q)
    (c : Context f p i z) (m : Fan f g p i z) (l : Live f w) (jw : j ≤ v q w)
    (dy : v 2 z < v 2 w) (q2 : q≠2) : False := by
  apply m.block e d.bad
  have vy := d.ax 2 Nat.prime_two q2.symm
  refine doubleCover l (fun r pr => (vsub _ _ _).trans (max_le ?_ ?_))
    (.inr ((vsub _ _ _).trans_lt (by omega)))
  · by_cases h : r=q
    · subst r; rw [d.level];exact jw
    rw [d.ax r pr h];omega
  by_cases dn : r ∣ n
  · rcases pq r pr dn with rfl|rfl|rfl
    · exact dy.le
    · rw [c.1];omega
    exact (ctxSmall e a d c).le.trans jw
  rw [lacks z dn];omega

theorem sameFan (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (pq : ∀ r : ℕ, r.Prime → r ∣ n → r=2 ∨ r=p ∨ r=q)
    (c : Context f p i z) (m : Fan f g p i z) (c' : Context f q j w) (m' : Fan f h q j w)
    (dy : v 2 z = v 2 w) : False := by
  obtain ⟨s,as,es⟩ := component a.pr w
  obtain ⟨u,au,eu⟩ := component d.pr z
  have ms := m.move e.first a as (by rw [← vdiff es];exact ctxSmall e.rev d a c')
  have mu := m'.move e.second d au (by rw [← vdiff eu];exact ctxSmall e a d c)
  have ne := noSame e a d
  have eq : O (z+s)=O (w+u) := by
    apply vsame
    intro r pr
    by_cases dn : r ∣ n
    · by_cases k : r=p
      · subst r; rw [add_comm,vstill c.1,vstill (au p pr ne),vdiff es]
      by_cases k' : r=q
      · subst r;rw [vstill (as q pr ne.symm),add_comm w,vstill c'.1,vdiff eu]
      rw [vstill (as _ pr k),vstill (au _ pr k')]
      rw [(pq r pr dn).resolve_right (not_or.mpr ⟨k,k'⟩),dy]
    rw [lacks _ dn,lacks _ dn]
  exact e.exclude (ms.orbit eq).flex mu.flex (by decide) (by decide)

theorem oddAxes (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (pq : ∀ r : ℕ, r.Prime → r ∣ n → r=2 ∨ r=p ∨ r=q)
    (p2 : p≠2) (q2 : q≠2) : False := by
  obtain ⟨z,c,m⟩ := oddFan e.first a p2
  obtain ⟨w,r,k⟩ := oddFan e.second d q2
  rcases lt_trichotomy (v 2 z) (v 2 w) with kOne|kOne|kOne
  · obtain ⟨_,t,l,vq,np⟩ := r
    exact unequal e a d pq c m l vq (by rw [← np 2 Nat.prime_two q2.symm];exact kOne) q2
  · exact sameFan e a d pq c m r k kOne
  obtain ⟨_,t,l,vq,np⟩ := c
  exact unequal e.rev d a (fun r pr h => (pq r pr h).imp_right Or.symm) r k l vq
    (by rw [← np 2 Nat.prime_two p2.symm];exact kOne) p2

theorem oneOdd (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (pq : ∀ r : ℕ, r.Prime → r ∣ n → r=2 ∨ r=p) : False := by
  obtain ⟨z,c,m⟩ := oddFan e.first a (noSame e a d)
  have vz := ctxSmall e a d c
  have ax : axis 2 z := by
    intro r pr ne
    by_cases dn : r ∣ n
    · rw [(pq r pr dn).resolve_left ne,c.1]
    exact lacks z dn
  apply m.block e d.bad
  exact (d.atLevel (d.ax.sub ax) (by rw [sub_eq_add_neg,vleft (by rw [vneg,d.level];exact vz : v 2 (-z)<v 2 y),d.level])).reach

end Classification
