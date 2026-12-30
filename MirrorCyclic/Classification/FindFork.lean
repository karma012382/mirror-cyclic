import MirrorCyclic.Classification.FivePoints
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
theorem contextBound (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (c : Context f p i z) (m : Fan f g p i z) (ll : Live f l)
    (jl : j≤v q l) (le : v r z≤v r l) : 0<v 2 z ∧ v 2 l≤v 2 z := by
  have vy := d.ax 2 Nat.prime_two D.q2.symm
  have yz := vsub 2 y z
  have ctx := ctxSmall e a d c
  by_contra! no
  have dv := D.divBy z l (by omega) (by rw [c.1];omega) (by omega) le
  apply m.block e d.bad
  apply doubleCover ll (fun s pr => (vsub ..).trans (max_le
    (vord.mp (axisDiv d.ax (d.level.le.trans jl)) s pr) (vord.mp dv s pr)))
  omega

theorem bareQ (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1) :
    ∃ l, Live f l ∧ 0<v q l ∧ v r l=0 := by
  by_contra! no
  obtain ⟨z,c,m⟩ := oddFan e.first a D.p2
  obtain ⟨l,ll,jl⟩ := d.hit
  have all (t : ZMod n) (lt : Live f t) (it : 0<v q t) : v q t=1 ∧ v r t=1 ∧ v p t=0 := by
    have := no t lt it;have := vbound t q;have := vbound t r
    have := lt_of_not_ge fun h => separateLevels e a d lt h it;omega
  obtain ⟨ql,rl,pl⟩ := all _ ll jl
  have hi (t : ZMod n) (lt : Live f t) (it : 0<v q t) :=
    contextBound e a d D c m lt it (by have := all t lt it;have := vbound z r;omega)
  obtain ⟨w,C,M,E⟩ := exactFan e.second d ll ql
  have rz : v r z=0 := by
    by_contra! nz
    have eq : v r z=v r w := by rw [E _ D.rr D.rq];have := vbound z r;omega
    obtain ⟨k,lk,ik,S⟩ := c.2
    have L := hi l ll jl
    have K := contextBound e.rev d a D.flip C M lk ik (by rw [← S _ D.rr D.rp,eq])
    exact sameFan3 e a d D c m C M eq
      (by have := S _ Nat.prime_two D.p2.symm;have := E _ Nat.prime_two D.q2.symm;omega)
  obtain ⟨k,lk,ik,S⟩ := c.2
  have dk := S _ Nat.prime_two D.p2.symm
  obtain ⟨u,ou,U⟩ := spinForce e.rev d a D.q2 D.p2 ll jl lk ik (by have := hi _ ll jl;omega)
    (fun w lw iw => (hi w lw iw).2.trans dk.le) (fun w lw iw =>
      oddLe D _ _ (by have := all w lw iw;omega) (by have := all w lw iw;omega) (by have := all w lw iw;omega))
  have ax : axis 2 z := by
    intro t pr ne
    by_cases dn : t ∣ n
    · rcases D.two _ pr dn ne with h|h|h
      · rw [h,c.1]
      · rw [h];have := ctxSmall e a d c;omega
      rw [h,rz]
    exact lacks _ dn
  exact e.exclude m.flex (U.orbit (ou.trans (pureOrd Nat.prime_two ax dk).symm)).flex (by decide) (by decide)

theorem pSplit (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Trio n p q r) (sp : n.factorization p≤2) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) :
    (∃ k, Live f k ∧ v p k=2 ∧ v r k=0) ∧ (∃ t, Live f t ∧ v p t=1 ∧ v r t=1) ∧
    (∀ k, Live f k → 0<v p k → (v p k=2 ∧ v r k=0 ∨ v p k=1 ∧ v r k=1)) ∧
    (∀ l, Live f l → 0<v q l → v r l=0 ∧ 0<v 2 l ∧ ∀ k, Live f k → 0<v p k → v 2 k≤v 2 l) := by
  obtain ⟨l,ll,jl,rl⟩ := bareQ e a d D sq sr
  have pl := lt_of_not_ge (fun h => separateLevels e a d ll h jl)
  have ql : v q l=1 := by have := vbound l q;omega
  have high (k : ZMod n) (lk : Live f k) (ik : 0<v p k) :=
    belowThree e.rev d a D.flip ll ql lk ik (by omega)
  have no (k : ZMod n) (lk : Live f k) (ik : 0<v p k)
      (dom : ∀ w, Live f w → 0<v p w → v p w≤v p k ∧ v r w≤v r k) : False := by
    obtain ⟨z,oz,m⟩ := spinForce e a d D.p2 D.q2 lk ik ll jl (high k lk ik).1
      (fun w lw iw => (high w lw iw).2) (fun w lw iw =>
        oddLe D _ _ (dom w lw iw).1 (by have := lt_of_not_ge (separateLevels e a d lw iw);omega) (dom w lw iw).2)
    apply noTopFan e a d D.q2 ll ql (high k lk ik).1 _ oz m
    intro w lw iw s pr ne nq h
    by_cases dn : s ∣ n
    · rcases D.two _ pr dn ne with t|t|t <;> subst s <;> omega
    rw [lacks _ dn] at h;omega
  have shape (k : ZMod n) (lk : Live f k) (ik : 0<v p k) :
      v p k=2 ∧ v r k=0 ∨ v p k=1 ∧ v r k=1 := by
    have pk := vbound k p;have rk := vbound k r
    by_contra! h
    have v : v p k≠1 := fun t => sameR e a d D lk t ll ql (by omega)
    apply no k lk ik
    intro w lw iw
    have := vbound w p;have := vbound w r;omega
  obtain ⟨k,lk,ik⟩ := a.hit
  have first : ∃ t, Live f t ∧ v p t=2 ∧ v r t=0 := by
    by_contra! h
    apply no k lk ik
    intro w lw iw
    have := h k lk;have := h w lw;have := shape k lk ik;have := shape w lw iw;omega
  have second : ∃ t, Live f t ∧ v p t=1 ∧ v r t=1 := by
    by_contra! h
    apply no k lk ik
    intro w lw iw
    have := h k lk;have := h w lw;have := shape k lk ik;have := shape w lw iw;omega
  refine ⟨first,second,shape,?_⟩
  obtain ⟨t,lt,pt,rt⟩ := second
  intro w lw iw
  have qw : v q w=1 := by have := vbound w q;omega
  have rw : v r w=0 := by have := sameR e a d D lt pt lw qw;have := vbound w r;omega
  exact ⟨rw,(belowThree e.rev d a D.flip lw qw lk ik (by omega)).1,
    fun u lu iu => (belowThree e.rev d a D.flip lw qw lu iu (by omega)).2⟩

end Classification
