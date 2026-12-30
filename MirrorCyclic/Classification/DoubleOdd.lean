import MirrorCyclic.Classification.FindFork
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r M : ℕ}
theorem doubleOdd (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Trio n p q r) (sp : n.factorization p≤2) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (cap : n.factorization 2≤2) (eq : n=2^2*M) (od : Odd M)
    (bf : Binary f) : False := by
  obtain ⟨⟨k,lk,pk,rk⟩,⟨t,lt,pt,rt⟩,shape,high⟩ := pSplit e a d D sp sq sr
  obtain ⟨l,ll,il⟩ := d.hit
  have clean (u : ZMod n) (lu : Live f u) (iu : 0<v p u) : v q u=0 := by
    have := lt_of_not_ge (separateLevels e a d lu iu);omega
  apply fivePoints eq od bf D.pp D.qq D.rr D.pq D.rp.symm D.rq.symm
    (i:=1) (j:=0) (b:=0) ⟨k,lk,by omega⟩ ⟨l,ll,il⟩ ⟨t,lt,by omega⟩
  · intro w lw
    refine ⟨fun h => ⟨(clean _ lw (by omega)).le,by have := shape w lw (by omega);omega⟩,
      fun h => (high _ lw h).1.le,?_⟩
    intro wp wq wr
    have PW : v p w=0 := by by_contra! ne;have := shape w lw (by omega);omega
    have ax : axis 2 w := by
      intro s pr ne
      by_cases dn : s ∣ n
      · rcases D.two _ pr dn ne with h|h|h <;> subst s <;> omega
      exact lacks _ dn
    exact (va (i:=2) Nat.prime_two).mpr ⟨ax,(vbound _ _).trans cap⟩
  · by_contra! no
    obtain ⟨⟨u,lu,pu,u2⟩,w,lw,pw,w2⟩ := no
    have l2 := (high _ ll il).2.2 w lw (by omega)
    have cl := (vbound l 2).trans cap
    have lu2 := (vbound w 2).trans cap
    have sl := high _ ll il
    have lp := lt_of_not_ge (fun h => separateLevels e a d ll h il)
    have ql : v q l=1 := by have := vbound l q;omega
    obtain ⟨z,C,F,E⟩ := exactFan e.second d ll ql
    have rz := E r D.rr D.rq
    have pz := E p D.pp D.pq
    have z2 := E 2 Nat.prime_two D.q2.symm
    have qz := C.1
    have sh1 := shape u lu (by omega);have sh2 := shape w lw (by omega)
    have qu := clean u lu (by omega);have qw := clean w lw (by omega)
    apply F.block e.rev a.bad
    apply twoCover lu lw
    intro s pr
    by_cases dn : s ∣ n
    · rcases D.all _ pr dn with t|t|t|t
      · subst s;rw [sub_eq_add_neg,add_comm,vstill (a.ax _ pr D.p2.symm),vneg];unfold SumAt;omega
      · subst s;rw [sub_eq_add_neg,vstill (by rw [vneg];omega : v p (-z)=0),a.level];unfold SumAt;omega
      · subst s;rw [sub_eq_add_neg,add_comm,vstill (a.ax _ pr D.pq.symm),vneg];unfold SumAt;omega
      subst s;rw [sub_eq_add_neg,add_comm,vstill (a.ax _ pr D.rp),vneg];unfold SumAt;omega
    rw [lacks _ dn,lacks _ dn,lacks _ dn];exact .inr (.inr ⟨rfl,le_rfl,.inr (.inl rfl)⟩)
  exact .inl fun w lw iw => (high w lw iw).2.1

end Classification
