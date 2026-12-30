import MirrorCyclic.Classification.TinyCut
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {r M : ℕ}
theorem tinyOdd (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Trio n p q r) (sp : n.factorization p≤2) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (cap : n.factorization 2≤3) (tiny : q=3 ∨ q=5) (bf : Binary f) (bh : Binary h)
    (eq : n=2^3*M) (od : Odd M) : False := by
  obtain ⟨⟨k,lk,pk,rk⟩,⟨t,lt,pt,rt⟩,shape,high⟩ := pSplit e a d D sp sq sr
  obtain ⟨l,ll,il⟩ := d.hit
  apply jointSlots eq od bf D.pp D.rr D.qq D.pp D.p2 D.rp.symm D.pq D.rq
    (i:=1) (j:=0) (b:=0) ⟨k,lk,by omega,by omega⟩ ⟨t,lt,by omega,by omega⟩ ⟨l,ll,il⟩
  · intro w lw
    have qw (pw : 0<v p w) : v q w=0 := by have := lt_of_not_ge (separateLevels e a d lw pw);omega
    refine ⟨fun h => ⟨by have := shape w lw (by omega);omega,(qw (by omega)).le⟩,?_,?_⟩
    · intro h;by_contra! u;have := (high w lw u).1;omega
    intro wp wr wq
    have PW : v p w=0 := by by_contra! ne;have := shape w lw (by omega);omega
    have ax : axis 2 w := by
      intro s pr ne
      by_cases dn : s ∣ n
      · rcases D.two _ pr dn ne with h|h|h <;> subst s <;> omega
      exact lacks _ dn
    exact (va (i:=3) Nat.prime_two).mpr ⟨ax,(vbound _ _).trans cap⟩
  · have cut := tinyCut e a d D sp sq sr cap tiny bf bh (fun u => 1<v p u ∧ 0<v p u)
      (fun _ _ s => s.2) (by
        intro u w lu lw su sw
        have := shape u lu su.2;have := shape w lw sw.2;omega)
    simpa only [and_imp] using cut
  have cut := tinyCut e a d D sp sq sr cap tiny bf bh (fun u => 0<v r u ∧ 0<v p u)
    (fun _ _ s => s.2) (by
      intro u w lu lw su sw
      have := shape u lu su.2;have := shape w lw sw.2;omega)
  simpa only [and_imp] using cut

end Classification
