import MirrorCyclic.Classification.JointSlots
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {r : ℕ}
theorem tinyCut (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Trio n p q r) (sp : n.factorization p≤2) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (cap : n.factorization 2≤3) (tiny : q=3 ∨ q=5) (bf : Binary f) (bh : Binary h)
    (S : ZMod n → Prop) (active : ∀ k, Live f k → S k → 0<v p k)
    (uni : ∀ k l, Live f k → Live f l → S k → S l → v p k=v p l ∧ v r k=v r l) :
    (∀ k, Live f k → S k → v 2 k≤1) ∨ (∀ k, Live f k → S k → v 2 k=2) := by
  obtain ⟨_,_,_,high⟩ := pSplit e a d D sp sq sr
  have bound (k : ZMod n) (lk : Live f k) (sk : S k) : v 2 k≤2 := by
    have pk := active k lk sk
    by_contra! lt
    have eq : v 2 k=3 := by have := vbound k 2;omega
    obtain ⟨t,P⟩ := sideLow e a D.p2 lk pk (by omega)
    rw [eq] at P
    apply forceLittle e a d D sp sq sr cap tiny bf bh P
    intro w lw iw
    have := (high w lw iw).2.2 k lk pk;have := vbound w 2;omega
  by_contra! no
  obtain ⟨⟨k,lk,sk,dk⟩,l,ll,sl,dl⟩ := no
  have pk := active k lk sk
  have pql (k : ZMod n) (lk : Live f k) (sk : S k) : v q k=0 := by
    have := lt_of_not_ge (separateLevels e a d lk (active k lk sk));omega
  have hi := bound k lk sk
  have lo := bound l ll sl
  have cover (z : ZMod n) (oz : O z=2^(1+1)) : Reach f 2 (x-z) := by
    apply mixCover a D.p2 lk pk ll (by omega) _ (by rwa [show v 2 k=1+1 by omega])
    intro s pr ne
    by_cases dn : s ∣ n
    · rcases D.two _ pr dn ne with t|t|t
      · subst s;exact (uni k l lk ll sk sl).1
      · subst s;rw [pql k lk sk,pql l ll sl]
      subst s;exact (uni k l lk ll sk sl).2
    rw [lacks k dn,lacks l dn]
  obtain ⟨t,P⟩ := fullRise e a D.p2 lk pk (by omega : v 2 k=1+1) cover
  apply forceLittle e a d D sp sq sr cap tiny bf bh P
  intro w lw iw
  have := (high w lw iw).2.2 k lk pk;have := vbound w 2
  by_contra! ne
  obtain ⟨z,C,m,E⟩ := exactFan e.second d lw (by have := vbound w q;omega)
  have ax : axis 2 z := by
    intro s pr n2
    by_cases dn : s ∣ n
    · rcases D.two _ pr dn n2 with h|h|h
      · subst s;rw [E p D.pp D.pq];have := lt_of_not_ge (fun u => separateLevels e a d lw u iw);omega
      · subst s;exact C.1
      subst s;rw [E r D.rr D.rq];exact (high _ lw iw).1
    exact lacks _ dn
  exact m.block e.rev a.bad (cover z (pureOrd Nat.prime_two ax (by rw [E 2 Nat.prime_two D.q2.symm];omega)))

end Classification
