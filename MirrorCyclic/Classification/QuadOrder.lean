import MirrorCyclic.Classification.Bits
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
theorem Quad.off (D : Quad n p q r s) (k w : ZMod n)
    (qq : v q k≤v q w) (rr : v r k≤v r w) (ss : v s k≤v s w)
    (t : ℕ) (pr : t.Prime) (t2 : t≠2) (tp : t≠p) : v t k≤v t w := by
  by_cases dn : t ∣ n
  · rcases ((D.all t pr dn).resolve_left t2).resolve_left tp with e|e|e <;> rwa [e]
  rw [lacks _ dn];omega

theorem bitSum (t : ℕ) (_t2 : t≠2) (a b c : ℕ) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (eq : a+b+c=2) : SumAt t a b c := by unfold SumAt;omega

theorem quadOrder (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤1) :
    ∃ b : ℕ, b.Prime ∧ ∀ z w, Live f z → Live f w → z+w=y → v 2 w=0 → O (dropF 1 w)=b := by
  obtain ⟨k,l,hk,hl,ik,kl,nk,nl,bad⟩ := taller e a d cap
  have k2 : v 2 k=0 := by have := lt_of_not_ge (separateLevels e a d hk ik);omega
  have l2 : v 2 l=0 := by have := lt_of_not_ge (separateLevels e a d hl (ik.trans kl));omega
  obtain ⟨pk,qk,rk,sk⟩ := D.hi k
  obtain ⟨pl,ql,rl,sl⟩ := D.hi l
  let b := if v q k+v q l=0 then q else if v r k+v r l=0 then r else s
  refine ⟨b,by unfold b;split;exact D.qq;split;exact D.rr;exact D.ss,?_⟩
  intro z w hz hw eq w2
  have z2 : v 2 z=1 := by
    have top := vadd 2 z w
    rw [eq,d.level] at top
    have := (vbound z 2).trans cap;omega
  have wp : v p w<1 := by
    rw [← offPair d.ax eq D.pp D.p2]
    exact lt_of_not_ge fun le => separateLevels e a d hz le z2.ge
  have low (t : ZMod n) (ht : Live f t) (it : 1 ≤ v p t) :
      ¬(v q w ≤ v q t ∧ v r w ≤ v r t ∧ v s w ≤ v s t) := by
    intro H
    apply noBelow e a d cap ht it hz eq w2
    intro m pr m2
    by_cases mp : m=p
    · subst m;omega
    exact D.off _ _ H.1 H.2.1 H.2.2 m pr m2 mp
  have up (t : ZMod n) (ht : Live f t) (it : 1 ≤ v p t) (t2 : v 2 t=0) :
      ¬(v q t ≤ v q w ∧ v r t ≤ v r w ∧ v s t ≤ v s w) := by
    intro H
    exact noAbove e a d ht t2 (fun u au eu => bad u au (by have := D.hi t;omega))
      hz hw eq (D.off _ _ H.1 H.2.1 H.2.2)
  obtain ⟨pw,qw,rw,sw⟩ := D.hi w
  have T := bits ⟨v q k,Nat.lt_succ_of_le qk⟩ ⟨v r k,Nat.lt_succ_of_le rk⟩ ⟨v s k,Nat.lt_succ_of_le sk⟩ ⟨v q l,Nat.lt_succ_of_le ql⟩ ⟨v r l,Nat.lt_succ_of_le rl⟩ ⟨v s l,Nat.lt_succ_of_le sl⟩
    ⟨v q w,Nat.lt_succ_of_le qw⟩ ⟨v r w,Nat.lt_succ_of_le rw⟩ ⟨v s w,Nat.lt_succ_of_le sw⟩
    (fun u => nk (D.divBy _ _ (by omega) kl u.1 u.2.1 u.2.2))
    (fun u => nl (D.divBy _ _ (by omega) (by omega) u.1 u.2.1 u.2.2))
    (up k hk ik k2) (low k hk ik) (up l hl (ik.trans kl) l2) (low l hl (ik.trans kl))
  rcases T with ⟨h1,h2,h3⟩|⟨h1,h2,h3,h4⟩
  · exfalso
    apply levelHit e a d D.p2 hk hl hz (by omega) (by omega) z2
    intro t pr t2
    by_cases dn : t ∣ n
    · rcases (D.all _ pr dn).resolve_left t2 with h|h|h|h
      · subst t;have := D.hi (x+z);unfold SumAt;omega
      · subst t;rw [add_comm,vstill (a.ax _ pr D.pq.symm),offPair d.ax eq pr D.q2]
        exact bitSum _ D.q2 _ _ _ qk ql qw h1
      · subst t;rw [add_comm,vstill (a.ax _ pr D.pr.symm),offPair d.ax eq pr D.r2]
        exact bitSum _ D.r2 _ _ _ rk rl rw h2
      subst t;rw [add_comm,vstill (a.ax _ pr D.ps.symm),offPair d.ax eq pr D.s2]
      exact bitSum _ D.s2 _ _ _ sk sl sw h3
    rw [lacks k dn,lacks l dn,lacks (x+z) dn];exact .inr (.inr ⟨rfl,le_rfl,.inl t2⟩)
  dsimp only at h1 h2 h3 h4
  simp only [dropF,Nat.cast_one,one_mul]
  unfold b
  split
  · have ax : axis q w := by
      intro t pr ne
      by_cases dn : t ∣ n
      · rcases D.all _ pr dn with h|h|h|h|h <;> subst t <;> omega
      exact lacks _ dn
    simpa using pureOrd D.qq ax (show v q w=1 by omega)
  split
  · have ax : axis r w := by
      intro t pr ne
      by_cases dn : t ∣ n
      · rcases D.all _ pr dn with h|h|h|h|h <;> subst t <;> omega
      exact lacks _ dn
    simpa using pureOrd D.rr ax (show v r w=1 by omega)
  have ax : axis s w := by
    intro t pr ne
    by_cases dn : t ∣ n
    · rcases D.all _ pr dn with h|h|h|h|h <;> subst t <;> omega
    exact lacks _ dn
  simpa using pureOrd D.ss ax (show v s w=1 by omega)

end Classification
