import MirrorCyclic.Classification.TinyOdd
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {k l w : ZMod n} {r : ℕ}
theorem lowPair (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 3 y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (cap : n.factorization 2≤3) (lk : Live f k) (pk : v p k=1) (qk : v q k=1) (rk : v r k=0)
    (P : Pass f (slide h t) (2^2)) : False := by
  have pair {z w : ZMod n} (lz : Live f z) (lw : Live f w) (eq : z+w=y) (z2 : v 2 z=3) :
      O (dropF (2^2) w)=r := by
    obtain ⟨_,_,w2,wp,wq,wr⟩ := lowQ e a d D sq sr lk pk qk rk lz lw eq z2
    have ax : axis r (dropF (2^2) w) := by
      intro s pr ne
      by_cases dy : s=2
      · subst s;rw [dropSelf Nat.prime_two];omega
      rw [dropPow Nat.prime_two _ dy]
      by_cases dn : s ∣ n
      · rcases D.two _ pr dn dy with t|t|t <;> subst s <;> omega
      exact lacks _ dn
    simpa using pureOrd D.rr ax (show v r (dropF (2^2) w)=1 by rw [dropPow Nat.prime_two _ D.r2,wr])
  have orient {z w : ZMod n} (lz : Live f z) (lw : Live f w) (eq : z+w=y) :
      ∃ u v, Live f u ∧ Live f v ∧ u+v=y ∧ O (dropF (2^2) v)=r ∧
        ratio f (slide h t) z*ratio f (slide h t) w=ratio f (slide h t) u*ratio f (slide h t) v := by
    by_cases h : v 2 z=3
    · exact ⟨_,_,lz,lw,eq,pair lz lw eq h,rfl⟩
    have H := vadd 2 z w;rw [eq,d.level] at H
    have := vbound z 2;have := vbound w 2
    exact ⟨_,_,lw,lz,(add_comm ..).trans eq,pair lw lz ((add_comm ..).trans eq) (by omega),mul_comm ..⟩
  apply d.bad.slideBad t
  intro u v k l lu lv lk ll eq eq'
  obtain ⟨u',v',mu,mv,A,B,C⟩ := orient lu lv eq
  obtain ⟨k',l',mk,ml,E,F,G⟩ := orient lk ll eq'
  rw [C,G]
  exact compPair P mu mv mk ml A E (F.trans B.symm) _ D.rr B

theorem lowBalance (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (cap : n.factorization 2≤3) (lk : Live f k) (pk : v p k=1) (qk : v q k=1) (rk : v r k=0)
    (S : ZMod n → Prop) (active : ∀ k, Live f k → S k → 0<v p k)
    (uni : ∀ k l, Live f k → Live f l → S k → S l → ∀ r : ℕ, r.Prime → r≠2 → v r k=v r l) :
    (∀ k, Live f k → S k → v 2 k≤1) ∨ (∀ k, Live f k → S k → v 2 k=2) := by
  by_contra! no
  obtain ⟨⟨u,lu,su,du⟩,w,lw,sw,dw⟩ := no
  have iu := active u lu su
  have := lt_of_not_ge (separateLevels e a d lu iu)
  have := lt_of_not_ge (separateLevels e a d lw (active w lw sw))
  obtain ⟨c,_,jc⟩ := d.hit;have := vbound c 2
  have e2 : v 2 u=1+1 := by omega
  obtain ⟨t,P⟩ := fullRise e a D.p2 lu iu e2 (fun z oz =>
    mixCover a D.p2 lu iu lw (by omega) (uni u w lu lw su sw) (by rw [e2,oz]))
  have j3 : j=3 := by omega
  subst j
  exact lowPair e a d D sq sr cap lk pk qk rk P

end Classification
