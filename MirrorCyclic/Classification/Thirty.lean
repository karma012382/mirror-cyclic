import MirrorCyclic.Classification.Triad
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {R : ℕ}
theorem Trio.swap (D : Trio n p q R) : Trio n p R q where
  pp := D.pp
  qq := D.rr
  pq := D.rp.symm
  p2 := D.p2
  q2 := D.r2
  all := fun s pr dn => by have := D.all s pr dn;tauto
  rr := D.qq
  r2 := D.q2
  rp := D.pq.symm
  rq := D.rq.symm

theorem Trio.two (D : Trio n p q R) (s : ℕ) (pr : s.Prime) (dn : s ∣ n)
    (ne : s≠2) : s=p ∨ s=q ∨ s=R := (D.all _ pr dn).resolve_left ne

theorem thirtyOdd (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n 3 5 R) (cap : n.factorization 2≤1) (sq3 : n.factorization 3≤1)
    (sq5 : n.factorization 5≤1) (big : 5≤R) (bf : Binary f) (bg : Binary g) (bh : Binary h)
    (p2 : p≠2) (q2 : q≠2) : False := by
  have ne := noSame e a d
  have stop {p q i j : ℕ} {x y : ZMod n} (a : Fail f g p i x) (d : Fail f h q j y)
      (T : Trio n p q R) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
      (tp : p=3 ∨ p=5) (tq : q=3 ∨ q=5) : False := by
    obtain ⟨b,u|u⟩ := chooseTower a d T cap sp sq
    · exact wideStop e a d u tq bf bh big
    exact wideStop e.rev d a u tp bf bg big
  have small {p q r i j : ℕ} {x y : ZMod n} {g h : Word n} (e : Exchange f g h)
      (a : Fail f g p i x) (d : Fail f h q j y) (T : Trio n p q r)
      (sq : n.factorization q≤1) (sr : n.factorization r≤1)
      (tq : q=3 ∨ q=5) (bh : Binary h) : False :=
    towerThree e a d (narrowTower e a d T cap sq sr) tq bf bh sr
  rcases D.two _ a.pr a.dv p2 with rfl|rfl|rfl <;>
    rcases D.two _ d.pr d.dv q2 with rfl|rfl|rfl <;> try contradiction
  · exact stop a d D sq3 sq5 (by decide) (by decide)
  · exact small e.rev d a D.swap.flip sq3 sq5 (by decide) bg
  · exact stop a d D.flip sq5 sq3 (by decide) (by decide)
  · exact small e.rev d a D.flip.swap.flip sq5 sq3 (by decide) bg
  · exact small e a d D.swap.flip sq3 sq5 (by decide) bh
  exact small e a d D.flip.swap.flip sq5 sq3 (by decide) bh

theorem thirtyStop (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n 3 5 R) (cap : n.factorization 2≤1) (sq3 : n.factorization 3≤1)
    (sq5 : n.factorization 5≤1) (big : 5≤R) (bf : Binary f) (bg : Binary g) (bh : Binary h) : False := by
  have stop {p i j : ℕ} {x y : ZMod n} {g h : Word n}
      (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y) : False := by
    rcases D.two _ a.pr a.dv (noSame e a d) with rfl|rfl|rfl
    · exact dyadicTrio e a d D cap sq5 (.inr sq3)
    · exact dyadicTrio e a d D.flip cap sq3 (.inr sq5)
    exact dyadicTrio e a d D.swap.flip cap sq3 (.inl sq5)
  by_cases p2 : p=2
  · subst p;exact stop e.rev d a
  by_cases q2 : q=2
  · subst q;exact stop e a d
  exact thirtyOdd e a d D cap sq3 sq5 big bf bg bh p2 q2

omit [NeZero n] in
theorem thirty (rr : R.Prime) (big : 7≤R) (shape : n=30*R^b)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  have D : Trio n 3 5 R := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_,rr,by omega,by omega,by omega⟩
    intro s pr dn
    rw [shape,show 30=2*(3*5) by decide] at dn
    rcases pr.dvd_mul.mp dn with u|u
    · rcases pr.dvd_mul.mp u with t|t
      · exact .inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp t)
      rcases pr.dvd_mul.mp t with t|t
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp t))
      exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp t)))
    exact .inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq pr rr).mp (pr.dvd_of_dvd_pow u))))
  have bound (p : ℕ) (pp : p.Prime) (u : p=2 ∨ p=3 ∨ p=5) : n.factorization p≤1 := by
    rw [shape,Nat.factorization_mul (by decide) (pow_ne_zero _ rr.ne_zero),add_apply,
      rr.factorization_pow,Finsupp.single_apply,ite_eq_right (by omega : p≠R),add_zero]
    by_contra! l
    have d := (pp.pow_dvd_iff_le_factorization (by decide : 30≠0)).mpr (by omega : 2≤(30:ℕ).factorization p)
    rcases u with rfl|rfl|rfl <;> revert d <;> decide
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,_,_,bf,bg,bh,E,a,d⟩ := from7 hn X Y e bad
  exact thirtyStop E a d D (bound 2 (by decide) (by decide)) (bound 3 D.pp (by decide))
    (bound 5 D.qq (by decide)) (by omega) bf bg bh

end Classification
