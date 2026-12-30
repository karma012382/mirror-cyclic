import MirrorCyclic.Classification.Round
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
theorem bothSimple (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (cap : n.factorization 2≤1) (sp : n.factorization p≤1)
    (sq : n.factorization q≤1) : False := by
  classical
  obtain rfl := a.one sp
  obtain rfl := d.one sq
  obtain ⟨t,lt,it⟩ := a.hit
  let S := univ.filter fun k => Live f k ∧ (1≤v p k ∨ 1≤v q k)
  obtain ⟨z,hz,mini⟩ := S.exists_min_image (v r) ⟨t,mem_filter.mpr ⟨mem_univ _,lt,.inl it⟩⟩
  obtain ⟨lz,ip|jq⟩ := (mem_filter.mp hz).2
  · exact bottomStop e.rev d a D.flip cap sq sp lz ip fun k lk jk => mini k (mem_filter.mpr ⟨mem_univ _,lk,.inr jk⟩)
  exact bottomStop e a d D cap sp sq lz jq fun k lk ik => mini k (mem_filter.mpr ⟨mem_univ _,lk,.inl ik⟩)

theorem thinTrio (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (cap : n.factorization 2≤1)
    (sq : n.factorization q≤1) (sr : n.factorization r≤1) (bf : Binary f) (bh : Binary h) :
    2≤ i ∧ i< n.factorization p ∧ 7≤q := by
  have l : 2≤ i := by
    have := a.pos
    by_contra! lt
    obtain rfl : i=1 := by omega
    exact narrowFirst e a d D cap sq sr bf
  have u := lt_of_not_ge (apexStop e a d D cap sq sr)
  refine ⟨l,u,?_⟩
  by_contra! h
  have := d.pr.two_le;have := D.q2
  have n4 : q≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ d.pr)
  have n6 : q≠6 := fun eq => (by decide : ¬Nat.Prime 6) (eq ▸ d.pr)
  exact towerThree e a d (narrowTower e a d D cap sq sr) (by omega) bf bh sr

theorem residueTrio (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    {s t : ℕ} (D : Trio n s t r) (cap : n.factorization 2≤1)
    (sq : n.factorization t≤1) (sr : n.factorization r≤1) (bf : Binary f) (bg : Binary g) (bh : Binary h) :
    (p=s ∧ 2≤ i ∧ i< n.factorization s ∧ 7≤q) ∨ (q=s ∧ 2≤j ∧ j< n.factorization s ∧ 7≤p) := by
  have dy {g h : Word n} {p i j : ℕ} {x y : ZMod n} (e : Exchange f g h)
      (a : Fail f g p i x) (d : Fail f h 2 j y) : False := by
    rcases D.two _ a.pr a.dv (noSame e a d) with rfl|rfl|rfl
    · exact dyadicTrio e a d D cap sq (.inl sr)
    · exact dyadicTrio e a d D.flip.swap cap sr (.inr sq)
    exact dyadicTrio e a d D.swap.flip.swap cap sq (.inr sr)
  by_cases p2 : p=2
  · subst p;exact (dy e.rev d a).elim
  by_cases q2 : q=2
  · subst q;exact (dy e a d).elim
  have ne := noSame e a d
  rcases D.two _ a.pr a.dv p2 with rfl|rfl|rfl <;>
    rcases D.two _ d.pr d.dv q2 with rfl|rfl|rfl <;> try contradiction
  · exact .inl ⟨rfl,thinTrio e a d D cap sq sr bf bh⟩
  · exact .inl ⟨rfl,thinTrio e a d D.swap cap sr sq bf bh⟩
  · exact .inr ⟨rfl,thinTrio e.rev d a D cap sq sr bf bg⟩
  · exact (bothSimple e a d D.flip.swap cap sq sr).elim
  · exact .inr ⟨rfl,thinTrio e.rev d a D.swap cap sr sq bf bg⟩
  exact (bothSimple e a d D.swap.flip.swap cap sr sq).elim

omit [NeZero n] in
theorem doubleThree (D : Trio n p q r) (sp : n.factorization p≤2) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (cap : n.factorization 2≤1)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,_,_,bf,bg,bh,E,a,d⟩ := from7 hn X Y e bad
  have := residueTrio E a d D cap sq sr bf bg bh;omega

end Classification
