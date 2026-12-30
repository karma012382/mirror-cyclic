import MirrorCyclic.Classification.TallCase
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {s k l w u : ZMod n} {r : ℕ}
theorem tallDy (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (sp : n.factorization p≤2) (cap : n.factorization 2≤3) (bf : Binary f) (bh : Binary h) : False := by
  have pair {z w : ZMod n} (lz : Live f z) (lw : Live f w) (eq : z+w=y) : j<v 2 z := by
    by_contra! le
    have nz : v 2 z≠j := tallExclude e a d D sq sr sp cap bf lz lw eq
    have nw : v 2 w≠j := tallExclude e a d D sq sr sp cap bf lw lz ((add_comm ..).trans eq)
    have H := sumAt 2 z w;rw [eq,d.level] at H;unfold SumAt at H;omega
  by_cases ne : j=1
  · exact tallOne e a d D sq sr sp cap bf bh ne pair
  obtain ⟨z,w,_,_,lz,lw,_,_,eq,_⟩ := d.bad.witness
  have j2 : j=2 := by have := pair lz lw eq;have := vbound z 2;have := d.pos;omega
  subst j
  obtain ⟨s,k,l,t,u,ik,il,F⟩ := realFork e a d
  have step {k l t u : ZMod n} (F : Fork f (slide g s) (2^(2-1)) x k l t u)
      (ik : 1≤v p k) (kl : v p k≤v p l) : False := by
    by_cases a1 : v q l<v q k
    · exact tallCase e a d D sq sr sp cap bf bh pair F ik kl a1
    by_cases b1 : v r l<v r k
    · exact tallCase e a d D.swap sr sq sp cap bf bh pair F ik kl b1
    have := lt_of_not_ge (separateLevels e a d F.lk ik)
    exact F.noMiddle F.lk (dropDiv _ (axisDiv a.ax (by rw [a.level];omega))) (dvd_refl _)
      (D.dropped _ _ _ (by omega) kl (by omega) (by omega))
  exact (le_total _ _).elim (step F ik) (step F.rev il)

end Classification
