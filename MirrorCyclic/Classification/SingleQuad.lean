import MirrorCyclic.Classification.QuadCover
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {r s : ℕ} {k l w u c : ZMod n}
set_option maxHeartbeats 3000000 in
theorem singleQuad (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤2) (bf : Binary f) (bh : Binary h)
    (pair : ∀ {z w}, Live f z → Live f w → z+w=y → 1<v 2 z)
    (lk : Live f k) (ll : Live f l) (pk : v p k=1) (pl : v p l=1)
    (nk : ¬Incl q r s k l) (nl : ¬Incl q r s l k) (mk : ¬Many q r s k) : False := by
  have K := D.hi k;have L := D.hi l
  have top {t u : ZMod n} (lt : Live f t) (pt : v p t=1) (lu : Live f u) (du : 1<v 2 u) :
      ¬Incl q r s t u := fun H => topHit e a d lt pt lu du (D.off _ _ H.1 H.2.1 H.2.2)
  have finish {t : ZMod n} (lt : Live f t) (it : 0<v p t)
      (all : ∀ w, Live f w → 1<v 2 w → Incl q r s w t) : False := by
    have t2 := lt_of_not_ge (separateLevels e a d lt it)
    apply oddShort e a d bf bh (by omega) lt it (by omega) pair
    intro w lw dw b pb ne
    by_cases bp : b=p
    · subst b;have := lt_of_not_ge fun i => separateLevels e a d lw i dw.le;omega
    obtain ⟨u,c,k⟩ := all _ lw dw
    exact D.off _ _ u c k b pb ne bp
  unfold Many at mk
  unfold Incl at nk nl
  by_cases ml : Many q r s l
  · apply finish ll pl.ge
    intro w lw dw
    have N := top lk pk lw dw
    have := D.hi w;unfold Many at ml;unfold Incl at N ⊢;omega
  unfold Many at ml
  obtain ⟨z,w,_,_,lz,lw,_,_,eq,_⟩ := d.bad.witness
  obtain ⟨u,c,⟨lu,pu⟩,⟨lc,dc⟩,ne⟩ := mixed bf a.pr d.pr (by decide : 0<(1:ℕ)) (by decide : 0<(2:ℕ))
    ⟨lk,(vd a.pr).mpr pk.ge⟩ ⟨lz,(vd d.pr).mpr (pair lz lw eq)⟩
    (fun _ u t => separateLevels e a d u.1 ((vd a.pr).mp u.2) (by have := (vd d.pr).mp t;omega))
  have ic := (vd d.pr).mp dc;have iu := (vd a.pr).mp pu
  have ud := lt_of_not_ge (separateLevels e a d lu iu)
  have cp := lt_of_not_ge fun h => separateLevels e a d lc h (by omega)
  have kc := top lk pk lc ic;have lc' := top ll pl lc ic
  unfold Incl at kc lc'
  apply finish lu iu
  intro v' lv dv
  have kv := top lk pk lv dv;have lv' := top ll pl lv dv
  unfold Incl at kv lv'
  have := D.hi v';have := D.hi c
  by_contra bad
  unfold Incl at bad
  apply ne
  apply Nat.coprime_of_dvd
  intro t pt tu tc
  have h1 : 1≤v t u := (pt.dvd_iff_one_le_factorization (op u).ne').mp tu
  have h2 : 1≤v t c := (pt.dvd_iff_one_le_factorization (op c).ne').mp tc
  rcases D.all t pt (tu.trans (on u)) with h|h|h|h|h <;> subst t <;> omega

end Classification
