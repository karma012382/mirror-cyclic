import MirrorCyclic.Classification.SpinForce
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
theorem belowThree (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (lk : Live f k) (ik : v p k=i) (ll : Live f l) (jl : j≤v q l)
    (le : v r k≤v r l) : 0<v 2 k ∧ v 2 l≤v 2 k := by
  obtain ⟨z,c,m,S⟩ := exactFan e.first a lk ik
  have dy := S 2 Nat.prime_two D.p2.symm
  have vy := d.ax 2 Nat.prime_two D.q2.symm
  have yz := vsub 2 y z
  have ctx := ctxSmall e a d c
  by_contra! no
  have dv := D.divBy z l (by omega) (by rw [c.1];omega) (by omega) ((S r D.rr D.rp).le.trans le)
  apply m.block e d.bad
  apply doubleCover ll (fun s pr => (vsub ..).trans (max_le
    (vord.mp (axisDiv d.ax (d.level.le.trans jl)) s pr) (vord.mp dv s pr)))
  omega

theorem sameR (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (lk : Live f k) (ik : v p k=i) (ll : Live f l) (jl : v q l=j) :
    v r k≠v r l := by
  intro eq
  have := belowThree e a d D lk ik ll jl.ge eq.le
  have := belowThree e.rev d a D.flip ll jl lk ik.ge eq.ge
  obtain ⟨z,c,m,S⟩ := exactFan e.first a lk ik
  obtain ⟨w,C,M,T⟩ := exactFan e.second d ll jl
  exact sameFan3 e a d D c m C M
    (by rw [S _ D.rr D.rp,T _ D.rr D.rq,eq])
    (by rw [S _ Nat.prime_two D.p2.symm,T _ Nat.prime_two D.q2.symm];omega)

theorem strictBottom (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (ll : Live f l) (jl : v q l=j)
    (low : ∀ w, Live f w → i≤v p w → v r l<v r w)
    (lk : Live f k) (ik : i≤v p k)
    (top : ∀ w, Live f w → i≤v p w → v p w≤v p k ∧ v q w≤v q k ∧ v r w≤v r k) : False := by
  have T (w : ZMod n) (lw : Live f w) (iw : i≤v p w) :=
    belowThree e.rev d a D.flip ll jl lw iw (low _ lw iw).le
  obtain ⟨z,o,m⟩ := spinForce e a d D.p2 D.q2 lk ik ll jl.ge (T _ lk ik).1
    (fun w lw iw => (T _ lw iw).2) (fun w lw iw => oddLe D _ _ (top w lw iw).1 (top w lw iw).2.1 (top w lw iw).2.2)
  apply noTopFan e a d D.q2 ll jl (T _ lk ik).1 _ o m
  intro w lw iw s pr ne nq h
  by_cases dn : s ∣ n
  · rcases D.two _ pr dn ne with t|t|t
    · subst s;have := lt_of_not_ge (fun v => separateLevels e a d ll v jl.ge);omega
    · contradiction
    subst s;exact low w lw iw
  rw [lacks _ dn] at h;omega

theorem exactThree (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (sp : n.factorization p≤ i) (sq : n.factorization q≤j)
    (small : i=1 ∧ j=1 ∨ n.factorization r≤1) : False := by
  classical
  obtain ⟨k,lk,ik⟩ := a.hit
  let S := univ.filter fun w => Live f w ∧ (i≤v p w ∨ j≤v q w)
  obtain ⟨m,hm,min⟩ := S.exists_min_image (v r) ⟨k,mem_filter.mpr ⟨mem_univ _,lk,.inl ik⟩⟩
  have aux {p q i j : ℕ} {g h : Word n} {x y : ZMod n}
      (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
      (D : Trio n p q r) (sp : n.factorization p≤ i) (sq : n.factorization q≤j)
      (small : i=1 ∧ j=1 ∨ n.factorization r≤1)
      (lm : Live f m) (jm : j≤v q m) (low : ∀ w, Live f w → i≤v p w → v r m≤v r w) : False := by
    have exactP (w : ZMod n) (iw : i≤v p w) := iw.antisymm ((vbound w p).trans sp) |>.symm
    have vq := jm.antisymm ((vbound m _).trans sq) |>.symm
    have strict (w : ZMod n) (lw : Live f w) (iw : i≤v p w) : v r m<v r w :=
      (low w lw iw).lt_of_ne (sameR e a d D lw (exactP _ iw) lm vq).symm
    obtain ⟨t,lt,it⟩ := a.hit
    let T := univ.filter fun w => Live f w ∧ i≤v p w
    obtain ⟨u,hu,maxi⟩ := T.exists_max_image (fun w => v q w+v r w) ⟨t,mem_filter.mpr ⟨mem_univ _,lt,it⟩⟩
    obtain ⟨lu,iu⟩ := (mem_filter.mp hu).2
    apply strictBottom e a d D lm vq strict lu iu
    intro w lw iw
    have A := maxi w (mem_filter.mpr ⟨mem_univ _,lw,iw⟩)
    have := strict w lw iw;have := strict u lu iu
    have := exactP w iw;have := exactP u iu
    have := vbound w r;have := vbound u r
    have := lt_of_not_ge (separateLevels e a d lu iu)
    have := lt_of_not_ge (separateLevels e a d lw iw)
    omega
  obtain ⟨lm,im|jm⟩ := (mem_filter.mp hm).2
  · exact aux e.rev d a D.flip sq sp (small.imp_left And.symm) lm im
      fun w lw jw => min w (mem_filter.mpr ⟨mem_univ _,lw,.inr jw⟩)
  exact aux e a d D sp sq small lm jm fun w lw iw => min w (mem_filter.mpr ⟨mem_univ _,lw,.inl iw⟩)

end Classification
