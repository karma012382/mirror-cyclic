import MirrorCyclic.Classification.FamilyE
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
theorem underAll (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (lk : Live f k) (kp : 0<v p k)
    (ll : Live f l) (lq : 0<v q l) (le : v r k≤v r l) (lt : v s k≤v s l) :
    0<v 2 k ∧ v 2 l≤v 2 k := by
  obtain ⟨z,c,m,ez⟩ := exactFan e.first a lk (by have := D.hi k;omega)
  have qz : v q z=0 := by have := ctxSmall e a d c;omega
  have dy := ez 2 Nat.prime_two D.p2.symm
  by_contra! no
  have dz := D.divBy z l (by omega) (by rw [c.1];omega) (by omega)
    ((ez r D.rr D.pr.symm).le.trans le) ((ez s D.ss D.ps.symm).le.trans lt)
  have v2 := vsub 2 y z;rw [d.ax _ Nat.prime_two D.q2.symm] at v2
  apply m.block e d.bad
  exact doubleCover ll (fun s pr => (vsub ..).trans (max_le
    (vord.mp (axisDiv d.ax (d.level.le.trans lq)) s pr) (vord.mp dz s pr))) (by omega)

theorem distinctAll (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (lk : Live f k) (kp : 0<v p k)
    (ll : Live f l) (lq : 0<v q l) (le : v r k=v r l) (lt : v s k=v s l) : False := by
  have tk := underAll e a d D lk kp ll lq le.le lt.le
  have tl := underAll e.rev d a D.flip ll lq lk kp le.ge lt.ge
  obtain ⟨z,c,m,ez⟩ := exactFan e.first a lk (by have := D.hi k;omega)
  obtain ⟨w,C,M,ew⟩ := exactFan e.second d ll (by have := D.hi l;omega)
  have qz : v q z=0 := by have := ctxSmall e a d c;omega
  have pw : v p w=0 := by have := ctxSmall e.rev d a C;omega
  have eq : O z=O w := by
    apply vsame
    intro t pr
    by_cases dn : t ∣ n
    · rcases D.all t pr dn with h|h|h|h|h
      · subst t;rw [ez _ pr D.p2.symm,ew _ pr D.q2.symm];omega
      · rw [h,c.1,pw]
      · rw [h,C.1,qz]
      · subst t;rw [ez _ pr D.pr.symm,ew _ pr D.qr.symm,le]
      subst t;rw [ez _ pr D.ps.symm,ew _ pr D.qs.symm,lt]
    rw [lacks _ dn,lacks _ dn]
  exact e.exclude (m.orbit eq).flex M.flex (by decide) (by decide)


theorem crownMove (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (C : Crown f p r s)
    (ll : Live f l) (jl : 0<v q l)
    (bound : ∀ w, Live f w → 0<v p w → v 2 w≤v 2 l) :
    0<v 2 l ∧ (∃ w, Live f w ∧ 0<v p w ∧ v 2 w=v 2 l) ∧
    ∃ z, O z=2^v 2 l ∧ Fan f g p 1 z := by
  obtain ⟨k,lk,ik,top⟩ := C
  have div (w : ZMod n) (lw : Live f w) (iw : 0<v p w) (t : ℕ) (pt : t.Prime) (ne : t≠2) :
      v t w≤v t k := by
    obtain ⟨rw,sw⟩ := top w lw iw
    have := D.hi w;have := lt_of_not_ge (separateLevels e a d lw iw)
    by_cases dn : t ∣ n
    · rcases D.all t pt dn with h|h|h|h|h <;> subst t <;> omega
    rw [lacks w dn];omega
  have no {z : ZMod n} {b : ℕ} (P : Pass f (slide g z) (2^b))
      (low : ∀ w, Live f w → 0<v p w → v 2 w≤b) : False := by
    have U : OrbitPass f (slide g z) (2^b) k :=
      ⟨P.norm,fun _ _ l r _ => P.pair _ _ l r,fun _ _ _ l r t _ => P.tri _ _ _ l r t⟩
    apply a.bad.slideBad z
    apply orbitFix U a.ax a.level lk (by rw [dropSelf Nat.prime_two];exact Nat.sub_eq_zero_of_le (low _ lk ik))
    intro w lw iw
    apply vord.mpr;intro t pt
    by_cases h : t=2
    · subst t;rw [dropSelf Nat.prime_two,Nat.sub_eq_zero_of_le (low _ lw iw)];omega
    rw [dropPow Nat.prime_two _ h,dropPow Nat.prime_two _ h];exact div _ lw iw t pt h
  have pos : 0<v 2 l := by
    by_contra! h
    apply no (z:=0) (b:=0) (by rw [show slide g 0=g by funext x;simp [slide]];exact passOne e.rev d)
    intro w lw iw;exact (bound _ lw iw).trans h
  refine ⟨pos,?_,spinForce e a d D.p2 D.q2 lk ik ll jl pos bound div⟩
  by_contra! none
  obtain ⟨z,P⟩ := sideLow e.rev d D.q2 ll jl pos
  apply no P
  intro w lw iw;have := none w lw iw;have := bound w lw iw;omega

end Classification
