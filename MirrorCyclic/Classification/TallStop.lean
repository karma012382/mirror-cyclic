import MirrorCyclic.Classification.LowPair
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h G : Word n} {k l w u : ZMod n} {r : ℕ}
theorem tallStop (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (sp : n.factorization p≤2) (cap : n.factorization 2≤3) (bf : Binary f)
    (F : Fork f G (2^(j-1)) x k l t u)
    (pk : v p k=1) (qk : v q k=1) (rk : v r k=0)
    (pl : v p l=2) (ql : v q l=0) (rl : v r l=0)
    (lz : Live f z) (lw : Live f w) (eq : z+w=y) (z2 : v 2 z=j) : False := by
  have T := fun v lv => cleanQ e a d D sq sr F.lk pk qk rk lz lw eq z2 (u:=v) lv
  by_cases h1 : j=1
  · rw [h1] at d T
    exact crossPQ e a d D bf (fun v lv => (T v lv).1)
      fun v lv dy => by by_contra! h;have := ((T v lv).2 (by omega)).2;omega
  have jp := d.pos;have := vbound z 2

  obtain ⟨qz,rz,_⟩ := lowQ e a d D sq sr F.lk pk qk rk lz lw eq z2
  have k2 := lt_of_not_ge (separateLevels e a d F.lk pk.ge)
  have l2 := lt_of_not_ge (separateLevels e a d F.ll (by omega))
  have dk := dropDiv (2^(j-1)) (axisDiv a.ax (a.level.trans pk.symm).le)
  have dl := dropDiv (2^(j-1)) (axisDiv a.ax (show v p x≤v p l by rw [a.level];omega))
  obtain ⟨L,M,od,hn⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  have exclude (c : ZMod n) (lc : Live f c) (pc : 1<v p c) : v q c=0 := by
    by_contra! no
    have cp := vbound c p;have cq := vbound c q
    have dy := cutDy e a d lc (by omega)
    exact F.noLarger dk dl lc dy (D.dropped _ _ _ (by omega) (by omega) (by omega) (by omega))
      (D.dropped _ _ _ (by omega) (by omega) (by omega) (by omega))
  apply jointSlots hn od bf D.pp D.qq D.rr D.pp D.p2 D.pq D.rp.symm D.rq.symm
    (i:=1) (j:=0) (b:=0) ⟨l,F.ll,by omega,by omega⟩ ⟨k,F.lk,by omega,by omega⟩ ⟨z,lz,by omega⟩
  case ma =>
    have B := lowBalance e a d D sq sr cap F.lk pk qk rk (fun y => 1<v p y ∧ 0<v p y)
      (fun _ _ s => s.2) (by
        intro y z ly lz sy sz s ps ne
        have := (T _ ly).1 sy.2;have := (T _ lz).1 sz.2
        have := vbound y p;have := vbound z p
        have := exclude y ly sy.1;have := exclude z lz sz.1
        by_cases dn : s ∣ n
        · rcases D.two _ ps dn ne with t|t|t <;> subst s <;> omega
        rw [lacks y dn,lacks z dn])
    simpa only [and_imp] using B
  case mb =>
    have B := lowBalance e a d D sq sr cap F.lk pk qk rk (fun y => 0<v q y ∧ 0<v p y)
      (fun _ _ s => s.2) (by
        intro y z ly lz sy sz s ps ne
        have := (T _ ly).1 sy.2;have := (T _ lz).1 sz.2
        have := vbound y q;have := vbound z q
        have := exclude y ly;have := exclude z lz
        by_cases dn : s ∣ n
        · rcases D.two _ ps dn ne with t|t|t <;> subst s <;> omega
        rw [lacks y dn,lacks z dn])
    simpa only [and_imp] using B
  intro c lc
  obtain ⟨pc,qc⟩ := T c lc
  have cp := vbound c p;have cq := vbound c q;have cd := vbound c 2
  refine ⟨fun h => ⟨?_,(pc (by omega)).le⟩,fun h => (qc h).1.le,?_⟩
  · by_contra! no
    have dy := cutDy e a d lc (by omega)
    exact F.noLarger dk dl lc dy (D.dropped _ _ _ (by omega) (by omega) (by omega) (by omega))
      (D.dropped _ _ _ (by omega) (by omega) (by omega) (by omega))
  intro lo q0 r0
  have p0 : v p c=0 := by
    by_contra! no
    have c2 := lt_of_not_ge (separateLevels e a d lc (by omega))
    exact F.noMiddle lc (dropDiv _ (axisDiv a.ax (by rw [a.level];omega)))
      (D.dropped _ _ _ (by omega) (by omega) (by omega) (by omega))
      (D.dropped _ _ _ (by omega) (by omega) (by omega) (by omega))
  have ax : axis 2 c := by
    intro s pr ne
    by_cases dn : s ∣ n
    · rcases D.two _ pr dn ne with h|h|h <;> subst s <;> omega
    exact lacks _ dn
  exact (va (i:=3) d.pr).mpr ⟨ax,cd.trans cap⟩


end Classification
