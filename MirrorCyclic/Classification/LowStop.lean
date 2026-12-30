import MirrorCyclic.Classification.DoubleCut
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
theorem crossPQ (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 1 y)
    (D : Trio n p q r) (bf : Binary f)
    (pr : ∀ u, Live f u → 0<v p u → v r u=0)
    (qd : ∀ u, Live f u → 0<v 2 u → v q u=0) : False := by
  obtain ⟨k,lk,ik⟩ := a.hit
  obtain ⟨l,ll,jl⟩ := d.hit
  obtain ⟨z,w,⟨lz,pz⟩,⟨lw,dw⟩,ne⟩ := mixed bf a.pr d.pr (by decide : 0<(1:ℕ)) (by decide : 0<(1:ℕ))
    ⟨lk,(vd a.pr).mpr ik⟩ ⟨ll,(vd d.pr).mpr jl⟩
    (fun _ u t => separateLevels e a d u.1 ((vd a.pr).mp u.2) ((vd d.pr).mp t))
  apply ne
  have iz := (vd a.pr).mp pz;have jw := (vd d.pr).mp dw
  have dz := lt_of_not_ge (separateLevels e a d lz iz)
  have pw := lt_of_not_ge (fun h => separateLevels e a d lw h jw)
  have qw := qd w lw jw;have rz := pr z lz iz
  apply Nat.coprime_of_dvd
  intro t pt tz tw
  have h1 : 1≤v t z := (pt.dvd_iff_one_le_factorization (op z).ne').mp tz
  have h2 : 1≤v t w := (pt.dvd_iff_one_le_factorization (op w).ne').mp tw
  rcases D.all t pt (tz.trans (on z)) with h|h|h|h <;> subst t <;> omega

theorem lowStop (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (_sp : n.factorization p≤2) (cap : n.factorization 2≤2) (bf : Binary f)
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
  have j2 : j=2 := by omega
  obtain ⟨qz,rz,_⟩ := lowQ e a d D sq sr F.lk pk qk rk lz lw eq z2
  have k2 := lt_of_not_ge (separateLevels e a d F.lk pk.ge)
  have l2 := lt_of_not_ge (separateLevels e a d F.ll (by omega))
  have dk := dropDiv (2^(j-1)) (axisDiv a.ax (a.level.trans pk.symm).le)
  have dl := dropDiv (2^(j-1)) (axisDiv a.ax (show v p x≤v p l by rw [a.level];omega))
  apply noThree bf D.pp D.qq D.rr D.pq D.rp.symm D.rq.symm
    (i:=1) (j:=0) (b:=0) ⟨l,F.ll,by omega⟩ ⟨k,F.lk,by omega⟩ ⟨z,lz,by omega⟩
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
  have dc : v 2 c ≤ 1 := by
    by_contra! hi
    exact directHit e a d F.lk pk.ge lc (by omega) (oddLe D _ _ (by omega) (by omega) (by omega))
  have ax : axis 2 c := by
    intro s pr ne
    by_cases dn : s ∣ n
    · rcases D.two _ pr dn ne with h|h|h <;> subst s <;> omega
    exact lacks _ dn
  simpa using (va d.pr).mpr (show axis 2 c ∧ v 2 c ≤ 1 from ⟨ax,dc⟩)

end Classification
