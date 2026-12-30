import MirrorCyclic.Classification.ResidueSlots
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
theorem unseen (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 2 y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (sp : n.factorization p≤2) (cap : n.factorization 2≤3) (bf : Binary f)
    (F : Fork f G (2^(2-1)) x k l t u)
    (pk : v p k=1) (qk : v q k=1) (rk : v r k=0)
    (pl : v p l=2) (ql : v q l=0) (rl : v r l=0)
    (pr : ∀ w, Live f w → 0<v p w → v r w=0) : False := by
  obtain ⟨z,w,lz,lw,eq⟩ : ∃ z w, Live f z ∧ Live f w ∧ z+w=y := by
    obtain ⟨z,w,_,_,lz,lw,_,_,eq,_⟩ := d.bad.witness;exact ⟨z,w,lz,lw,eq⟩
  have dy : 2<v 2 z := by
    by_contra! le
    have nz : v 2 z≠2 := tallExclude e a d D sq sr sp cap bf lz lw eq
    have nw : v 2 w≠2 := tallExclude e a d D sq sr sp cap bf lw lz ((add_comm ..).trans eq)
    have H := sumAt 2 z w;rw [eq,d.level] at H;unfold SumAt at H;omega
  have co : Nat.Coprime (p^2*q) (2^2*r) := by
    have ct : p.Coprime 2 := Nat.coprime_primes D.pp Nat.prime_two |>.mpr D.p2
    have qt : q.Coprime 2 := Nat.coprime_primes D.qq Nat.prime_two |>.mpr D.q2
    have cr : p.Coprime r := Nat.coprime_primes D.pp D.rr |>.mpr D.rp.symm
    have qr : q.Coprime r := Nat.coprime_primes D.qq D.rr |>.mpr D.rq.symm
    exact (Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_right.mpr ⟨ct.pow_right _,cr⟩).pow_left _,
      Nat.coprime_mul_iff_right.mpr ⟨qt.pow_right _,qr⟩⟩)
  have dv (s u v : ℕ) (ps : s.Prime) (pos : 0<v) (dv : s^u ∣ v) : u≤v.factorization s :=
    (ps.pow_dvd_iff_le_factorization pos.ne').mp dv
  have hp := D.pp.pos;have hq := D.qq.pos;have hr := D.rr.pos
  have cmp : ¬p ∣ 2^2*r := D.pp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left (by
    exact (dvd_pow_self p (by decide : 2≠0)).trans (dvd_mul_right ..)) co)
  apply residueSlots co bf D.pp D.qq Nat.prime_two D.pp cmp D.pq D.p2 D.q2
    (i:=1) (j:=0) (b:=2) ⟨l,F.ll,by omega,by omega⟩ ⟨k,F.lk,by omega,by omega⟩ ⟨z,lz,dy⟩
  · intro c lc
    have dc (pc : 0<v p c) := lt_of_not_ge (separateLevels e a d lc pc)
    have cp := vbound c p;have cq := vbound c q;have cr := vbound c r
    refine ⟨fun h => ⟨?_,(dc (by omega)).le⟩,?_,?_⟩
    · by_contra! no
      have := dc (by omega);have := lt_of_not_ge (separateLevels e a d F.lk pk.ge)
      have := lt_of_not_ge (separateLevels e a d F.ll (by omega))
      have dk := dropDiv (2^(2-1)) (axisDiv a.ax (a.level.trans pk.symm).le)
      have dl := dropDiv (2^(2-1)) (axisDiv a.ax (show v p x≤v p l by rw [a.level];omega))
      exact F.noLarger dk dl lc (cutDy e a d lc (by omega))
        (D.dropped _ _ _ (by have := dc (by omega);omega) (by omega) (by omega) (by omega))
        (D.dropped _ _ _ (by have := dc (by omega);omega) (by omega) (by omega) (by omega))
    · intro qc;by_contra! hi
      exact topHit e a d F.lk pk lc hi (D.off _ _ (by omega) (by omega))
    intro pc qc tc
    have p0 : v p c=0 := by
      by_contra! no
      have := pr c lc (by omega)
      exact F.noMiddle lc (dropDiv _ (axisDiv a.ax (by rw [a.level];omega)))
        (D.dropped _ _ _ (by have := dc (by omega);omega) (by omega) (by omega) (by omega))
        (D.dropped _ _ _ (by have := dc (by omega);omega) (by omega) (by omega) (by omega))
    rw [← Nat.factorization_prime_le_iff_dvd (op _).ne' (by positivity)]
    intro s ps;change v s c≤_
    by_cases dn : s ∣ n
    · rcases D.all _ ps dn with t|t|t|t
      · subst s;exact tc.trans (dv _ _ _ ps (by positivity) (dvd_mul_right ..))
      · rw [t,p0];omega
      · subst s;omega
      subst s;exact (cr.trans sr).trans (dv _ _ _ ps (by positivity) (by rw [pow_one];exact dvd_mul_left ..))
    rw [lacks _ dn];omega
  intro c lc pc
  have dy := lt_of_not_ge (separateLevels e a d lc pc)
  rw [← Nat.factorization_prime_le_iff_dvd (op _).ne' (by positivity)]
  intro s ps;change v s c≤_
  by_cases dn : s ∣ n
  · rcases D.all _ ps dn with t|t|t|t
    · subst s;exact le_trans (by omega : v 2 c≤1) (dv _ _ _ ps (by positivity) (by rw [pow_one];exact dvd_mul_right ..))
    · subst s;exact ((vbound c p).trans sp).trans (dv _ _ _ ps (by positivity)
        ((dvd_mul_right ..).trans (dvd_mul_left ..)))
    · subst s;exact ((vbound c q).trans sq).trans (dv _ _ _ ps (by positivity)
        (by rw [pow_one];exact (dvd_mul_left ..).trans (dvd_mul_left ..)))
    subst s;rw [pr c lc pc];omega
  rw [lacks _ dn];omega

end Classification
