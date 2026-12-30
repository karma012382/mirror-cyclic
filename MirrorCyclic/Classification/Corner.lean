import MirrorCyclic.Classification.QuadFan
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
theorem Crown.turn (C : Crown f p r s) : Crown f p s r := by
  obtain ⟨k,h,j,m⟩ := C
  exact ⟨k,h,j,fun w lw iw => (m w lw iw).symm⟩

theorem noCorner (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤1) (bf : Binary f)
    (big : 5≤r) : Crown f p r s := by
  by_contra C
  obtain ⟨k,lk,pk,rk,sk⟩ := solo D a C
  obtain ⟨m,lm,pm,sm,rm⟩ := solo D.turn a (fun t => C t.turn)
  have twin (w : ZMod n) (lw : Live f w) (iw : 0<v q w) : v r w=v s w := by
    have := D.hi w
    by_contra! ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact notSameProfile e a d D cap lm pm.ge lw iw (by omega) (by omega)
    exact notSameProfile e a d D cap lk pk.ge lw iw (by omega) (by omega)
  obtain ⟨l,ll,jl,rl⟩ := cornerBig e a d D cap C big twin
  obtain ⟨A,i,ai,da,ta,z,za⟩ := stepAxis D.rr lk (show 0<v r k by omega)
  obtain ⟨B,j,bj,db,tb,_⟩ := stepAxis D.ss lm (show 0<v s m by omega)
  have small : Little (row f (r^i) A) q := by
    intro w hw iw
    obtain ⟨lw,wa⟩ := rowKill hw da
    have rw := (ta w).mp wa
    have sw := twin w lw iw
    have pw := lt_of_not_ge (separateLevels e.rev d a lw iw)
    have w2 := underTop e.rev d a D.flip cap lw iw lk pk.ge (by omega) (by omega)
    apply ord2q D.qq D.q2 w2 (by have := D.hi w;omega)
    intro t pr t2 tq
    by_cases dn : t ∣ n
    · rcases D.all _ pr dn with h|h|h|h|h <;> subst t <;> omega
    exact lacks _ dn
  have hrow : Live (row f (r^i) A) l := by
    rw [Live,ft_keep _ _ ((ta l).mpr rl.le)]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero i D.rr.ne_zero)) ll
  have sq : n.factorization q=1 := by have := vbound l q;have := D.simple _ D.qq D.q2;omega
  apply za
  symm
  apply meanConst D.qq sq bf ai small hrow jl _ z
  intro t z test
  exact meanEdge da db (Nat.coprime_pow_primes _ _ D.rr D.ss D.rs)
    (fun w lw wt => by rw [ta,tb,twin w lw (test w wt)]) z

theorem oddQuad (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤1) (bf : Binary f) : False := by
  have c : Crown f p r s ∧ Crown f q r s := by
    by_cases big : 5≤r
    · exact ⟨noCorner e a d D cap bf big,noCorner e.rev d a D.flip cap bf big⟩
    have bs : 5≤s := by
      have hr := (D.rr.eq_two_or_odd.resolve_left D.r2);have hs := (D.ss.eq_two_or_odd.resolve_left D.s2)
      have := D.r2;have := D.s2;have := D.rs
      have := D.rr.two_le;have := D.ss.two_le
      omega
    exact ⟨(noCorner e a d D.turn cap bf bs).turn,(noCorner e.rev d a D.flip.turn cap bf bs).turn⟩
  obtain ⟨z,oz,m⟩ := crownFan e a d D cap c.1
  obtain ⟨w,ow,M⟩ := crownFan e.rev d a D.flip cap c.2
  exact e.exclude (m.orbit (oz.trans ow.symm)).flex M.flex (by decide) (by decide)

end Classification
