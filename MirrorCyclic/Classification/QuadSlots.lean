import MirrorCyclic.Classification.ActPairs
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {a r s M : ℕ} {A B T k l w : ZMod n}
theorem twinChange (da : A*a=0) (db : B*b=0) (bp : 0<b)
    (twin : ∀ k, Live f k → k*T≠0 → (k*A=0 ↔ k*B=0)) (x : ZMod n)
    (ne : row f a A x≠row f a A (x+T)) : row f b B x≠row f b B (x+T) := by
  let U := row f a A
  let V := row f b B
  have eq : plus (scale b (slide U T)) (scale a V)=plus (scale b U) (scale a (slide V T)) := by
    apply ft_ext
    intro k
    rw [ft_plus,ft_sc,ft_sc,ft_sl,ft_plus,ft_sc,ft_sc,ft_sl]
    by_cases h : k*T=0
    · rw [mul_neg,h,neg_zero,E0,mul_one,mul_one]
    have r : (b : K n)*ft U k=(a : K n)*ft V k := by
      by_cases hk : Live f k
      · by_cases u : k*A=0
        · unfold U V
          rw [ft_keep _ _ u,ft_keep _ _ ((twin k hk h).mp u),mul_left_comm]
        unfold U V
        rw [ft_kill f a u (by rw [mul_assoc,da,mul_zero]),
          ft_kill f b (mt (twin k hk h).mpr u) (by rw [mul_assoc,db,mul_zero]),mul_zero,mul_zero]
      unfold U V;rw [ft_row,ft_row,not_ne_iff.mp hk];ring
    rw [← mul_assoc,← mul_assoc (a:K n),r,add_comm]
  have u := congrFun eq x
  change b*U (x+T)+a*V x=b*U x+a*V (x+T) at u
  intro t
  change V x=V (x+T) at t
  rw [← t] at u
  exact ne (Nat.eq_of_mul_eq_mul_left bp (Nat.add_right_cancel u).symm)

theorem quadSlots (D : Quad n p q r s) (cap : n.factorization 2≤2)
    (rk : v r k=0) (qk : v q k=0) : O k ∣ 4*s*p := by
  have dv (t u v : ℕ) (pt : t.Prime) (pos : 0<v) (dv : t^u ∣ v) : u≤v.factorization t :=
    (pt.pow_dvd_iff_le_factorization pos.ne').mp dv
  have hp := D.pp.pos;have hs := D.ss.pos
  rw [← Nat.factorization_prime_le_iff_dvd (op _).ne' (by positivity)]
  intro t pt;change v t k ≤ _
  have := D.hi k
  by_cases dn : t ∣ n
  · rcases D.all _ pt dn with l|l|l|l|l
    · subst t;exact ((vbound k 2).trans cap).trans (dv _ _ _ pt (by positivity)
        (by exact (dvd_mul_right (2^2) s).trans (dvd_mul_right ..)))
    · subst t;exact this.1.trans (dv _ _ _ pt (by positivity) (by rw [pow_one];exact dvd_mul_left ..))
    · rw [l,qk];omega
    · rw [l,rk];omega
    subst t;exact this.2.2.2.trans (dv _ _ _ pt (by positivity)
      (by rw [pow_one];exact (dvd_mul_left ..).trans (dvd_mul_right ..)))
  rw [lacks _ dn];omega

theorem bareSlots (D : Quad n p q r s) (cap : n.factorization 2≤2)
    (pk : v p k=0) (rk : v r k=0) (sk : v s k=0) : O k ∣ (4*1)*q := by
  have hq := D.qq.pos
  rw [← Nat.factorization_prime_le_iff_dvd (op _).ne' (by positivity)]
  intro t pt;change v t k≤_
  by_cases dn : t ∣ n
  · rcases D.all _ pt dn with l|l|l|l|l
    · subst t;exact ((vbound k 2).trans cap).trans
        ((pt.pow_dvd_iff_le_factorization (by positivity)).mp (dvd_mul_right ..))
    · rw [l,pk];omega
    · subst t;exact (D.hi k).2.1.trans ((pt.dvd_iff_one_le_factorization (by positivity)).mp (dvd_mul_left ..))
    · rw [l,rk];omega
    rw [l,sk];omega
  rw [lacks _ dn];omega

theorem underCut (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤2)
    (ll : Live f l) (il : 0<v q l) (rl : v r l=0) (sl : v s l=0)
    (shape : ∀ w, Live f w → 0<v p w → v r w=0 → v s w=1)
    (da : A*↑(m:ℕ)=0) :
    (∀ k, Live (row f m A) k → 0<v p k → 0<v 2 k) ∨
    (∀ k, Live (row f m A) k → 0<v p k → v 2 k≤1) ∨
    (∃ k, Live (row f m A) k ∧ k*A=0 ∧ 0<v r k) := by
  by_contra! no
  obtain ⟨⟨u,lu,pu,du⟩,⟨w,lw,pw,dw⟩,gone⟩ := no
  have ru := gone u lu (rowKill lu da).2
  have rw' := gone w lw (rowKill lw da).2
  have lu := (rowKill lu da).1;have lw := (rowKill lw da).1
  have su := shape u lu pu (by omega);have sw := shape w lw pw (by omega)
  have dk := (underAll e.rev d a D.flip ll il lw pw (by omega) (by omega)).2
  have cl := (vbound l 2).trans cap
  have cw := (vbound w 2).trans cap
  have ql : v q l=1 := by have := D.hi l;omega
  obtain ⟨z,C,F,E⟩ := exactFan e.second d ll ql
  have ax : axis 2 z := by
    intro t pt ne
    by_cases dn : t ∣ n
    · rcases D.all _ pt dn with v|v|v|v|v
      · contradiction
      · rw [v];have := ctxSmall e.rev d a C;omega
      · rw [v,C.1]
      · rw [v,E _ D.rr D.qr.symm,rl]
      rw [v,E _ D.ss D.qs.symm,sl]
    exact lacks _ dn
  apply F.block e.rev a.bad
  apply mixCover a D.p2 lw pw lu (by omega) _ (pureOrd Nat.prime_two ax (by rw [E 2 Nat.prime_two D.q2.symm];omega))
  intro t pt ne
  have := D.hi u;have := D.hi w
  have := lt_of_not_ge (separateLevels e a d lu pu);have := lt_of_not_ge (separateLevels e a d lw pw)
  by_cases dn : t ∣ n
  · rcases D.all _ pt dn with v|v|v|v|v <;> subst t <;> omega
  rw [lacks _ dn,lacks _ dn]

end Classification
