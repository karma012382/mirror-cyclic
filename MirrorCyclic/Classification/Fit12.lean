import MirrorCyclic.Classification.Read12
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {M L : ℕ}
theorem twelveRows (eq : n=2^L*M) (od : Odd M) (bf : Binary f)
    (high : ∀ k, Live f k → 1<v 2 k → O k=12) :
    readD (row f M (↑(12:ℕ))) 6 M ∧ Period (row f M (↑(12:ℕ))) (2*6) ∧
    Period (row (row f M (↑(12:ℕ))) 3 (↑(4:ℕ))) 2 := by
  have spec (k : ZMod n) (lk : Live f k) : O k ∣ 6*M ∨ O k ∣ 2*6 := by
    by_cases h : 1<v 2 k
    · exact .inr (dvd_of_eq (high k lk h))
    exact .inl ((levelBound eq k 1 (by omega)).trans (Nat.mul_dvd_mul (by decide : 2^1 ∣ 6) (dvd_refl M)))
  have a : Period f (2*6*M) := by
    apply (spectral _).mpr
    intro k l
    exact (spec k l).elim (fun d => d.trans (by rw [mul_assoc];exact dvd_mul_left ..)) (fun d => d.trans (dvd_mul_right ..))
  have p : Period (row f M (↑(12:ℕ))) (2*6) := missPer a (fun _ _ d => d)
  refine ⟨parities bf od a spec,p,?_⟩
  apply missPer (m:=4) (M:=3) (by exact p)
  intro k l d
  have z := (liveRow l a).1
  obtain ⟨ax,v2⟩ := (va (i:=2) Nat.prime_two).mp d
  by_cases h : 1<v 2 k
  · rw [high k z h] at d;exact (by decide : ¬12 ∣ 4) d |>.elim
  exact (va (i:=1) Nat.prime_two).mpr ⟨ax,by omega⟩

theorem fit12 (bf : Binary f) (bg : Binary g) (e : Norm f g)
    (high : ∀ k, Live f k → 1<v 2 k → O k=12) (o : O x=12) :
    ∃ t, ft g x=ft f x*E (x*t) := by
  obtain ⟨a,M,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  have mz : (M:ℤ)≠0 := by have := Nat.odd_iff.mp od;omega
  obtain ⟨u,p,A⟩ := twelveRows eq od bf high
  obtain ⟨v,q,B⟩ := twelveRows eq od bg (fun k l => high k (e.rev.live l))
  obtain ⟨l,m,i,lf,mf,ri⟩ := normal12 u mz A p
  obtain ⟨s,t,j,lg,mg,rj⟩ := normal12 v mz B q
  have corr : ∀ i, Corr (row f M (↑(12:ℕ))) 6 i=Corr (row g M (↑(12:ℕ))) 6 i := by
    apply weakCorr p q _ (by decide) ((dvd_of_eq o.symm).trans (on x))
    intro k _ _
    rw [ft_row,ft_row,ft_row,ft_row,mul_mul_mul_comm (ft f k),e k,mul_mul_mul_comm (ft g k)]
  have l1 := mul_left_cancel₀ (pow_ne_zero 2 mz) (lf.symm.trans ((corr 0).trans lg))
  have l2 := mul_left_cancel₀ (pow_ne_zero 2 mz) (mf.symm.trans ((corr 1).trans mg))
  subst s;subst t
  have same := ri.trans rj.symm
  simp only [read12,Prod.mk.injEq] at same
  obtain ⟨t,H⟩ := matchD x (by rw [o];decide : ¬O x ∣ 6) i j (seqExtend p q (by decide) i j (by
    intro r hr;interval_cases r <;> tauto))
  refine ⟨t,?_⟩
  have z := (ord_dvd ..).mp (dvd_of_eq o)
  rw [ft_keep _ _ z,ft_keep _ _ z] at H
  simpa [mul_assoc] using (mul_left_cancel₀ (show (M:K n)≠0 by exact_mod_cast mz) (by simpa [mul_assoc] using H :
    (M:K n)*ft g x=(M:K n)*(ft f x*E (x*t))))

end Classification
