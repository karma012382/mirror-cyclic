import MirrorCyclic.Classification.Barrier
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {w k : ZMod n}
def boxN (p q i b : ℕ) := p^(i-1)*q^(b-1)
theorem Duo.valBox (D : Duo n p q) (r i b : ℕ) :
    (boxN p q i b).factorization r =
      if r=p then i-1 else if r=q then b-1 else 0 := by
  rw [boxN,Nat.factorization_mul (pow_ne_zero _ D.pp.ne_zero) (pow_ne_zero _ D.qq.ne_zero),
    D.pp.factorization_pow,D.qq.factorization_pow,add_apply,Finsupp.single_apply,Finsupp.single_apply]
  by_cases e : r=p
  · subst r;simp [D.pq]
  simp [e,eq_comm]

theorem Duo.oddBox (D : Duo n p q) (i b : ℕ) : Odd (boxN p q i b) :=
  (Odd.pow (D.pp.odd_of_ne_two D.p2)).mul (Odd.pow (D.qq.odd_of_ne_two D.q2))

theorem Duo.box0 (D : Duo n p q) (i b : ℕ) : boxN p q i b≠0 :=
  mul_ne_zero (pow_ne_zero _ D.pp.ne_zero) (pow_ne_zero _ D.qq.ne_zero)

theorem underShell (a : Live f k) (l : ∀ p : ℕ, p.Prime → v p z=0 ∨ v p z<v p k) :
    Live f (k+z) := by
  apply shell a
  apply vsame
  intro p pr
  exact ((l p pr).elim vstill vleft).symm

theorem BoxPass (e : Exchange f g h) (a : Fail f g p i x) (B : Barrier f p q i j b) :
    ∃ t, Pass f (slide h t) (boxN p q i b) := by
  obtain ⟨k,hk,ik,qk⟩ := B.anchor
  have D := B.duo
  have ip := B.ip;have bp := B.bp
  have div : boxN p q i b ∣ O k := by
    rw [← Nat.factorization_prime_le_iff_dvd (D.box0 i b) (op _).ne']
    intro r _
    rw [D.valBox]
    change _ ≤ v r k
    split
    · next h => subst r;omega
    split
    · next h => subst r;omega
    exact Nat.zero_le _
  have cut (z : ZMod n) (d : O z ∣ boxN p q i b) (r : ℕ) (pr : r.Prime) :
      v r z=0 ∨ v r z<v r k := by
    have u := (Nat.factorization_le_iff_dvd (op _).ne' (D.box0 i b)).mpr d r
    rw [D.valBox] at u
    change v r z ≤ _ at u
    split at u
    · next h => subst r;omega
    split at u
    · next h => subst r;omega
    omega
  apply quotient e a.bad (div.trans (on _)) (fun z dz => underShell hk (cut z dz))
  intro z dz
  have dy : v 2 z=0 := by
    have u := (Nat.factorization_le_iff_dvd (op _).ne' (D.box0 i b)).mpr dz 2
    rw [D.valBox,ite_eq_right D.p2.symm,ite_eq_right D.q2.symm] at u
    exact Nat.eq_zero_of_le_zero u
  apply doubleCover hk
  · intro r pr
    have h := cut z dz r pr
    apply (vsub _ _ _).trans
    apply max_le _ (by omega)
    by_cases d : r=p
    · subst r;rw [a.level];exact ik
    rw [a.ax _ pr d];omega
  rw [sub_eq_add_neg,vstill (by rw [vneg,dy] : v 2 (-z)=0),a.ax 2 Nat.prime_two D.p2.symm];omega

theorem Duo.boxAxis (D : Duo n p q) (ip : 0< i) (bp : 0<b) (k : ZMod n) :
    axis 2 (dropF (boxN p q i b) k) ↔ v p k < i ∧ v q k < b := by
  constructor
  · intro h
    have u := h p D.pp D.p2
    have w := h q D.qq D.q2
    rw [dropV _ (D.box0 i b),D.valBox] at u w
    simp only [ite_true,ite_eq_right D.pq.symm] at u w
    omega
  rintro ⟨l,r⟩ s ps ne
  rw [dropV _ (D.box0 i b),D.valBox]
  by_cases dn : s ∣ n
  · rcases (D.all s ps dn).resolve_left ne with w|w
    · subst s;simp;omega
    subst s;simp [D.pq.symm];omega
  rw [lacks _ dn];simp

theorem Barrier.upperPure (B : Barrier f p q i j b) (hk : Live f k) (u : j<v 2 k) :
    axis 2 (dropF (boxN p q i b) k) :=
  (B.duo.boxAxis B.ip B.bp k).mpr ⟨(B.gap _ hk u.le).1,(B.gap _ hk u.le).2.2 u⟩

theorem Barrier.miss (B : Barrier f p q i j b) (hk : Live f k) :
    O (dropF (boxN p q i b) k)≠2^j := by
  intro eq
  have u := ((va Nat.prime_two).mp (dvd_of_eq eq)).1
  have v1 := (vd (x:=dropF (boxN p q i b) k) Nat.prime_two).mp (dvd_of_eq eq.symm)
  have v2 := ((va Nat.prime_two).mp (dvd_of_eq eq)).2
  rw [dropDy (B.duo.oddBox ..)] at v1 v2
  have h := (B.duo.boxAxis B.ip B.bp _).mp u
  have w := (B.gap _ hk v1).2.1 (by omega)
  omega

end Classification
