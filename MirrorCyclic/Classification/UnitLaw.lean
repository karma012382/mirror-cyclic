import MirrorCyclic.Classification.Fan
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

-- The missing residue zero is crossed in one jump of length two.
theorem unitPower {K' : Type} [Field K'] (pp : p.Prime) (odd : p≠2)
    (F : ℕ → K') (law : ∀ i j, ¬p ∣ i → ¬p ∣ j → ¬p ∣ i+j → F (i+j)=F i*F j)
    (m : ℕ) (hm : ¬p ∣ m) : F m=F 1^m := by
  have w : ¬p ∣ 2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have v : F 2=F 1^2 := (law 1 1 pp.not_dvd_one pp.not_dvd_one w).trans (sq _).symm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact False.elim (hm (dvd_zero _))
    | succ j =>
      cases j with
      | zero => simp
      | succ k =>
        by_cases u : p ∣ k+1
        · have t : ¬p ∣ k := fun h => pp.not_dvd_one (by simpa using Nat.dvd_sub u h)
          rw [law k 2 t w hm,ih k (by omega) t,v,← pow_add]
        rw [law (k+1) 1 u pp.not_dvd_one hm,ih (k+1) (by omega) u,← pow_succ]

theorem pureOrd (pp : p.Prime) (a : axis p x) (w : v p x=b) : O x=p^b :=
  Nat.dvd_antisymm ((va pp).mpr ⟨a,w.le⟩) ((vd pp).mpr w.ge)

theorem unitV (pp : p.Prime) (pos : 0<b) (w : v p x=b) (k : ℕ) :
    v p (x*(k:ZMod n))=b ↔ ¬p ∣ k := by
  by_cases l : k=0
  · subst k;simp [pos.ne]
  rw [vnat p k l,w,pp.dvd_iff_one_le_factorization l]
  omega

theorem shellBase (pp : p.Prime) (hx : Live f x) (w : v p x=b) :
    ∃ r h : ZMod n, axis p h ∧ v p h=b ∧ v p r=0 ∧
      (∀ q, Nat.Prime q → q≠p → v q r=v q x) ∧
      ∀ k, axis p k → v p k=b → Live f (r+k) := by
  obtain ⟨h,ah,eh⟩ := component pp x
  have np (q : ℕ) (hq : q.Prime) (ne : q≠p) : v q (x-h)=v q x := by
    rw [sub_eq_add_neg,vstill (ah.neg q hq ne)]
  refine ⟨x-h,h,ah,(vdiff eh).symm.trans w,eh,np,fun k ak ek => ?_⟩
  apply shell hx
  apply vsame
  intro q hq
  by_cases ne : q=p
  · subst q; rw [add_comm,vstill eh,ek,w]
  rw [vstill (ak q hq ne),np _ hq ne]

def Context (f : Word n) (p i : ℕ) (z : ZMod n) :=
  v p z=0 ∧ ∃ k, Live f k ∧ i ≤ v p k ∧ ∀ q, Nat.Prime q → q≠p → v q z=v q k

theorem anchorLaw (e : Norm f g) (pp : p.Prime) (odd : p≠2)
    (hi : 0< i) (il : i ≤ b) {r h : ZMod n} (vh : v p h=b)
    (er : v p r=0) (ah : axis p h)
    (alive : ∀ k, axis p k → v p k=b → Live f (r+k))
    (nf : ¬ Fan f g p i r) :
    ∃ c u : K n, c≠0 ∧ u^(O h)=1 ∧ ∀ k : ℕ, ¬p ∣ k → ratio f g (r+h*(k:ZMod n))=c*u^k := by
  let R := fun k : ℕ => ratio f g (r+h*(k:ZMod n))
  have vk (k : ℕ) (u : ¬p ∣ k) := (unitV pp (by omega) vh k).mpr u
  have live (k : ℕ) (u : ¬p ∣ k) := alive _ (ah.mul _) (vk _ u)
  have nz (k : ℕ) (u : ¬p ∣ k) : R k≠0 := e.nz (live k u)
  have w : ¬p ∣ 2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  let c := R 1 * R 1 * ratio f g (-(r+h*(↑(2:ℕ) : ZMod n)))
  have nc : c≠0 := mul_ne_zero (mul_ne_zero (nz _ pp.not_dvd_one) (nz _ pp.not_dvd_one))
    (e.nz (negLive (live _ w)))
  have eq (a d : ℕ) (u : ¬p ∣ a) (v1 : ¬p ∣ d) (s : ¬p ∣ a+d) :
      Mark f g p i r (R a * R d * ratio f g (-(r+h*(↑(a+d):ZMod n)))) := by
    have m := mark3 (g:=g) (live a u) (live d v1) (negLive (live _ s))
      (show i ≤ v p (r+h*(a:ZMod n)) by rw [add_comm,vstill er,vk _ u];exact il)
    rw [show r+h*(a:ZMod n)+(r+h*(d:ZMod n))+ -(r+h*(↑(a+d):ZMod n))=r by push_cast;ring] at m
    exact m
  have law (a d : ℕ) (u : ¬p ∣ a) (v1 : ¬p ∣ d) (s : ¬p ∣ a+d) : R (a+d)/c=R a/c*(R d/c) := by
    have fixed : c = R a * R d * ratio f g (-(r+h*(↑(a+d):ZMod n))) :=
      fanEq nf (eq 1 1 pp.not_dvd_one pp.not_dvd_one w) (eq a d u v1 s)
    have key : R (a+d)*c=R a*R d := by
      rw [fixed,mul_left_comm]
      change R a * R d * (ratio f g (r+h*(↑(a+d):ZMod n))*_)=_
      rw [e.inv (live _ s),mul_one]
    rw [div_mul_div_comm,div_eq_div_iff nc (mul_ne_zero nc nc),← mul_assoc,key]
  have power (k : ℕ) (u : ¬p ∣ k) : R k=c*(R 1/c)^k := by
    rw [← unitPower pp odd (fun j => R j/c) law k u,mul_div_cancel₀ _ nc]
  refine ⟨c,R 1/c,nc,?_,power⟩
  have pd : p ∣ O h := by rw [pureOrd pp ah vh];exact dvd_pow_self _ (by omega)
  have h1 : ¬ p ∣ O h+1 := fun v => pp.not_dvd_one (by simpa using Nat.dvd_sub v pd)
  have rep : R (O h+1) = R 1 := by
    unfold R;rw [Nat.cast_add,mul_add,(ord_dvd ..).mp (dvd_refl _),zero_add]
  rw [power _ h1,pow_succ,← mul_assoc,mul_right_comm c,mul_div_cancel₀ _ nc] at rep
  exact mul_left_cancel₀ (nz _ pp.not_dvd_one) (rep.trans (mul_one _).symm)

end Classification
