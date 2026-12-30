import MirrorCyclic.FourierDeck.Compress
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2200
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FourierDeck
open Finset IsCyclotomicExtension DeckFiber Witness2880
variable {n : ℕ} [NeZero n]
attribute [local instance 2000] CyclotomicField.algebra

variable {f g : Word n} {a M i h : ℕ}

theorem liveEq (d : Dir 3 f g) (x : ZMod n) : Live f x ↔ Live g x :=
  ⟨liveD d,liveD (show Dir 3 g f from fun l b e => (d l b e).symm)⟩
theorem Period.twin (u : Period f h) (d : Dir 3 f g) : Period g h :=
  (spectral _).mpr fun k hk => (spectral _).mp u k ((liveEq d _).mpr hk)

theorem descend (u : Period f (2^a*M)) (v : ¬Period f M) :
    ∃ i<a, Period f (2^(i+1)*M) ∧ ¬Period f (2^i*M) := by
  induction a with
  | zero => simp [v] at u
  | succ j ih =>
    by_cases l : Period f (2^j*M)
    · obtain ⟨i,hi,p,q⟩ := ih l
      exact ⟨i,by omega,p,q⟩
    exact ⟨j,by omega,u,l⟩

theorem layerDvd {r : ℕ} (od : Odd M) (d : r ∣ 2^(i+1)*M) :
    ¬ r ∣ 2^i*M ↔ 2^(i+1) ∣ r := by
  constructor
  · intro e
    obtain ⟨s,t,ds,dt,rfl⟩ := Nat.dvd_mul.mp d
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ds
    by_cases x : j ≤ i
    · exact False.elim (e (Nat.mul_dvd_mul (pow_dvd_pow 2 x) dt))
    rw [show j=i+1 by omega]
    exact dvd_mul_right ..
  intro t u
  have l := dvd_trans t u
  rw [pow_succ] at l
  have := (Nat.mul_dvd_mul_iff_left (show 0<2^i by positivity)).mp l
  have := Nat.odd_iff.mp od
  omega

theorem sign (u : Period f (2*h)) {k : ZMod n} (hk : Live f k) :
    E (k*(h : ZMod n)) = if O k ∣ h then 1 else -1 := by
  have v := (ord_dvd ..).mp ((spectral _).mp u k hk)
  have s : E (k*(h : ZMod n)) * E (k*(h : ZMod n))=1 := by
    rw [two_mul,Nat.cast_add] at v
    rw [← Eadd,← mul_add,v,E0]
  split
  next e => exact Eone.mpr ((ord_dvd ..).mp e)
  next ne =>
    have l : E (k*(h : ZMod n)) ≠ 1 := fun e => ne ((ord_dvd ..).mpr (Eone.mp e))
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr l)
    rw [mul_zero]
    linear_combination s

def PairWave (f : Word n) (h : ℕ) : Prop := ∀ x, let y:= x+(h:ZMod n)
    (f x : ℤ)-f y ∈ ([-1,0,1] : List ℤ) ∧ (f y : ℤ)-f (y+h) = -((f x : ℤ)-f y) ∧
      f y+f (y+h)=f x+f y ∧ (f x≠f y ↔ f x + f y=1)

theorem wave (bin : Binary f) (p : Period f (2*h)) : PairWave f h := by
  intro x
  have e := p x
  rw [two_mul,Nat.cast_add,← add_assoc] at e
  have := bin x
  have := bin (x+h)
  simp only [List.mem_cons,List.not_mem_nil]
  omega

def Miss (f g : Word n) (h : ℕ) := ∀ t : ZMod n,
  (∃ k, Live f k ∧ O k ∣ h ∧ ft g k ≠ ft f k * E (k*t)) ∨
  ((∃ k, Live f k ∧ ¬O k ∣ h ∧ ft g k ≠ ft f k * E (k*t)) ∧
   (∃ k, Live f k ∧ ¬O k ∣ h ∧ ft g k ≠ -(ft f k * E (k*t))))

theorem mismatch (p : Period f (2*h)) (d : Dir 3 f g) (bad : ∀ t, ¬∀ x, f x=g (x+t)) :
    Miss f g h := by
  intro t
  have ex (y : ZMod n) : ∃ k, Live f k ∧ ft g k ≠ ft f k * E (k*y) := by
    by_contra! e
    apply bad y
    apply move
    intro k
    by_cases a : Live f k
    · exact e k a
    simp [not_ne_iff.mp a,not_ne_iff.mp (mt (liveEq d k).mpr a)]
  apply or_iff_not_imp_left.mpr
  intro lo
  obtain ⟨k,hk,v⟩ := ex t
  obtain ⟨l,hl,w⟩ := ex (t+h)
  refine ⟨⟨k,hk,fun a => lo ⟨k,hk,a,v⟩,v⟩,?_⟩
  rw [mul_add,Eadd,sign p hl] at w
  by_cases a : O l ∣ h
  · simp only [a,↓reduceIte,mul_one] at w
    exact False.elim (lo ⟨l,hl,a,w⟩)
  simp only [a,↓reduceIte,mul_one,mul_neg] at w
  exact ⟨l,hl,a,w⟩

end FourierDeck
