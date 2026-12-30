import MirrorCyclic.Classification.Short
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {M : ℕ}
theorem liveRow (h : Live (row f M m) x) (period : Period f (m*M)) :
    Live f x ∧ O x ∣ m := by
  have l : Live f x := by rw [Live,ft_row] at h; exact left_ne_zero_of_mul h
  refine ⟨l,?_⟩
  rw [ord_dvd]
  by_contra ne
  apply h
  apply ft_kill _ _ ne
  rw [mul_assoc,← Nat.cast_mul,← ord_dvd]
  exact (spectral _).mp period x l

theorem rowNorm (e : Norm f g) (M m : ℕ) : Norm (row f M m) (row g M m) := by
  intro k
  rw [ft_row,ft_row,ft_row,ft_row,mul_mul_mul_comm (ft f k),e,mul_mul_mul_comm (ft g k)]

theorem missPer (per : Period f (m*M)) (miss : ∀ k, Live f k → O k ∣ m → O k ∣ b) :
    Period (row f M m) b :=
  (spectral _).mpr fun k l => (liveRow l per).elim (miss k)

theorem parityHalf (per : Period f (2*m)) (miss : ∀ k, Live f k → O k≠2^j)
    (small : m=2 ∧ j=1 ∨ m=4 ∧ (j=1 ∨ j=2)) : evenD f m := by
  have h (r s t : ℕ) (size : 2*m=r*s) (cut : ∀ k, k ∣ r → k≠2^j → k ∣ t) :
      Period (row f s r) t := by
    apply missPer (size ▸ per)
    exact fun x hx d => cut _ d (miss _ hx)
  rcases small with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
  · have u := h 2 2 1 rfl (by intro k w;have := Nat.le_of_dvd (by decide : 0<2) w;have := Nat.pos_of_dvd_of_pos w (by decide);norm_num;omega) 0
    norm_num [row,sum_range_succ] at u
    norm_num [evenD,seqD,sum_range_succ]
    omega
  · have u := h 2 4 1 rfl (by intro k w;have := Nat.le_of_dvd (by decide : 0<2) w;have := Nat.pos_of_dvd_of_pos w (by decide);norm_num;omega) 0
    norm_num [row,sum_range_succ] at u
    norm_num [evenD,seqD,sum_range_succ]
    omega
  have r := h 4 2 2 rfl (by
    intro k w
    obtain ⟨i,t,rfl⟩ := (Nat.dvd_prime_pow (m:=2) Nat.prime_two).mp w
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> decide)
  have u := r 0
  have q := r 1
  norm_num [row,sum_range_succ] at u q
  norm_num [evenD,seqD,sum_range_succ]
  omega

theorem parities (bin : Binary f) (od : Odd M) (a : Period f (2*m*M))
    (spec : ∀ k, Live f k → O k ∣ m*M ∨ O k ∣ 2*m) :
    readD (row f M (2*m:ℕ)) m M := by
  let P := (↑(2*m:ℕ) : ZMod n)
  let H := (↑(m*M:ℕ) : ZMod n)
  have per : Period (row f M P) (2*m) :=
    missPer a (fun _ _ d => d)
  have cong (i : ZMod n) : row f M P (i+H)=row f M P (i+m) := by
    obtain ⟨w,hw⟩ := od
    rw [show i+H=i+m+P*(w:ZMod n) by unfold H P;rw [hw];push_cast;ring]
    exact periodAdd per _ _
  have flat (i : ZMod n) (j : ℕ) : f (i+H+P*j) + f i = f (i+P*j)+f (i+H) := by
    have k := FourierDeck.rectangle H (P*j) (f:=f) (fun k hk => (spec k hk).imp
      (ord_dvd ..).mp (fun h => by rw [← mul_assoc,show k*P=0 from (ord_dvd ..).mp h,zero_mul])) i
    omega
  intro i
  have u : seqD (row f M P) m i=(M:ℤ)*((f (i+H):ℤ)-f i) := by
    unfold seqD
    rw [← cong]
    unfold row
    rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    have h (j : ℕ) : (f (i+H+P*j):ℤ)-f (i+P*j)=(f (i+H):ℤ)-f i := by have := flat i j;omega
    simp_rw [h];simp [mul_sub]
  rw [u]
  rcases bin (i+H) with l|l <;> rcases bin i with r|r <;> rw [l,r]
  · exact ⟨none,rfl⟩
  · exact ⟨some false,rfl⟩
  · exact ⟨some true,rfl⟩
  exact ⟨none,rfl⟩

end Classification
