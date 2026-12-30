import MirrorCyclic.Classification.AC
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {M a : ℕ}
def Limited (f : Word n) (b : ℕ) := ∀ k, Live f k →
  v 2 k≤b ∧ v 2 k≠1 ∧ (1<v 2 k → axis 2 k)
def TopNorm (f g : Word n) := ∀ k, 1<v 2 k → ft f k*ft f (-k)=ft g k*ft g (-k)

theorem weakFit (bf : Binary f) (bg : Binary g) (e : TopNorm f g)
    (sf : Limited f b) (sg : Limited g b)
    (hb : 1<b) (cap : b≤3) (o : O x=2^b) :
    ∃ t, ft g x=ft f x*E (x*t) := by
  obtain ⟨a,M,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  let m := 2^(b-1)
  have sz : 2^b=2*m := by conv => lhs;rw [← Nat.sub_add_cancel (by omega : 1≤b),pow_succ']
  have d : 2*m ∣ n := by rw [← sz,← o];exact on x
  have hm : 0<m := pow_pos (by decide) _
  have small : m=2 ∧ 1=1 ∨ m=4 ∧ (1=1 ∨ 1=2) := by
    unfold m;rcases (by omega : b=2 ∨ b=3) with rfl|rfl <;> decide
  have rows {f : Word n} (bf : Binary f) (s : Limited f b) :
      Period (row f M (2*m:ℕ)) (2*m) ∧ evenD (row f M (2*m:ℕ)) m ∧ readD (row f M (2*m:ℕ)) m M := by
    have a : Period f (2*m*M) := by
      rw [← sz,spectral];exact fun k h => levelBound eq k _ (s k h).1
    have A := missPer a (fun _ _ d => d)
    refine ⟨A,parityHalf A ?_ small,parities bf od a ?_⟩
    · intro k hk o
      apply (s k (liveRow hk a).1).2.1
      exact (((va Nat.prime_two).mp (dvd_of_eq o)).2).antisymm ((vd Nat.prime_two).mp (dvd_of_eq o.symm))
    intro k hk
    by_cases l : 1<v 2 k
    · rw [← sz];exact .inr ((va Nat.prime_two).mpr ⟨(s k hk).2.2 l,(s k hk).1⟩)
    exact .inl (levelBound eq k _ (by omega))
  obtain ⟨A,fm,R⟩ := rows bf sf
  obtain ⟨C,gm,S⟩ := rows bg sg
  have corr : ∀ r, Corr (row f M (2*m:ℕ)) m r=Corr (row g M (2*m:ℕ)) m r := by
    refine weakCorr A C ?_ hm d
    intro k dk ne
    rw [← sz] at dk
    have big : 1<v 2 k := by
      by_contra! l;exact ne ((va Nat.prime_two).mpr ⟨((va Nat.prime_two).mp dk).1,by omega⟩)
    rw [ft_row,ft_row,ft_row,ft_row,mul_mul_mul_comm (ft f k),e k big,mul_mul_mul_comm (ft g k)]
  obtain ⟨u,w,t⟩ : ∃ i j, ∀ r, seqD (row f M (2*m:ℕ)) m (r+i)=seqD (row g M (2*m:ℕ)) m (r+j) := by
    rcases small with ⟨em,_⟩|⟨em,_⟩
    · rw [em] at A C R S fm gm corr ⊢;exact short4 od A C R S fm gm corr
    rw [em] at A C R S fm gm corr ⊢;exact short8 od A C R S fm gm corr
  rw [sz] at o
  obtain ⟨s,v⟩ := matchD x (by rw [o];exact fun h => absurd (Nat.le_of_dvd hm h) (by omega)) u w t
  have k := (ord_dvd ..).mp (dvd_of_eq o)
  rw [ft_keep _ _ k,ft_keep _ _ k,mul_assoc] at v
  exact ⟨s,mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by have := Nat.odd_iff.mp od;omega)) v⟩

end Classification
