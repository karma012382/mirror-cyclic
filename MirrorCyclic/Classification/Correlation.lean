import MirrorCyclic.Classification.Slice
import MirrorCyclic.Witness20580.Phase
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

theorem Norm.two (e : Norm f g) (x y : ZMod n) : mass f [x,y]=mass g [x,y] := by
  apply Nat.cast_injective (R:=K n)
  rw [massCast,massCast]
  apply scanInject
  rintro (_|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩) h <;> simp at h
  rw [scanFull,scanFull]
  split
  next hz =>
    simp at hz
    rw [eq_neg_of_add_eq_zero_right hz]
    simp [W,e i]
  simp
theorem periodAdd (p : Period f m) (x : ZMod n) (a : ℕ) :
    f (x+(m:ZMod n)*a)=f x := by
  induction a with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,← p,ih]
theorem sumPair (p : Period f m) (hm : 0<m) (d : m ∣ n) (x y : ZMod n) :
    mass f [x,y]= n/m * ∑ i ∈ range m, f (i+x)*f (i+y) := by
  have h := Construction.divsum hm (n/m) (fun i : ℕ => f (i+x)*f (i+y))
  rw [Nat.mul_div_cancel' d,range_mod,tot_range] at h
  simp only [ZMod.natCast_zmod_val,tot_range,Nat.cast_add,Nat.cast_mul,add_right_comm (_ : ZMod n)
    ((m:ZMod n)*_) _,periodAdd p,sum_const,card_range,smul_eq_mul,← mul_sum] at h
  simpa [mass] using h

def seqD (f : Word n) (m i : ℕ) : ℤ := (f (↑i+m):ℤ) - f i
theorem flipD (per : Period f (2*m)) (i : ℕ) :
    seqD f m (i+m)= -seqD f m i := by
  have h := per i
  rw [two_mul,Nat.cast_add,← add_assoc] at h
  unfold seqD;rw [Nat.cast_add,← h];omega

theorem twoCorr (e : Norm f g) (a : Period f (2*m)) (c : Period g (2*m))
    (hm : 0<m) (d : 2*m ∣ n) (j : ℕ) :
    ∑ i ∈ range m, seqD f m i*seqD f m (i+j)=∑ i ∈ range m, seqD g m i*seqD g m (i+j) := by
  have h2 : 0<2*m := by omega
  have same (x y : ZMod n) : ∑ i ∈ range (2*m), (f (i+x):ℤ)*f (i+y)=
      ∑ i ∈ range (2*m), (g (i+x):ℤ)*g (i+y) := by
    have h := e.two x y
    rw [sumPair a h2 d,sumPair c h2 d] at h
    have q := Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) d) h2) h
    simpa using congrArg (Nat.cast : ℕ → ℤ) q
  have both : ∑ i ∈ range (2*m), seqD f m i*seqD f m (i+j)=
      ∑ i ∈ range (2*m), seqD g m i*seqD g m (i+j) := by
    simp only [seqD,Nat.cast_add,add_assoc,sub_mul,mul_sub,sum_sub_distrib]
    have z (y : ZMod n) := same 0 y
    simp only [add_zero] at z
    rw [same,same,z,z]
  rw [two_mul,sum_range_add,sum_range_add] at both
  simp only [add_comm m _,show ∀ i, i+m+j=i+j+m from fun i => add_right_comm ..,
    flipD a,flipD c,neg_mul_neg] at both
  omega

theorem matchD (x : ZMod n) (dx : ¬ O x ∣ m) (i j : ℕ)
    (h : ∀ r, seqD f m (r+i) = seqD g m (r+j)) :
    ∃ t, ft g x=ft f x*E (x*t) := by
  have l : plus (slide f (↑i+m)) (slide g j)=plus (slide g (↑j+m)) (slide f i) := by
    funext y
    have v := h y.val
    simp only [seqD,Nat.cast_add,ZMod.natCast_zmod_val,add_assoc] at v
    simp only [plus,slide];omega
  have k := congrArg (fun w => ft w x) l
  simp only [ft_plus,ft_sl] at k
  have ne : E (x* -(m:ZMod n))≠1 := by rw [Ne,Eone,mul_neg,neg_eq_zero];exact mt (ord_dvd ..).mpr dx
  have w : ft f x * E (x* -(i:ZMod n))=ft g x * E (x* -(j:ZMod n)) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    rw [neg_add,mul_add,Eadd,neg_add,mul_add,Eadd] at k
    linear_combination k
  exact ⟨-↑i+j,by rw [mul_add,Eadd,← mul_assoc,w,mul_assoc,← Eadd,← mul_add,neg_add_cancel,mul_zero,E0,mul_one]⟩

end Classification
