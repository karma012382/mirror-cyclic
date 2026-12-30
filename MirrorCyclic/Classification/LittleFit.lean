import MirrorCyclic.Classification.Signs
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r : ℕ}
theorem littleFit (bf : Binary f) (bg : Binary g) (e : Norm f g) (qq : q.Prime)
    (sq : n.factorization q=1) (tiny : q=3 ∨ q=5)
    (small : Little f q) (hk : Live f k) (vk : 0<v q k) :
    ∃ t, (∃ w, Live f w ∧ O w=2) ∧
      ∀ z, ¬O z ∣ q → ft g z=ft f z*E (z*t) := by
  obtain ⟨a,c⟩ := littleRow qq sq bf small hk vk
  obtain ⟨b,d⟩ := littleRow qq sq bg (fun r h => small r (e.rev.live h)) (e.live hk) vk
  have two := littleTwo a c (qq.odd_of_ne_two (by omega))
  have dv := (dvd_of_eq (small k hk vk).symm).trans (on k)
  have eq : ∀ j, Corr f q j=Corr g q j := twoCorr e a b qq.pos dv
  obtain ⟨i,j,h⟩ : ∃ i j, ∀ r, seqD f q (r+i)=seqD g q (r+j) := by
    rcases tiny with rfl|rfl
    · obtain ⟨i,l⟩ := canon3 bf c a
      obtain ⟨j,r⟩ := canon3 bg d b
      rw [eq,eq,← r] at l
      simp only [read3,Prod.mk.injEq] at l
      refine ⟨i,j,seqExtend a b qq.pos i j ?_⟩
      intro x hx
      interval_cases x <;> exact (by tauto)
    obtain ⟨i,l⟩ := canon5 bf c a
    obtain ⟨j,r⟩ := canon5 bg d b
    rw [eq,eq,← r] at l
    simp only [read5,Prod.mk.injEq] at l
    refine ⟨i,j,seqExtend a b qq.pos i j ?_⟩
    intro x hx
    interval_cases x <;> exact (by tauto)
  have a0 : plus (slide f (↑i+q)) (slide g j)=plus (slide g (↑j+q)) (slide f i) := by
    funext y
    have v := h y.val
    simp only [seqD,Nat.cast_add,ZMod.natCast_zmod_val,add_assoc] at v
    simp only [plus,slide];omega
  refine ⟨(↑j:ZMod n)-i,two,fun z dx => ?_⟩
  have a1 := congrArg (fun w => ft w z) a0
  simp only [ft_plus,ft_sl] at a1
  have ne : E (z* -(q:ZMod n))≠1 := by rw [Ne,Eone,mul_neg,neg_eq_zero];exact mt (ord_dvd ..).mpr dx
  rw [neg_add,mul_add,Eadd,neg_add,mul_add,Eadd] at a1
  apply mul_right_cancel₀ (Enz (z* -(j:ZMod n)))
  rw [mul_assoc,← Eadd,show z*((j:ZMod n)-i)+z* -j=z* -i by ring]
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination -a1

theorem ord2q (qq : q.Prime) (q2 : q≠2) (v2 : v 2 k=1)
    (vq : v q k=1) (off : ∀ r : ℕ, r.Prime → r≠2 → r≠q → v r k=0) : O k=2*q := by
  apply Nat.dvd_antisymm
  · rw [← Nat.factorization_prime_le_iff_dvd (op _).ne' (mul_ne_zero (by decide : 2≠0) qq.ne_zero)]
    intro r pr
    rw [Nat.factorization_mul (by decide) qq.ne_zero,add_apply]
    change v r k ≤ _
    by_cases a : r=2
    · subst r;rw [Nat.prime_two.factorization_self,v2];omega
    by_cases b : r=q
    · subst r;rw [qq.factorization_self,vq];omega
    rw [off _ pr a b];omega
  exact (Nat.coprime_two_left.mpr (qq.odd_of_ne_two q2)).mul_dvd_of_dvd_of_dvd
    ((Nat.prime_two.dvd_iff_one_le_factorization (op k).ne').mpr v2.ge)
    ((qq.dvd_iff_one_le_factorization (op k).ne').mpr vq.ge)

end Classification
