import MirrorCyclic.Classification.Quotient
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {a c d s : ZMod n}
theorem Pass.sliceRatio (u : Pass f g m) (z : ZMod n) (hx : Live f x) :
    ft (slice g m z) (dropF m x)=ft (slice f m z) (dropF m x)*ratio f g x := by
  rw [project,project,sum_mul]
  apply sum_congr rfl
  intro i _
  split
  next eq =>
    by_cases h : Live f i
    · rw [← u.pair i x h hx eq,mul_right_comm,ratio,mul_div_cancel₀ _ h]
    rw [not_ne_iff.mp h,not_ne_iff.mp (mt u.norm.rev.live h),zero_mul,zero_mul]
  rw [zero_mul]
theorem Pass.sliceNorm (u : Pass f g m) (z : ZMod n) : Norm (slice f m z) (slice g m z) := by
  intro k
  by_cases h : Live (slice f m z) k
  · obtain ⟨x,hx,rfl⟩ := preimage h
    change ft _ (dropF m x) * ft _ (-(dropF m x))=ft _ (dropF m x)*ft _ (-(dropF m x))
    rw [← dropNeg,u.sliceRatio _ hx,u.sliceRatio _ (negLive hx),mul_mul_mul_comm (ft (slice f _ _) _),
      u.norm.inv hx,mul_one]
  have q : ¬ Live (slice g m z) k := by
    intro t
    obtain ⟨x,hx,rfl⟩ := preimage t
    exact t ((u.sliceRatio z (u.norm.rev.live hx)).trans (by rw [dropF,not_ne_iff.mp h,zero_mul]))
  rw [not_ne_iff.mp h,not_ne_iff.mp q,zero_mul,zero_mul]

theorem Pass.orbitEq (u : Pass f g m) (hx : Live f x) (hy : Live f y)
    (o : O (dropF m x)=O (dropF m y)) (fit : ratio f g x=E (dropF m x*t)) :
    ratio f g y=E (dropF m y*t) := by
  obtain ⟨a,ha⟩ := unitSame o
  have d : dropF m (a.val*x) = dropF m y := by rw [← ha];unfold dropF;ring
  rw [← u.pair _ _ (liveU hx a.isUnit) hy d,← ratioU,fit,autE,← mul_assoc,ha]

theorem Pass.matchTop (u : Pass f g m) (hx : Live f x) (hy : Live f y)
    (o : O (dropF m x)=2^b) (d : O (dropF m y) ∣ 2^b)
    (fit : ratio f g x=E (dropF m x*t)) : ratio f g y=E (dropF m y*t) := by
  have w : O (dropF m y) ∣ O (dropF m x) := d.trans (dvd_of_eq o.symm)
  rcases (vord.mp w 2 Nat.prime_two).eq_or_lt with eq|lt
  · apply u.orbitEq hx hy _ fit
    apply vsame
    intro p pp
    by_cases ne : p=2
    · subst p;exact eq.symm
    rw [((va Nat.prime_two).mp d).1 p pp ne,((va Nat.prime_two).mp (dvd_of_eq o)).1 p pp ne]
  have eq : O (dropF m y - dropF m x)=O (dropF m x) := by
    apply vsame
    intro p pp
    by_cases ne : p=2
    · subst p;rw [sub_eq_add_neg,vright (by rw [vneg];exact lt : v 2 (dropF m y)<v 2 (-dropF m x)),vneg]
    have a := vsub p (dropF m y) (dropF m x)
    rw [((va Nat.prime_two).mp d).1 p pp ne,((va Nat.prime_two).mp (dvd_of_eq o)).1 p pp ne] at a
    rw [((va Nat.prime_two).mp (dvd_of_eq o)).1 p pp ne];omega
  obtain ⟨r,hr⟩ := unitSame eq.symm
  have er : dropF m (r.val*x)=dropF m y-dropF m x := by rw [← hr];unfold dropF;ring
  have l := liveU hx r.isUnit
  rw [← u.tri x _ y hx l hy (by rw [er,add_sub_cancel]),u.orbitEq hx l (by rw [er,eq]) fit,fit,← Eadd,
    ← add_mul,er,add_sub_cancel]

theorem ratioAt (a : Live f x) (e : ft g x=ft f x*E t) : ratio f g x=E t := by
  rw [ratio,div_eq_iff a,e,mul_comm]
theorem Pass.fromSlice (u : Pass f g m) (hx : Live f x)
    (v : Live (slice f m z) (dropF m x))
    (fit : ft (slice g m z) (dropF m x)=ft (slice f m z) (dropF m x)*E (dropF m x*t)) :
    ratio f g x=E (dropF m x*t) :=
  mul_left_cancel₀ v ((u.sliceRatio z hx).symm.trans fit)

end Classification
