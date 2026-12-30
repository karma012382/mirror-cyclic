import MirrorCyclic.Classification.Reflect
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {A B C : ZMod n} {a b c : ℕ}
theorem totalSym (da : A*a=0) (db : B*b=0) (dc : C*c=0)
    (trivial : ∀ k, Live f k → k*A=0 → k*B=0 → k*C=0 → O k ∣ 3)
    (sym : LowReflection f 3) :
    Period (total3 f a b c A B C) 3 ∧ ∃ s, ∀ x, total3 f a b c A B C x=total3 f a b c A B C (s-x) := by
  let F := total3 f a b c A B C
  have aux (k : ZMod n) (hk : Live F k) : O k ∣ 3 ∧ k*A=0 ∧ k*B=0 ∧ k*C=0 := by
    obtain ⟨u,l⟩ := rowKill hk da
    obtain ⟨v,m⟩ := rowKill u db
    obtain ⟨w,r⟩ := rowKill v dc
    exact ⟨trivial k w l m r,l,m,r⟩
  obtain ⟨s,eq⟩ := sym
  refine ⟨(spectral _).mpr (fun k h => (aux k h).1),-1-s,?_⟩
  have R : F=slide (bar F) s := by
    apply ft_ext;intro k
    rw [ft_sl,reflect]
    by_cases h : Live F k
    · obtain ⟨d,l,m,r⟩ := aux k h
      have e := eq k d;rw [ft_sl,reflect] at e
      unfold F total3
      rw [ft_keep _ _ l,ft_keep _ _ m,ft_keep _ _ r,
        ft_keep _ _ (show -k*A=0 by rw [neg_mul,l,neg_zero]),
        ft_keep _ _ (show -k*B=0 by rw [neg_mul,m,neg_zero]),
        ft_keep _ _ (show -k*C=0 by rw [neg_mul,r,neg_zero]),e];ring
    have u : ¬Live F (-k) := fun l => h (by simpa using negLive l)
    rw [not_ne_iff.mp h,not_ne_iff.mp u,zero_mul,zero_mul]
  intro x;have h := congrFun R x
  simp only [slide,bar] at h
  change F x=F _
  rw [h];congr 1;ring

theorem threeOrbit (F : Word n) (p : Period F 3) (s : ZMod n) (w : ∀ x, F x=F (s-x)) :
    ∃ a b, ∀ x, F x=a ∨ F x=b := by
  have reduce (z : ZMod n) : F z=F 0 ∨ F z=F 1 ∨ F z=F 2 := by
    have r := periodAdd p (↑(z.val%3):ZMod n) (z.val/3)
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val] at r
    rcases (by omega : z.val%3=0 ∨ z.val%3=1 ∨ z.val%3=2) with h|h|h <;> rw [h] at r <;> simp at r <;> tauto
  have orbit (z : ZMod n) (h : s=z+↑(3:ℕ)*↑(s.val/3)) (x : ZMod n) : F x=F (z-x) := by
    rw [w x,h,add_sub_right_comm,periodAdd p]
  have e : s=↑(s.val%3)+↑(3:ℕ)*↑(s.val/3) := by
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  rcases (by omega : s.val%3=0 ∨ s.val%3=1 ∨ s.val%3=2) with h|h|h <;> rw [h] at e
  · have u := orbit _ e 1
    have v : F 1=F 2 := by
      rw [u,p (↑(0:ℕ)-1)];push_cast;congr 1;ring
    exact ⟨F 0,F 1,fun x => by have := reduce x;grind⟩
  · have u := orbit _ e 0;simp at u
    exact ⟨F 0,F 2,fun x => by have := reduce x;grind⟩
  have u := orbit _ e 0;simp at u
  exact ⟨F 0,F 1,fun x => by have := reduce x;grind⟩

end Classification
