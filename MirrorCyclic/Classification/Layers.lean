import MirrorCyclic.Classification.Weak
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r s : ℕ}
theorem jointPass (d : Fail f h 2 j y) (P : Pass f (slide h z) m) (od : Odd m)
    (hi : ∃ k, Live f k ∧ j<v 2 k) :
    ∃ s, Pass f (slide h s) m ∧ Flat f (slide h s) (2^(j-1)) := by
  obtain ⟨k,hk,vk⟩ := hi
  obtain ⟨a,A⟩ := peaksOf hk 2
  have ja := vk.trans_le (A.2 k hk)
  have norm : Norm f h := by
    have q := slideNorm P.norm (-z)
    rwa [show slide (slide h z) (-z)=h by funext x;simp [slide]] at q
  obtain ⟨s,t⟩ := adjustDy norm (i:=j-1) (fun z dz =>
    d.low z ((va Nat.prime_two).mp dz).1 (by have := ((va Nat.prime_two).mp dz).2;have := d.pos;omega))
    (smallWalk Nat.prime_two A (by omega) (by omega))
  obtain ⟨c,u,w⟩ := Nat.chineseRemainder ((Nat.coprime_two_right.mpr od).pow_right (j-1)) z.val s
  obtain ⟨v,hv⟩ := u.symm.dvd
  have eq := congrArg (Int.cast : ℤ → ZMod n) hv
  push_cast at eq
  rw [ZMod.natCast_zmod_val] at eq
  have r : slide h c=slide (slide h z) ((m:ZMod n)*v) := by
    funext x;unfold slide;congr 1;linear_combination eq
  refine ⟨c,by rw [r];exact P.shifted _,slideNorm norm _,?_⟩
  intro l r hl hr eq
  have dv : O (l-r) ∣ 2^(j-1) := drop0.mp (by rw [dropSub,eq,sub_self])
  rw [slideRatio,slideRatio,t l r hl hr dv,← (modOrd (l-r)).mpr (w.of_dvd dv),
      mul_assoc,← Eadd,show (l-r)*(c:ZMod n)+l* -c=r* -c by ring]

structure HighFlat (f g : Word n) (m : ℕ) : Prop where
  norm : Norm f g
  pair : ∀ x y, Live f x → Live f y → dropF m x=dropF m y → 1<v 2 (dropF m x) →
      ratio f g x=ratio f g y

theorem highJoint (P : Pass f g m) (F : Flat f g (2^b)) (od : Odd m) : HighFlat f g (m*2^b) := by
  refine ⟨P.norm,?_⟩
  intro k l hk hl eq hi
  have mix (x : ZMod n) : dropF (m*2^b) x=dropF m (dropF (2^b) x) := by
    unfold dropF;rw [Nat.cast_mul,mul_assoc]
  rw [mix,dropDy od,dropSelf Nat.prime_two] at hi
  have div := drop0.mp (show dropF (m*2^b) (k-l)=0 by rw [dropSub,eq,sub_self])
  have co := (Nat.coprime_two_right.mpr od).pow_right b
  rw [← co.lcm_eq_mul] at div
  obtain ⟨u,w,du,dw,uw⟩ := sumO (show 0<m by have := Nat.odd_iff.mp od;omega) div
  obtain ⟨aw,vw⟩ := (va Nat.prime_two).mp dw
  have hw := shiftShell hk aw.neg (vleft (by rw [vneg];omega))
  refine (F.pair _ _ hk hw ?_).trans (P.pair _ _ hw hl ?_)
  · rw [dropAdd,dropNeg,drop0.mpr dw,neg_zero,add_zero]
  have t : k+ -w=l+u := by linear_combination uw
  rw [t,dropAdd,drop0.mpr du,add_zero]

end Classification
