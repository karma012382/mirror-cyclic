import MirrorCyclic.Classification.Twelve
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


abbrev SixD := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
def mul12 (M : ℤ) (T : SixD) : SixD := (M*T.1, M*T.2.1, M*T.2.2.1, M*T.2.2.2.1, M*T.2.2.2.2.1, M*T.2.2.2.2.2)
def read12 (f : Word n) (a : ℕ) : SixD := (seqD f 6 (0+a), seqD f 6 (1+a), seqD f 6 (2+a), seqD f 6 (3+a), seqD f 6 (4+a), seqD f 6 (5+a))
variable {M : ℤ}
theorem trioRead (u : readD f 6 M) (mz : M≠0) (P : Period (row f 3 (↑(4:ℕ))) 2) (i : ℕ) :
    ∃ r, seqD f 6 i=M*(tv r).1 ∧ seqD f 6 (i+2)=M*(tv r).2.1 ∧ seqD f 6 (i+4)=M*(tv r).2.2 := by
  obtain ⟨a,l⟩ := u i;obtain ⟨b,k⟩ := u (i+2);obtain ⟨c,h⟩ := u (i+4)
  have sum : seqD f 6 i+seqD f 6 (i+4)=seqD f 6 (i+2) := by
    have g := P i
    norm_num [row,sum_range_succ,add_assoc] at g
    norm_num [seqD,add_assoc];omega
  rw [l,k,h,← mul_add] at sum
  obtain ⟨r,t⟩ := makeD a b c (mul_left_cancel₀ mz sum)
  refine ⟨r,?_⟩;rw [l,k,h,← t];exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 3000000 in
theorem normal12 (u : readD f 6 M) (mz : M≠0) (P : Period (row f 3 (↑(4:ℕ))) 2)
    (per : Period f (2*6)) : ∃ l m i, Corr f 6 0=M^2*l ∧ Corr f 6 1=M^2*m ∧ read12 f i=mul12 M (key12 l m) := by
  obtain ⟨r,h0,h2,h4⟩ := trioRead u mz P 0
  obtain ⟨s,h1,h3,h5⟩ := trioRead u mz P 1
  norm_num at h2 h4 h3 h5
  have h6 : seqD f 6 6=M*(-(tv r).1) := by simpa only [show 0+6=(6:ℕ) by rfl,h0,mul_neg,neg_neg] using flipD per 0
  have h7 : seqD f 6 7=M*(-(tv s).1) := by simpa only [show 1+6=(7:ℕ) by rfl,h1,mul_neg,neg_neg] using flipD per 1
  have h8 : seqD f 6 8=M*(-(tv r).2.1) := by simpa only [show 2+6=(8:ℕ) by rfl,h2,mul_neg,neg_neg] using flipD per 2
  have h9 : seqD f 6 9=M*(-(tv s).2.1) := by simpa only [show 3+6=(9:ℕ) by rfl,h3,mul_neg,neg_neg] using flipD per 3
  have h10 : seqD f 6 10=M*(-(tv r).2.2) := by simpa only [show 4+6=(10:ℕ) by rfl,h4,mul_neg,neg_neg] using flipD per 4
  have h11 : seqD f 6 11=M*(-(tv s).2.2) := by simpa only [show 5+6=(11:ℕ) by rfl,h5,mul_neg,neg_neg] using flipD per 5
  have h12 : seqD f 6 12=M*((tv r).1) := by simpa only [show 6+6=(12:ℕ) by rfl,h6,mul_neg,neg_neg] using flipD per 6
  have h13 : seqD f 6 13=M*((tv s).1) := by simpa only [show 7+6=(13:ℕ) by rfl,h7,mul_neg,neg_neg] using flipD per 7
  have h14 : seqD f 6 14=M*((tv r).2.1) := by simpa only [show 8+6=(14:ℕ) by rfl,h8,mul_neg,neg_neg] using flipD per 8
  have h15 : seqD f 6 15=M*((tv s).2.1) := by simpa only [show 9+6=(15:ℕ) by rfl,h9,mul_neg,neg_neg] using flipD per 9
  have h16 : seqD f 6 16=M*((tv r).2.2) := by simpa only [show 10+6=(16:ℕ) by rfl,h10,mul_neg,neg_neg] using flipD per 10
  refine ⟨(tv r).1*((tv r).1)+(tv s).1*((tv s).1)+(tv r).2.1*((tv r).2.1)+(tv s).2.1*((tv s).2.1)+(tv r).2.2*((tv r).2.2)+(tv s).2.2*((tv s).2.2), (tv r).1*((tv s).1)+(tv s).1*((tv r).2.1)+(tv r).2.1*((tv s).2.1)+(tv s).2.1*((tv r).2.2)+(tv r).2.2*((tv s).2.2)+(tv s).2.2*(-(tv r).1),?_⟩
  have hl : Corr f 6 0=M^2*((tv r).1*(tv r).1+(tv s).1*(tv s).1+(tv r).2.1*(tv r).2.1+(tv s).2.1*(tv s).2.1+(tv r).2.2*(tv r).2.2+(tv s).2.2*(tv s).2.2) := by
    norm_num [Corr,sum_range_succ,h0,h1,h2,h3,h4,h5];ring
  have hm : Corr f 6 1=M^2*((tv r).1*((tv s).1)+(tv s).1*((tv r).2.1)+(tv r).2.1*((tv s).2.1)+(tv s).2.1*((tv r).2.2)+(tv r).2.2*((tv s).2.2)+(tv s).2.2*(-(tv r).1)) := by
    norm_num [Corr,sum_range_succ,h0,h1,h2,h3,h4,h5,h6];ring
  rcases rotate12 r s with u0|u1|u2|u3|u4|u5|u6|u7|u8|u9|u10|u11
  · exact ⟨0,hl,hm,by rw [← u0];norm_num [read12,mul12,h0,h1,h2,h3,h4,h5]⟩
  · exact ⟨1,hl,hm,by rw [← u1];norm_num [read12,mul12,h1,h2,h3,h4,h5,h6]⟩
  · exact ⟨2,hl,hm,by rw [← u2];norm_num [read12,mul12,h2,h3,h4,h5,h6,h7]⟩
  · exact ⟨3,hl,hm,by rw [← u3];norm_num [read12,mul12,h3,h4,h5,h6,h7,h8]⟩
  · exact ⟨4,hl,hm,by rw [← u4];norm_num [read12,mul12,h4,h5,h6,h7,h8,h9]⟩
  · exact ⟨5,hl,hm,by rw [← u5];norm_num [read12,mul12,h5,h6,h7,h8,h9,h10]⟩
  · exact ⟨6,hl,hm,by rw [← u6];norm_num [read12,mul12,h6,h7,h8,h9,h10,h11]⟩
  · exact ⟨7,hl,hm,by rw [← u7];norm_num [read12,mul12,h7,h8,h9,h10,h11,h12]⟩
  · exact ⟨8,hl,hm,by rw [← u8];norm_num [read12,mul12,h8,h9,h10,h11,h12,h13]⟩
  · exact ⟨9,hl,hm,by rw [← u9];norm_num [read12,mul12,h9,h10,h11,h12,h13,h14]⟩
  · exact ⟨10,hl,hm,by rw [← u10];norm_num [read12,mul12,h10,h11,h12,h13,h14,h15]⟩
  · exact ⟨11,hl,hm,by rw [← u11];norm_num [read12,mul12,h11,h12,h13,h14,h15,h16]⟩

end Classification
