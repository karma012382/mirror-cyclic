import MirrorCyclic.Classification.Little
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

def bitS (a : Bool) : ℤ := if a then 1 else -1
theorem readS (bf : Binary f) (comp : ∀ z, f z+f (z+q)=1) (j : ℕ) :
    ∃ a, seqD f q j=bitS a := by
  have l := comp j
  rcases bf j with r|r
  · exact ⟨true,by unfold seqD;rw [r];simp [bitS];omega⟩
  exact ⟨false,by unfold seqD;rw [r];simp [bitS];omega⟩
def key3 (l m : ℤ) : ℤ × ℤ × ℤ :=
  if l=1 ∧ m=-1 then (-1 , -1 , -1) else
  if l=-3 ∧ m=3 then (-1 , 1 , -1) else
  (0 , 0 , 0)
theorem rotate3 (a b c : Bool) :
    let a := bitS a
    let b := bitS b
    let c := bitS c
    let K := key3 ((a*b)+(b*c)+(c*(-a))) ((a*c)+(b*(-a))+(c*(-b)))
    (a , b , c)=K ∨
    (b , c , (-a))=K ∨
    (c , (-a) , (-b))=K ∨
    ((-a) , (-b) , (-c))=K ∨
    ((-b) , (-c) , a)=K ∨
    ((-c) , a , b)=K := by
  dsimp only
  cases a <;> cases b <;> cases c <;> decide
def read3 (f : Word n) (i : ℕ) := (seqD f 3 (0+i) , seqD f 3 (1+i) , seqD f 3 (2+i))
theorem canon3 (bf : Binary f) (comp : ∀ z, f z+f (z+(3:ℕ))=1) (per : Period f (2*3)) :
    ∃ i, read3 f i=key3 (Corr f 3 1) (Corr f 3 2) := by
  obtain ⟨a,h0⟩ := readS (q:=3) bf comp 0
  obtain ⟨b,h1⟩ := readS (q:=3) bf comp 1
  obtain ⟨c,h2⟩ := readS (q:=3) bf comp 2
  have h3 : seqD f 3 3=-bitS a := by simpa only [h0,neg_neg] using flipD per 0
  have h4 : seqD f 3 4=-bitS b := by simpa only [h1,neg_neg] using flipD per 1
  have h5 : seqD f 3 5=-bitS c := by simpa only [h2,neg_neg] using flipD per 2
  have h6 : seqD f 3 6=bitS a := by simpa only [h3,neg_neg] using flipD per 3
  have h7 : seqD f 3 7=bitS b := by simpa only [h4,neg_neg] using flipD per 4
  have u := rotate3 a b c
  norm_num [Corr,sum_range_succ,h0,h1,h2,h3,h4] 
  rcases u with u0|u1|u2|u3|u4|u5
  · exact ⟨0,by simpa [read3,h0,h1,h2] using u0⟩
  · exact ⟨1,by simpa [read3,h1,h2,h3] using u1⟩
  · exact ⟨2,by simpa [read3,h2,h3,h4] using u2⟩
  · exact ⟨3,by simpa [read3,h3,h4,h5] using u3⟩
  · exact ⟨4,by simpa [read3,h4,h5,h6] using u4⟩
  · exact ⟨5,by simpa [read3,h5,h6,h7] using u5⟩
def key5 (l m : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  if l=3 ∧ m=1 then (-1 , -1 , -1 , -1 , -1) else
  if l=-1 ∧ m=1 then (-1 , -1 , -1 , 1 , -1) else
  if l=-1 ∧ m=-3 then (-1 , -1 , 1 , -1 , -1) else
  if l=-5 ∧ m=5 then (-1 , 1 , -1 , 1 , -1) else
  (0 , 0 , 0 , 0 , 0)
set_option synthInstance.maxSize 4096 in
theorem rotate5 (a b c d e : Bool) :
    let a := bitS a
    let b := bitS b
    let c := bitS c
    let d := bitS d
    let e := bitS e
    let K := key5 ((a*b)+(b*c)+(c*d)+(d*e)+(e*(-a))) ((a*c)+(b*d)+(c*e)+(d*(-a))+(e*(-b)))
    (a , b , c , d , e)=K ∨
    (b , c , d , e , (-a))=K ∨
    (c , d , e , (-a) , (-b))=K ∨
    (d , e , (-a) , (-b) , (-c))=K ∨
    (e , (-a) , (-b) , (-c) , (-d))=K ∨
    ((-a) , (-b) , (-c) , (-d) , (-e))=K ∨
    ((-b) , (-c) , (-d) , (-e) , a)=K ∨
    ((-c) , (-d) , (-e) , a , b)=K ∨
    ((-d) , (-e) , a , b , c)=K ∨
    ((-e) , a , b , c , d)=K := by
  dsimp only
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
def read5 (f : Word n) (i : ℕ) := (seqD f 5 (0+i) , seqD f 5 (1+i) , seqD f 5 (2+i) , seqD f 5 (3+i) , seqD f 5 (4+i))
theorem canon5 (bf : Binary f) (comp : ∀ z, f z+f (z+(5:ℕ))=1) (per : Period f (2*5)) :
    ∃ i, read5 f i=key5 (Corr f 5 1) (Corr f 5 2) := by
  obtain ⟨a,h0⟩ := readS (q:=5) bf comp 0
  obtain ⟨b,h1⟩ := readS (q:=5) bf comp 1
  obtain ⟨c,h2⟩ := readS (q:=5) bf comp 2
  obtain ⟨d,h3⟩ := readS (q:=5) bf comp 3
  obtain ⟨e,h4⟩ := readS (q:=5) bf comp 4
  have h5 : seqD f 5 5=-bitS a := by simpa only [h0,neg_neg] using flipD per 0
  have h6 : seqD f 5 6=-bitS b := by simpa only [h1,neg_neg] using flipD per 1
  have h7 : seqD f 5 7=-bitS c := by simpa only [h2,neg_neg] using flipD per 2
  have h8 : seqD f 5 8=-bitS d := by simpa only [h3,neg_neg] using flipD per 3
  have h9 : seqD f 5 9=-bitS e := by simpa only [h4,neg_neg] using flipD per 4
  have h10 : seqD f 5 10=bitS a := by simpa only [h5,neg_neg] using flipD per 5
  have h11 : seqD f 5 11=bitS b := by simpa only [h6,neg_neg] using flipD per 6
  have h12 : seqD f 5 12=bitS c := by simpa only [h7,neg_neg] using flipD per 7
  have h13 : seqD f 5 13=bitS d := by simpa only [h8,neg_neg] using flipD per 8
  have u := rotate5 a b c d e
  norm_num [Corr,sum_range_succ,h0,h1,h2,h3,h4,h5,h6] 
  rcases u with u0|u1|u2|u3|u4|u5|u6|u7|u8|u9
  · exact ⟨0,by simpa [read5,h0,h1,h2,h3,h4] using u0⟩
  · exact ⟨1,by simpa [read5,h1,h2,h3,h4,h5] using u1⟩
  · exact ⟨2,by simpa [read5,h2,h3,h4,h5,h6] using u2⟩
  · exact ⟨3,by simpa [read5,h3,h4,h5,h6,h7] using u3⟩
  · exact ⟨4,by simpa [read5,h4,h5,h6,h7,h8] using u4⟩
  · exact ⟨5,by simpa [read5,h5,h6,h7,h8,h9] using u5⟩
  · exact ⟨6,by simpa [read5,h6,h7,h8,h9,h10] using u6⟩
  · exact ⟨7,by simpa [read5,h7,h8,h9,h10,h11] using u7⟩
  · exact ⟨8,by simpa [read5,h8,h9,h10,h11,h12] using u8⟩
  · exact ⟨9,by simpa [read5,h9,h10,h11,h12,h13] using u9⟩

end Classification
