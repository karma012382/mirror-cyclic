import MirrorCyclic.Classification.TallExclude
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


inductive TriD where
  | t0
  | t1
  | t2
  | t3
  | t4
  | t5
  | t6
def tv : TriD → ℤ × ℤ × ℤ
  | .t0 => (-1 , -1 , 0)
  | .t1 => (-1 , 0 , 1)
  | .t2 => (0 , -1 , -1)
  | .t3 => (0 , 0 , 0)
  | .t4 => (0 , 1 , 1)
  | .t5 => (1 , 0 , -1)
  | .t6 => (1 , 1 , 0)

theorem makeD (a b c : Witness20580.Digit) (h : valD a+valD c=valD b) :
    ∃ t, (valD a,valD b,valD c)=tv t := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> rcases c with _|(_|_) <;>
    simp [valD] at h <;> first | exact ⟨.t0,rfl⟩ | exact ⟨.t1,rfl⟩ | exact ⟨.t2,rfl⟩ | exact ⟨.t3,rfl⟩ | exact ⟨.t4,rfl⟩ | exact ⟨.t5,rfl⟩ | exact ⟨.t6,rfl⟩

def key12 (l m : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  if l=4 ∧ m=3 then (-1 , -1 , -1 , -1 , 0 , 0) else
  if l=4 ∧ m=0 then (-1 , 0 , -1 , -1 , 0 , -1) else
  if l=2 ∧ m=0 then (-1 , 0 , -1 , 0 , 0 , 0) else
  if l=4 ∧ m=-3 then (-1 , 1 , -1 , 0 , 0 , -1) else
  (0,0,0,0,0,0)

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 4000000 in
theorem rotate12 (r s : TriD) :
    let a := (tv r).1
    let b := (tv s).1
    let c := (tv r).2.1
    let d := (tv s).2.1
    let e := (tv r).2.2
    let f := (tv s).2.2
    let K := key12 (a*a+b*b+c*c+d*d+e*e+f*f) (a*b+b*c+c*d+d*e+e*f+f*(-a))
    (a , b , c , d , e , f)=K ∨
    (b , c , d , e , f , (-a))=K ∨
    (c , d , e , f , (-a) , (-b))=K ∨
    (d , e , f , (-a) , (-b) , (-c))=K ∨
    (e , f , (-a) , (-b) , (-c) , (-d))=K ∨
    (f , (-a) , (-b) , (-c) , (-d) , (-e))=K ∨
    ((-a) , (-b) , (-c) , (-d) , (-e) , (-f))=K ∨
    ((-b) , (-c) , (-d) , (-e) , (-f) , a)=K ∨
    ((-c) , (-d) , (-e) , (-f) , a , b)=K ∨
    ((-d) , (-e) , (-f) , a , b , c)=K ∨
    ((-e) , (-f) , a , b , c , d)=K ∨
    ((-f) , a , b , c , d , e)=K := by
  dsimp only
  cases r <;> cases s <;> decide

end Classification
