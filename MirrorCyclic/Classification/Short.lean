import MirrorCyclic.Classification.Correlation
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

open Witness20580 (Digit Four negD sqD dotD normD lagD rotateD stepD row8)
def valD : Digit → ℤ
  | none => 0
  | some true => 1
  | some false => -1
theorem negVal (u : Digit) : valD (negD u)= -valD u := by rcases u with _|(_|_) <;> rfl
theorem squareVal (u : Digit) : valD u * valD u=(sqD u:ℤ) := by rcases u with _|(_|_) <;> rfl
theorem dotVal (u w : Digit) : valD u * valD w=(dotD u w:ℤ)-1 := by
  rcases u with _|(_|_) <;> rcases w with _|(_|_) <;> rfl

theorem parD (od : Odd b) (d : Digit) : (b:ℤ)*valD d % 2=(sqD d:ℤ)%2 := by
  have := Nat.odd_iff.mp od
  rcases d with _|(_|_) <;> simp [valD,sqD] <;> omega

def readD (f : Word n) (m : ℕ) (z : ℤ) := ∀ i : ℕ, ∃ u : Digit, seqD f m i=z*valD u
def Corr (f : Word n) (m r : ℕ) := ∑ i ∈ range m, seqD f m i*seqD f m (i+r)
def evenD (f : Word n) (m : ℕ) := (∑ i ∈ range m, seqD f m i)%2=0

theorem seqExtend (a : Period f (2*m)) (c : Period g (2*m)) (pm : 0<m)
    (i j : ℕ) (same : ∀ r<m, seqD f m (r+i)=seqD g m (r+j)) :
    ∀ r, seqD f m (r+i)=seqD g m (r+j) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases u : r<m
    · exact same _ u
    have k := ih (r-m) (by omega)
    rw [show r+i=r-m+i+m by omega,show r+j=r-m+j+m by omega,flipD a,flipD c,k]

def view4 (f : Word n) (z : ℤ) (i : ℕ) (w : Four) :=
  seqD f 4 i=z*valD w.1 ∧ seqD f 4 (i+1)=z*valD w.2.1 ∧
  seqD f 4 (i+2)=z*valD w.2.2.1 ∧ seqD f 4 (i+3)=z*valD w.2.2.2
theorem read4 {z : ℤ} (d : readD f 4 z) : ∃ w, view4 f z 0 w := by
  obtain ⟨r,l⟩ := d 0
  obtain ⟨s,m⟩ := d 1
  obtain ⟨t,n⟩ := d 2
  obtain ⟨u,k⟩ := d 3
  exact ⟨(r,s,t,u),l,m,n,k⟩

theorem view4.step {z : ℤ} {w : Four} (r : view4 f z 0 w) (a : Period f 8) (i : ℕ) :
    view4 f z i (stepD i w) := by
  induction i with
  | zero => exact r
  | succ i ih =>
    refine ⟨ih.2.1,ih.2.2.1,ih.2.2.2,?_⟩
    change seqD f 4 (i+4)=z*valD (negD (stepD i w).1)
    rw [flipD (m:=4) a i,ih.1,negVal,mul_neg]

theorem view4.facts {w : Four} (r : view4 f b 0 w) (od : Odd b) (a : Period f 8) (ev : evenD f 4) :
    normD w%2=0 ∧ Corr f 4 0=(b:ℤ)^2*normD w ∧ Corr f 4 1=(b:ℤ)^2*((lagD w:ℤ)-4) := by
  rcases r with ⟨h0,h1,h2,h3⟩
  have h4 : seqD f 4 4=(b:ℤ)*valD (negD w.1) := by rw [flipD (m:=4) a 0,h0,negVal,mul_neg]
  simp only [Nat.zero_add] at h1 h2 h3
  have s (u v : Digit) : (b:ℤ)*valD u*(b*valD v)=b^2*(valD u*valD v) := by ring
  constructor
  · simp only [evenD,show 4=Nat.succ 3 by rfl,sum_range_succ, sum_range_zero,zero_add,h0,h1,h2,h3] at ev
    have := parD od w.1;have := parD od w.2.1;have := parD od w.2.2.1;have := parD od w.2.2.2
    unfold normD;omega
  simp only [Corr,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero,h0,h1,h2,h3,h4,s,squareVal,
    dotVal,normD,lagD,Nat.cast_add]
  constructor <;> ring

theorem short8 (od : Odd b) (a : Period f 8) (c : Period g 8)
    (u : readD f 4 b) (w : readD g 4 b) (l : evenD f 4) (r : evenD g 4)
    (eq : ∀ j, Corr f 4 j=Corr g 4 j) :
    ∃ i j, ∀ t, seqD f 4 (t+i)=seqD g 4 (t+j) := by
  obtain ⟨x,vx⟩ := read4 u
  obtain ⟨y,vy⟩ := read4 w
  obtain ⟨en,nx,jx⟩ := vx.facts od a l
  obtain ⟨_,ny,jy⟩ := vy.facts od c r
  have hn : (b:ℤ)^2≠0 := pow_ne_zero _ (by have := Nat.odd_iff.mp od;omega)
  have p := mul_left_cancel₀ hn (nx.symm.trans ((eq 0).trans ny))
  have q := mul_left_cancel₀ hn (jx.symm.trans ((eq 1).trans jy))
  obtain ⟨i,j,h⟩ := row8 x y en (by omega) (by omega)
  have vi := vx.step a i
  rw [h] at vi
  have vj := vy.step c j
  refine ⟨i,j,seqExtend a c (by decide) i j ?_⟩
  intro t ht
  rw [add_comm t,add_comm t]
  unfold view4 at vi vj
  rcases (by omega : t=0 ∨ t=1 ∨ t=2 ∨ t=3) with rfl|rfl|rfl|rfl <;> try rw [add_zero,add_zero]
  all_goals omega

theorem short4 (od : Odd b) (a : Period f 4) (c : Period g 4)
    (u : readD f 2 b) (w : readD g 2 b) (l : evenD f 2) (r : evenD g 2)
    (eq : ∀ j, Corr f 2 j=Corr g 2 j) :
    ∃ i j, ∀ t, seqD f 2 (t+i)=seqD g 2 (t+j) := by
  have pair {k : Word n} (q : readD k 2 b) (v : evenD k 2) :
      seqD k 2 1=seqD k 2 0 ∨ seqD k 2 1= -seqD k 2 0 := by
    obtain ⟨x,ex⟩ := q 0
    obtain ⟨y,ey⟩ := q 1
    have := Nat.odd_iff.mp od
    simp only [evenD,sum_range_succ,sum_range_zero,zero_add] at v
    rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> simp [valD] at ex ey <;> omega
  have L := pair u l
  have R := pair w r
  have p := eq 0
  simp only [Corr,sum_range_succ,sum_range_zero,zero_add,add_zero] at p
  have h : seqD f 2 0=seqD g 2 0 ∨ seqD f 2 0= -seqD g 2 0 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rcases L with h|h <;> rcases R with t|t <;> rw [h,t] at p <;> simp only [neg_mul_neg,← two_mul] at p <;>
      rw [sq,sq] <;> omega
  have h2 := flipD (m:=2) c 0;have h3 := flipD (m:=2) c 1
  have h4 := flipD (m:=2) c 2
  norm_num at h2 h3 h4
  obtain ⟨j,e0,e1⟩ : ∃ j, seqD f 2 0=seqD g 2 j ∧ seqD f 2 1=seqD g 2 (1+j) := by
    rcases L with L|L <;> rcases R with R|R <;> rcases h with h|h <;>
      first | (refine ⟨0,?_,?_⟩ <;> norm_num <;> omega) | (refine ⟨1,?_,?_⟩ <;> norm_num <;> omega) |
        (refine ⟨2,?_,?_⟩ <;> norm_num <;> omega) | (refine ⟨3,?_,?_⟩ <;> norm_num <;> omega)
  refine ⟨0,j,seqExtend a c (by decide) 0 j ?_⟩
  intro t ht
  rcases (by omega : t=0 ∨ t=1) with rfl|rfl
  · simpa
  exact e1

end Classification
