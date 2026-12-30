import MirrorCyclic.Classification.Gram
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {a M : ℕ} {T : ZMod n}
def wt3 (T : ZMod n) (f : Word n) (x : ZMod n) := f x + f (x+T) + f (x+T+T)
theorem gram3 (T : ZMod n) (f : Word n) (x y : ZMod n) :
    gram T f x y=f x*f y+f (x+T)*f (y+T)+f (x+T+T)*f (y+T+T) := by
  simp [gram,sum_range_succ,mul_two,add_assoc]

theorem sqmod {u w : ℕ} (h : u ≡ w [MOD 2]) (l : w=0 ∨ w=1) : u*u ≡ w [MOD 4] := by
  have a : u%2=w%2 := h
  rw [Nat.ModEq,Nat.mul_mod]
  have p : u%4=0 ∨ u%4=1 ∨ u%4=2 ∨ u%4=3 := by omega
  rcases p with e|e|e|e <;> rw [e] <;> omega

theorem coeffWeight (bin : Binary f) (od : Odd M) (eq : n=2^a*M) (T x : ZMod n) :
    gram T (mid a M f) x x ≡ wt3 T f x [MOD 4] := by
  have w (z : ZMod n) := sqmod (midMod od eq bin z) (bin z)
  rw [gram3]
  exact ((w x).add (w _)).add (w _)

theorem coeffCross (bin : Binary f) (od : Odd M) (eq : n=2^a*M) (T x y : ZMod n) :
    gram T (mid a M f) x y ≡ gram T f x y [MOD 2] := by
  have w (z w : ZMod n) := (midMod od eq bin z).mul (midMod od eq bin w)
  rw [gram3,gram3]
  exact ((w x y).add (w _ _)).add (w _ _)

structure Rows (T : ZMod n) (f g : Word n) : Prop where
  left : Binary f
  right : Binary g
  firstCycle : ∀ z, f (z+T+T+T) = f z
  cycle : ∀ z, g (z+T+T+T) = g z
  weight : ∀ z, wt3 T f z=wt3 T g z
  prod : ∀ x y, gram T f x y ≡ gram T g x y [MOD 2]

theorem bound3 (bin : Binary f) (T z : ZMod n) : wt3 T f z<4 := by
  unfold wt3
  have := bin z;have := bin (z+T);have := bin (z+T+T);omega

theorem Rows.turn (r : Rows T f g) : Rows T f (slide g T) := by
  refine ⟨r.left,fun z => r.right _,r.firstCycle,fun z => r.cycle (z+T),fun z => ?_,fun x y => ?_⟩
  · rw [r.weight]; simp only [wt3,slide,r.cycle];omega
  have eq : gram T (slide g T) x y=gram T g x y := by
    simp only [gram3,slide,r.cycle];omega
  rw [eq];exact r.prod _ _

theorem Rows.shift (r : Rows T f g) : ∃ t, ∀ x, f x=g (x+t) := by
  have rotate (h : ∃ t, ∀ x, f x=slide g T (x+t)) : ∃ t, ∀ x, f x=g (x+t) := by
    obtain ⟨t,h⟩ := h
    exact ⟨t+T,fun x => by rw [h,slide,add_assoc]⟩
  by_cases a : ∀ x, f x=f (x+T)
  · refine ⟨0,fun x => ?_⟩
    rw [add_zero]
    have e := r.weight x
    unfold wt3 at e
    have := a x;have := a (x+T);have := r.left x
    have := r.right x;have := r.right (x+T);have := r.right (x+T+T)
    omega
  push Not at a
  obtain ⟨k,dk⟩ := a
  obtain ⟨x,d,same⟩ : ∃ x, f x≠f (x+T) ∧ f (x+T)=f (x+T+T) := by
    by_cases h : f (k+T)=f (k+T+T)
    · exact ⟨k,dk,h⟩
    have := r.left k;have := r.left (k+T);have := r.left (k+T+T)
    exact ⟨k+T,h,by rw [r.firstCycle];omega⟩
  have fit {h : Word n} (u : Rows T f h) (u0 : f x=h x) (u1 : f (x+T)=h (x+T)) :
      ∃ t, ∀ y, f y=h (y+t) := by
    have u2 : f (x+T+T)=h (x+T+T) := by have := u.weight x;unfold wt3 at this;omega
    have one (y : ZMod n) : f y=h y := by
      have q := u.prod x y
      have w := u.weight y
      unfold wt3 at w
      have := u.left y;have := u.right y;have := u.left (y+T);have := u.right (y+T)
      rw [Nat.ModEq,gram3,gram3,← u0,← u1,← u2] at q
      rw [← same] at q
      rcases u.left x with e|e <;> rcases u.left (x+T) with z|z <;>
        simp [e,z] at q <;> omega
    exact ⟨0,fun y => by rw [add_zero,one]⟩
  have w := r.weight x
  unfold wt3 at w
  have := r.left x;have := r.left (x+T);have := r.left (x+T+T)
  have := r.right x;have := r.right (x+T);have := r.right (x+T+T)
  by_cases m : f x=g x ∧ f (x+T)=g (x+T)
  · exact fit r m.1 m.2
  by_cases v : f x=g (x+T) ∧ f (x+T)=g (x+T+T)
  · exact rotate (fit r.turn v.1 v.2)
  have z := r.turn
  have q := fit z.turn (by unfold slide;omega) (by simp only [slide,r.cycle];omega)
  obtain ⟨t,e⟩ := q
  exact rotate ⟨t+T,fun y => by rw [e,← add_assoc];rfl⟩

end Classification
