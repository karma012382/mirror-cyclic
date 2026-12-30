import MirrorCyclic.Elementary.Base
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace BinaryGroup
open Elementary

-- V n is the n-fold Cartesian product of Bool with addition modulo two.
@[reducible] def V : Nat → Type
  | 0 => Unit
  | n+1 => Bool × V n
def zeroV : (n : Nat) → V n
  | 0 => ()
  | n+1 => (false,zeroV n)
def plusV : {n : Nat} → V n → V n → V n
  | 0, _, _ => ()
  | n+1, x,y => (x.1 ^^ y.1, plusV (n:=n) x.2 y.2)
def vsum : (n : Nat) → (V n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => vsum n (fun x => f (false,x)) + vsum n (fun x => f (true,x))
variable {n : Nat}
theorem vx (a b c : Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem vc (a b : Bool) : (a ^^ b) = (b ^^ a) := by cases a <;> cases b <;> rfl
theorem v0 (a : Bool) : (a ^^ false) = a := by cases a <;> rfl
theorem vv (a : Bool) : (a ^^ a) = false := by cases a <;> rfl
theorem vAssoc (x y z : V n) : plusV (plusV x y) z = plusV x (plusV y z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((x.1 ^^ y.1) ^^ z.1,plusV (plusV x.2 y.2) z.2) =
      (x.1 ^^ (y.1 ^^ z.1),plusV x.2 (plusV y.2 z.2))
    rw [vx,ih]
theorem vComm (x y : V n) : plusV x y = plusV y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (x.1 ^^ y.1, plusV x.2 y.2) = (y.1 ^^ x.1, plusV y.2 x.2)
    rw [vc,ih]
theorem vZero (x : V n) : plusV x (zeroV n) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    change (x.1 ^^ false,plusV x.2 (zeroV n)) = (x.1,x.2)
    rw [v0,ih]
theorem vSelf (x : V n) : plusV x x = zeroV n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (x.1 ^^ x.1,plusV x.2 x.2) = (false,zeroV n)
    rw [vv,ih]

theorem vsEq {f g : V n → Nat} (h : ∀ x, f x = g x) : vsum n f = vsum n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rw [vsum,vsum]
    rw [ih (f:=fun x => f (false,x)) (g:=fun x => g (false,x)) (fun x => h (false,x)),
        ih (f:=fun x => f (true,x)) (g:=fun x => g (true,x)) (fun x => h (true,x))]
theorem vsNull (n : Nat) : vsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vsum,ih]
theorem vsPick {f : V n → Nat} (a : V n) (h : ∀ x, x ≠ a → f x = 0) :
    vsum n f = f a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    rw [vsum]
    cases b with
    | false =>
      rw [ih a (f:=fun x => f (false,x)) (fun x ne => h _ (fun e => ne (congrArg Prod.snd e))),
        vsEq (f:=fun x => f (true,x)) (g:=fun _ => 0)
          (fun x => h _ (fun e => Bool.noConfusion (congrArg Prod.fst e))),vsNull,Nat.add_zero]
    | true =>
      rw [ih a (f:=fun x => f (true,x)) (fun x ne => h _ (fun e => ne (congrArg Prod.snd e))),
        vsEq (f:=fun x => f (false,x)) (g:=fun _ => 0)
          (fun x => h _ (fun e => Bool.noConfusion (congrArg Prod.fst e))),vsNull,Nat.zero_add]
theorem vsShift (a : V n) (f : V n → Nat) :
    vsum n (fun x => f (plusV x a)) = vsum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    rw [vsum,vsum]
    change vsum n (fun x => f (false ^^ b, plusV x a)) +
      vsum n (fun x => f (true ^^ b,plusV x a)) = _
    rw [ih a (fun y => f (false ^^ b,y)),ih a (fun y => f (true ^^ b,y))]
    cases b with
    | false => rfl
    | true => exact Nat.add_comm _ _
theorem vsConst (n k : Nat) : vsum n (fun _ => k) = 2^n * k := by
  induction n with
  | zero => exact (Nat.one_mul _).symm
  | succ n ih =>
    rw [vsum,ih,Nat.pow_succ,Nat.mul_two,nadd_mul]

-- Fin sums, including the empty sum.
def fsum : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m+1, f => f fz + fsum m (fun i => f i.succ)
theorem fsEq {f g : Fin n → Nat} (h : ∀ i, f i = g i) : fsum n f = fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fsum,fsum,h]
    exact congrArg (_ + ·) (ih (fun i => h i.succ))
theorem fsNull (n : Nat) : fsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum,ih]
theorem fsConst (n k : Nat) : fsum n (fun _ => k) = n*k := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [fsum,ih,Nat.mul_comm (n+1),Nat.mul_succ,Nat.mul_comm k n,Nat.add_comm]
theorem fsPick {f : Fin n → Nat} (a : Fin n) (h : ∀ i, i ≠ a → f i = 0) :
    fsum n f = f a := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    rw [fsum]
    cases fin_cases0 a with
    | inl e =>
      subst a
      rw [fsEq (f:=fun i : Fin n => f i.succ) (g:=fun _ => 0)
          (fun i => h _ (succ_ne_fz i)),fsNull,Nat.add_zero]
    | inr e =>
      obtain ⟨i,rfl⟩ := e
      rw [h _ (fz_ne_succ _),Nat.zero_add]
      exact ih i (fun j hj => h _ (succ_ne_succ hj))
theorem fsAdd (f g : Fin n → Nat) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fsum,fsum,fsum,ih (fun i => f i.succ) (fun i => g i.succ),
        Nat.add_assoc,Nat.add_assoc (f fz) (fsum _ _),Nat.add_left_comm (g fz)]
theorem fsSwap {m : Nat} (f : Fin n → Fin m → Nat) :
    fsum n (fun i => fsum m (f i)) = fsum m (fun j => fsum n (fun i => f i j)) := by
  induction n with
  | zero => exact (fsNull _).symm
  | succ n ih =>
    rw [fsum,ih (fun i => f i.succ)]
    exact (fsAdd (f fz) (fun j => fsum n (fun i => f i.succ j))).symm
theorem fsInv (t : Fin n → Fin n) (inv : ∀ i, t (t i) = i) (f : Fin n → Nat) :
    fsum n (fun i => f (t i)) = fsum n f := by
  let w := fun i j => if t i = j then f j else 0
  have row (i) : fsum n (w i) = f (t i) := by
    rw [fsPick (t i) (fun j h => ite_eq_right (Ne.symm h))]
    exact ite_eq_left rfl
  have col (j) : fsum n (fun i => w i j) = f j := by
    rw [fsPick (t j) (fun i h => ite_eq_right (fun e => h ((inv i).symm.trans (congrArg t e))))]
    exact ite_eq_left (inv j)
  exact (fsEq (fun i => (row i).symm)).trans ((fsSwap w).trans (fsEq col))
end BinaryGroup
