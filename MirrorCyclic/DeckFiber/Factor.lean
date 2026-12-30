import MirrorCyclic.DeckFiber.Local
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace DeckFiber
open FiniteGeometry

def prod {T : Type} (f : T → Nat) : List T → Nat
  | [] => 1
  | x::xs => f x * prod f xs
def moment {T : Type} (m : Nat) (f : T → Nat → Nat) (xs : List T) :=
  tot m fun i => prod (fun x => f x i) xs

def Same {T : Type} (m c : Nat) (f g : T → Nat → Nat) :=
  ∀ xs : List T, xs.length < c → moment m f xs = moment m g xs

theorem cubSame (m n : Nat) (f g : Nat → Nat → Nat)
    (hf : ∀ i, f m i = 1) (hg : ∀ i, g m i = 1)
    (ok : ∀ x, x < m → ∀ y z, y < m+1 → z < m+1 → cub n f x y z = cub n g x y z) :
    Same n 4 (fun x : Fin m => f x.val) (fun x => g x.val) := by
  intro xs h
  match xs with
  | [] => rfl
  | [x] =>
    apply Eq.trans _ (Eq.trans (ok _ x.isLt m m (Nat.lt_succ_self _) (Nat.lt_succ_self _)) _)
    · apply totEq
      intro i _
      change f x.val i * 1 = f x.val i * (f m i * (f m i * 1))
      rw [hf]
    · apply totEq
      intro i _
      change g x.val i * (g m i * (g m i * 1)) = g x.val i * 1
      rw [hg]
  | [x,y] =>
    apply Eq.trans _ (Eq.trans (ok _ x.isLt y.val m (Nat.lt_succ_of_lt y.isLt) (Nat.lt_succ_self _)) _)
    · apply totEq
      intro i _
      change f x.val i * (f y.val i * 1) = f x.val i * (f y.val i * (f m i * 1))
      rw [hf]
    · apply totEq
      intro i _
      change g x.val i * (g y.val i * (g m i * 1)) = g x.val i * (g y.val i * 1)
      rw [hg]
  | [x,y,z] => exact ok _ x.isLt y.val z.val (Nat.lt_succ_of_lt y.isLt) (Nat.lt_succ_of_lt z.isLt)
  | _::_::_::_::ts =>
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))))

def leftA (r : Bool) (x : Fin 24) := a r x.val
def rightB (r : Bool) (x : Fin 14) := b r x.val

theorem sameA : Same 45 4 (leftA false) (leftA true) :=
  cubSame 24 45 (a false) (a true) (fun _ => rfl) (fun _ => rfl) testA

theorem sameB : Same 14 4 (rightB false) (rightB true) := by
  apply cubSame 14 14 (b false) (b true) (fun _ => rfl) (fun _ => rfl)
  intro x hx y z hy hz
  exact Nat.eq_of_beq_eq_true (allBelow_sound (allBelow_sound
    (allBelow_sound checkB x (Nat.lt_succ_of_lt hx)) y hy) z hz)

variable {U V T : Type}
def lhs (s : T → Sum U V) : List T → List U
  | [] => []
  | x::xs => match s x with
    | .inl u => u :: lhs s xs
    | .inr _ => lhs s xs
def rhs (s : T → Sum U V) : List T → List V
  | [] => []
  | x::xs => match s x with
    | .inl _ => rhs s xs
    | .inr v => v :: rhs s xs

theorem size (s : T → Sum U V) (xs : List T) :
    (lhs s xs).length + (rhs s xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lhs,rhs]
    cases s x with
    | inl u =>
      change (lhs s xs).length.succ + (rhs s xs).length = xs.length.succ
      rw [Nat.succ_add,ih]
    | inr v => exact congrArg Nat.succ ih

def look (s : T → Sum U V) (f : U → Nat → Nat) (g : V → Nat → Nat)
    (i j : Nat) (x : T) :=
  match s x with | .inl u => f u i | .inr v => g v j

theorem assocF (x y z : Nat) : (x*y)*z = x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ,Nat.mul_succ,ih,Nat.mul_add]
theorem swapF (x y z : Nat) : x*(y*z) = y*(x*z) := by
  rw [← assocF, Nat.mul_comm x y, assocF]

theorem pointSplit (s : T → Sum U V) (f : U → Nat → Nat) (g : V → Nat → Nat)
    (i j : Nat) (xs : List T) :
    prod (look s f g i j) xs =
      prod (fun u => f u i) (lhs s xs) * prod (fun v => g v j) (rhs s xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [prod,ih,look,lhs,rhs]
    cases s x with
    | inl u => exact (assocF _ _ _).symm
    | inr v => exact swapF _ _ _

theorem totMul (n k : Nat) (f : Nat → Nat) :
    tot n (fun i => k * f i) = k * tot n f := by
  induction n with
  | zero => exact (Nat.mul_zero _).symm
  | succ n ih => rw [tot,tot,ih,Nat.mul_add]

def layer (m n : Nat) (s : T → Sum U V) (f : U → Nat → Nat) (g : V → Nat → Nat)
    (xs : List T) := tot m fun i => tot n fun j => prod (look s f g i j) xs

theorem factor (m n : Nat) (s : T → Sum U V) (f : U → Nat → Nat) (g : V → Nat → Nat)
    (xs : List T) :
    layer m n s f g xs = moment m f (lhs s xs) * moment n g (rhs s xs) := by
  rw [Nat.mul_comm, moment,moment, ← totMul]
  apply totEq
  intro i _
  rw [Nat.mul_comm,← totMul]
  exact totEq (fun j _ => pointSplit s f g i j xs)

theorem glue {m n p q : Nat} (s : T → Sum U V) {f f' : U → Nat → Nat} {g g' : V → Nat → Nat}
    (hf : Same m p f f') (hg : Same n q g g') (xs : List T) (h : xs.length < p+q) :
    layer m n s f g xs + layer m n s f' g' xs =
    layer m n s f' g xs + layer m n s f g' xs := by
  rw [factor,factor,factor,factor]
  cases Nat.lt_or_ge (lhs s xs).length p with
  | inl hl => rw [hf _ hl]
  | inr hl =>
    cases Nat.lt_or_ge (rhs s xs).length q with
    | inl hr => rw [hg _ hr,Nat.add_comm]
    | inr hr =>
      have bad := Nat.add_le_add hl hr
      rw [size] at bad
      exact False.elim (Nat.not_lt_of_ge bad h)

end DeckFiber
