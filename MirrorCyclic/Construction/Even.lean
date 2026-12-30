import MirrorCyclic.Construction.Odd
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {n r : Nat}
def rev (n i : Nat) := n-1-i%n
theorem revLt (hn : 0<n) (x : Nat) : rev n x < n := by unfold rev; omega
theorem revP (n : Nat) : Per n (rev n) := by intro x; unfold rev; rw [Nat.mod_mod]
theorem revSum (hn : 0<n) (x : Nat) : (x+rev n x)%n=n-1 := by
  rw [←Nat.mod_add_mod]
  have h := Nat.mod_lt x hn
  have eq : x%n+rev n x=n-1 := by unfold rev; omega
  rw [eq,Nat.mod_eq_of_lt (by omega)]
theorem addCancel (hn : 0<n) {x y z : Nat} (e : (x+z)%n=(y+z)%n) : x%n=y%n := by
  let t := n-z%n
  have ht : (z+t)%n=0 := by
    unfold t
    rw [←Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hn)),Nat.mod_self]
  have k (x : Nat) : ((x+z)%n+t)%n=x%n := by
    rw [Nat.mod_add_mod,Nat.add_assoc,←Nat.add_mod_mod,ht,Nat.add_zero]
  rw [←k x,e,k]
theorem revShift (hn : 0<n) (x y : Nat) : (rev n (x+y)+y)%n=rev n x := by
  rw [←Nat.mod_eq_of_lt (revLt hn x)]
  apply addCancel hn (z:=x)
  rw [Nat.add_assoc,Nat.add_comm y,Nat.add_comm (rev _ _),revSum hn,Nat.add_comm,revSum hn]
theorem revPerm (hn : 0<n) (f : Nat → Nat) : tot n (fun i => f (rev n i))=tot n f := by
  apply (perm (τ:=rev n) (fun i _ => revLt hn i) ?_).2
  intro i j hi hj e
  unfold rev at e
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at e
  omega

def tooth (r x : Nat) : Nat :=
  if (x%(2*r)<r ∧ x%(2*r)≠2) ∨ x%(2*r)=r+2 then 1 else 0
theorem tp (r : Nat) : Per (2*r) (tooth r) := by intro i; unfold tooth; rw [Nat.mod_mod]
theorem anti (hr : 6≤r) (i : Nat) : tooth r i + tooth r (i+r) = 1 := by
  unfold tooth
  rw [←Nat.mod_add_mod]
  have lt := Nat.mod_lt i (by omega : 0<2*r)
  by_cases h : i%(2*r)<r
  · rw [Nat.mod_eq_of_lt (by omega : i%(2*r)+r<2*r)]
    split <;> split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : i%(2*r)+r≥2*r),Nat.mod_eq_of_lt (by omega : i%(2*r)+r-2*r<2*r)]
    split <;> split <;> omega

def flip (n : Nat) (f : Nat → Nat) (i : Nat) := f (rev n i)
theorem flipP (n : Nat) (f : Nat → Nat) : Per n (flip n f) := by
  intro i; unfold flip; rw [revP]
def met (n : Nat) (f : Nat → Nat) (xs : List Nat) :=
  moment n (fun x i => f (i+x)) xs
theorem metPer {f : Nat → Nat} (p : Per n f) (xs : List Nat) :
    Per n (fun i => prod (fun x => f (i+x)) xs) := by
  intro i
  dsimp only
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [prod,prod,ih,extmod p (Nat.mod_add_mod i n x)]

theorem pairFlip (hn : 0<n) {f : Nat → Nat} (p : Per n f) (x y : Nat) :
    met n f [x,y]=met n (flip n f) [x,y] := by
  have e : met n f [x,y] = tot n (fun i => f (rev n (i+x+y)+x)*f (rev n (i+x+y)+y)) := by
    have q : Per n (fun i => f (rev n i+x)*f (rev n i+y)) := by
      intro i; dsimp only; rw [revP]
    simp only [met,moment,prod,Nat.mul_one,Nat.add_assoc]
    rw [rotate hn q (x+y),revPerm hn (fun i => f (i+x)*f (i+y))]
  rw [e]
  apply totEq
  intro i _
  simp only [prod,Nat.mul_one,flip]
  rw [←p (rev n (i+x+y)+y),revShift hn, Nat.add_right_comm i,←p (rev n (i+y+x)+x),revShift hn,Nat.mul_comm]

theorem singleFlip (hn : 0<n) {f : Nat → Nat} (p : Per n f) (x : Nat) :
    met n f [x]=met n (flip n f) [x] := by
  simp only [met,moment,prod,Nat.mul_one]
  rw [rotate hn p,rotate hn (flipP n f)]
  exact (revPerm hn f).symm

theorem identity3 (x y z a b c : Nat) (e : x+a=1) (d : y+b=1) (k : z+c=1) :
    x*(y*z)+a*(b*c)+(x+(y+z))=1+(x*y+(x*z+y*z)) := by
  have h (x a : Nat) (e : x+a=1) : (x=0 ∧ a=1) ∨ (x=1 ∧ a=0) := by omega
  rcases h _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases h _ _ d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases h _ _ k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem tripleEq (hn : 0<n) {f : Nat → Nat} (p : Per n f) (r : Nat) (h : ∀ i, f i+f (i+r)=1) (x y z : Nat) :
    met n f [x,y,z]+met n f [x,y,z]+(met n f [x]+(met n f [y]+met n f [z])) =
    n+(met n f [x,y]+(met n f [x,z]+met n f [y,z])) := by
  have e := rotate hn (metPer p [x,y,z]) r
  simp only [met,moment,prod,Nat.mul_one] at e ⊢
  have d := congrArg (fun w => (tot n (fun i => f (i+x)*(f (i+y)*f (i+z)))) + w) e.symm
  rw [d]
  conv => rhs; lhs; rw [←oneSum n]
  simp only [←plusTot]
  apply totEq
  intro i _
  rw [Nat.add_right_comm i r x,Nat.add_right_comm i r y,Nat.add_right_comm i r z]
  exact identity3 _ _ _ _ _ _ (h _) (h _) (h _)

def ec (r : Nat) (u : Bool) := if u then flip (2*r) (tooth r) else tooth r

theorem evenSame (hr : 6≤r) :
    Same (2*r) 4 (fun t i => ec r false (i+t)) (fun t i => ec r true (i+t)) := by
  intro xs h
  change met (2*r) (tooth r) xs = met (2*r) (flip (2*r) (tooth r)) xs
  have hn : 0<2*r := by omega
  match xs with
  | [] => rfl
  | [x] => exact singleFlip hn (tp r) x
  | [x,y] => exact pairFlip hn (tp r) x y
  | [x,y,z] =>
    have a := tripleEq hn (tp r) r (anti hr) x y z
    have k (i : Nat) : flip (2*r) (tooth r) i + flip (2*r) (tooth r) (i+r)=1 := by
      unfold flip
      have e := anti hr (rev (2*r) (i+r))
      rw [←tp r (rev (2*r) (i+r)+r),revShift hn,Nat.add_comm] at e
      exact e
    have b := tripleEq hn (flipP _ _) r k x y z
    simp only [←singleFlip hn (tp r),←pairFlip hn (tp r)] at b
    omega
  | _::_::_::_::_ => simp at h; omega


def teeth4 (r : Nat) (u : Bool) (i : Nat) :=
  ec r u i * (ec r u (i+1) * (ec r u (i+(r+2))*ec r u (i+(r+4))))

theorem erase (hr : 6≤r) : tot (2*r) (teeth4 r false)=0 := by
  apply zeroSum
  intro i hi
  have k (x : Nat) (hx : x<2*r) (h : tooth r x ≠ 0) :
      (x<r ∧ x≠2) ∨ x=r+2 := by
    unfold tooth at h
    rw [Nat.mod_eq_of_lt hx] at h
    split at h <;> omega
  change tooth r i * (tooth r (i+1) * (tooth r (i+(r+2))*tooth r (i+(r+4)))) = 0
  by_cases h : tooth r i=0
  · rw [h,Nat.zero_mul]
  have l := k _ hi h
  by_cases u : tooth r (i+1)=0
  · rw [u,Nat.zero_mul,Nat.mul_zero]
  have v := k (i+1) (by omega) u
  have hit (x : Nat) (hx : x<2*r) (e : (x<r ∧ x≠2) ∨ x=r+2) : tooth r (x+r)=0 := by
    have q := anti hr x
    have b : tooth r x=1 := by unfold tooth; rw [Nat.mod_eq_of_lt hx,ite_eq_left e]
    omega
  by_cases w : i+2<r ∧ i+2≠2
  · have z := hit (i+2) (by omega) (Or.inl w)
    rw [Nat.add_assoc,Nat.add_comm 2 r] at z
    rw [z,Nat.zero_mul,Nat.mul_zero,Nat.mul_zero]
  · have z := hit (i+4) (by omega) (by omega)
    rw [Nat.add_assoc, Nat.add_comm 4 r] at z
    rw [z,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]

theorem survives (hr : 6≤r) : tot (2*r) (teeth4 r true) ≠ 0 := by
  intro h
  have y := sumEqPt (g:=teeth4 r true) (f:=fun _ => 0) (fun _ _ => Nat.zero_le _)
    ((nullTot _).trans h.symm) (2*r-2) (by omega)
  have t (x : Nat) (hx : x<2*r) (hh : 2*r-1-x<r ∧ 2*r-1-x≠2) :
      ec r true x=1 := by
    change tooth r (rev (2*r) x) = 1
    unfold tooth
    rw [Nat.mod_eq_of_lt (revLt (by omega) _)]
    unfold rev
    rw [Nat.mod_eq_of_lt hx,ite_eq_left (Or.inl hh)]
  unfold teeth4 at y
  rw [t _ (by omega) (by omega),t _ (by omega) (by omega),show ec r true (2*r-2+(r+2))=1 from
      (flipP (2*r) (tooth r) _).symm.trans (t _ (Nat.mod_lt _ (by omega)) (by
        rw [Nat.mod_eq_sub_mod (by omega : 2*r-2+(r+2)≥2*r),Nat.mod_eq_of_lt (by omega)]; omega)),
    show ec r true (2*r-2+(r+4))=1 from
      (flipP (2*r) (tooth r) _).symm.trans (t _ (Nat.mod_lt _ (by omega)) (by
        rw [Nat.mod_eq_sub_mod (by omega : 2*r-2+(r+4)≥2*r),Nat.mod_eq_of_lt (by omega)]; omega))] at y
  omega
end Construction
