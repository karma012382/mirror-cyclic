import MirrorCyclic.BinaryGroup.Group
import MirrorCyclic.DeckFiber.Factor
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace CyclePair
open Elementary
-- The parameter c is one less than the period. Modular identities adapted
-- from BinaryGroup.Group with no restriction on the parity of that period.
abbrev Z (c : Nat) := Fin (c+1)
abbrev G (c : Nat) := Z c × Z c × Bool
variable {c : Nat}
def z (c i : Nat) : Z c := ⟨i % (c+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def za (a b : Z c) := z c (a.val + b.val)
def zn (a : Z c) := z c ((c+1) - a.val)
theorem zsmall {i : Nat} (h : i < (c+1)) : (z c i).val = i :=
  mod_unique (q:=0) h (Nat.zero_add i).symm
theorem zval (a : Z c) : z c a.val = a := Fin.ext (zsmall a.isLt)
theorem zWrap (i : Nat) : z c ((c+1) + i) = z c i := by
  obtain ⟨q,hq⟩ := mod_spec i ((c+1)) (Nat.succ_pos _)
  apply Fin.ext
  exact mod_unique (q:=q+1) (Nat.mod_lt i (Nat.succ_pos _))
    (by change (c+1)+i=(c+1)*(q+1)+i%(c+1)
        rw [Nat.mul_succ,Nat.add_comm ((c+1) * q),Nat.add_assoc ((c+1)) ((c+1)*q),← hq])
theorem zleft (i j : Nat) : z c ((z c i).val + j) = z c (i+j) := by
  have hp : 0 < (c+1) := Nat.succ_pos _
  obtain ⟨q,hq⟩ := mod_spec i ((c+1)) hp
  obtain ⟨r,hr⟩ := mod_spec (i % (c+1) + j) ((c+1)) hp
  symm
  apply Fin.ext
  refine mod_unique (q:=q+r) (Nat.mod_lt _ hp) ?_
  change i+j = (c+1) * (q+r) + ((i%(c+1)+j)%(c+1))
  rw [Nat.mul_add,Nat.add_assoc,←hr,←Nat.add_assoc,←hq]
theorem zpair (i j : Nat) : za (z c i) (z c j) = z c (i+j) := by
  unfold za
  rw [zleft,Nat.add_comm i,zleft,Nat.add_comm j]
theorem zcomm (a b : Z c) : za a b = za b a := by unfold za; rw [Nat.add_comm]
theorem zassoc (a b d : Z c) : za (za a b) d = za a (za b d) := by
  unfold za
  rw [zleft,Nat.add_comm a.val (z c (b.val+d.val)).val,zleft,Nat.add_comm (b.val+d.val),Nat.add_assoc]
theorem zzero (a : Z c) : za a (z c 0) = a := by
  unfold za
  rw [zsmall (i:=0) (Nat.succ_pos _),Nat.add_zero,zval]
theorem zopp (a : Z c) : za a (zn a) = z c 0 := by
  rw [zcomm]
  unfold za zn
  rw [zleft,nsub_add_cancel (Nat.le_of_lt a.isLt)]
  exact zWrap 0
theorem zcancel {a b d : Z c} (h : za a b = za a d) : b = d := by
  have e := congrArg (za (zn a)) h
  rw [←zassoc,←zassoc,zcomm (zn a),zopp,zcomm,zcomm (z c 0),zzero,zzero] at e
  exact e
theorem zinv (a : Z c) : zn (zn a) = a :=
  zcancel (a:=zn a) (by rw [zopp,zcomm (zn a),zopp])
theorem znzero : zn (z c 0) = z c 0 :=
  zcancel (a:=z c 0) (by rw [zopp,zzero])
theorem znSum (a b : Z c) : zn (za a b) = za (zn a) (zn b) := by
  apply zcancel (a:=za a b)
  rw [zopp,←zassoc (za a b),zcomm a b,zassoc b a,zopp,zzero,zopp]


def add (g p : G c) : G c := (za g.1 p.1, za g.2.1 p.2.1, g.2.2 ^^ p.2.2)
def neg (g : G c) : G c := (zn g.1,zn g.2.1,g.2.2)
def origin (c : Nat) : G c := (z c 0,z c 0,false)
theorem abelian (g h k : G c) :
    add g h = add h g ∧ add (add g h) k = add g (add h k) ∧
    add g (origin c) = g ∧ add g (neg g) = origin c ∧ neg (neg g) = g ∧
    neg (add g h) = add (neg g) (neg h) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold add; rw [zcomm,zcomm g.2.1,BinaryGroup.vc]
  · change (za (za g.1 h.1) k.1,za (za g.2.1 h.2.1) k.2.1,(g.2.2 ^^ h.2.2) ^^ k.2.2) =
      (za g.1 (za h.1 k.1),za g.2.1 (za h.2.1 k.2.1),g.2.2 ^^ (h.2.2 ^^ k.2.2))
    rw [zassoc,zassoc,BinaryGroup.vx]
  · change (za g.1 (z c 0),za g.2.1 (z c 0),g.2.2 ^^ false) = _
    rw [zzero,zzero,BinaryGroup.v0]
  · change (za g.1 (zn g.1),za g.2.1 (zn g.2.1),g.2.2 ^^ g.2.2) = _
    rw [zopp,zopp,BinaryGroup.vv]; rfl
  · change (zn (zn g.1),zn (zn g.2.1),g.2.2) = _
    rw [zinv,zinv]
  · change (zn (za g.1 h.1),zn (za g.2.1 h.2.1),g.2.2 ^^ h.2.2) = _
    rw [znSum,znSum]; rfl

open BinaryGroup (fsum fsInv fsEq fsConst fsPick hit hitEq hitYes bit)
def sheet (s : Bool) (f : G c → Nat) :=
  fsum (c+1) (fun x => fsum (c+1) (fun y => f (x,y,s)))
def allG (f : G c → Nat) := sheet false f + sheet true f
theorem order (c : Nat) : allG (c:=c) (fun _ => 1) = 2*((c+1)*(c+1)) := by
  unfold allG sheet
  rw [fsConst,fsConst,Nat.mul_one,Nat.two_mul]

def direct (A : G c → Bool) (P : List (G c)) :=
  allG (fun g => bit (hit (fun p => A (add g p)) P))
def mirror (A : G c → Bool) (P : List (G c)) :=
  allG (fun g => bit (hit (fun p => A (add g (neg p))) P))
def D (A : G c → Bool) (P : List (G c)) := direct A P + mirror A P
def Congruent (A B : G c → Bool) : Prop :=
  ∃ g : G c, (∀ p, A p = B (add g p)) ∨ (∀ p, A p = B (add g (neg p)))
def Reconstructs (c k : Nat) := ∀ A B : G c → Bool,
  (∀ P : List (G c), P.length ≤ k → D A P = D B P) → Congruent A B
def R_ge (c d : Nat) := ∀ k, Reconstructs c k → d≤k

theorem flipSheet (s : Bool) (A : G c → Bool) (P : List (G c)) :
    sheet s (fun g => bit (hit (fun p => A (add g (neg p))) P)) =
    sheet s (fun g => bit (hit (fun p => A (neg (add g p))) P)) := by
  unfold sheet
  rw [←fsInv zn zinv]
  apply fsEq
  intro x
  rw [←fsInv zn zinv]
  apply fsEq
  intro y
  apply congrArg bit
  apply hitEq
  intro p _
  exact congrArg A (abelian (x,y,s) p p).2.2.2.2.2.symm
theorem mirrorEq (A : G c → Bool) (P : List (G c)) :
    mirror A P = direct (fun g => A (neg g)) P :=
  by unfold mirror direct allG; rw [flipSheet,flipSheet]

theorem vanishes {n : Nat} {f : Fin n → Nat} (h : fsum n f = 0) (x : Fin n) : f x = 0 := by
  induction n with
  | zero => exact x.elim0
  | succ n ih =>
    rw [fsum] at h
    cases fin_cases0 x with
    | inl e => rw [e]; exact Nat.eq_zero_of_add_eq_zero_right h
    | inr e =>
      obtain ⟨i,rfl⟩ := e
      exact ih (Nat.eq_zero_of_add_eq_zero_left h) i

theorem zeroAll {f : G c → Nat} (h : allG f = 0) (g : G c) : f g = 0 := by
  obtain ⟨x,y,b⟩ := g
  cases b with
  | false => exact vanishes (vanishes (f:=fun a => fsum _ (fun u => f (a,u,false)))
      (Nat.eq_zero_of_add_eq_zero_right h) x) y
  | true => exact vanishes (vanishes (f:=fun a => fsum _ (fun u => f (a,u,true)))
      (Nat.eq_zero_of_add_eq_zero_left h) x) y

theorem separate {A B : G c → Bool} {P : List (G c)}
    (ha : hit A P = true) (hb : D B P = 0) : ¬Congruent A B := by
  rintro ⟨g,h⟩
  have yes := BinaryGroup.hitAt ha
  cases h with
  | inl e =>
    have hv : bit (hit (fun p => B (add g p)) P) = 0 :=
      zeroAll (f:=fun u => bit (hit (fun p => B (add u p)) P))
        (Nat.eq_zero_of_add_eq_zero_right hb) g
    rw [hitYes (fun q hq => (e q).symm.trans (yes q hq))] at hv
    exact Nat.noConfusion hv
  | inr e =>
    have hv : bit (hit (fun p => B (add g (neg p))) P) = 0 :=
      zeroAll (f:=fun u => bit (hit (fun p => B (add u (neg p))) P))
        (Nat.eq_zero_of_add_eq_zero_left hb) g
    rw [hitYes (fun q hq => (e q).symm.trans (yes q hq))] at hv
    exact Nat.noConfusion hv

theorem lower {A B : G c → Bool} {d : Nat} (ne : ¬Congruent A B)
    (eq : ∀ P, List.length P < d → D A P = D B P) : R_ge c d := by
  intro k h
  cases Nat.lt_or_ge k d with
  | inr e => exact e
  | inl e => exact False.elim (ne (h A B (fun P u => eq P (Nat.lt_of_le_of_lt u e))))
end CyclePair
