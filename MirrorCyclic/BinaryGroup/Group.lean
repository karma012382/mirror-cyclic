import MirrorCyclic.BinaryGroup.Base
import MirrorCyclic.FiniteGeometry.GF
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace BinaryGroup
open Elementary

abbrev W (c : Nat) := c+c
abbrev N (c : Nat) := W c + W c + 1
abbrev Z (c : Nat) := Fin (N c)
abbrev U (c : Nat) := V (c-1)
abbrev G (c : Nat) := U c × U c × Z c
variable {c : Nat}
def z (c i : Nat) : Z c := ⟨i % N c,Nat.mod_lt _ (Nat.succ_pos _)⟩
def za (a b : Z c) := z c (a.val + b.val)
def zn (a : Z c) := z c (N c - a.val)
theorem zsmall {i : Nat} (h : i < N c) : (z c i).val = i :=
  mod_unique (q:=0) h (Nat.zero_add i).symm
theorem zval (a : Z c) : z c a.val = a := Fin.ext (zsmall a.isLt)
theorem zWrap (i : Nat) : z c (N c + i) = z c i := by
  obtain ⟨q,hq⟩ := mod_spec i (N c) (Nat.succ_pos _)
  apply Fin.ext
  exact mod_unique (q:=q+1) (Nat.mod_lt i (Nat.succ_pos _))
    (by change N c+i=N c*(q+1)+i%N c
        rw [Nat.mul_succ,Nat.add_comm (N c * q),Nat.add_assoc (N c) (N c*q),← hq])
theorem zleft (i j : Nat) : z c ((z c i).val + j) = z c (i+j) := by
  have hp : 0 < N c := Nat.succ_pos _
  obtain ⟨q,hq⟩ := mod_spec i (N c) hp
  obtain ⟨r,hr⟩ := mod_spec (i % N c + j) (N c) hp
  symm
  apply Fin.ext
  refine mod_unique (q:=q+r) (Nat.mod_lt _ hp) ?_
  change i+j = N c * (q+r) + ((i%N c+j)%N c)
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

def add (g p : G c) : G c :=
  (plusV g.1 p.1,plusV g.2.1 p.2.1,za g.2.2 p.2.2)
def neg (g : G c) : G c := (g.1,g.2.1,zn g.2.2)
def origin (c : Nat) : G c := (zeroV _,zeroV _,z c 0)
theorem abelian (g h k : G c) :
    add g h = add h g ∧ add (add g h) k = add g (add h k) ∧
    add g (origin c) = g ∧ add g (neg g) = origin c ∧ neg (neg g) = g ∧
    neg (add g h) = add (neg g) (neg h) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold add; rw [vComm,vComm g.2.1,zcomm]
  · change (plusV (plusV g.1 h.1) k.1,plusV (plusV g.2.1 h.2.1) k.2.1,
        za (za g.2.2 h.2.2) k.2.2) = _
    rw [vAssoc,vAssoc,zassoc]; rfl
  · change (plusV g.1 (zeroV _),plusV g.2.1 (zeroV _),za g.2.2 (z c 0)) = _
    rw [vZero,vZero,zzero]
  · change (plusV g.1 g.1,plusV g.2.1 g.2.1,za g.2.2 (zn g.2.2)) = _
    rw [vSelf,vSelf,zopp]; rfl
  · change (g.1,g.2.1,zn (zn g.2.2)) = _
    rw [zinv]
  · change (plusV g.1 h.1,plusV g.2.1 h.2.1,zn (za g.2.2 h.2.2)) = _
    rw [znSum]; rfl

def allG (f : G c → Nat) := fsum (N c) fun r =>
  vsum (c-1) fun x => vsum (c-1) fun y => f (x,y,r)
theorem order (c : Nat) : allG (c:=c) (fun _ => 1) = (4*c+1)*(2^(c-1)*(2^(c-1))) := by
  have e : 4*c = W c + W c := by
    change (2+2)*c = _
    rw [nadd_mul,Nat.two_mul]
  unfold allG
  change fsum (N c) (fun _ => vsum (c-1) (fun _ => vsum (c-1) (fun _ => 1))) = _
  rw [vsConst (c-1) 1,Nat.mul_one,vsConst,fsConst,e]

def hit {T : Type} (f : T → Bool) : List T → Bool
  | [] => true
  | a::P => f a && hit f P
theorem hitYes {T : Type} {f : T → Bool} {P : List T}
    (h : ∀ p, p ∈ P → f p = true) : hit f P = true := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [hit,h p (.head _),ih (fun q hq => h q (.tail _ hq))]; rfl
theorem hitAt {T : Type} {f : T → Bool} {P : List T}
    (h : hit f P = true) (p : T) (hp : p ∈ P) : f p = true := by
  induction hp with
  | head => rw [hit] at h; exact (FiniteGeometry.band_split h).1
  | tail _ _ ih => rw [hit] at h; exact ih (FiniteGeometry.band_split h).2
theorem hitEq {T : Type} {f g : T → Bool} {P : List T}
    (h : ∀ p, p ∈ P → f p = g p) : hit f P = hit g P := by
  induction P with
  | nil => rfl
  | cons p P ih => rw [hit,hit,h p (.head _),ih (fun q hq => h q (.tail _ hq))]

def bit (b : Bool) : Nat := if b then 1 else 0
def direct (S : G c → Bool) (P : List (G c)) :=
  allG (fun g => bit (hit (fun p => S (add g p)) P))
def mirror (S : G c → Bool) (P : List (G c)) :=
  allG (fun g => bit (hit (fun p => S (add g (neg p))) P))
def D (S : G c → Bool) (P : List (G c)) := direct S P + mirror S P
def Congruent (S T : G c → Bool) : Prop :=
  ∃ g : G c, (∀ p, S p = T (add g p)) ∨ (∀ p, S p = T (add g (neg p)))
theorem mirrorEq (S : G c → Bool) (P : List (G c)) :
    mirror S P = direct (fun g => S (neg g)) P := by
  unfold mirror direct allG
  rw [←fsInv zn zinv]
  apply fsEq
  intro r
  apply vsEq
  intro x
  apply vsEq
  intro y
  apply congrArg bit
  apply hitEq
  intro p _
  exact congrArg S (abelian (x,y,r) p p).2.2.2.2.2.symm
end BinaryGroup
