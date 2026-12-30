import MirrorCyclic.CyclePair.Core
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2000000
namespace AnchoredDeck
open CyclePair Elementary
open BinaryGroup (fsum fsEq fsSwap fsPick fsNull)
variable {c d k : Nat}

-- Orders are c+1 and d+1. Decode is only used on the image.
def inc (d k : Nat) (x : Z c) := z d (k*x.val)
def dec (c k : Nat) (y : Z d) := z c (y.val/k)
def Supported (c k : Nat) (y : Z d) := inc d k (dec c k y) = y
def extend (k : Nat) (A : Z c → Bool) (y : Z d) : Bool :=
  if inc d k (dec c k y) = y then A (dec c k y) else false

variable (hk : 0 < k) (hd : d+1=k*(c+1))
include hk hd

theorem retract (x : Z c) : dec c k (inc d k x) = x := by
  have h : k*x.val < d+1 := by rw [hd]; exact Nat.mul_lt_mul_of_pos_left x.isLt hk
  unfold inc dec
  rw [zsmall h,mul_div_self _ hk,zval]

theorem add_inc (x y : Z c) :
    inc d k (za x y) = za (inc d k x) (inc d k y) := by
  unfold inc
  rw [zpair,←Nat.mul_add]
  have small : k*(za x y).val < d+1 := by
    rw [hd]; exact Nat.mul_lt_mul_of_pos_left (za x y).isLt hk
  obtain ⟨q,e⟩ := mod_spec (x.val+y.val) (c+1) (Nat.succ_pos _)
  apply Fin.ext
  rw [zsmall small]
  symm
  apply mod_unique (q:=q) small
  rw [hd,nmul_assoc,←Nat.mul_add]
  exact congrArg (k * ·) e

theorem neg_inc (x : Z c) : inc d k (zn x) = zn (inc d k x) := by
  apply zcancel (a:=inc d k x)
  rw [←add_inc hk hd,zopp,zopp]
  unfold inc
  rw [zsmall (Nat.succ_pos _ : 0<c+1),Nat.mul_zero]

theorem on_image (x : Z c) (A : Z c → Bool) :
    extend k A (inc d k x) = A x := by
  unfold extend
  rw [retract hk hd,ite_eq_left rfl]

theorem in_image (x : Z c) : Supported c k (inc d k x) := by
  unfold Supported
  rw [retract hk hd]

theorem diff_image (x y : Z d) (hx : Supported c k x)
    (hs : Supported c k (za x y)) : Supported c k y := by
  have e : inc d k (za (zn (dec c k x)) (dec c k (za x y))) = y := by
    unfold Supported at hx hs
    rw [add_inc hk hd,neg_inc hk hd,hx,hs,←zassoc,zcomm (zn x),zopp,zcomm,zzero]
  exact e ▸ in_image hk hd _

theorem sum_image (f : Z d → Nat) (h : ∀ y, ¬Supported c k y → f y=0) :
    fsum (d+1) f = fsum (c+1) (fun x => f (inc d k x)) := by
  let w := fun (y : Z d) (x : Z c) => if inc d k x = y then f y else 0
  have row (y : Z d) : fsum (c+1) (w y) = f y := by
    rw [fsPick (dec c k y) (fun x ne => ite_eq_right
        (fun e => ne ((retract hk hd x).symm.trans (congrArg (dec c k) e))))]
    by_cases hy : inc d k (dec c k y) = y
    · exact ite_eq_left hy
    · exact (ite_eq_right hy).trans (h y hy).symm
  have col (x : Z c) : fsum (d+1) (fun y => w y x) = f (inc d k x) := by
    rw [fsPick (inc d k x) (fun y ne => ite_eq_right (Ne.symm ne))]
    exact ite_eq_left rfl
  exact (fsEq (fun y => (row y).symm)).trans ((fsSwap w).trans (fsEq col))
end AnchoredDeck
