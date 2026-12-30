import MirrorCyclic.PhaseDistance.Path
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2000000
namespace PhaseDistance
open CyclePair
variable {P : Type} {c : Nat} [Mul P] [One P]
variable (w : Z c → P)
def step (a : Z c) : Prop := ∀ x, w (za x a) = w x * w a
variable (assoc : ∀ x y z : P, (x*y)*z=x*(y*z)) (comm : ∀ x y : P, x*y=y*x)
    (unit : ∀ x : P, 1*x=x)
omit [One P] in
include assoc in
theorem sum_step {a b : Z c} (u : step w a) (v : step w b) : step w (za a b) := by
  intro x
  rw [←zassoc,v,u,v,assoc]
include assoc comm unit in
theorem index_two (inv : ∀ x, w (zn x)*w x = 1)
    (coverage : ∀ x y, step w x ∨ step w y ∨ step w (za x y)) :
    ∀ x y, w (za x y) = w x * w y := by
  intro x y
  cases coverage x y with
  | inl h => rw [zcomm,h,comm]
  | inr h =>
    cases h with
    | inl b => exact b x
    | inr h =>
      have e := h (zn x)
      rw [←zassoc,zcomm (zn x),zopp,zcomm (z c 0),zzero] at e
      have j := congrArg (fun v => v*w x) e
      change w y*w x = (w (zn x)*w (za x y))*w x at j
      rw [comm (w (zn x)),assoc,inv,comm (w (za x y)),unit,comm (w y)] at j
      exact j.symm

theorem exchange (x y z t : Z c) :
    za (za x y) (za z t) = za (za x z) (za y t) := by
  rw [zassoc,←zassoc y,zcomm y z,zassoc z,←zassoc]

omit [One P] in
include assoc comm in
theorem residue_three (a u v : Z c) (hu : step w u) (hv : step w v)
    (doubling : w (za a a)=w a*w a) :
    w (za (za a u) (za a v)) = w (za a u) * w (za a v) := by
  rw [exchange,sum_step w assoc hu hv,hv,hu,hv,doubling]
  rw [assoc,←assoc (w a) (w u),comm (w a) (w u),assoc (w u),←assoc,comm (w a) (w u)]
end PhaseDistance
