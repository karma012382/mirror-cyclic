import MirrorCyclic.FourierDeck.Fourier
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1800
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FourierDeck
open Finset IsCyclotomicExtension DeckFiber Witness2880
variable {n : ℕ} [NeZero n]
attribute [local instance 2000] CyclotomicField.algebra

def W (f : Word n) (P : List (ZMod n)) := (P.map (ft f)).prod
def scan (l : List (ZMod n)) : (List (ZMod n) → K n) → K n :=
  l.foldr (fun k rest F => ∑ x, E (k*x) * rest (fun p => F (x::p))) (fun F => F [])
theorem scanNil (F : List (ZMod n) → K n) : scan [] F = F [] := rfl
theorem scanCons (k : ZMod n) (l : List (ZMod n)) (F : List (ZMod n) → K n) :
    scan (k::l) F = ∑ x, E (k*x) * scan l (fun p => F (x::p)) := rfl

theorem scanSum (l : List (ZMod n)) (F : ZMod n → List (ZMod n) → K n) :
    scan l (fun P => ∑ i, F i P) = ∑ i, scan l (F i) := by
  induction l generalizing F with
  | nil => simp [scanNil]
  | cons k l ih =>
    simp only [scanCons]
    conv => rhs; rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [ih (fun i P => F i (x::P)),mul_sum]

theorem scanMul (l : List (ZMod n)) (a : K n) (F : List (ZMod n) → K n) :
    scan l (fun P => a * F P) = a * scan l F := by
  induction l generalizing F with
  | nil => rfl
  | cons k l ih =>
    simp only [scanCons,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [ih (fun P => F (x::P)),mul_left_comm] 

theorem scanRow (f : Word n) (l : List (ZMod n)) (i : ZMod n) :
    scan l (fun P => (P.map fun x => (f (i+x) : K n)).prod) = W f l * E (l.sum * -i) := by
  induction l with
  | nil => simp [scanNil,W]
  | cons k l ih =>
    rw [scanCons]
    simp only [List.map_cons,List.prod_cons]
    have a (x : ZMod n) := scanMul l (↑(f (i+x))) (fun P => (P.map fun t => (f (i+t) : K n)).prod)
    simp_rw [a,ih]
    simp_rw [← mul_assoc (E (k*_)) (↑(f _)), mul_comm (E (k*_)) (↑(f _))]
    rw [← sum_mul, shift]
    simp only [W,List.map_cons,List.prod_cons,List.sum_cons,add_mul,Eadd]
    ring

theorem scanEq (f : Word n) {l : List (ZMod n)} (h : l.sum=0) :
    scan l (card f) = (n : K n)*W f l := by
  unfold card
  rw [scanSum (F:=fun i P => (P.map fun x => (f (i+x) : K n)).prod)]
  simp [scanRow,h,ZMod.card]

theorem scanBoth (l : List (ZMod n)) (F G : List (ZMod n) → K n) :
    scan l (fun p => F p+G p)=scan l F+scan l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons k l ih =>
    simp only [scanCons,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [ih (fun P => F (x::P)) (fun P => G (x::P)),mul_add]

theorem scanExt {l : List (ZMod n)} {F G : List (ZMod n) → K n}
    (h : ∀ P, P.length=l.length → F P=G P) : scan l F=scan l G := by
  induction l generalizing F G with
  | nil => exact h [] rfl
  | cons k l ih =>
    rw [scanCons,scanCons]
    apply sum_congr rfl
    intro x _
    exact congrArg _ (ih fun P hp => h (x::P) (by simp [hp]))

def Dir (r : ℕ) (f g : Word n) := ∀ l : List (ZMod n), l.length ≤ r → l.sum=0 → W f l=W g l
def Trace (f g : Word n) := ∀ l : List (ZMod n), l.length ≤ 7 → l.sum=0 →
    W f l + W (bar f) l = W g l + W (bar g) l

structure Data (f g : Word n) : Prop where
  dir : Dir 3 f g
  rev : Dir 3 f (bar g)
  tr : Trace f g
  bad : ∀ t, ¬∀ x, f x=g (x+t)
  opp : ∀ t, ¬∀ x, f x=bar g (x+t)

theorem extract (gate : Construction.Gate7to3 n) (hn : 0<n) (X Y : Fin n → Bool)
    (e : Construction.Same7 hn X Y) (bad : ¬ Construction.Cong hn X Y) :
    Data (raw (n:=n) (Construction.read hn X)) (raw (n:=n) (Construction.read hn Y)) := by
  have H := gate hn X Y e bad
  have px := Construction.readPer hn X
  have py := Construction.readPer hn Y
  have step (l : List (ZMod n)) (hl : l.length ≤ 3) (hz : l.sum=0) :
      W (raw (Construction.read hn X)) l=W (raw (Construction.read hn Y)) l ∧
      W (raw (Construction.read hn X)) l=W (bar (raw (Construction.read hn Y))) l := by
    have a (P : List (ZMod n)) (hp : P.length=l.length) := H (P.map ZMod.val) (by simpa [hp])
    have b (P : List (ZMod n)) (hp : P.length=l.length) :=
      congrArg (Nat.cast : ℕ → K n) ((a P hp).1.trans (a P hp).2.1)
    have c (P : List (ZMod n)) (hp : P.length=l.length) :=
      congrArg (Nat.cast : ℕ → K n) (((a P hp).1.trans (a P hp).2.1).trans (a P hp).2.2)
    simp only [met_card px,met_card py,met_card (Construction.flipP _ _),raw_bar py] at b c
    have u := scanExt (l:=l) b
    have v := scanExt (l:=l) c
    rw [scanEq _ hz,scanEq _ hz] at u v
    exact ⟨mul_left_cancel₀ n0 u,mul_left_cancel₀ n0 v⟩
  refine ⟨fun l a b => (step l a b).1,fun l a b => (step l a b).2,?_,?_,?_⟩
  · intro l hl hz
    have h (P : List (ZMod n)) (hp : P.length=l.length) :=
      congrArg (Nat.cast : ℕ → K n) (e (P.map ZMod.val) (by simpa [hp]))
    simp only [Construction.deck,Construction.D,Nat.cast_add,met_card px,met_card py,
      met_card (Construction.flipP _ _),raw_bar px,raw_bar py] at h
    have v := scanExt (l:=l) h
    rw [scanBoth,scanBoth,scanEq _ hz,scanEq _ hz,scanEq _ hz,scanEq _ hz,← mul_add,← mul_add] at v
    exact mul_left_cancel₀ n0 v
  · intro t h
    apply bad
    refine ⟨t.val,.inl fun i => ?_⟩
    rw [← raw_nat px i,← raw_nat py (i+t.val),Nat.cast_add,ZMod.natCast_zmod_val,h]
  · intro t h
    apply bad
    refine ⟨t.val,.inr fun i => ?_⟩
    rw [← raw_nat px i,← raw_nat (Construction.flipP _ _) (i+t.val),Nat.cast_add,ZMod.natCast_zmod_val,raw_bar py,h]

theorem norms {f g : Word n} (h : Dir 3 f g) (k : ZMod n) :
    ft f k * ft f (-k) = ft g k * ft g (-k) := by
  simpa [W] using h [k,-k] (by simp) (by simp)
theorem Wcons (f : Word n) (k : ZMod n) (l : List (ZMod n)) :
    W f (k::l)=ft f k*W f l := by simp only [W,List.map_cons,List.prod_cons]
theorem normProd {f g : Word n} (h : Dir 3 f g) (l : List (ZMod n)) :
    W f l * W (bar f) l=W g l * W (bar g) l := by
  induction l with
  | nil => simp [W]
  | cons k l ih =>
    rw [Wcons,Wcons,Wcons,Wcons,reflect,reflect]
    calc
      _ = (ft f k*ft f (-k))*E (-k)*(W f l*W (bar f) l) := by rw [mul_mul_mul_comm,← mul_assoc (ft f k) (ft f (-k))]
      _ = _ := by rw [norms h,ih,mul_assoc (ft g k) (ft g (-k)),mul_mul_mul_comm]

theorem roots {F : Type} [Field F] {x y z t : F} (a : x+y=z+t) (b : x*y=z*t) :
    x=z ∨ x=t := by
  have m : (x-z)*(x-t)=0 := by linear_combination x*a-b
  simpa [sub_eq_zero] using mul_eq_zero.mp m

theorem split {f g : Word n} (D : Data f g) {l : List (ZMod n)} (hl : l.length≤7) (hz : l.sum=0) :
    W f l = W g l ∨ W f l = W (bar g) l := by
  have a := D.tr l hl hz
  have b := normProd D.dir l
  exact roots a b

end FourierDeck
