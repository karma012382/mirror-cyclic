import MirrorCyclic.FourierDeck.Dyad
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2200
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FourierDeck
open Finset IsCyclotomicExtension DeckFiber Witness2880
variable {n : ℕ} [NeZero n]
attribute [local instance 2000] CyclotomicField.algebra

variable {M : ℕ} [NeZero M] {f g : Word n}
abbrev quotientMap (d : M ∣ n) := ZMod.castHom d (ZMod M)
def push (d : M ∣ n) (f : Word n) : Word M :=
  fun i => ∑ x, if quotientMap d x=i then f x else 0

theorem pushBar (d : M ∣ n) (g : Word n) : push d (bar g)=bar (push d g) := by
  funext i
  change (∑ x, if quotientMap d x=i then g (-1-x) else 0)=
    ∑ x, if quotientMap d x= -1-i then g x else 0
  rw [← Equiv.sum_comp (Equiv.subLeft (-1 : ZMod n)) (fun x => if quotientMap d x= -1-i then g x else 0)]
  simp only [Equiv.subLeft_apply,map_sub,map_neg,map_one,sub_right_inj]

def mass (f : Word n) (P : List (ZMod n)) := ∑ x, (P.map fun y => f (x+y)).prod
theorem massCast (f : Word n) (P : List (ZMod n)) : (mass f P : K n)=card f P := by
  simp [mass,card,List.map_map,Function.comp_def]

def Identical (f g : Word n) := ∀ P : List (ZMod n), P.length≤7 →
  mass f P + mass (bar f) P = mass g P + mass (bar g) P

theorem Identical.weight (e : Identical f g) : Weighted7 f g := by
  intro P hp
  simpa only [Nat.cast_add,massCast] using congrArg (Nat.cast : ℕ → K n) (e P hp)

theorem identical (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) :
    Identical (raw (n:=n) (Construction.read hn X)) (raw (Construction.read hn Y)) := by
  intro P hp
  have px := Construction.readPer hn X
  have py := Construction.readPer hn Y
  have h := congrArg (Nat.cast : ℕ → K n) (e (P.map ZMod.val) (by simpa))
  apply Nat.cast_injective (R:=K n)
  simp only [Nat.cast_add,massCast]
  simpa only [Construction.deck,Construction.D,Nat.cast_add,met_card px,met_card py,met_card (Construction.flipP _ _),
    raw_bar px,raw_bar py] using h

def expand (d : M ∣ n) (P : List (ZMod M)) : (List (ZMod n) → ℕ) → ℕ :=
  P.foldr (fun k rest F => ∑ x, if quotientMap d x=k then rest (fun p => F (x::p)) else 0) (fun F => F [])

theorem expandCong (d : M ∣ n) (P : List (ZMod M)) (F G : List (ZMod n) → ℕ)
    (e : ∀ p, p.length=P.length → F p=G p) : expand d P F=expand d P G := by
  induction P generalizing F G with
  | nil => exact e [] rfl
  | cons k l ih =>
    apply sum_congr rfl
    intro x _
    split
    · exact ih (fun p => F (x::p)) (fun p => G (x::p)) fun p h => e _ (by simp [h])
    rfl

theorem expandSum {ι : Type} [Fintype ι] (d : M ∣ n) (P : List (ZMod M)) (F : ι → List (ZMod n) → ℕ) :
    expand d P (fun p => ∑ i, F i p) = ∑ i, expand d P (F i) := by
  induction P generalizing F with
  | nil => rfl
  | cons k l ih =>
    simp only [expand,List.foldr_cons] at ih ⊢
    conv => rhs;rw [sum_comm]
    apply sum_congr rfl
    intro x _
    split
    · exact ih (fun i p => F i (x::p))
    simp

theorem expandRow (d : M ∣ n) (P : List (ZMod M)) (f : Word n) (i : ZMod n) (a : ℕ) :
    expand d P (fun p => a * (p.map fun x => f (i+x)).prod) =
    a * (P.map fun x => push d f (quotientMap d i+x)).prod := by
  induction P generalizing a with
  | nil => rfl
  | cons k l ih =>
    simp only [expand,List.foldr_cons,List.map_cons,List.prod_cons,← mul_assoc] at ih ⊢
    unfold push
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun y => if quotientMap d y=quotientMap d i+k then f y else 0),
      mul_sum,sum_mul]
    apply sum_congr rfl
    intro x _
    simp only [Equiv.coe_addLeft,map_add,add_right_inj]
    split
    · exact ih _
    simp


theorem expandAdd (d : M ∣ n) (P : List (ZMod M)) (F G : List (ZMod n) → ℕ) :
    expand d P (fun p => F p + G p) = expand d P F + expand d P G := by
  induction P generalizing F G with
  | nil => rfl
  | cons k l ih =>
    simp only [expand,List.foldr_cons,← sum_add_distrib] at ih ⊢
    apply sum_congr rfl
    intro x _
    split
    · exact ih (fun p => F (x::p)) (fun p => G (x::p))
    simp

theorem countFibers (d : M ∣ n) (F : ZMod M → ℕ) :
    M * ∑ i, F (quotientMap d i) = n * ∑ j, F j := by
  have e (j : ZMod M) : (∑ i, F (quotientMap d i + j))=∑ i, F (quotientMap d i) := by
    simpa only [Equiv.coe_addRight,map_add,map_natCast,ZMod.natCast_zmod_val]
      using Equiv.sum_comp (Equiv.addRight (j.val : ZMod n)) (fun i => F (quotientMap d i))
  have r (i : ZMod n) : (∑ j, F (quotientMap d i + j))=∑ j, F j :=
    Equiv.sum_comp (Equiv.addLeft (quotientMap d i)) F
  have s := sum_comm (s:=univ) (t:=univ) (f:=fun i j => F (quotientMap d i+j))
  simpa only [r,e,sum_const,card_univ,ZMod.card,smul_eq_mul] using s.symm

theorem expandMass (d : M ∣ n) (P : List (ZMod M)) (f : Word n) :
    M * expand d P (mass f) = n * mass (push d f) P := by
  unfold mass
  rw [expandSum d P (fun i p => (p.map fun x => f (i+x)).prod)]
  have z (i : ZMod n) := expandRow d P f i 1
  simp only [one_mul] at z
  simp_rw [z]
  exact countFibers d (fun i => (P.map fun x => push d f (i+x)).prod)

theorem Identical.project (v : Identical f g) (d : M ∣ n) : Identical (push d f) (push d g) := by
  intro P hp
  have e := expandCong d P (fun p => mass f p+mass (bar f) p) (fun p => mass g p+mass (bar g) p)
    (fun p h => v _ (by omega))
  rw [expandAdd,expandAdd] at e
  have l := congrArg (M * ·) e
  simp only [mul_add,expandMass,pushBar] at l
  rw [← mul_add,← mul_add] at l
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos n) l

end FourierDeck
