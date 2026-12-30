import MirrorCyclic.Witness121275.Phase
import MirrorCyclic.AnchoredDeck.Deck
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {n m a b g : Nat}
def Per (n : Nat) (f : Nat → Nat) := ∀ x, f (x%n) = f x

theorem extmod {f : Nat → Nat} (p : Per n f) {x y : Nat} (h : x%n=y%n) : f x=f y := by
  rw [←p x,h,p]

theorem zeroSum {f : Nat → Nat} (h : ∀ i, i<n → f i = 0) : tot n f = 0 :=
  (totEq h).trans (nullTot n)

theorem oneSum (n : Nat) : tot n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tot,ih,Nat.add_comm]

theorem sumLe {f g : Nat → Nat} (h : ∀ i, i<n → f i ≤ g i) : tot n f ≤ tot n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tot,tot]
    exact Nat.add_le_add (h n (by omega)) (ih fun i hi => h i (by omega))

theorem sumEqPt {f g : Nat → Nat} (h : ∀ i, i<n → f i ≤ g i) (e : tot n f = tot n g)
    (i : Nat) (hi : i<n) : f i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have l := h n (by omega)
    have k := fun i (hi : i<n) => h i (by omega)
    have j := sumLe k
    rw [tot,tot] at e
    by_cases eq : i=n
    · subst i; omega
    · exact ih k (by omega) (by omega)

theorem perm {τ : Nat → Nat} (bd : ∀ i, i<n → τ i < n)
    (inj : ∀ i j, i<n → j<n → τ i = τ j → i=j) :
    (∀ j, j<n → ∃ i, i<n ∧ τ i=j) ∧
    ∀ f, tot n (fun i => f (τ i)) = tot n f := by
  let w := fun (i j : Nat) => if τ i=j then 1 else 0
  have col (j : Nat) : (∃ i, i<n ∧ τ i=j) ∧ tot n (fun i => w i j) = 1 ∨
      tot n (fun i => w i j) = 0 := by
    by_cases h : ∃ i, i<n ∧ τ i=j
    · refine Or.inl ⟨h,?_⟩
      obtain ⟨i,hi,rfl⟩ := h
      rw [pickTot hi (fun x hx ne => ite_eq_right (fun e => ne (inj x i hx hi e)))]
      exact ite_eq_left rfl
    · exact Or.inr (zeroSum fun i hi => ite_eq_right fun e => h ⟨i,hi,e⟩)
  have eq : tot n (fun j => tot n (fun i => w i j)) = tot n (fun _ => 1) := by
    rw [←switchTot n n w]
    apply totEq
    intro i hi
    rw [pickTot (bd i hi) (fun j _ ne => ite_eq_right (Ne.symm ne))]
    exact ite_eq_left rfl
  have onto (j : Nat) (hj : j<n) : ∃ i, i<n ∧ τ i=j := by
    have z := sumEqPt (fun x _ => by have := col x; omega) eq j hj
    exact (Or.resolve_right (col j) (by omega)).1
  refine ⟨onto,?_⟩
  intro f
  let v := fun i j => if τ i=j then f j else 0
  have r : tot n (fun i => f (τ i)) = tot n (fun i => tot n (v i)) := by
    apply totEq
    intro i hi
    rw [pickTot (bd i hi) (fun j _ ne => ite_eq_right (Ne.symm ne))]
    exact (ite_eq_left rfl).symm
  rw [r,switchTot]
  apply totEq
  intro j hj
  obtain ⟨i,hi,rfl⟩ := onto j hj
  rw [pickTot hi (fun x hx ne => ite_eq_right (fun e => ne (inj x i hx hi e)))]
  exact ite_eq_left rfl

theorem subdvd {x y : Nat} (e : x%n=y%n) : n ∣ x-y := by
  rw [←Nat.mod_add_div x n,←Nat.mod_add_div y n,e,Nat.add_sub_add_left]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem aff (hn : 0<n) (c : Nat.Coprime n a) (t : Nat) :
    (∀ j, j<n → ∃ i, i<n ∧ (t+a*i)%n=j) ∧
    ∀ f, tot n (fun i => f ((t+a*i)%n)) = tot n f :=
  perm (n:=n) (τ:=fun i => (t+a*i)%n) (fun _ _ => Nat.mod_lt _ hn) (by
    intro i j hi hj e
    have le (x y : Nat) (hx : x<n) (w : (t+a*x)%n=(t+a*y)%n) : x ≤ y := by
      have h := subdvd w
      rw [Nat.add_sub_add_left,←Nat.mul_sub] at h
      have d := c.dvd_of_dvd_mul_left h
      by_cases l : x ≤ y
      · exact l
      · have := Nat.le_of_dvd (by omega : 0<x-y) d
        omega
    exact Nat.le_antisymm (le i j hi e) (le j i hj e.symm))

theorem rotate {f : Nat → Nat} (hn : 0<n) (p : Per n f) (t : Nat) :
    tot n (fun i => f (i+t)) = tot n f := by
  rw [← (aff hn (Nat.coprime_one_right n) t).2 f]
  apply totEq
  intro i _
  rw [p,Nat.one_mul,Nat.add_comm]

theorem divsum (ha : 0<a) (b : Nat) (f : Nat → Nat) :
    tot (a*b) f = tot a fun i => tot b fun j => f (i+a*j) := by
  have band (i j : Nat) (hi : i<a) (hj : j<b) : i+a*j < a*b := by
    have h := Nat.mul_le_mul_left a hj
    rw [Nat.mul_succ] at h
    omega
  let w := fun x i j => if i+a*j=x then f x else 0
  have row (x : Nat) (hx : x<a*b) : tot a (fun i => tot b (w x i)) = f x := by
    have hx' := Nat.div_lt_iff_lt_mul ha |>.mpr (show x<b*a by rw [Nat.mul_comm]; exact hx)
    have u (i j : Nat) (hi : i<a) (e : i+a*j=x) : i=x%a ∧ j=x/a := by
      subst x
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt hi,Nat.zero_add]
      exact ⟨rfl,rfl⟩
    rw [pickTot (Nat.mod_lt x ha) (fun i hi ne =>
      zeroSum (fun j _ => ite_eq_right fun e => ne (u i j hi e).1))]
    rw [pickTot hx' (fun j _ ne => ite_eq_right fun e => ne (u _ j (Nat.mod_lt x ha) e).2)]
    exact ite_eq_left (Nat.mod_add_div x a)
  refine Eq.trans (totEq fun x hx => (row x hx).symm) ?_
  rw [switchTot]
  apply totEq
  intro i hi
  rw [switchTot]
  apply totEq
  intro j hj
  rw [pickTot (band i j hi hj) (fun _ _ ne => ite_eq_right (Ne.symm ne))]
  exact ite_eq_left rfl

theorem crt (ha : 0<a) (hb : 0<b) (c : Nat.Coprime a b) (F : Nat → Nat → Nat) :
    tot (a*b) (fun x => F (x%a) (x%b)) = tot a fun i => tot b fun j => F i j := by
  rw [divsum ha]
  apply totEq
  intro i hi
  rw [←(aff hb c.symm i).2 (F i)]
  apply totEq
  intro j _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem crtExists (_ha : 0<a) (hb : 0<b) (c : Nat.Coprime a b) (x y : Nat) :
    ∃ t, t%a=x%a ∧ t%b=y%b := by
  obtain ⟨j,_,e⟩ := (aff hb c.symm x).1 _ (Nat.mod_lt y hb)
  exact ⟨x+a*j, Nat.add_mul_mod_self_left .., e⟩

end Construction
