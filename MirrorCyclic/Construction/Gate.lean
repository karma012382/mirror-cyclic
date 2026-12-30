import MirrorCyclic.Construction.Budget
import MirrorCyclic.Construction.Pure
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {n p a b m : Nat}
def Directed3 (h : 0<n) (X Y : ZMod n → Bool) : Prop :=
  ∀ P : List Nat, P.length≤3 →
    met n (read h X) P = met n (flip n (read h X)) P ∧
    met n (flip n (read h X)) P = met n (read h Y) P ∧
    met n (read h Y) P = met n (flip n (read h Y)) P

def Same7 (h : 0<n) (X Y : ZMod n → Bool) :=
  ∀ P : List Nat, P.length≤7 → deck h X P=deck h Y P

def Gate7to3 (n : Nat) := ∀ (h : 0<n) (X Y : ZMod n → Bool),
  Same7 h X Y → ¬Cong h X Y → Directed3 h X Y

-- Divisor certificates for ω≥4, Ω≥7, and the capped sum t≥6.
def Four (n : Nat) := ∃ a b c d, OP a ∧ OP b ∧ OP c ∧ OP d ∧
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ a*b*c*d ∣ n
def Seven (n : Nat) := ∃ a b c d e f r, OP a ∧ OP b ∧ OP c ∧ OP d ∧ OP e ∧ OP f ∧ OP r ∧
    a*b*c*d*e*f*r ∣ n
def CappedSix (n : Nat) := ∃ a b c d e f, OP a ∧ OP b ∧ OP c ∧ OP d ∧ OP e ∧ OP f ∧
  a*b*c*(d*e*f) ∣ n ∧ ∀ x, OP x → ¬x*x*x ∣ a*b*c*(d*e*f)

theorem distinctOfCo (p : OP a) (h : Nat.Coprime a b) : a≠b := by
  intro e
  have := h.eq_one_of_dvd (e ▸ Nat.dvd_refl _)
  have := p.ge
  omega

theorem coprime_or_eq (p : OP a) (q : OP b) : Nat.Coprime a b ∨ a=b := by
  by_cases h : a=b
  · exact Or.inr h
  · exact Or.inl (p.disjoint q h)

theorem cube {g x : Nat} (v : OP x) (w : OP g) (y : OP a) (z : OP b) (ne : a≠b)
    (h : x*x*x ∣ g*a*b) : False := by
  have xp := v.ge
  have pos : 0<x := by omega
  have cut {u t : Nat} (pu : OP u) (s : x*x*x ∣ u*t) : x*x ∣ t := by
    rcases coprime_or_eq v pu with e|rfl
    · rw [←Nat.pow_two]
      exact (e.pow_left 2).dvd_of_dvd_mul_left
        (show x^2 ∣ u*t by rw [Nat.pow_two]; exact Nat.dvd_trans (Nat.dvd_mul_right _ _) s)
    · rw [Nat.mul_assoc] at s
      exact (Nat.mul_dvd_mul_iff_left pos).mp s
  rw [Nat.mul_assoc g] at h
  have j := cut w h
  have k {u t : Nat} (pu : OP u) (s : x*x ∣ u*t) : x ∣ t := by
    rcases coprime_or_eq v pu with e|rfl
    · exact e.dvd_of_dvd_mul_left (Nat.dvd_trans (Nat.dvd_mul_right _ _) s)
    · exact (Nat.mul_dvd_mul_iff_left pos).mp s
  have t := k y j
  rw [Nat.mul_comm a b] at j
  have r := k z j
  rcases z.prime x t with l|l <;> rcases y.prime x r with u|u <;> omega

theorem six_bounds (H : Six n) : Four n ∧ CappedSix n := by
  obtain ⟨p,a,b,q,c,d,pp,pa,pb,pq,pc,pd,ab,cd,co,v⟩ := H
  have com : Nat.Coprime (a*b) (c*d) := by
    rw [Nat.mul_assoc p,Nat.mul_assoc q] at co
    exact co.coprime_mul_left.coprime_mul_left_right
  constructor
  · refine ⟨a,b,c,d,pa,pb,pc,pd,ab,distinctOfCo pa com.coprime_mul_right.coprime_mul_right_right,
      distinctOfCo pa com.coprime_mul_right.coprime_mul_left_right,
      distinctOfCo pb com.coprime_mul_left.coprime_mul_right_right,
      distinctOfCo pb com.coprime_mul_left.coprime_mul_left_right,cd,?_⟩
    rw [Nat.mul_assoc (a*b)]
    rw [Nat.mul_assoc p,Nat.mul_assoc q] at v
    exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)) v
  refine ⟨p,a,b,q,c,d,pp,pa,pb,pq,pc,pd,v,?_⟩
  intro x px h
  have cubePower : x^3=x*x*x := by rw [Nat.pow_succ,Nat.pow_two]
  rw [←cubePower] at h
  by_cases hx : x ∣ p*a*b
  · have u := (Nat.Coprime.coprime_dvd_left hx co).pow_left 3 |>.dvd_of_dvd_mul_right h
    rw [cubePower] at u
    exact cube px pp pa pb ab u
  have j : Nat.Coprime x (p*a*b) := by
    apply Nat.gcd_eq_one_iff.mpr
    intro t tx td
    rcases px.prime t tx with t1|rfl
    · exact t1
    exact False.elim (hx td)
  have u := (j.pow_left 3).dvd_of_dvd_mul_left h
  rw [cubePower] at u
  exact cube px pq pc pd cd u

theorem tight (H : Six n) (odd : n%2=1) (small : ¬Seven n) :
    ∃ p a b q c d, OP p ∧ OP a ∧ OP b ∧ OP q ∧ OP c ∧ OP d ∧
      a≠b ∧ c≠d ∧ Nat.Coprime (p*a*b) (q*c*d) ∧ n=p*a*b*(q*c*d) := by
  obtain ⟨p,a,b,q,c,d,pp,pa,pb,pq,pc,pd,ab,cd,co,w,e⟩ := H
  refine ⟨p,a,b,q,c,d,pp,pa,pb,pq,pc,pd,ab,cd,co,?_⟩
  have od := oddFactor odd (show w ∣ n from ⟨_,e.trans (Nat.mul_comm ..)⟩)
  by_cases z : w=1
  · rw [e,z,Nat.mul_one]
  obtain ⟨r,pr,dr⟩ := divisorPrime od (by omega)
  apply False.elim
  apply small
  refine ⟨p,a,b,q,c,d,r,pp,pa,pb,pq,pc,pd,pr,?_⟩
  rw [e,show p*a*b*q*c*d=p*a*b*(q*c*d) by ac_rfl]
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) dr

-- Explicit geometric data left by a Fourier reduction, separated from the gate.
def Separate (_h : 0<n) (X : ZMod n → Bool) :=
  ∃ (U V I J : Type) (A : U → I → Nat) (B : V → J → Nat)
    (N : U → V → Nat) (index : U → V → I → J → ZMod n),
    (∀ u v i j, bit (X (index u v i j))+N u v=A u i+B v j) ∧
    (∃ u, ¬Constant (A u)) ∧ (∃ v, ¬Constant (B v))

theorem noSeparate {h : 0<n} {X : ZMod n → Bool} (s : Separate h X) : False := by
  obtain ⟨_,_,_,_,A,B,N,I,e,a,b⟩ := s
  exact crt_exclusion A B N (fun u v i j => X (I u v i j)) e a b

def Layers (p : Nat) :=
  ∃ s A B C D, s<p ∧ labelSet p s A ∧ labelSet p s B ∧ labelSet p s C ∧ labelSet p s D ∧
    disj A B ∧ disj A C ∧ disj A D ∧ disj B C ∧ disj B D ∧ disj C D

theorem noLayers (z : p=1 ∨ p=3 ∨ p=5) (g : Layers p) : False := by
  obtain ⟨s,A,B,C,D,h,a,b,c,d,ab,ac,ad,bc,bd,cd⟩ := g
  exact layer_limit z h a b c d ab ac ad bc bd cd

theorem odd_wall (gate : Gate7to3 n) (h : 0<n) (X Y : ZMod n → Bool)
    (e : Same7 h X Y) (bad : ¬Cong h X Y)
    (orders : Directed3 h X Y → ∃ a b c d p q i j, Orders n a b c d p q i j)
    (split : Directed3 h X Y → Six n → ¬Seven n → Separate h X) :
    Four n ∧ CappedSix n ∧ Seven n := by
  have eq := gate h X Y e bad
  obtain ⟨_,_,_,_,_,_,_,_,o⟩ := orders eq
  have six := private_budget o
  exact ⟨(six_bounds six).1,(six_bounds six).2,
    Classical.byContradiction fun k => noSeparate (split eq six k)⟩

end Construction
