import MirrorCyclic.Classification.Orbit
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n}
theorem spin (P : Pass f g 1) (pr : p.Prime) (p2 : p≠2)
    (k : ZMod n) (ik : i≤v p k) (nf : ∀ z, O z=2 → ¬Fan f g p i z) :
    ∃ s, OrbitPass f (slide g s) 2 k := by
  have sign : ∃ t, ∀ z u, O z ∣ 2 → Mark f g p i z u → u=E (z*t) := by
    have zero (u : K n) (m : Mark f g p i 0 u) : u=1 := by
      obtain ⟨l,hl,len,sum,prod⟩ := m.toRep
      have tri (a b c : ZMod n) (la : Live f a) (lb : Live f b) (lc : Live f c) (eq : a+b+c=0) :
          ratio f g a * ratio f g b * ratio f g c =1 := by
        rw [P.tri a b (-c) la lb (negLive lc) (by simp only [dropOne];exact eq_neg_of_add_eq_zero_left eq),
          mul_comm,P.norm.inv lc]
      rw [← prod]
      rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩
      · rfl
      · simp at sum;subst a
        have l0 := hl 0 (by simp)
        have t := P.tri 0 0 0 l0 l0 l0 (by simp)
        simpa [muls] using (mul_left_cancel₀ (P.norm.nz l0) (t.trans (mul_one _).symm))
      · simp at sum
        rw [eq_neg_of_add_eq_zero_right sum];simpa [muls] using P.norm.inv (hl a (by simp))
      · simpa [muls,mul_assoc] using tri a b c (hl a (by simp)) (hl b (by simp)) (hl c (by simp))
          (by simpa [add_assoc] using sum)
      simp at len;omega
    by_cases ex : ∃ z u, O z=2 ∧ Mark f g p i z u
    · obtain ⟨z,u,oz,M⟩ := ex
      have root : u^2=1 := by
        have nz : -z=z := neg_eq_of_add_eq_zero_left (by
          have t := (ord_dvd ..).mp (dvd_of_eq oz);simpa [mul_two] using t)
        obtain ⟨a,l,la,ia,hl,len,sum,eq⟩ := M
        have N : Mark f g p i z (ratio f g (-a)*muls f g (oppList l)) :=
          ⟨_,_,negLive la,by rw [vneg];exact ia,oppOk hl,by simpa [oppList] using len,
            by rw [oppSum,← neg_add,sum,nz],rfl⟩
        have e := fanEq (nf _ oz) (show Mark f g p i z u from ⟨a,l,la,ia,hl,len,sum,eq⟩) N
        rw [sq,show u*u=ratio f g a*muls f g l*(ratio f g (-a)*muls f g (oppList l)) by rw [eq,← e],mul_mul_mul_comm,P.norm.inv la,P.norm.oprod hl,mul_one]
      obtain ⟨t,ht⟩ := extendRoot (x:=z) (by rw [oz];exact root)
      refine ⟨t,fun w v d h => ?_⟩
      rcases halfUnique d oz with eq|eq
      · subst w;rw [zero_mul,E0];exact zero v h
      subst w;rw [ht];exact fanEq (nf _ oz) h M
    refine ⟨0,fun z u d m => ?_⟩
    rw [mul_zero,E0]
    have h := ((Nat.dvd_prime Nat.prime_two).mp d).resolve_right (fun h => ex ⟨_,_,h,m⟩)
    have eq : z=0 := by simpa using (ord_dvd ..).mp (dvd_of_eq h)
    subst z;exact zero u m
  obtain ⟨s,r⟩ := sign
  have same (a : ZMod n) (ok : O (dropF 2 a)=O (dropF 2 k)) : i≤v p a := by
    have t := congrArg (fun d : ℕ => d.factorization p) ok
    change v p (dropF 2 a)=v p (dropF 2 k) at t
    have cp : ¬p ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    rw [dropPure pr _ cp,dropPure pr _ cp] at t;omega
  refine ⟨s,slideNorm P.norm _,?_,?_⟩
  · intro x y lx ly o eq
    have z := r _ _ (drop0.mp (by rw [dropAdd,dropNeg,eq,add_neg_cancel])) (mark2 lx (negLive ly) (same _ o))
    have t := congrArg (· * ratio f g y) z
    rw [mul_assoc,mul_comm (ratio f g (-y)),P.norm.inv ly,mul_one] at t
    rw [slideRatio,slideRatio,t,mul_comm (E _),mul_assoc,← Eadd,show (x+ -y)*s+x* -s=y* -s by ring]
  intro x y z lx ly lz o eq
  have v := r _ _ (drop0.mp (by rw [dropAdd,dropAdd,dropNeg,eq,add_neg_cancel]))
    (mark3 lx ly (negLive lz) (same _ o))
  have w := congrArg (· * ratio f g z) v
  rw [mul_assoc (ratio f g x * ratio f g y),mul_comm (ratio f g (-z)),P.norm.inv lz,mul_one] at w
  rw [slideRatio,slideRatio,slideRatio,mul_mul_mul_comm,w,mul_comm (E _),mul_assoc,← Eadd,← Eadd,
    show (x+y+ -z)*s+(x* -s+y* -s)=z* -s by ring]

end Classification
