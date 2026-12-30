import MirrorCyclic.Classification.MoveLayer
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w : ZMod n} {r : ℕ} {V : K n}
theorem spinSign (P : Pass f g (2^b)) (pr : p.Prime) (p2 : p≠2)
    (nf : ∀ z, O z=2^(b+1) → ¬Fan f g p i z) :
    ∃ t, ∀ z u, O z ∣ 2^(b+1) → Mark f g p i z u → u=E (z*t) := by
  have split (z : ZMod n) (d : O z ∣ 2^(b+1)) :
      dropF (2^b) z=0 ∨ O z=2^(b+1) ∧ O (dropF (2^b) z)=2 ∧ b<v 2 z := by
    obtain ⟨ax,vz⟩ := (va Nat.prime_two).mp d
    by_cases lo : v 2 z≤b
    · exact .inl (drop0.mpr ((va Nat.prime_two).mpr ⟨ax,lo⟩))
    have A : axis 2 (dropF (2^b) z) := fun s pr ne => by rw [dropPow Nat.prime_two _ ne,ax _ pr ne]
    exact .inr ⟨pureOrd Nat.prime_two ax (by omega),by
      simpa using pureOrd Nat.prime_two A (show v 2 (dropF (2^b) z)=1 by rw [dropSelf Nat.prime_two];omega),by omega⟩
  have sign : ∃ t, ∀ z u, O z ∣ 2^(b+1) → Mark f g p i z u → u=E (z*t) := by
    by_cases ex : ∃ z u, O z=2^(b+1) ∧ Mark f g p i z u
    · obtain ⟨z,u,oz,M⟩ := ex
      have top : v 2 z=b+1 := (((va Nat.prime_two).mp (dvd_of_eq oz)).2).antisymm
        ((vd Nat.prime_two).mp (dvd_of_eq oz.symm))
      obtain ⟨_,short,hi⟩ := (split z (dvd_of_eq oz)).resolve_left (by
        intro e;have := ((va Nat.prime_two).mp (drop0.mp e)).2;omega)
      have root : u^2=1 := by
        have nz : dropF (2^b) (-z)=dropF (2^b) z := by
          rw [dropNeg];apply neg_eq_of_add_eq_zero_left
          have t := (ord_dvd ..).mp (dvd_of_eq short);simpa [mul_two] using t
        obtain ⟨a,l,la,ia,hl,len,sum,eq⟩ := M
        have N : Mark f g p i (-z) (ratio f g (-a)*muls f g (oppList l)) :=
          ⟨_,_,negLive la,by rw [vneg];exact ia,oppOk hl,by simpa [oppList] using len,
            by rw [oppSum,← neg_add,sum],rfl⟩
        have e := fanEq (nf _ oz) (show Mark f g p i z u from ⟨a,l,la,ia,hl,len,sum,eq⟩)
          (N.topShift P pr p2 (by rw [vneg];omega) nz)
        rw [sq,show u*u=ratio f g a*muls f g l*(ratio f g (-a)*muls f g (oppList l)) by rw [eq,← e],mul_mul_mul_comm,P.norm.inv la,P.norm.oprod hl,mul_one]
      obtain ⟨t,ht⟩ := extendRoot (x:=dropF (2^b) z) (by rw [short];exact root)
      refine ⟨(↑(2^b:ℕ):ZMod n)*t,fun w v d h => ?_⟩
      rw [show w*((↑(2^b:ℕ):ZMod n)*t)=dropF (2^b) w*t by unfold dropF;ring]
      rcases split w d with e|⟨ow,sw,hw⟩
      · rw [e,zero_mul,E0];exact P.nullMark h e
      have same := (halfUnique (dvd_of_eq sw) short).resolve_left (by intro e;rw [e] at sw;simp [O] at sw)
      rw [same,ht];exact fanEq (nf _ oz) (h.topShift P pr p2 hw same) M
    refine ⟨0,fun z u d m => ?_⟩
    rw [mul_zero,E0]
    exact P.nullMark m ((split z d).resolve_right fun h => ex ⟨_,_,h.1,m⟩)
  exact sign

theorem spinLevel (P : Pass f g (2^b)) (pr : p.Prime) (p2 : p≠2)
    (k : ZMod n) (ik : i≤v p k) (nf : ∀ z, O z=2^(b+1) → ¬Fan f g p i z) :
    ∃ s, OrbitPass f (slide g s) (2^(b+1)) k := by
  obtain ⟨s,r⟩ := spinSign P pr p2 nf
  have same (a : ZMod n) (ok : O (dropF (2^(b+1)) a)=O (dropF (2^(b+1)) k)) : i≤v p a := by
    have t := congrArg (fun d : ℕ => d.factorization p) ok
    change v p (dropF (2^(b+1)) a)=v p (dropF (2^(b+1)) k) at t
    rw [dropPow Nat.prime_two _ p2,dropPow Nat.prime_two _ p2] at t;omega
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
