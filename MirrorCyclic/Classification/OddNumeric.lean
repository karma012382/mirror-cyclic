import MirrorCyclic.Classification.Weight
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

open Construction (Factors OP)
variable {F : Factors}
theorem Canonical.oddTable (C : Canonical n F) (od : Odd n) (pos : PosOdd n) : F.positive := by
  obtain ⟨p,a,b,q,c,d,r,pp,pa,pb,pq,pc,pd,ab,cd,co,hr,eq⟩ := pos
  let S := p*a*b*(q*c*d)
  have dn : S ∣ n := by rw [eq];exact dvd_mul_left .. 
  have rn : r ∣ n := by rw [eq];exact dvd_mul_right ..
  have six : Construction.Six n := ⟨p,a,b,q,c,d,pp,pa,pb,pq,pc,pd,ab,cd,co,dn⟩
  have h4 := C.four (Construction.six_bounds six).1
  have h2 : F.s=0 := by
    rw [← C.dy,Nat.factorization_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp od;omega)]
  left
  refine ⟨h2,h4,?_⟩
  have sort := F.sort
  by_cases no : F.w=0
  swap
  · unfold Construction.Factors.capped Construction.Factors.weight;omega
  have sn : S≠0 := (Nat.pos_of_dvd_of_pos dn (NeZero.pos n)).ne'
  have total : mass7 F S=6 := by
    have tri {u v w : ℕ} (hu : OP u) (hv : OP v) (hw : OP w) (dn : u*v*w ∣ n) :
        mass7 F (u*v*w)=3 := by
      have t := (dvd_mul_right (u*v) w).trans dn
      rw [mass7Mul F (mul_ne_zero (FourierDeck.prime hu).ne_zero (FourierDeck.prime hv).ne_zero) (FourierDeck.prime hw).ne_zero,
        mass7Mul F (FourierDeck.prime hu).ne_zero (FourierDeck.prime hv).ne_zero,
        C.single no hu ((dvd_mul_right ..).trans t),C.single no hv ((dvd_mul_left ..).trans t),
        C.single no hw ((dvd_mul_left ..).trans dn)]
    unfold S at *
    rw [mass7Mul F (left_ne_zero_of_mul sn) (right_ne_zero_of_mul sn),
      tri pp pa pb ((dvd_mul_right ..).trans dn),tri pq pc pd ((dvd_mul_left ..).trans dn)]
  have lim (x : ℕ) (px : OP x) : S.factorization x≤2 := by
    by_contra! h
    have h := ((FourierDeck.prime px).pow_dvd_iff_le_factorization sn).mpr (show 3≤S.factorization x by omega)
    by_cases hx : x ∣ p*a*b
    · have u := (Nat.Coprime.coprime_dvd_left hx co).pow_left 3 |>.dvd_of_dvd_mul_right h
      rw [pow_succ,sq] at u
      exact Construction.cube px pp pa pb ab u
    have j := (FourierDeck.prime px).coprime_iff_not_dvd.mpr hx
    have u := (j.pow_left 3).dvd_of_dvd_mul_left h
    rw [pow_succ,sq] at u
    exact Construction.cube px pq pc pd cd u
  have le := (Nat.factorization_le_iff_dvd sn (NeZero.ne n)).mpr dn
  have bound : 6≤F.capped := by
    have ba : S.factorization F.a≤min F.i 2 := le_min ((le _).trans C.ha.le) (lim _ F.pa)
    have bb : S.factorization F.b≤min F.j 2 := le_min ((le _).trans C.hb.le) (lim _ F.pb)
    have bc : S.factorization F.c≤min F.k 2 := le_min ((le _).trans C.hc.le) (lim _ F.pc)
    have bd : S.factorization F.d≤min F.l 2 := le_min ((le _).trans C.hd.le) (lim _ F.pd)
    have be : S.factorization F.e≤min F.u 2 := le_min ((le _).trans C.he.le) (lim _ F.pe)
    have bf : S.factorization F.f≤min F.v 2 := le_min ((le _).trans C.hf.le) (lim _ F.pf)
    have bg : S.factorization F.g≤min F.w 2 := le_min ((le _).trans C.hg.le) (lim _ F.pg)
    unfold mass7 at total
    unfold Construction.Factors.capped;omega
  have n7 : mass7 F r+6=F.weight := by
    rw [← C.total,show n=r*S from eq,mass7Mul F (by omega) sn,total]
  obtain ⟨r1,rp⟩ := C.large no od hr rn
  refine ⟨bound,by omega,?_⟩
  by_cases s : 8≤F.weight ∨ F.i≤2
  · tauto
  have primeR := rp (by omega)
  have t := C.ha
  rw [show n=r*S from eq,Nat.factorization_mul (by omega) sn,add_apply] at t
  have := lim _ F.pa
  have d := ((FourierDeck.prime F.pa).dvd_iff_one_le_factorization primeR.ne_zero).mpr (by omega)
  have e := (Nat.prime_dvd_prime_iff_eq (FourierDeck.prime F.pa) primeR).mp d
  omega

end Classification
