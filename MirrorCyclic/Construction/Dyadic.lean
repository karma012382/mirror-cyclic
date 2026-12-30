import MirrorCyclic.Construction.Gate
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {i j M s r g a b u v p : Nat}

-- i,j count powers of two in the layer count and in the even core.
structure Allocation (i j M s r g a b : Nat) : Prop where
  layer : 4≤2^i*s
  even : 12≤2^j*r
  hj : 1≤j
  so : s%2=1
  ro : r%2=1
  pg : OP g
  pa : OP a
  pb : OP b
  ab : a≠b
  co : Nat.Coprime (g*a*b) r
  mul : M=g*a*b*s*r

theorem smallTwo (h : i≤1) : 2^i≤2 := by
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;> decide
theorem smallEight (h : i≤3) : 2^i≤8 := by
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl|rfl <;> decide

variable (A : Allocation i j M s r g a b)
include A
theorem extraS (hi : i≤1) : 1<s := by
  have := A.layer; have := Nat.mul_le_mul_right s (smallTwo hi); omega
theorem extraR (hj : j≤3) : 1<r := by
  have := A.even; have := Nat.mul_le_mul_right r (smallEight hj); omega
theorem extra4 (h : i+j≤5) : 1<s ∨ 1<r := by
  by_cases w : i≤1
  · exact .inl (extraS A w)
  · exact .inr (extraR A (by omega))

def AtLeast3 (M : Nat) := ∃ a b c, OP a ∧ OP b ∧ OP c ∧ a≠b ∧ a≠c ∧ b≠c ∧ a*b*c ∣ M
def Weight4 (M : Nat) := ∃ g a b c, OP g ∧ OP a ∧ OP b ∧ OP c ∧ g*a*b*c ∣ M
def Weight5 (M : Nat) := ∃ g a b c d, OP g ∧ OP a ∧ OP b ∧ OP c ∧ OP d ∧ g*a*b*c*d ∣ M

theorem d3 (h : i+j≤3) : AtLeast3 M := by
  obtain ⟨p,pp,hp⟩ := divisorPrime A.ro (extraR A (by omega))
  have ab := (Nat.Coprime.coprime_dvd_right hp A.co)
  refine ⟨a,b,p,A.pa,A.pb,pp,A.ab,distinctOfCo A.pa ab.coprime_mul_right.coprime_mul_left,
    distinctOfCo A.pb ab.coprime_mul_left,?_⟩
  rw [A.mul,Nat.mul_assoc g a]
  exact Nat.mul_dvd_mul (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)) hp

theorem w4 (h : i+j≤5) : Weight4 M := by
  rcases extra4 A h with hs|hr
  · obtain ⟨c,v,d⟩ := divisorPrime A.so hs
    refine ⟨g,a,b,c,A.pg,A.pa,A.pb,v,?_⟩
    rw [A.mul]
    exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl _) d) (Nat.dvd_mul_right _ _)
  · obtain ⟨c,v,d⟩ := divisorPrime A.ro hr
    refine ⟨g,a,b,c,A.pg,A.pa,A.pb,v,?_⟩
    rw [A.mul]
    exact Nat.mul_dvd_mul (Nat.dvd_mul_right _ _) d

theorem w5 (h : i+j≤2) : Weight5 M := by
  have := A.hj
  obtain ⟨c,v,d⟩ := divisorPrime A.so (extraS A (by omega))
  obtain ⟨e,w,f⟩ := divisorPrime A.ro (extraR A (by omega))
  refine ⟨g,a,b,c,e,A.pg,A.pa,A.pb,v,w,?_⟩
  rw [A.mul]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.dvd_refl _) d) f

omit A in
theorem op3 : OP 3 := by
  refine ⟨by decide,by decide,?_⟩
  intro t ht
  have h := Nat.le_of_dvd (by decide : 0<3) ht
  have z := oddFactor (by decide : 3%2=1) ht
  omega

omit A in
theorem op5 : OP 5 := by
  refine ⟨by decide,by decide,?_⟩
  intro t ht
  have h := Nat.le_of_dvd (by decide : 0<5) ht
  have z := oddFactor (by decide : 5%2=1) ht
  by_cases u : t=3
  · subst t; exact False.elim ((by decide : ¬3 ∣ 5) ht)
  omega

omit A in
theorem primeAvoid {x y : Nat} (u : OP x) (e : ¬x ∣ y) : Nat.Coprime x y := by
  apply Nat.gcd_eq_one_iff.mpr
  intro k hx hy
  rcases u.prime k hx with z|z
  · exact z
  · exact False.elim (e (z ▸ hy))

omit A in
theorem primeSplit {x y z : Nat} (p : OP x) (h : x ∣ y*z) : x ∣ y ∨ x ∣ z := by
  by_cases v : x ∣ y
  · exact .inl v
  · exact .inr ((primeAvoid p v).dvd_of_dvd_mul_left h)

omit A in
theorem identify {x y : Nat} (p : OP x) (q : OP y) (e : x ∣ y) : x=y :=
  (q.prime _ e).resolve_left (by have := p.ge; omega)

omit A in
theorem dividesPower {x y t : Nat} (p : OP x) (q : OP y) (d : x ∣ y^t) : x=y := by
  by_cases w : x=y
  · exact w
  have := ((p.disjoint q w).pow_right t).eq_one_of_dvd d
  have := p.ge
  omega

theorem coreDiv : g*a*b ∣ M := by
  rw [A.mul]
  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem exE (q : OP p) (e : Nat) (hr : 5<r) (eq : M=15*p^e) : False := by
  have large := Nat.mul_le_mul (Nat.mul_le_mul A.pg.ge A.pa.ge) A.pb.ge
  have hd := coreDiv A
  rw [eq] at hd
  by_cases vh : p ∣ r
  · have co := Nat.Coprime.coprime_dvd_right vh A.co
    have z := (co.pow_right e).dvd_of_dvd_mul_right hd
    have := Nat.le_of_dvd (by decide : 0<15) z
    omega
  have rd : r ∣ 15*p^e := by rw [←eq,A.mul]; exact Nat.dvd_mul_left _ _
  have rd' := ((primeAvoid q vh).symm.pow_right e).dvd_of_dvd_mul_right rd
  have u := Nat.le_of_dvd (by decide : 0<15) rd'
  have odds := A.ro
  have rr : r=15 := by
    rcases (by omega : r=7 ∨ r=9 ∨ r=11 ∨ r=13 ∨ r=15) with rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | exact False.elim ((by decide : ¬_ ∣ 15) rd')
  have z := A.co
  rw [rr] at z
  have only {x : Nat} (px : OP x) (co : Nat.Coprime x 15) (d : x ∣ g*a*b) : x=p :=
    dividesPower px q (co.dvd_of_dvd_mul_left (Nat.dvd_trans d hd))
  exact A.ab ((only A.pa z.coprime_mul_right.coprime_mul_left
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))).trans
    (only A.pb z.coprime_mul_left (Nat.dvd_mul_left _ _)).symm)

theorem exE1 (q : OP p) (e : Nat) (h : i+j=1) : M≠15*p^e := by
  have v := A.hj; have := A.even
  exact fun eq => exE A q e (by have := Nat.mul_le_mul_right r (smallTwo (by omega : j≤1)); omega) eq


omit A in
theorem no5 {a b c d e x y z t : Nat}
    (a1 : OP a) (b1 : OP b) (c1 : OP c) (d1 : OP d) (e1 : OP e)
    (x1 : OP x) (y1 : OP y) (z1 : OP z) (t1 : OP t)
    (w : a*b*c*d*e ∣ x*y*z*t) : False := by
  have trim {p u x y z t : Nat} (hp : OP p) (hx : OP x) (hy : OP y) (hz : OP z) (ht : OP t)
      (h : p*u ∣ x*y*z*t) : ∃ m n l, OP m ∧ OP n ∧ OP l ∧ u ∣ m*n*l := by
    have pp : 0<p := by have := hp.ge; omega
    have step := Nat.dvd_trans (Nat.dvd_mul_right _ _) h
    rcases primeSplit hp step with r|r
    · rcases primeSplit hp r with s|s
      · rcases primeSplit hp s with f|f
        · rw [←identify hp hx f,show p*y*z*t=p*(y*z*t) by ac_rfl] at h
          exact ⟨y,z,t,hy,hz,ht,(Nat.mul_dvd_mul_iff_left pp).mp h⟩
        rw [←identify hp hy f,show x*p*z*t=p*(x*z*t) by ac_rfl] at h
        exact ⟨x,z,t,hx,hz,ht,(Nat.mul_dvd_mul_iff_left pp).mp h⟩
      rw [←identify hp hz s,show x*y*p*t=p*(x*y*t) by ac_rfl] at h
      exact ⟨x,y,t,hx,hy,ht,(Nat.mul_dvd_mul_iff_left pp).mp h⟩
    rw [←identify hp ht r,Nat.mul_comm (x*y*z)] at h
    exact ⟨x,y,z,hx,hy,hz,(Nat.mul_dvd_mul_iff_left pp).mp h⟩
  rw [Nat.mul_comm _ e] at w
  obtain ⟨m,n,l,hm,hn,hl,dv⟩ := trim e1 x1 y1 z1 t1 w
  have rule {u v p : Nat} (pp : OP p) (dp : p*u ∣ p*v) : u ∣ v :=
    (Nat.mul_dvd_mul_iff_left (by have := pp.ge; omega : 0<p)).mp dp
  have three {m n : Nat} (hm : OP m) (hn : OP n) (h : a*b*c ∣ m*n) : False := by
    have two {l : Nat} (hl : OP l) (w : a*b ∣ l) : False := by
      have e := identify a1 hl (Nat.dvd_trans (Nat.dvd_mul_right _ _) w)
      rw [←e] at w
      have z := Nat.le_of_dvd (by have := a1.ge; omega : 0<a) w
      have := Nat.mul_le_mul_left a b1.ge
      have := a1.ge
      omega
    rcases primeSplit c1 (Nat.dvd_trans (Nat.dvd_mul_left _ _) h) with s|s
    · rw [Nat.mul_comm _ c,←identify c1 hm s] at h
      exact two hn (rule c1 h)
    rw [Nat.mul_comm _ c,←identify c1 hn s,Nat.mul_comm m] at h
    exact two hm (rule c1 h)
  rcases primeSplit d1 (Nat.dvd_trans (Nat.dvd_mul_left _ _) dv) with s|s
  · rcases primeSplit d1 s with j|j
    · rw [Nat.mul_comm _ d,←identify d1 hm j,Nat.mul_assoc d] at dv
      exact three hn hl (rule d1 dv)
    rw [Nat.mul_comm _ d,←identify d1 hn j,Nat.mul_comm m,Nat.mul_assoc d] at dv
    exact three hm hl (rule d1 dv)
  rw [Nat.mul_comm _ d,←identify d1 hl s,Nat.mul_comm (m*n)] at dv
  exact three hm hn (rule d1 dv)

theorem ex15 (q : OP p) (h : i+j=3) : M≠15*p^2 := by
  intro eq
  by_cases z : j=1
  · have := A.even; rw [z,Nat.pow_one] at this
    exact exE A q 2 (by omega) eq
  have hj := A.hj
  obtain ⟨x,hx,dx⟩ := divisorPrime A.so (extraS A (by omega))
  obtain ⟨y,hy,dy⟩ := divisorPrime A.ro (extraR A (by omega))
  apply no5 A.pg A.pa A.pb hx hy op3 op5 q q
  rw [show 3*5*p*p=15*p^2 by rw [Nat.pow_two,←Nat.mul_assoc],←eq,A.mul]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.dvd_refl _) dx) dy

omit A in
theorem triple3 {q t : Nat} (qt : OP q) (h : q ∣ 27*t) (neq : q≠3) : q ∣ t :=
  ((qt.disjoint op3 neq).pow_right 3).dvd_of_dvd_mul_left h

theorem ex27 (q : OP p) (h : i+j=4) : M≠27*p := by
  intro eq
  have core : a*b ∣ M := Nat.dvd_trans (by rw [Nat.mul_assoc]; exact Nat.dvd_mul_left _ _) (coreDiv A)
  rw [eq] at core
  have aa := Nat.dvd_trans (Nat.dvd_mul_right _ _) core
  have bb := Nat.dvd_trans (Nat.dvd_mul_left _ _) core
  have av := A.ab
  have z : a*b=3*p := by
    by_cases na : a=3
    · have e := identify A.pb q (triple3 A.pb bb (by omega))
      rw [na,e]
    have e := identify A.pa q (triple3 A.pa aa na)
    have t : b=3 := by
      by_cases y : b=3
      · exact y
      have := identify A.pb q (triple3 A.pb bb y)
      omega
    rw [t,e,Nat.mul_comm]
  have y := eq.symm.trans A.mul
  rw [Nat.mul_assoc g,z,show g*(3*p)*s*r=(3*p)*(g*s*r) by ac_rfl,
    show 27*p=3*p*9 by omega] at y
  have e := Nat.eq_of_mul_eq_mul_left (show 0<3*p by have := q.ge; omega) y
  have sv := A.so; have rv := A.ro; have gv := A.pg.ge
  have rr : r=1 := by
    by_cases r1 : r=1
    · exact r1
    have x := A.co
    rw [Nat.mul_assoc g,z] at x
    have cr := x.coprime_mul_left.coprime_mul_right
    have d : r ∣ 9 := ⟨g*s,by rw [e,Nat.mul_comm]⟩
    have := (cr.symm.pow_right 2).eq_one_of_dvd d
    omega
  rw [rr,Nat.mul_one] at e
  have ej := A.even
  rw [rr,Nat.mul_one] at ej
  have j4 : 4≤j := by
    by_cases v : j≤3
    · have := smallEight v; omega
    omega
  have l := A.layer
  rw [show i=0 by omega,Nat.pow_zero,Nat.one_mul] at l
  have := Nat.mul_le_mul gv l
  omega

theorem exF (pu : OP u) (pv : OP v) (h : i+j=1) : M≠27*u*v := by
  intro eq
  have one := A.hj
  have S := A.layer; have R := A.even
  rw [show i=0 by omega,Nat.pow_zero,Nat.one_mul] at S
  rw [show j=1 by omega,Nat.pow_one] at R
  have G := A.pg.ge
  have gr := Nat.mul_le_mul G S
  have e := A.mul.symm.trans eq
  rw [Nat.mul_assoc g,Nat.mul_assoc 27] at e
  have div : a*b ∣ 27*(u*v) := by
    rw [←e]
    exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)
  have cr (z : 3 ∣ a*b) : r ∣ u*v := by
    have z' : 3 ∣ g*a*b := by rw [Nat.mul_assoc]; exact Nat.dvd_mul_left_of_dvd z _
    have t := (Nat.Coprime.coprime_dvd_left z' A.co).symm.pow_right 3
    apply t.dvd_of_dvd_mul_left
    change r ∣ 27*(u*v)
    rw [←e]
    exact Nat.dvd_mul_left _ _
  have close (z : 3 ∣ a*b) (x : Nat) (px : OP x) (d : x ∣ a*b) (ne : x≠3)
      (e' : a*b=3*x) : False := by
    have t := triple3 px (Nat.dvd_trans d div) ne
    have cx : Nat.Coprime x r := Nat.Coprime.coprime_dvd_left
      (by rw [Nat.mul_assoc]; exact Nat.dvd_mul_left_of_dvd d _) A.co
    have k := cx.mul_dvd_of_dvd_of_dvd t (cr z)
    have r1 : 1<r := by omega
    have xr : x*r=u*v := by
      rcases primeSplit px t with l|l
      · have eu := identify px pu l
        rw [←eu] at k ⊢
        have y := (Nat.mul_dvd_mul_iff_left (show 0<x by have := px.ge; omega)).mp k
        rw [(pv.prime r y).resolve_left (by omega)]
      · have ev := identify px pv l
        rw [←ev,Nat.mul_comm u] at k ⊢
        have y := (Nat.mul_dvd_mul_iff_left (show 0<x by have := px.ge; omega)).mp k
        rw [(pu.prime r y).resolve_left (by omega)]
    rw [e',←xr,show g*(3*x)*s*r=(g*s*3)*(x*r) by ac_rfl] at e
    have := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by have := px.ge; omega : 0<x) (by omega : 0<r)) e
    omega
  have ab := A.ab
  by_cases na : a=3
  · exact close (by rw [na]; exact Nat.dvd_mul_right _ _) b A.pb (Nat.dvd_mul_left _ _) (by omega) (by rw [na])
  by_cases nb : b=3
  · exact close (by rw [nb]; exact Nat.dvd_mul_left _ _) a A.pa (Nat.dvd_mul_right _ _) na (by rw [nb,Nat.mul_comm])
  have t := ((A.pa.disjoint op3 na).mul_left (A.pb.disjoint op3 nb)).pow_right 3
  have d : a*b ∣ u*v := t.dvd_of_dvd_mul_left div
  have z : a*b=u*v := by
    rcases primeSplit A.pa (Nat.dvd_trans (Nat.dvd_mul_right _ _) d) with l|l
    · rw [←identify A.pa pu l] at d ⊢
      rw [identify A.pb pv ((Nat.mul_dvd_mul_iff_left (by have := A.pa.ge; omega : 0<a)).mp d)]
    · rw [←identify A.pa pv l,Nat.mul_comm u] at d ⊢
      rw [identify A.pb pu ((Nat.mul_dvd_mul_iff_left (by have := A.pa.ge; omega : 0<a)).mp d)]
  rw [z,show g*(u*v)*s*r=(g*s*r)*(u*v) by ac_rfl] at e
  have := Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (by have := pu.ge; omega : 0<u) (by have := pv.ge; omega : 0<v)) e
  have := Nat.mul_le_mul gr (show 6≤r by omega)
  omega
end Construction
