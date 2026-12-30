import MirrorCyclic.FourierDeck.Six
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

variable {p q a b c d : ℕ} {f g : Word n} {x y T : ZMod n}
def excursion (f : Word n) (p : ℕ) := ∃ z v : ZMod n, f z+2 ≤ f (z+v) ∧
    ∀ k : ZMod n, k*v≠0 → p ∣ O k

theorem normalize (T : ZMod n) (f : Word n)
    (small : ∀ z t, f (z+T*t) ≤ f z+1) :
    ∃ h : Word n, Binary h ∧ ∀ k, k*T≠0 → ft h k=ft f k := by
  have m (z : ZMod n) : ∃ t, ∀ s, f (z+T*t) ≤ f (z+T*s) := by
    obtain ⟨t,_,v⟩ := exists_min_image univ (fun t => f (z+T*t)) univ_nonempty
    exact ⟨t,fun s => v s (mem_univ _)⟩
  choose t ht using m
  let g : Word n := fun z => f (z+T*t z)
  have lo (z : ZMod n) : g z≤f z := by simpa [g] using ht z 0
  have hi (z : ZMod n) : f z≤g z+1 := by
    have v := small (z+T*t z) (-t z)
    rw [show z+T*t z+T* -t z=z by ring] at v
    exact v
  have shift : ∀ z, g z=g (z+T) := by
    intro z
    apply Nat.le_antisymm
    · unfold g
      rw [show z+T+T*t (z+T)=z+T*(t (z+T)+1) by ring]
      exact ht _ _
    unfold g
    rw [show z+T*t z=z+T+T*(t z-1) by ring]
    exact ht _ _
  let h : Word n := fun z => f z-g z
  have e : f=plus h g := by
    funext z
    exact (Nat.sub_add_cancel (lo z)).symm
  refine ⟨h,fun z => by unfold h;have := hi z;omega,?_⟩
  intro k hk
  have v : ¬Live g k := by
    intro w
    obtain ⟨z,h⟩ := changed w hk
    exact h (shift z)
  exact (show ft f k=ft h k by rw [e,ft_plus,not_ne_iff.mp v,add_zero]).symm

theorem wide (pp : p.Prime) (ha : a.Prime) (hb : b.Prime) (ab : a≠b)
    (sup : ∀ k, Live f k → p ∣ O k → O k=p*a ∨ O k=p*b)
    (ax : Live f x) (ex : O x=p*a) (ay : Live f y) (ey : O y=p*b) : excursion f p := by
  let r := n / p^n.factorization p
  have co : p.Coprime r := Nat.coprime_ordCompl pp (NeZero.ne _)
  have dv (k : ZMod n) (e : p ∣ O k) : k*(r : ZMod n) ≠ 0 :=
    fun h => pp.coprime_iff_not_dvd.mp co (dvd_trans e ((ord_dvd _ _).mpr h))
  have sk (k : ZMod n) (h : k*(r : ZMod n) ≠ 0) : p ∣ O k := by
    by_contra v
    have cr := (pp.coprime_iff_not_dvd.mpr v).symm.pow_right (n.factorization p)
    have pw := (pp.pow_dvd_iff_le_factorization (NeZero.ne n)).mpr (le_refl _)
    apply h
    apply (ord_dvd _ _).mp
    apply cr.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' pw]
    exact on k
  by_contra no
  have small (z t : ZMod n) : f (z+r*t) ≤ f z+1 := by
    by_contra! e
    exact no ⟨z,r*t,by omega,fun k h => sk k (fun w => h (by rw [← mul_assoc,w,zero_mul]))⟩
  obtain ⟨h,bin,same⟩ := normalize r f small
  have ax' := dv x (by rw [ex];exact dvd_mul_right ..)
  have ay' := dv y (by rw [ey];exact dvd_mul_right ..)
  have G : Grid h p a b r := ⟨pp,ha,hb,ab,
    fun k hk e => sup k (by unfold Live at *; rwa [← same k e]) (sk k e),
    ⟨x,by unfold Live; rwa [same x ax'],ax',ex⟩,⟨y,by unfold Live; rwa [same y ay'],ay',ey⟩⟩
  exact G.impossible bin (by simpa using co.symm.isCoprime.map (Int.castRingHom (ZMod n)))

theorem transportWide (h : f x+2≤f (x+T)) (v : ∀ k, Live f k → k*T≠0 → k*y=0) :
    f (x+y)+2≤f (x+y+T) := by
  have e := rectangle T y (f:=f) (fun k hk => or_iff_not_imp_left.mpr (v k hk)) x
  rw [add_right_comm] at e
  omega

theorem PairShape.four (H : PairShape f p q a b c d) (pp : p.Prime) (qq : q.Prime) :
    ∃ z, 4≤f z := by
  obtain ⟨_,l,e⟩ := H.a
  obtain ⟨_,l',e'⟩ := H.b
  obtain ⟨x,v,hx,vx⟩ := wide pp (prime H.x) (prime H.y) H.ab H.left l e l' e'
  obtain ⟨_,k,u⟩ := H.c
  obtain ⟨_,k',u'⟩ := H.d
  obtain ⟨y,w,hy,wy⟩ := wide qq (prime H.z) (prime H.w) H.cd H.right k u k' u'
  let r := p*a*b
  let s := q*c*d
  have co : IsCoprime (r : ZMod n) (s : ZMod n) := by simpa [r,s] using H.co.isCoprime.map (Int.castRingHom (ZMod n))
  obtain ⟨i,j,eq⟩ := co
  let I := (y-x)*i
  let J := (x-y)*j
  have coord : y+J*s=x+I*r := by
    unfold I J
    linear_combination -(y-x)*eq
  have h1 (z) (hz : Live f z) (e : z*v≠0) : O z ∣ r := by
    unfold r
    rcases H.left z hz (vx z e) with l|l <;> rw [l]
    · exact dvd_mul_right ..
    rw [mul_right_comm];exact dvd_mul_right ..
  have h2 (z) (hz : Live f z) (e : z*w≠0) : O z ∣ s := by
    unfold s
    rcases H.right z hz (wy z e) with l|l <;> rw [l]
    · exact dvd_mul_right ..
    rw [mul_right_comm];exact dvd_mul_right ..
  have hx' := transportWide (y:=I*(r : ZMod n)) hx (fun k hk ne => by
    rw [mul_comm I,← mul_assoc,(ord_dvd k r).mp (h1 k hk ne),zero_mul])
  have hy' := transportWide (y:=J*(s : ZMod n)) hy (fun k hk ne => by
    rw [mul_comm J,← mul_assoc,(ord_dvd k s).mp (h2 k hk ne),zero_mul])
  rw [coord] at hy'
  have z := rectangle v w (f:=f) (fun k hk => or_iff_not_imp_left.mpr fun e =>
    Classical.byContradiction fun d => qq.coprime_iff_not_dvd.mp
      H.co.symm.coprime_mul_right.coprime_mul_right (dvd_trans (wy k d) (h1 k hk e))) (x+I*r)
  exact ⟨x+I*r+v+w,by omega⟩

theorem Data.weighted (D : Data f g) (od : Odd n) (small : ∀ x, f x≤3) :
    ∃ p a b q c d m, Construction.OP p ∧ Construction.OP a ∧ Construction.OP b ∧ Construction.OP q ∧ Construction.OP c ∧ Construction.OP d ∧
      a≠b ∧ c≠d ∧ Nat.Coprime (p*a*b) (q*c*d) ∧ 3≤m ∧ n=m*(p*a*b*(q*c*d)) := by
  obtain ⟨t,s,H,_,_,⟨p,i,pp,hi,a,b,v⟩,q,j,qq,hj,c,d,w⟩ := D.both od
  have o := H.orders pp qq hi hj v w
  have seven : Construction.Seven n := by
    by_contra no
    obtain ⟨_,_,_,_,h⟩ := peaks o
    obtain ⟨rfl,rfl,_⟩ := tightSix o h no
    rw [pow_one] at v w
    obtain ⟨_,_,_,_,l⟩ := pairShape H no pp qq v w
    obtain ⟨x,hx⟩ := l.four pp qq
    have := small x
    omega
  obtain ⟨u,A,B,rr,C,D,pu,aa,bb,prv,cc,dd,ab,cd,co,m,e⟩ := Construction.private_budget o
  have odd := Construction.oddFactor o.odd (show m ∣ n from ⟨_,e.trans (mul_comm ..)⟩)
  have ne : m≠1 := by
    rintro rfl
    rw [mul_one] at e
    obtain ⟨a,b,c,d,k,l,r,pa,pb,pc,pd,pk,pl,pr,w⟩ := seven
    have j := (Nat.primeFactorsList_sublist_of_dvd w (NeZero.ne _)).length_le
    have i := (Nat.primeFactorsList_unique (l:=[a,b,c,d,k,l,r]) (n:=a*b*c*d*k*l*r)
      (by simp [mul_assoc]) (by
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> apply prime <;> assumption)).length_eq
    have v := (Nat.primeFactorsList_unique (l:=[u,A,B,rr,C,D]) (n:=n)
      (by rw [e];simp [mul_assoc]) (by
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> apply prime <;> assumption)).length_eq
    simp only [List.length_cons,List.length_nil] at i v
    omega
  exact ⟨u,A,B,rr,C,D,m,pu,aa,bb,prv,cc,dd,ab,cd,co,by omega,e.trans (mul_comm ..)⟩

end FourierDeck
