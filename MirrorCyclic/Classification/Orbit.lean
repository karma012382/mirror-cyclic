import MirrorCyclic.Classification.DuoStop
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
structure OrbitPass (f g : Word n) (m : ℕ) (k : ZMod n) : Prop where
  norm : Norm f g
  pair : ∀ x y, Live f x → Live f y → O (dropF m x)=O (dropF m k) →
    dropF m x=dropF m y → ratio f g x=ratio f g y
  tri : ∀ x y z, Live f x → Live f y → Live f z → O (dropF m x)=O (dropF m k) →
    dropF m x+dropF m y=dropF m z → ratio f g x * ratio f g y = ratio f g z
theorem OrbitPass.orbitEq (u : OrbitPass f g m x) (hx : Live f x) (hy : Live f y)
    (o : O (dropF m x)=O (dropF m y)) (fit : ratio f g x=E (dropF m x*t)) :
    ratio f g y=E (dropF m y*t) := by
  obtain ⟨a,ha⟩ := unitSame o
  have d : dropF m (a.val*x) = dropF m y := by rw [← ha];unfold dropF;ring
  rw [← u.pair _ _ (liveU hx a.isUnit) hy (d ▸ o.symm) d,← ratioU,fit,autE,← mul_assoc,ha]


theorem OrbitPass.oddChart (P : OrbitPass f g m x) (hx : Live f x) (od : v 2 (dropF m x)=0) :
    ∃ t, ratio f g x=E (dropF m x*t) := by
  let d := dropF m x
  have twice : O d=O (d+d) := by
    apply vsame
    intro p pp
    by_cases e : p=2
    · subst p; have := vadd 2 d d
      change v 2 d=0 at od
      omega
    exact (vdouble pp e _).symm
  obtain ⟨u,eq⟩ := unitSame twice
  have pow : aut u (ratio f g x)=ratio f g x^2 := by
    rw [ratioU,sq]
    exact (P.tri _ _ _ hx hx (liveU hx u.isUnit) rfl (by rw [← eq];unfold d dropF;ring)).symm
  have rep (k : ℕ) : aut (u^k) (ratio f g x)=ratio f g x^(2^k) := by
    have act (u w : (ZMod n)ˣ) : aut (u*w) (ratio f g x)=aut u (aut w (ratio f g x)) := by
      rw [ratioU,ratioU,ratioU,Units.val_mul,mul_assoc]
    induction k with
    | zero => simp [ratioU]
    | succ k ih => rw [pow_succ,act,pow,map_pow,ih,← pow_mul,pow_succ]
  have z := rep (orderOf u)
  rw [pow_orderOf_eq_one,ratioU,Units.val_one,one_mul] at z
  have h0 : 1<2^orderOf u := one_lt_pow₀ (by decide) (orderOf_pos u).ne'
  have finite : IsOfFinOrder (ratio f g x) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨2^orderOf u-1,by omega,?_⟩
    apply mul_right_cancel₀ (P.norm.nz hx)
    rw [← pow_succ,Nat.sub_add_cancel (by omega),one_mul,← z]
  let : @IsCyclotomicExtension {n} ℚ (K n) _ _ DivisionRing.toRatAlgebra := by
    rw [Subsingleton.elim (DivisionRing.toRatAlgebra : Algebra ℚ (K n)) (CyclotomicField.algebra n ℚ)]
    infer_instance
  have double : ratio f g x^(2*n)=1 := by
    obtain ⟨a,ha⟩ := (IsPrimitiveRoot.orderOf (ratio f g x)).dvd_of_isCyclotomicExtension n
      finite.orderOf_pos.ne'
    rw [ha,pow_mul,pow_orderOf_eq_one,one_pow]
  have rn : ratio f g x^n=1 := (aut u).injective (by rw [map_pow,pow,← pow_mul,double,map_one])
  obtain ⟨a,_,ha⟩ := (zeta_spec n ℚ (K n)).eq_pow_of_pow_eq_one rn
  rw [← Ecast (n:=n)] at ha
  let y := (a:ZMod n)
  change E y=ratio f g x at ha
  rw [← ha,autE,sq,← Eadd] at pow
  have vy : v 2 y=0 := by
    have w := congrArg (v 2) (Einj pow)
    rw [uv] at w
    by_contra! l
    have r := lowerTwo (x:=y) (y:=y) rfl rfl (Nat.pos_of_ne_zero l)
    omega
  have same (v w : (ZMod n)ˣ) (r : v.val*d=w.val*d) : v.val*y=w.val*y := by
    apply Einj
    rw [← autE,← autE,ha,ratioU,ratioU]
    apply P.pair _ _ (liveU hx v.isUnit) (liveU hx w.isUnit)
    · rw [show dropF m (v.val*x)=v.val*dropF m x by unfold dropF;ring];exact vsame fun s _ => uv v s _
    unfold d dropF at r
    unfold dropF
    rwa [mul_left_comm,mul_left_comm (m:ZMod n) w.val]
  let s := (↑(O d):ZMod n)
  have one : O (1:ZMod n)=n := by simp [O]
  have cond (p : ℕ) (pr : p.Prime) : SumAt p (v p (1:ZMod n)) (v p (1:ZMod n)) (v p (s+s)) := by
    have l (z : ZMod n) : v p z≤v p (1:ZMod n) := vord.mp ((on z).trans (dvd_of_eq one.symm)) p pr
    refine .inr (.inr ⟨rfl,l _,?_⟩)
    by_cases ne : p=2
    · subst p
      by_cases eq : v 2 (1:ZMod n)=0
      · exact .inr (.inl eq)
      rcases (l s).eq_or_lt with t|t
      · exact .inr (.inr (lowerTwo t t (by omega)))
      exact .inr (.inr ((vadd 2 s s).trans_lt (by omega)))
    exact .inl ne
  obtain ⟨z,oz,os⟩ := sumShell _ _ _ cond
  obtain ⟨r,hr⟩ := unitSame oz.symm
  obtain ⟨w,hw⟩ := unitSame os.symm
  rw [mul_one] at hr hw
  have h : (s+s)*y=0 := by
    have l : s*d=0 := by rw [mul_comm];exact (ord_dvd ..).mp (dvd_refl _)
    have t := same r (-w) (by rw [hr,Units.val_neg,hw,neg_mul,sub_mul,add_mul,l];ring)
    rw [hr,Units.val_neg,hw,neg_mul,sub_mul] at t
    linear_combination t
  have dv : O y ∣ O d := by
    have l : O y ∣ 2*O d := (ord_dvd ..).mpr (by rw [two_mul,Nat.cast_add,mul_comm];exact h)
    exact (Nat.coprime_two_right.mpr ((oddV y).mpr vy)).dvd_of_dvd_mul_left l
  obtain ⟨t,r⟩ := span dv
  exact ⟨t,by rw [← ha,r]⟩

theorem OrbitPass.oddMatch (P : OrbitPass f g m x) (hx : Live f x) (hy : Live f y)
    (od : v 2 (dropF m x)=0) (d : O (dropF m y) ∣ O (dropF m x))
    (fit : ratio f g x=E (dropF m x*t)) : ratio f g y=E (dropF m y*t) := by
  have h (p : ℕ) (pp : p.Prime) : SumAt p (v p (dropF m x)) (v p (dropF m x)) (v p (dropF m y)) :=
    .inr (.inr ⟨rfl,vord.mp d p pp,or_iff_not_imp_left.mpr (fun e => .inl (by rw [not_not.mp e,od]))⟩)
  obtain ⟨z,hz,hw⟩ := sumShell _ _ _ h
  obtain ⟨a,l,r⟩ := liftPoint hx m hz.symm
  obtain ⟨b,k,s⟩ := liftPoint hx m hw.symm
  have eq : dropF m a+dropF m b=dropF m y := by rw [r,s,add_sub_cancel]
  rw [← P.tri a b y l k hy (by rw [r,hz]) eq,P.orbitEq hx l (by rw [r,hz]) fit,P.orbitEq hx k (by rw [s,hw]) fit,← Eadd,← add_mul,eq]


theorem orbitFix (P : OrbitPass f g m k) (A : axis p x) (lev : v p x=i)
    (hk : Live f k) (od : v 2 (dropF m k)=0)
    (maxi : ∀ l, Live f l → i ≤ v p l → O (dropF m l) ∣ O (dropF m k)) : Fixed f g x := by
  obtain ⟨t,fit⟩ := P.oddChart hk od
  have each (u w : ZMod n) (a : Live f u) (b : Live f w) (r : u+w=x) :
      ratio f g u*ratio f g w=E (dropF m x*t) := by
    have both : O (dropF m u) ∣ O (dropF m k) ∧ O (dropF m w) ∣ O (dropF m k) := by
      rcases dominant A lev r with ⟨l,d⟩|⟨l,d⟩
      · exact ⟨maxi u a l,(dropDiv _ d).trans (maxi u a l)⟩
      exact ⟨(dropDiv _ d).trans (maxi w b l),maxi w b l⟩
    rw [P.oddMatch hk a od both.1 fit,P.oddMatch hk b od both.2 fit,← Eadd,← add_mul,← dropAdd,r]
  exact fun u w r s a b c d l m => (each u w a b l).trans (each r s c d m).symm


end Classification
