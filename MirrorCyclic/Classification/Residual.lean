import MirrorCyclic.Classification.UnitLaw
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

theorem extendRoot {u : K n} (r : u^(O x)=1) : ∃ t, E (x*t)=u := by
  have rn : u^n=1 := by
    obtain ⟨m,hm⟩ := on x
    change u^(id n)=1
    rw [show id n=O x*m from hm,pow_mul,r,one_pow]
  obtain ⟨a,_,ha⟩ := (zeta_spec n ℚ (K n)).eq_pow_of_pow_eq_one rn
  rw [← Ecast (n:=n)] at ha
  have dh : O (a:ZMod n) ∣ O x := by rw [ord_dvd,← Eone,Ep,ha,r]
  obtain ⟨t,ht⟩ := span dh
  exact ⟨t,ht ▸ ha⟩

theorem anchorPairs (e : Norm f g) (pp : p.Prime) (odd : p≠2) (hi : 0< i)
    (il : i ≤ b) (l : Live f x) (vx : v p x=b)
    (nf : ∀ r, Context f p i r → ¬ Fan f g p i r) :
    ∃ t : ZMod n, ∀ k : ZMod n, axis p k → v p k≤b →
      ∃ a d, Live f a ∧ i ≤ v p a ∧ Live f d ∧ a+d=k ∧ ratio f g a * ratio f g d = E (k*t) := by
  obtain ⟨r,h,ah,vh,er,np,alive⟩ := shellBase pp l vx
  obtain ⟨c,u,nc,root,power⟩ := anchorLaw e pp odd hi il vh er ah alive (nf _ ⟨er,x,l,by omega,np⟩)
  obtain ⟨t,ht⟩ := extendRoot root
  have calcR (z : ZMod n) (o : O z=O h) : Live f (r+z) ∧ i ≤ v p (r+z) ∧
      ratio f g (r+z)=c*E (z*t) := by
    have vz : v p z=b := by rw [v,o];exact vh
    have az : axis p z := fun q hq w => by rw [v,o]; exact ah _ hq w
    refine ⟨alive _ az vz,by rw [add_comm,vstill er,vz];exact il,?_⟩
    obtain ⟨k,hk⟩ := span (dvd_of_eq o)
    have m := (unitV pp (by omega) vh k.val).mp (by rw [ZMod.natCast_zmod_val,← hk,vz])
    have d := power _ m
    rw [← ht,← Ep,mul_right_comm h t,ZMod.natCast_zmod_val,← hk] at d
    exact d
  refine ⟨t,fun k ak vk => ?_⟩
  have cond (q : ℕ) (hq : q.Prime) : SumAt q (v q h) (v q h) (v q k) := by
    by_cases w : q=p
    · subst q; exact .inr (.inr ⟨rfl,vh ▸ vk,.inl odd⟩)
    rw [ah q hq w,ak q hq w]; exact .inr (.inr ⟨rfl,le_rfl,.inr (.inl rfl)⟩)
  obtain ⟨a,oa,od⟩ := sumShell _ _ _ cond
  obtain ⟨ha,ia,ea⟩ := calcR a oa
  obtain ⟨hd,_,ed⟩ := calcR (-(k-a)) (by rw [O,addOrderOf_neg];exact od)
  refine ⟨_,_,ha,ia,negLive hd,by abel,?_⟩
  apply mul_right_cancel₀ (e.nz hd)
  rw [mul_assoc,mul_comm (ratio f g (-_)),e.inv hd,mul_one,ea,ed,mul_left_comm (E _),← Eadd,← add_mul]
  congr 3; abel

theorem oddFan (e : Norm f g) (a : Fail f g p i x) (odd : p≠2) :
    ∃ z, Context f p i z ∧ Fan f g p i z := by
  by_contra! nf
  obtain ⟨w,hw,iw⟩ := a.hit
  obtain ⟨b,⟨j,hj,vj⟩,le⟩ := peaksOf hw p
  have ib := iw.trans (le _ hw)
  obtain ⟨t,rt⟩ := anchorPairs e a.pr odd a.pos ib hj vj nf
  have first (k l : ZMod n) (hk : Live f k) (hl : Live f l) (eq : k+l=x)
      (ik : i ≤ v p k) : ratio f g k * ratio f g l=E (x*t) := by
    obtain ⟨r,ar,er⟩ := component a.pr k
    have ctx : Context f p i (k-r) := ⟨er,k,hk,ik,fun q hq ne => by rw [sub_eq_add_neg,vstill (ar.neg q hq ne)]⟩
    have vr := (vdiff er).symm.le.trans (le _ hk)
    obtain ⟨y,z,hy,iy,hz,yz,ry⟩ := rt _ ar.neg (by rw [vneg];exact vr)
    obtain ⟨d,s,hd,id,hs,ds,rd⟩ := rt _ (a.ax.sub ar) ((vsub _ _ _).trans (max_le (a.level.le.trans ib) vr))
    have mk := mark3 (g:=g) hy hz hk iy
    have ml := mark3 (g:=g) hd hs (negLive hl) id
    rw [yz,ry,show -r+k=k-r by abel] at mk
    rw [ds,rd,show x-r+ -l=k-r by rw [← eq];abel] at ml
    have prod := fanEq (nf _ ctx) mk ml
    apply mul_left_cancel₀ (Enz (-r*t))
    rw [← mul_assoc,prod,mul_assoc,mul_comm (ratio f g (-l)),e.inv hl,mul_one,← Eadd,← add_mul]
    rw [show -r+x=x-r by abel]
  have each (k l) (hk : Live f k) (hl : Live f l) (eq : k+l=x) : ratio f g k * ratio f g l=E (x*t) := by
    have h := vadd p k l
    rw [eq,a.level] at h
    rcases le_max_iff.mp h with u|u
    · exact first k l hk hl eq u
    rw [mul_comm];exact first l k hl hk ((add_comm ..).trans eq) u
  apply a.bad
  exact fun k l y z hk hl hy hz eq r => (each k l hk hl eq).trans (each y z hy hz r).symm

end Classification
