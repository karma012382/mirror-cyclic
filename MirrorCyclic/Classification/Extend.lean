import MirrorCyclic.Classification.Paired
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u c : ZMod n} {r : ℕ}
theorem mulShift (f h : Word n) (t : ZMod n) (l : List (ZMod n)) :
    muls f (slide h t) l=muls f h l*E (l.sum* -t) := by
  induction l with
  | nil => simp [muls,E0]
  | cons a l ih =>
    simp only [List.sum_cons,add_mul,Eadd]
    change ratio f (slide h t) a*muls f (slide h t) l=ratio f h a*muls f h l*_
    rw [ih,slideRatio,mul_mul_mul_comm]
theorem Exchange.secondShift (e : Exchange f g h) (t : ZMod n) : Exchange f g (slide h t) := by
  refine ⟨e.first,slideNorm e.second t,fun l r u v a b => ?_⟩
  exact (e.test l r u v a b).imp_right fun p => by rw [mulShift,mulShift,p,b]

theorem dropTwice (r m : ℕ) (x : ZMod n) : dropF r (dropF m x)=dropF (r*m) x := by
  unfold dropF;rw [Nat.cast_mul,mul_assoc]
theorem dropPure (_pp : p.Prime) (m : ℕ) (pm : ¬p ∣ m) (x : ZMod n) :
    v p (dropF m x)=v p x := by
  rw [dropV _ (fun h => pm (by rw [h];simp)),Nat.factorization_eq_zero_of_not_dvd pm,Nat.sub_zero]

theorem descendPass (e : Norm f g)
    (ch : ∀ z u, O z ∣ m → Rep f g 3 z u → u=E (z*t)) :
    Pass f (slide g t) m := by
  refine ⟨slideNorm e t,?_,?_⟩
  · intro r s lr ls eq
    have hz := (drop0 (x:=r-s) (m:=m)).mp (by rw [dropSub,eq,sub_self])
    have w := ch _ (ratio f g r * ratio f g (-s)) hz
      ⟨[r,-s],by simp [ok];exact ⟨lr,negLive ls⟩,by simp,by simp [sub_eq_add_neg],by simp [muls]⟩
    have v := congrArg (· * ratio f g s) w
    rw [mul_assoc,mul_comm (ratio f g (-s)),e.inv ls,mul_one] at v
    rw [slideRatio,slideRatio,v,mul_comm (E _),mul_assoc,← Eadd,show (r-s)*t+r* -t=s* -t by ring]
  intro r s z lr ls lz eq
  have hz := (drop0 (x:=r+s-z) (m:=m)).mp (by rw [dropSub,dropAdd,eq,sub_self])
  have v1 := ch _ (ratio f g r * ratio f g s * ratio f g (-z)) hz
    ⟨[r,s,-z],by simp [ok]; exact ⟨lr,ls,negLive lz⟩,by simp,by simp [sub_eq_add_neg,add_assoc],by simp [muls,mul_assoc]⟩
  have v2 := congrArg (· * ratio f g z) v1
  rw [mul_assoc (ratio f g r * ratio f g s),mul_comm (ratio f g (-z)),e.inv lz,mul_one] at v2
  rw [slideRatio,slideRatio,slideRatio,mul_mul_mul_comm,v2,mul_comm (E _),mul_assoc,← Eadd,← Eadd,
    show (r+s-z)*t+(r* -t+s* -t)=z* -t by ring]

def Uniform (f g : Word n) (m b : ℕ) :=
  ∀ z w u v, O (dropF m z) ∣ b → dropF m z=dropF m w →
    Rep f g 3 z u → Rep f g 3 w v → u=v
theorem uniformOf (P : Pass f h (p^(i-1))) (pp : p.Prime) (ip : 0< i)
    (mk : ∀ z, O (dropF (p^(i-1)) z) ∣ b → ∃ u, Mark f h p i z u)
    (un : ∀ z, O (dropF (p^(i-1)) z) ∣ b → ¬ Flex f h 3 z) :
    Uniform f h (p^(i-1)) b := by
  intro z w u V dz eq rz rw
  have d : O (z-w) ∣ p^(i-1) := drop0.mp (by rw [dropSub,eq,sub_self])
  obtain ⟨ax,l⟩ := (va pp).mp d
  obtain ⟨t,M⟩ := mk w (by rwa [← eq])
  have mw := M.toRep
  obtain ⟨k,r,hk,ik,hr,len,sum,eq'⟩ := M
  have hk' := shiftShell hk ax (vleft (by omega))
  have mz : Mark f h p i z t :=
    ⟨_,_,hk',by rw [vleft (by omega : v p (z-w)<v p k)];exact ik,hr,len,by rw [add_right_comm,sum];abel,
      by rw [P.pair _ _ hk' hk (by rw [dropAdd,drop0.mpr d,add_zero]),eq']⟩
  exact (by_contra (fun ne => un z dz ⟨_,_,rz,mz.toRep,ne⟩) : u=t).trans
    (by_contra fun ne => un w (by rwa [← eq]) ⟨_,_,mw,rw,ne⟩)

def Moves (f : Word n) (m b : ℕ) :=
  ∀ x y, O x ∣ b → O y ∣ b → ∃ u v w, Live f u ∧ Live f v ∧ Live f w ∧
    dropF m (v-u)=x ∧ dropF m (w-v)=y

theorem extendPass (P : Pass f g m) (U : Uniform f g m b) (bd : b ∣ n)
    (walk : Moves f m b) : ∃ t, Pass f (slide g t) (b*m) := by
  let h := (↑(n/b : ℕ) : ZMod n)
  have oh : O h=b := generator bd
  have edge (z : ZMod n) (dz : O z ∣ b) : ∃ t, ∀ w u, dropF m w=z → Rep f g 3 w u → u=t := by
    obtain ⟨x,y,_,hx,hy,_,eq,_⟩ := walk z z dz dz
    refine ⟨_,fun w u a q => U w (y-x) _ (ratio f g y*ratio f g (-x)) (by rwa [a]) (a.trans eq.symm) q ?_⟩
    exact ⟨[y,-x],by simp [ok];exact ⟨hy,negLive hx⟩,by simp,by simp [sub_eq_add_neg],by simp [muls]⟩
  have all (z : ZMod n) : ∃ t, O z ∣ b → ∀ w u, dropF m w=z → Rep f g 3 w u → u=t := by
    by_cases dz : O z ∣ b
    · obtain ⟨t,v⟩ := edge z dz;exact ⟨t,fun _ => v⟩
    exact ⟨0,fun e => (dz e).elim⟩
  choose R r using all
  have empty : R 0=1 := (r 0 (by simp [O]) 0 1 (by simp [dropF]) ⟨[],by simp [ok],by simp,by simp,by simp [muls]⟩).symm
  have diff (x y : ZMod n) (hx : Live f x) (hy : Live f y) (dz : O (dropF m (y-x)) ∣ b) :
      ratio f g y*ratio f g (-x)=R (dropF m (y-x)) :=
    r _ dz _ _ rfl ⟨[y,-x],by simp [ok];exact ⟨hy,negLive hx⟩,by simp,by simp [sub_eq_add_neg],by simp [muls]⟩
  have mult (z w : ZMod n) (dz : O z ∣ b) (dw : O w ∣ b) : R (z+w)=R z*R w := by
    obtain ⟨x,y,k,hx,hy,hk,a,c⟩ := walk z w dz dw
    have l := diff x y hx hy (by rwa [a])
    have u := diff y k hy hk (by rwa [c])
    have eq : dropF m (k-x)=z+w := by rw [← a,← c,← dropAdd];congr 1;abel
    have s := diff x k hx hk (by rw [eq,ord_dvd,add_mul,(ord_dvd ..).mp dz,(ord_dvd ..).mp dw,zero_add])
    rw [a] at l;rw [c] at u;rw [eq] at s
    rw [← s,← l,← u,mul_comm (ratio f g y) (ratio f g (-x)),mul_mul_mul_comm (ratio f g (-x)),
      P.norm.inv hy,mul_one,mul_comm]
  have pow (j : ℕ) : R (h*(j:ZMod n))=R h^j := by
    induction j with
    | zero => simp [empty]
    | succ j ih =>
      rw [Nat.cast_succ,mul_add,mul_one,mult _ _ _ (dvd_of_eq oh),ih,pow_succ]
      rw [ord_dvd,mul_right_comm,(ord_dvd ..).mp (dvd_of_eq oh),zero_mul]
  have root : R h ^ O h=1 := by rw [← pow,(ord_dvd ..).mp (dvd_refl _),empty]
  obtain ⟨s,hs⟩ := extendRoot root
  refine ⟨(m:ZMod n)*s,descendPass P.norm ?_⟩
  intro z u dz q
  have l : O (dropF m z) ∣ b := drop0.mp (by rw [dropTwice,drop0];exact dz)
  rw [r _ l _ _ rfl q,show z*((m:ZMod n)*s)=dropF m z*s by unfold dropF;ring]
  obtain ⟨w,e⟩ := span (x:=h) (l.trans (dvd_of_eq oh.symm))
  rw [e]
  simpa [← hs,← Ep,mul_right_comm h s] using pow w.val

end Classification
