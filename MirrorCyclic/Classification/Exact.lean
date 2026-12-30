import MirrorCyclic.Classification.Thirty
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r : ℕ}
theorem liftBad (norm : Norm f g) (a : Fail f g p i x) (l : Live f k) (vk : v p k=i)
    (pz : v p z=0) (same : ∀ s : ℕ, s.Prime → s≠p → v s z=v s k) :
    Live f (z-x) ∧ Flex f g 3 z := by
  have l' : Live f (z-x) := by
    apply shell l
    apply vsame
    intro s pr
    by_cases ne : s=p
    · subst s;rw [sub_eq_add_neg,add_comm,vstill pz,vneg,vk,a.level]
    rw [sub_eq_add_neg,vstill (a.ax.neg _ pr ne),same _ pr ne]
  obtain ⟨u,w,r,s,ne⟩ := a.bad.flex
  have c : Rep f g 1 (z-x) (ratio f g (z-x)) :=
    ⟨[z-x],by simpa [ok],by simp,by simp,by simp [muls]⟩
  exact ⟨l',by simpa using (show Flex f g 3 (x+(z-x)) from ⟨_,_,r.add c,s.add c,
    fun t => ne (mul_right_cancel₀ (norm.nz l') t)⟩)⟩

theorem Flex.block3 (m : Flex f g 3 z) (e : Exchange f g h) (a : Bad f h y)
    (r : Reach f 2 (y-z)) : False := by
  have w : Reach f 2 (z-y) := by simpa using r.neg
  exact e.exclude m (by simpa using a.flex.raise e.second w) (by decide) (by decide)

theorem sideLow (e : Exchange f g h) (a : Fail f g p i x) (p2 : p≠2)
    (l : Live f k) (ik : i≤v p k) (dy : 0<v 2 k) :
    ∃ t, Pass f (slide h t) (2^(v 2 k-1)) := by
  have d : 2^(v 2 k-1) ∣ n := ((vd Nat.prime_two).mpr (Nat.sub_le (v 2 k) 1)).trans (on k)
  apply quotient e a.bad d (a:=k)
  · intro z dz
    obtain ⟨az,w⟩ := (va Nat.prime_two).mp dz
    exact shiftShell l az (vleft (by omega))
  intro z dz
  obtain ⟨az,w⟩ := (va Nat.prime_two).mp dz
  apply doubleCover l
  · intro r pr
    apply (vsub ..).trans
    refine max_le (vord.mp (axisDiv a.ax (a.level.le.trans ik)) r pr) ?_
    by_cases ne : r=2
    · subst r;omega
    rw [az _ pr ne];omega
  have v2 := vsub 2 x z;rw [a.ax _ Nat.prime_two p2.symm] at v2;omega

theorem sideFull (e : Exchange f g h) (a : Fail f g p i x) (p2 : p≠2)
    (l : Live f k) (ik : v p k=i) (dy : 0<v 2 k) (az : axis 2 z) (zk : v 2 z=v 2 k)
    (rest : ∀ s : ℕ, s.Prime → s≠2 → s≠p → v s k=0) :
    ∃ G, Pass f G (2^(v 2 k)) ∧ (Bad f h y → Bad f G y) := by
  let b := v 2 k
  let m := 2^(b-1)
  obtain ⟨s,P⟩ := sideLow e a p2 l ik.ge dy
  have E' := e.secondShift s
  let G := slide h s
  have pick (w : ZMod n) (aw : axis 2 w) (vw : v 2 w=b) :
      Live f (w-x) ∧ Flex f g 3 w := by
    apply liftBad e.first a l ik (aw p a.pr p2)
    intro r pr ne
    by_cases r2 : r=2
    · subst r;exact vw
    rw [aw r pr r2,rest r pr r2 ne]
  have o : O (dropF m z)=2 := by
    have u : axis 2 (dropF m z) := by unfold dropF;rw [mul_comm];exact az.mul _
    simpa using pureOrd Nat.prime_two u (show v 2 (dropF m z)=1 by
      unfold m b;rw [dropSelf Nat.prime_two];omega)
  obtain ⟨u,w,_,_,lu,lw,_,_,eq,_⟩ := a.bad.witness
  let A := ratio f G (z-x)*ratio f G u*ratio f G w
  have un (r : ZMod n) (er : dropF m r=dropF m z) (v' : K n) (R : Rep f G 3 r v') : v'=A := by
    obtain ⟨ar,lr⟩ := (va Nat.prime_two).mp (show O (r-z) ∣ m from drop0.mp (by rw [dropSub,er,sub_self]))
    have at' : axis 2 r := by simpa using ar.add az
    have rv : v 2 r=b := by
      have h := vleft (show v 2 (r-z)<v 2 z by unfold b at *;omega)
      rwa [add_sub_cancel,zk] at h
    obtain ⟨hr,M⟩ := pick r at' rv
    have hz := (pick z az zk).1
    have t : Rep f G 3 r A := by
      refine ⟨[r-x,u,w],by simp [ok];exact ⟨hr,lu,lw⟩,by simp,by simp [eq],?_⟩
      have vv := P.pair _ _ hr hz (by change dropF m _=dropF m _;rw [dropSub,dropSub,er])
      unfold A;simp only [muls,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      rw [vv,mul_assoc]
    exact by_contra fun ne => E'.exclude M ⟨_,_,R,t,ne⟩ (by decide) (by decide)
  have root : A^2=1 := by
    have hz := (pick z az zk).1
    have T := mark3 (g:=G) hz lu lw (Nat.zero_le (v 2 (z-x)))
    rw [add_assoc,eq,sub_add_cancel] at T
    obtain ⟨c,hc,len,eq,prod⟩ := T.toRep
    have inv := P.norm.oprod hc
    have neg : dropF m (-z)=dropF m z := by
      rw [dropNeg];apply neg_eq_of_add_eq_zero_left
      have t := (ord_dvd ..).mp (dvd_of_eq o);simpa [mul_two] using t
    have R : Rep f G 3 (-z) (muls f G (oppList c)) :=
      ⟨_,oppOk hc,by simpa [oppList] using len,by rw [oppSum,eq],rfl⟩
    rw [prod,un _ neg _ R] at inv
    rw [sq];exact inv
  obtain ⟨t,ht⟩ := extendRoot (x:=dropF m z) (by rw [o];exact root)
  rw [show 2^v 2 k=2*m by unfold m b;rw [← pow_succ',Nat.sub_add_cancel dy]]
  refine ⟨slide G ((m:ZMod n)*t),descendPass P.norm ?_,fun bad => (bad.slideBad s).slideBad _⟩
  intro r u dr R
  have d : O (dropF m r) ∣ 2 := drop0.mp (by rw [dropTwice,drop0];exact dr)
  rw [show r*((m:ZMod n)*t)=dropF m r*t by unfold dropF;ring]
  rcases halfUnique d o with eq|eq
  · rw [eq,zero_mul,E0]
    obtain ⟨ax,vr⟩ := (va Nat.prime_two).mp (drop0.mp eq)
    have lr := shiftShell l ax (vleft (by unfold b at *;omega))
    have reach : Reach f 2 (x-r) := by
      apply doubleCover l
      · intro j pr
        refine (vsub ..).trans (max_le (vord.mp (axisDiv a.ax (a.level.trans ik.symm).le) j pr) ?_)
        by_cases ne : j=2
        · subst j;unfold b at *;omega
        rw [ax _ pr ne];omega
      have h := vsub 2 x r;rw [a.ax _ Nat.prime_two p2.symm] at h;unfold b at *;omega
    have mk := mark2 (g:=G) lr (negLive l) (Nat.zero_le (v 2 (k+r)))
    have v' := P.pair _ _ lr l (by change dropF m _=dropF m _;rw [dropAdd,eq,add_zero])
    rw [show k+r+ -k=r by abel,v',P.norm.inv l] at mk
    exact packetUnique E' a.bad reach R mk.toRep
  rw [eq,ht,un r eq _ R]

end Classification
