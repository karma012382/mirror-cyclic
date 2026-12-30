import MirrorCyclic.Classification.Bridge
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

theorem Mark.shift (P : Pass f h (p^(i-1))) (pp : p.Prime) (ip : 0< i)
    {a : K n} (M : Mark f h p i z a) (eq : dropF (p^(i-1)) w=dropF (p^(i-1)) z) :
    Mark f h p i w a := by
  have d : O (w-z) ∣ p^(i-1) := drop0.mp (by rw [dropSub,eq,sub_self])
  obtain ⟨ax,l⟩ := (va pp).mp d
  obtain ⟨k,r,hk,ik,hr,len,sum,eq'⟩ := M
  have hk' := shiftShell hk ax (vleft (by omega))
  exact ⟨_,_,hk',by rw [vleft (by omega : v p (w-z)<v p k)];exact ik,hr,len,by rw [add_right_comm,sum];abel,
    by rw [P.pair _ _ hk' hk (by rw [dropAdd,drop0.mpr d,add_zero]),eq']⟩

theorem halfUnique (d : O z ∣ 2) (o : O w=2) : z=0 ∨ z=w := by
  obtain ⟨u,e⟩ := span (x:=w) (d.trans (dvd_of_eq o.symm))
  have a : w*(u.val:ZMod n)=w*((↑(u.val%2):ZMod n)) := (modOrd _).mpr (by rw [o];exact (Nat.mod_modEq ..).symm)
  rw [ZMod.natCast_zmod_val,← e] at a
  rcases (by omega : u.val%2=0 ∨ u.val%2=1) with t|t <;> simp [a,t]

theorem halfPass (e : Exchange f g h) (a : Fail f g p i x)
    (p2 : p≠2) (oz : O z=2) (fan : Fan f g p i z) :
    ∃ G, Pass f G (2*p^(i-1)) ∧ (Bad f h y → Bad f G y) := by
  let m := p^(i-1)
  obtain ⟨s,P⟩ := lowPass e a
  have E' := e.secondShift s
  have backup := fan
  obtain ⟨_,_,⟨k,r,hk,ik,hr,len,sum,_⟩,_,_⟩ := fan
  let G := slide h s
  let A := ratio f G k*muls f G r
  have mk : Mark f G p i z A := ⟨k,r,hk,ik,hr,len,sum,rfl⟩
  have un (w : ZMod n) (eq : dropF m w=dropF m z) (u : K n) (R : Rep f G 3 w u) : u=A := by
    have dv : O (w-z) ∣ m := drop0.mp (by rw [dropSub,eq,sub_self])
    obtain ⟨ax,l⟩ := (va a.pr).mp dv
    have j := a.pos
    have M := backup.move e.first a ax (by omega)
    rw [add_sub_cancel] at M
    exact by_contra fun ne => E'.exclude M.flex ⟨_,_,R,(mk.shift P a.pr a.pos eq).toRep,ne⟩ (by decide) (by decide)
  have root : A^2=1 := by
    obtain ⟨l,hl,len,eq,prod⟩ := mk.toRep
    have n : -z=z := neg_eq_of_add_eq_zero_left (by
      have h := (ord_dvd ..).mp (dvd_of_eq oz)
      simpa [mul_two] using h)
    have R : Rep f G 3 z (muls f G (oppList l)) :=
      ⟨_,oppOk hl,by simpa [oppList] using len,by rw [oppSum,eq,n],rfl⟩
    have inv := E'.second.oprod hl
    change muls f G l * muls f G (oppList l)=1 at inv
    rw [prod,un z rfl _ R] at inv
    rw [sq];exact inv
  have od := Odd.pow (n:=i-1) (a.pr.odd_of_ne_two p2)
  have o : O (dropF m z)=2 := by
    have w : axis 2 z ∧ v 2 z≤1 := (va Nat.prime_two).mp (by simp [oz])
    have h : 1≤v 2 z := (vd Nat.prime_two).mp (by simp [oz])
    have u : axis 2 (dropF m z) := by unfold dropF;rw [mul_comm];exact w.1.mul _
    simpa using pureOrd Nat.prime_two u (show v 2 (dropF m z)=1 by rw [dropDy od];omega)
  obtain ⟨t,ht⟩ := extendRoot (x:=dropF m z) (by rw [o];exact root)
  refine ⟨slide G ((m:ZMod n)*t),descendPass P.norm ?_,fun bad => (bad.slideBad s).slideBad _⟩
  intro w u dw R
  have d : O (dropF m w) ∣ 2 := drop0.mp (by rw [dropTwice,drop0];exact dw)
  rw [show w*((m:ZMod n)*t)=dropF m w*t by unfold dropF;ring]
  rcases halfUnique d o with eq|eq
  · rw [eq,zero_mul,E0]
    obtain ⟨ax,l⟩ := (va a.pr).mp (drop0.mp eq)
    have ip := a.pos
    have bad := a.atLevel (a.ax.sub ax) (by rw [sub_eq_add_neg,vleft
      (by rw [vneg,a.level];omega : v p (-w)<v p x),a.level])
    have mk0 : Mark f G p i 0 1 := by
      have t := mark2 (g:=G) hk (negLive hk) ik
      rw [add_neg_cancel,P.norm.inv hk] at t;exact t
    exact packetUnique E' a.bad bad.reach R (mk0.shift P a.pr ip (by simpa [dropF,m] using eq)).toRep
  rw [eq,ht,un w eq _ R]

theorem axisHalf (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (cap : n.factorization 2≤1) (sq : n.factorization q≤1)
    (fan : Fan f g p i z) (ax : axis 2 z) : False := by
  classical
  have z1 : v 2 z=1 := by
    have hi := (vbound z 2).trans cap
    by_contra! k
    have eq : z=0 := zeroV fun t pt => by
      by_cases ne : t=2
      · subst t;omega
      exact ax t pt ne
    exact fan.block e d.bad (by simpa [eq] using d.bad.reach)
  have oz : O z=2 := by simpa using pureOrd Nat.prime_two ax z1
  obtain ⟨G,P,bad⟩ := halfPass (y:=y) e a D.p2 oz fan
  let m := 2*p^(i-1)
  obtain ⟨w,hw,iw⟩ := d.hit
  let S := univ.filter (fun k => Live f k ∧ j ≤ v q k)
  obtain ⟨k,hk,maxi⟩ := S.exists_max_image (v r) ⟨w,mem_filter.mpr ⟨mem_univ _,hw,iw⟩⟩
  obtain ⟨lk,jk⟩ := (mem_filter.mp hk).2
  have dy (s : ZMod n) : v 2 (dropF m s)=0 := by
    have b := (vbound s 2).trans cap
    unfold m
    rw [← dropTwice,dropV _ (by decide : (2:ℕ)≠0),Nat.prime_two.factorization_self,dropPow a.pr _ D.p2.symm]
    omega
  apply bad d.bad
  apply chainFix P d.ax d.level lk (dy k)
  intro s ls js
  have ps := lt_of_not_ge fun h => separateLevels e a d ls h js
  have pk := lt_of_not_ge fun h => separateLevels e a d lk h jk
  have mn : m≠0 := mul_ne_zero (by decide) (pow_ne_zero _ a.pr.ne_zero)
  apply D.divBy
  · rw [dy,dy]
  · rw [← dropTwice,← dropTwice,dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0),
      dropSelf a.pr,dropSelf a.pr];omega
  · rw [dropV _ mn,dropV _ mn]
    have := (vbound s q).trans sq;have := d.pos;omega
  rw [dropV _ mn,dropV _ mn]
  exact Nat.sub_le_sub_right (maxi s (mem_filter.mpr ⟨mem_univ _,ls,js⟩)) _
end Classification
