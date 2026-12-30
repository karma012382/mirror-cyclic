import MirrorCyclic.Classification.Quad
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r s : ℕ}
theorem underTop (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤1) (lk : Live f k) (kp : 0<v p k)
    (ll : Live f l) (lq : 0<v q l) (le : v r k≤v r l) (lt : v s k≤v s l) :
    v 2 k=1 := by
  obtain ⟨z,c,m,ez⟩ := exactFan e.first a lk (by have := D.hi k;omega)
  have qz : v q z=0 := by have := ctxSmall e a d c;omega
  have dy := ez 2 Nat.prime_two D.p2.symm
  have l2 := (vbound k 2).trans cap
  by_contra! no
  have dz := D.divBy z l (by omega) (by rw [c.1];omega) (by omega)
    ((ez r D.rr D.pr.symm).le.trans le) ((ez s D.ss D.ps.symm).le.trans lt)
  have v2 := vsub 2 y z;rw [d.ax _ Nat.prime_two D.q2.symm] at v2
  apply m.block e d.bad
  exact doubleCover ll (fun s pr => (vsub ..).trans (max_le
    (vord.mp (axisDiv d.ax (d.level.le.trans lq)) s pr) (vord.mp dz s pr))) (by omega)

theorem notSameProfile (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤1) (lk : Live f k) (kp : 0<v p k)
    (ll : Live f l) (lq : 0<v q l) (le : v r k=v r l) (lt : v s k=v s l) : False := by
  have tk := underTop e a d D cap lk kp ll lq le.le lt.le
  have tl := underTop e.rev d a D.flip cap ll lq lk kp le.ge lt.ge
  obtain ⟨z,c,m,ez⟩ := exactFan e.first a lk (by have := D.hi k;omega)
  obtain ⟨w,C,M,ew⟩ := exactFan e.second d ll (by have := D.hi l;omega)
  have qz : v q z=0 := by have := ctxSmall e a d c;omega
  have pw : v p w=0 := by have := ctxSmall e.rev d a C;omega
  have eq : O z=O w := by
    apply vsame
    intro t pr
    by_cases dn : t ∣ n
    · rcases D.all t pr dn with h|h|h|h|h
      · subst t;rw [ez _ pr D.p2.symm,ew _ pr D.q2.symm,tk,tl]
      · rw [h,c.1,pw]
      · rw [h,C.1,qz]
      · subst t;rw [ez _ pr D.pr.symm,ew _ pr D.qr.symm,le]
      subst t;rw [ez _ pr D.ps.symm,ew _ pr D.qs.symm,lt]
    rw [lacks _ dn,lacks _ dn]
  exact e.exclude (m.orbit eq).flex M.flex (by decide) (by decide)

theorem cornerBig (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤1) (C : ¬Crown f p r s)
    (big : 5≤r) (twin : ∀ w, Live f w → 0<v q w → v r w=v s w) :
    ∃ l, Live f l ∧ 0<v q l ∧ v r l=0 := by
  by_contra! no
  obtain ⟨l,ll,jl⟩ := d.hit
  have all (t : ZMod n) (lt : Live f t) (jt : 0<v q t) : v r t=1 ∧ v s t=1 := by
    have := no t lt jt;have := twin t lt jt;have := D.hi t;omega
  obtain ⟨rl,sl⟩ := all l ll jl
  obtain ⟨b,ob,F⟩ := crownFan e.rev d a D.flip cap
    ⟨l,ll,jl,fun w _ _ => by have := D.hi w;omega⟩
  obtain ⟨k,lk,pk,rk,sk⟩ := solo D a C
  have k2 := underTop e a d D cap lk pk.ge ll jl (by omega) (by omega)
  obtain ⟨z,c,m,ez⟩ := exactFan e.first a lk pk
  have vz := (ez _ D.rr D.pr.symm).trans rk
  have sz := (ez _ D.ss D.ps.symm).trans sk
  have z2 := (ez _ Nat.prime_two D.p2.symm).trans k2
  have qz : v q z=0 := by have := ctxSmall e a d c;omega
  obtain ⟨u,au,eu⟩ := component D.rr z
  have vu := (vdiff eu).symm.trans vz
  have ax : axis 2 (z-u) := by
    intro t pr ne
    by_cases tr : t=r
    · subst t;exact eu
    rw [sub_eq_add_neg,vstill (au.neg _ pr tr)]
    by_cases dn : t ∣ n
    · rcases (D.all _ pr dn).resolve_left ne with h|h|h|h
      · rw [h,c.1]
      · rw [h,qz]
      · contradiction
      rw [h,sz]
    exact lacks _ dn
  have eq : O b=O (z-u) := by
    rw [ob,pureOrd Nat.prime_two ax (show v 2 (z-u)=1 by
      rw [sub_eq_add_neg,vstill (au.neg _ Nat.prime_two D.r2.symm),z2]),pow_one]
  have aux (v : ZMod n) (av : axis r v) (vv : Classification.v r v=1) : Fixed f h v := by
    have reach : Reach f 2 (x-v) := by
      have x2 := a.ax 2 Nat.prime_two D.p2.symm
      have u2 := av 2 Nat.prime_two D.r2.symm
      have dy := vsub 2 x v
      exact doubleCover lk (fun t pr => (vsub ..).trans (max_le
        (vord.mp (axisDiv a.ax (a.level.trans pk.symm).le) t pr) (vord.mp (axisDiv av (vv.trans rk.symm).le) t pr))) (by omega)
    intro i j v w li lj lv lw l r
    exact packetUnique e a.bad reach
      ⟨[i,j],by simp [ok];exact ⟨li,lj⟩,by simp,by simp [l],by simp [muls]⟩
      ⟨[v,w],by simp [ok];exact ⟨lv,lw⟩,by simp,by simp [r],by simp [muls]⟩
  have choice (a c : ZMod n) : ∃ v, axis r v ∧ Classification.v r v=1 ∧ Classification.v r (a+v)=1 ∧ Classification.v r (c+v)=1 := by
    let L := fun j : ℕ => u*(j:ZMod n)
    have keep (j : ℕ) (p : 0<j) (t : j≤3) : v r (L j)=1 := by
      unfold L;rw [vnat _ _ (by omega),Nat.factorization_eq_zero_of_lt (by omega),vu,Nat.sub_zero]
    have choices (w : ZMod n) (i j : ℕ) (l : 1≤ i) (lt : i<j) (hi : j≤3) :
        v r (w+L i)=1 ∨ v r (w+L j)=1 := by
      have h := keep (j-i) (by omega) (by omega)
      rw [show L (j-i)=w+L j-(w+L i) by unfold L;rw [Nat.cast_sub lt.le];ring] at h
      have b := vsub r (w+L j) (w+L i)
      have := D.hi (w+L j);have := D.hi (w+L i);omega
    have m (w : ZMod n) : (v r (w+L 1)=1 ∨ v r (w+L 2)=1) ∧
        (v r (w+L 1)=1 ∨ v r (w+L 3)=1) ∧ (v r (w+L 2)=1 ∨ v r (w+L 3)=1) :=
      ⟨choices _ _ _ (by decide) (by decide) (by decide),choices _ _ _ (by decide) (by decide) (by decide),
        choices _ _ _ (by decide) (by decide) (by decide)⟩
    have ma := m a;have mc := m c
    have either : (v r (a+L 1)=1 ∧ v r (c+L 1)=1) ∨ (v r (a+L 2)=1 ∧ v r (c+L 2)=1) ∨
        (v r (a+L 3)=1 ∧ v r (c+L 3)=1) := by omega
    rcases either with h|h|h
    · exact ⟨L 1,au.mul _,keep _ (by decide) (by decide),h⟩
    · exact ⟨L 2,au.mul _,keep _ (by decide) (by decide),h⟩
    exact ⟨L 3,au.mul _,keep _ (by decide) (by decide),h⟩
  obtain ⟨V,W,⟨t,P,hT,iT,hP,dP,eP,uP⟩,⟨j,Q,hJ,iJ,hQ,dQ,eQ,uQ⟩,ne⟩ := F.orbit eq
  obtain ⟨v',av,vv,vt,vj⟩ := choice t j
  have ht' := shiftShell hT av (vt.trans (all _ hT iT).1.symm)
  have hj' := shiftShell hJ av (vj.trans (all _ hJ iJ).1.symm)
  let K' := ratio f h (t+v') / ratio f h t
  have edge := edgeOf e.second (aux _ av vv) hT ht' K' (mul_div_cancel₀ _ (e.second.nz hT)).symm
  have G : Fan f h q 1 (z-u+v') :=
    ⟨V*K',W*K',⟨_,P,ht',by rw [vstill (av _ d.pr D.qr)];exact iT,hP,dP,by rw [add_right_comm,eP],
      by rw [edge t hT ht',mul_right_comm,uP]⟩,
     ⟨_,Q,hj',by rw [vstill (av _ d.pr D.qr)];exact iJ,hQ,dQ,by rw [add_right_comm,eQ],
      by rw [edge j hJ hj',mul_right_comm,uQ]⟩,
      fun w => ne (mul_right_cancel₀ (div_ne_zero (e.second.nz ht') (e.second.nz hT)) w)⟩
  have same : O (z-u+v')=O z := by
    apply vsame;intro t pr
    by_cases tr : t=r
    · subst t;rw [add_comm,vstill eu,vv,vz]
    rw [vstill (av _ pr tr),sub_eq_add_neg,vstill (au.neg _ pr tr)]
  exact e.exclude m.flex (G.orbit same).flex (by decide) (by decide)

end Classification
