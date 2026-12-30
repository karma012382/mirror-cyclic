import MirrorCyclic.Classification.Bind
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
theorem narrowFirst (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q j y)
    (D : Trio n p q r) (cap : n.factorization 2≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (bf : Binary f) : False := by
  obtain ⟨k,lk,jk⟩ := d.hit
  have B := narrowTower e a d D cap sq sr
  have small : Little f q := by
    intro w lw qw
    have jw : j≤v q w := by rw [d.one sq];omega
    apply ord2q D.qq D.q2 (towerTop e a d B lw qw) (by have := vbound w q;omega)
    intro s pr ne nq
    by_cases dn : s ∣ n
    · rcases (D.all _ pr dn).resolve_left ne with t|t|t
      · subst s;have := lt_of_not_ge fun le => separateLevels e a d lw le jw;omega
      · contradiction
      subst s;exact noTwoR e a d D cap sq sr lw jw
    exact lacks _ dn
  have q1 : n.factorization q=1 := by have := vbound k q;have := d.pos;omega
  have p := (littleRow d.pr q1 bf small lk (d.pos.trans_le jk)).1
  obtain ⟨z,l,iz⟩ := a.hit
  have div := ((a.pr.dvd_iff_one_le_factorization (op z).ne').mpr iz).trans ((spectral _).mp p z l)
  rcases a.pr.dvd_mul.mp div with t|t
  · exact D.p2 ((Nat.prime_dvd_prime_iff_eq a.pr Nat.prime_two).mp t)
  exact D.pq ((Nat.prime_dvd_prime_iff_eq a.pr d.pr).mp t)

theorem Fan.generalMove (m : Fan f g p i z) (e : Norm f g)
    (fix : Fixed f g w)
    (shift : ∀ k, Live f k → i ≤ v p k → Live f (k+w) ∧ i ≤ v p (k+w)) :
    Fan f g p i (z+w) := by
  obtain ⟨u,t,⟨k,r,hk,ik,hr,dr,er,ur⟩,⟨j,q,hj,ij,hq,dq,eq,wq⟩,ne⟩ := m
  obtain ⟨hk',ik'⟩ := shift k hk ik
  obtain ⟨hj',ij'⟩ := shift j hj ij
  let c := ratio f g (k+w) / ratio f g k
  have edge := edgeOf e fix hk hk' c (mul_div_cancel₀ _ (e.nz hk)).symm
  refine ⟨u*c,t*c,⟨_,r,hk',ik',hr,dr,by rw [add_right_comm,er],?_⟩,
    ⟨_,q,hj',ij',hq,dq,by rw [add_right_comm,eq],?_⟩,
    fun d => ne (mul_right_cancel₀ (div_ne_zero (e.nz hk') (e.nz hk)) d)⟩
  · rw [edge k hk hk',mul_right_comm,ur]
  rw [edge j hj hj',mul_right_comm,wq]

theorem bottomStop (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Trio n p q r) (cap : n.factorization 2≤1) (sp : n.factorization p≤1)
    (sq : n.factorization q≤1) (ll : Live f l) (ql : 1≤v q l)
    (bottom : ∀ k, Live f k → 1≤v p k → v r l≤v r k) : False := by
  classical
  obtain ⟨w,C,M,ew⟩ := exactFan e.second d ll (by have := vbound l q;omega)
  have wr := ew r D.rr D.rq
  have wp : v p w=0 := by have := ctxSmall e.rev d a C;omega
  have wq := C.1
  have block {p q : ℕ} {f g h : Word n} {x y z s : ZMod n} (e : Exchange f g h)
      (a : Fail f g p 1 x) (d : Fail f h q 1 y) (D : Trio n p q r)
      (m : Fan f g p 1 z) (L : Live f s) (js : 1≤v q s) (pz : v p z=0) (qz : v q z=0)
      (rz : v r z≤v r s) : v 2 z=1 := by
    have l := (vbound z 2).trans cap
    by_contra! no
    have dy := vsub 2 y z;rw [d.ax _ Nat.prime_two D.q2.symm] at dy
    have hz := D.divBy z s (by omega) (by omega) (by omega) rz
    apply m.block e d.bad
    exact doubleCover L (fun s pr => (vsub ..).trans (max_le
      (vord.mp (axisDiv d.ax (d.level.le.trans js)) s pr) (vord.mp hz s pr))) (by omega)
  obtain ⟨s,ls,is'⟩ := a.hit
  have w2 := block e.rev d a D.flip M ls is' wq wp (wr.le.trans (bottom _ ls is'))
  have strict (k : ZMod n) (lk : Live f k) (ik : 1≤v p k) : v r l<v r k := by
    apply lt_of_le_of_ne (bottom k lk ik)
    intro eq
    obtain ⟨z,c,m,ez⟩ := exactFan e.first a lk (by have := vbound k p;omega)
    have rz := (ez _ D.rr D.rp).trans eq.symm
    have qz : v q z=0 := by have := ctxSmall e a d c;omega
    have z2 := block e a d D m ll ql c.1 qz rz.le
    exact sameFan3 e a d D c m C M (rz.trans wr.symm) (z2.trans w2.symm)
  have nf (z : ZMod n) (oz : O z=2) (m : Fan f g p 1 z) : False := by
    obtain ⟨u,au,eu⟩ := component D.rr w
    have uv := (vdiff eu).symm.trans wr
    have fix : Fixed f g u := by
      have reach : Reach f 2 (y-u) := by
        have y2 := d.ax 2 Nat.prime_two D.q2.symm
        have u2 := au 2 Nat.prime_two D.r2.symm
        have dy := vsub 2 y u
        exact doubleCover ll (fun s pr => (vsub ..).trans (max_le
          (vord.mp (axisDiv d.ax (d.level.le.trans ql)) s pr) (vord.mp (axisDiv au uv.le) s pr))) (by omega)
      intro a b c d' la lb lc ld eq eq'
      exact packetUnique e.rev d.bad reach
        ⟨[a,b],by simp [ok];exact ⟨la,lb⟩,by simp,by simp [eq],by simp [muls]⟩
        ⟨[c,d'],by simp [ok];exact ⟨lc,ld⟩,by simp,by simp [eq'],by simp [muls]⟩
    have ax : axis 2 (w-u) := by
      intro s pr s2
      by_cases sr : s=r
      · subst s;exact eu
      rw [sub_eq_add_neg,vstill (au.neg _ pr sr)]
      by_cases dn : s ∣ n
      · rcases (D.all _ pr dn).resolve_left s2 with t|t|t <;> subst s <;> omega
      exact lacks _ dn
    have h : O z=O (w-u) := by
      rw [oz,pureOrd Nat.prime_two ax (show v 2 (w-u)=1 by
        rw [sub_eq_add_neg,vstill (au.neg _ Nat.prime_two D.r2.symm),w2]),pow_one]
    have shift (k : ZMod n) (lk : Live f k) (ik : 1≤v p k) : Live f (k+u) ∧ 1≤v p (k+u) :=
      ⟨shiftShell lk au (vleft (uv.le.trans_lt (strict _ lk ik))),by rw [vstill (au _ a.pr D.rp.symm)];exact ik⟩
    have n := (m.orbit h).generalMove e.first fix shift
    rw [sub_add_cancel] at n
    exact e.exclude n.flex M.flex (by decide) (by decide)
  let S := univ.filter fun k => Live f k ∧ 1≤v p k
  obtain ⟨k,hk,maxi⟩ := S.exists_max_image (v r) ⟨s,mem_filter.mpr ⟨mem_univ _,ls,is'⟩⟩
  obtain ⟨lk,ik⟩ := (mem_filter.mp hk).2
  obtain ⟨t,P⟩ := spin (passOne e.rev d) a.pr D.p2 k ik nf
  apply a.bad.slideBad t
  have dy (w : ZMod n) : v 2 (dropF 2 w)=0 := by
    rw [dropV _ (by decide : (2:ℕ)≠0),Nat.prime_two.factorization_self];have := vbound w 2;omega
  apply orbitFix P a.ax a.level lk (dy k)
  intro w lw iw
  apply D.divBy
  · rw [dy,dy]
  · rw [dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0)]
    have := vbound w p;omega
  · rw [dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0)]
    have := lt_of_not_ge (separateLevels e a d lw iw);omega
  rw [dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0)]
  exact Nat.sub_le_sub_right (maxi w (mem_filter.mpr ⟨mem_univ _,lw,iw⟩)) _

end Classification
