import MirrorCyclic.Classification.Spin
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

theorem exactFan (norm : Norm f g) (a : Fail f g p i x) (lk : Live f k) (vk : v p k=i) :
    ∃ z, Context f p i z ∧ Fan f g p i z ∧ ∀ s, Nat.Prime s → s≠p → v s z=v s k := by
  obtain ⟨u,au,eu⟩ := component a.pr k
  let z := k-u
  have oth (s : ℕ) (pr : s.Prime) (ne : s≠p) : v s z=v s k := by
    unfold z;rw [sub_eq_add_neg,vstill (au.neg _ pr ne)]
  have l := (liftBad norm a lk vk eu oth).1
  obtain ⟨b,c,d,r,lb,lc,ld,lr,bc,dr,ne⟩ := a.bad.witness
  have pz : i≤v p (z-x) := by rw [sub_eq_add_neg,add_comm,vstill eu,vneg,a.level]
  have A := mark3 (g:=g) l lb lc pz
  have B := mark3 (g:=g) l ld lr pz
  rw [add_assoc,bc,sub_add_cancel,mul_assoc] at A
  rw [add_assoc,dr,sub_add_cancel,mul_assoc] at B
  exact ⟨z,⟨eu,k,lk,vk.ge,oth⟩,⟨_,_,A,B,fun eq => ne (mul_left_cancel₀ (norm.nz l) eq)⟩,oth⟩

theorem noTwoR (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (cap : n.factorization 2≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (lk : Live f k) (jk : j≤v q k) : v r k=0 := by
  have B := narrowTower e a d D cap sq sr
  obtain ⟨z,c,m⟩ := oddFan e.first a D.p2
  have zq : v q z=0 := by have := ctxSmall e a d c;rw [d.one sq] at this;omega
  have zr : v r z=1 := by
    have := (vbound z r).trans sr
    by_contra! nz
    apply axisHalf e a d D cap sq m
    intro s pr ne
    by_cases dn : s ∣ n
    · rcases (D.all _ pr dn).resolve_left ne with t|t|t
      · rw [t,c.1]
      · rw [t,zq]
      rw [t];omega
    exact lacks _ dn
  have qk := d.pos.trans_le jk
  have kt := towerTop e a d B lk qk
  by_contra! ne
  have kr := (vbound k r).trans sr
  obtain ⟨w,C,M,eq⟩ := exactFan e.second d lk (by have := d.pos;have := vbound k q;omega)
  by_cases z1 : v 2 z=1
  · exact sameFan3 e a d D c m C M (by rw [eq _ D.rr D.rq];omega)
      (by rw [eq _ Nat.prime_two D.q2.symm,z1,kt])
  have z2 : v 2 z=0 := by have := (vbound z 2).trans cap;omega
  have dy := vsub 2 y z;rw [d.ax _ Nat.prime_two D.q2.symm,z2] at dy
  have dz := D.divBy z k (by omega) (by rw [c.1];omega) (by omega) (by omega)
  apply m.block e d.bad
  exact doubleCover lk (fun s pr => (vsub ..).trans (max_le
    (vord.mp (axisDiv d.ax (d.level.le.trans jk)) s pr) (vord.mp dz s pr))) (.inr (by omega))

theorem noSpin (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (cap : n.factorization 2≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (z : ZMod n) (oz : O z=2) (m : Fan f g p i z) : False := by
  obtain ⟨k,lk,jk⟩ := d.hit
  obtain ⟨w,C,M,eq⟩ := exactFan e.second d lk (by have := d.pos;have := vbound k q;omega)
  have w2 := (eq 2 Nat.prime_two D.q2.symm).trans
    (towerTop e a d (narrowTower e a d D cap sq sr) lk (d.pos.trans_le jk))
  have wr := (eq r D.rr D.rq).trans (noTwoR e a d D cap sq sr lk jk)
  obtain ⟨t,at',et⟩ := component a.pr w
  have ax : axis 2 (w-t) := by
    intro s pr ne
    by_cases sp : s=p
    · subst s;exact et
    rw [sub_eq_add_neg,vstill (at'.neg _ pr sp)]
    by_cases dn : s ∣ n
    · rcases ((D.all _ pr dn).resolve_left ne).resolve_left sp with h|h
      · rw [h,C.1]
      rw [h,wr]
    exact lacks _ dn
  have eq : O z=O (w-t) := by
    rw [oz,pureOrd Nat.prime_two ax (show v 2 (w-t)=1 by
      rw [sub_eq_add_neg,vstill (at'.neg _ Nat.prime_two D.p2.symm),w2]),pow_one]
  have A := (m.orbit eq).move e.first a at' (by rw [← vdiff et];exact ctxSmall e.rev d a C)
  rw [sub_add_cancel] at A
  exact e.exclude A.flex M.flex (by decide) (by decide)

theorem apexStop (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q r) (cap : n.factorization 2≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) (peak : n.factorization p≤ i) : False := by
  obtain ⟨k,lk,ik,rk⟩ := (narrowTower e a d D cap sq sr).anchor
  have q1 := d.one sq
  subst j
  obtain ⟨s,P⟩ := spin (passOne e.rev d) a.pr D.p2 k ik (noSpin e a d D cap sq sr)
  apply a.bad.slideBad s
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
  have := vbound w r;omega

end Classification
