import MirrorCyclic.Classification.RatioMean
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
structure Quad (n p q r s : ℕ) : Prop where
  pp : p.Prime
  qq : q.Prime
  rr : r.Prime
  ss : s.Prime
  p2 : p≠2
  q2 : q≠2
  r2 : r≠2
  s2 : s≠2
  pq : p≠q
  pr : p≠r
  ps : p≠s
  qr : q≠r
  qs : q≠s
  rs : r≠s
  all : ∀ t : ℕ, t.Prime → t ∣ n → t=2 ∨ t=p ∨ t=q ∨ t=r ∨ t=s
  simple : ∀ t : ℕ, t.Prime → t≠2 → n.factorization t≤1

theorem Quad.flip (D : Quad n p q r s) : Quad n q p r s :=
  ⟨D.qq,D.pp,D.rr,D.ss,D.q2,D.p2,D.r2,D.s2,D.pq.symm,D.qr,D.qs,D.pr,D.ps,D.rs,
  fun t pr dn => by have := D.all _ pr dn;tauto,D.simple⟩
theorem Quad.turn (D : Quad n p q r s) : Quad n p q s r :=
  ⟨D.pp,D.qq,D.ss,D.rr,D.p2,D.q2,D.s2,D.r2,D.pq,D.ps,D.pr,D.qs,D.qr,D.rs.symm,
  fun t pr dn => by have := D.all _ pr dn;tauto,D.simple⟩

theorem Quad.divBy (D : Quad n p q r s) (x y : ZMod n)
    (dy : v 2 x≤v 2 y) (pv : v p x≤v p y) (qv : v q x≤v q y)
    (rv : v r x≤v r y) (sv : v s x≤v s y) : O x ∣ O y := by
  apply vord.mpr
  intro t pr
  by_cases dn : t ∣ n
  · rcases D.all t pr dn with w|w|w|w|w <;> rwa [w]
  rw [lacks x dn];omega

theorem Quad.hi (D : Quad n p q r s) (k : ZMod n) :
    v p k≤1 ∧ v q k≤1 ∧ v r k≤1 ∧ v s k≤1 :=
  ⟨(vbound _ _).trans (D.simple _ D.pp D.p2),(vbound _ _).trans (D.simple _ D.qq D.q2),
    (vbound _ _).trans (D.simple _ D.rr D.r2),(vbound _ _).trans (D.simple _ D.ss D.s2)⟩
theorem Quad.isOne (D : Quad n p q r s) (a : Fail f g p i x) : i=1 := a.one (D.simple _ D.pp D.p2)

def Crown (f : Word n) (p r s : ℕ) :=
  ∃ k, Live f k ∧ 0<v p k ∧ ∀ w, Live f w → 0<v p w → v r w≤v r k ∧ v s w≤v s k

theorem crownFan (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤1) (C : Crown f p r s) :
    ∃ z, O z=2 ∧ Fan f g p 1 z := by
  by_contra! no
  obtain ⟨k,lk,ik,top⟩ := C
  obtain ⟨t,P⟩ := spin (passOne e.rev d) a.pr D.p2 k ik no
  apply a.bad.slideBad t
  have dy (w : ZMod n) : v 2 (dropF 2 w)=0 := by
    rw [dropV _ (by decide : (2:ℕ)≠0),Nat.prime_two.factorization_self];have := vbound w 2;omega
  apply orbitFix P a.ax a.level lk (dy k)
  intro w lw iw
  obtain ⟨r1,s1⟩ := top w lw iw
  apply D.divBy
  · rw [dy,dy]
  · rw [dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0)]
    have := D.hi w;omega
  · rw [dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0)]
    have := lt_of_not_ge (separateLevels e a d lw iw);omega
  · rw [dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0)];omega
  rw [dropV _ (by decide : (2:ℕ)≠0),dropV _ (by decide : (2:ℕ)≠0)];omega

theorem solo (D : Quad n p q r s) (a : Fail f g p 1 x) (C : ¬Crown f p r s) :
    ∃ k, Live f k ∧ v p k=1 ∧ v r k=1 ∧ v s k=0 := by
  classical
  obtain ⟨w,lw,iw⟩ := a.hit
  let S := univ.filter fun z => Live f z ∧ 0<v p z
  obtain ⟨k,hk,maxi⟩ := S.exists_max_image (fun t => 2*v s t+v r t) ⟨w,mem_filter.mpr ⟨mem_univ _,lw,iw⟩⟩
  obtain ⟨lk,ik⟩ := (mem_filter.mp hk).2
  by_contra! no
  apply C
  refine ⟨_,lk,ik,?_⟩
  intro u lu iu
  have hi := maxi u (mem_filter.mpr ⟨mem_univ _,lu,iu⟩)
  have hk := D.hi k;have hu := D.hi u
  have := no k lk (by omega);have := no u lu (by omega)
  omega

end Classification
