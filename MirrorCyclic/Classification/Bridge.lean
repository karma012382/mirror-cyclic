import MirrorCyclic.Classification.Extend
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
theorem divAdd (x y : ZMod n) (a : O x ∣ b) (c : O y ∣ b) : O (x+y) ∣ b := by
  rw [ord_dvd,add_mul,(ord_dvd ..).mp a,(ord_dvd ..).mp c,zero_add]
theorem dropPow (pp : p.Prime) (r : ℕ) (ne : r≠p) (x : ZMod n) :
    v r (dropF (p^i) x)=v r x := by
  rw [dropV _ (pow_ne_zero _ pp.ne_zero),pp.factorization_pow,Finsupp.single_apply,ite_eq_right ne,Nat.sub_zero]
theorem dropSelf (pp : p.Prime) (x : ZMod n) :
    v p (dropF (p^i) x)=v p x-i := by
  rw [dropV _ (pow_ne_zero _ pp.ne_zero),pp.factorization_pow,Finsupp.single_eq_same]
theorem bigMoves (pp : p.Prime) (rr : r.Prime) (rp : r≠p) (big : 5≤r)
    (l : Live f k) (rk : v r k=b) : Moves f (p^i) (r^b) := by
  obtain ⟨a,A⟩ := peaksOf l r
  have ba := rk.ge.trans (A.2 _ l)
  have pre (x : ZMod n) (d : O x ∣ r^b) : ∃ z, O z ∣ r^b ∧ dropF (p^i) z=x := by
    have eq : O x=O (dropF (p^i) x) := by
      apply vsame
      intro s pr
      by_cases ne : s=p
      · subst s;rw [dropSelf pp,((va rr).mp d).1 _ pp rp.symm,Nat.zero_sub]
      rw [dropPow pp s ne]
    obtain ⟨z,h⟩ := span (dvd_of_eq eq)
    exact ⟨x*z,(vord.mpr (fun s _ => vmul s x z)).trans d,by rw [show dropF (p^i) (x*z)=dropF (p^i) x*z by unfold dropF;ring,← h]⟩
  intro x y dx dy
  obtain ⟨s,ds,hs⟩ := pre x dx
  obtain ⟨t,dt,ht⟩ := pre y dy
  obtain ⟨as,ls⟩ := (va rr).mp ds
  obtain ⟨au,lu⟩ := (va rr).mp (divAdd s t ds dt)
  obtain ⟨z,l,h,k⟩ := threePlaces rr big A as au (ls.trans ba) (lu.trans ba)
  exact ⟨_,_,_,l,h,k,by simpa using hs,by rwa [show z+(s+t)-(z+s)=t by abel]⟩

theorem mixedMoves (rr : r.Prime) (lk : Live f k) (ll : Live f l)
    (k0 : v r (dropF m k)=0) (l1 : v r (dropF m l)=1)
    (same : ∀ s : ℕ, s.Prime → s≠r → v s (dropF m k)=v s (dropF m l)) :
    Moves f m r := by
  have pick (x : ZMod n) (dx : O x ∣ r) : ∃ w, Live f w ∧ dropF m w=dropF m k+x := by
    by_cases h : x=0
    · exact ⟨k,lk,by rw [h,add_zero]⟩
    apply liftPoint ll
    apply vsame
    intro s pr
    have d : O x ∣ r^1 := by simpa
    by_cases ne : s=r
    · subst s
      have vx : v r x=1 := by
        have le := ((va rr).mp d).2
        by_contra! a
        apply h
        apply zeroV
        intro s ps
        by_cases t : s=r
        · subst s;omega
        exact ((va rr).mp d).1 _ ps t
      rw [add_comm,vstill k0,l1,vx]
    rw [vstill (((va rr).mp d).1 _ pr ne),same _ pr ne]
  intro x y dx dy
  obtain ⟨u,hu,du⟩ := pick x dx
  obtain ⟨w,hw,dw⟩ := pick _ (divAdd _ _ dx dy)
  exact ⟨k,u,w,lk,hu,hw,by rw [dropSub,du];abel,by rw [dropSub,dw,du];abel⟩

theorem broad (e : Exchange f g h) (a : Fail f g p i x)
    (rr : r.Prime) (rp : r≠p) (r2 : r≠2) (p2 : p≠2)
    (hk : Live f k) (ik : i ≤ v p k) (rk : v r k=b)
    (walk : Moves f (p^(i-1)) (r^b)) :
    ∃ G, Pass f G (r^b*p^(i-1)) ∧ (Binary h → Binary G) ∧ (Bad f h y → Bad f G y) := by
  obtain ⟨s,P⟩ := lowPass e a
  have ip := a.pos
  have cover (z : ZMod n) (dz : O (dropF (p^(i-1)) z) ∣ r^b) :
      ∀ u, O u ∣ O x → ∃ w, O w=O k ∧ O (u-z-w)=O k := by
    intro u du
    obtain ⟨az,vz⟩ := (va rr).mp dz
    have vu := vord.mp du
    apply sumShell
    intro l pl
    have low := vu l pl
    have pv := vsub l u z
    have base : v l z≤v l k := by
      by_cases lt : l=r
      · subst l;rw [dropPow a.pr r rp] at vz;omega
      have h := az _ pl lt
      by_cases lp : l=p
      · subst l;rw [dropSelf a.pr] at h;omega
      rw [dropPow a.pr l lp] at h;omega
    have up : v l x≤v l k := by
      by_cases lp : l=p
      · subst l;rw [a.level];exact ik
      rw [a.ax _ pl lp];omega
    refine .inr (.inr ⟨rfl,by omega,?_⟩)
    by_cases lt : l=2
    · subst l
      have dy := az _ pl r2.symm
      rw [dropPow a.pr _ p2.symm] at dy
      rw [a.ax _ pl p2.symm] at low;omega
    exact .inl lt
  have U : Uniform f (slide h s) (p^(i-1)) (r^b) := by
    apply uniformOf P a.pr ip
    · intro z dz
      obtain ⟨w,ow,oy⟩ := cover (-z) (by rw [dropNeg];simpa [O] using dz) 0 (by simp [O])
      rw [zero_sub,neg_neg] at oy
      have mk := mark2 (g:=slide h s) (shell hk ow.symm) (shell hk oy.symm)
        (show i≤v p w by unfold v;rw [ow];exact ik)
      rw [add_sub_cancel] at mk
      exact ⟨_,mk⟩
    intro z dz
    obtain ⟨w,ow,oy⟩ := cover z dz x (dvd_refl _)
    have reach : Reach f 2 (x-z) := by simpa using twoR (shell hk ow.symm) (shell hk oy.symm)
    rintro ⟨_,_,l,u,ne⟩
    exact ne (packetUnique (e.secondShift s) a.bad reach l u)
  obtain ⟨t,Q⟩ := extendPass P U (((vd rr).mpr rk.ge).trans (on k)) walk
  exact ⟨slide (slide h s) t,Q,fun bin _ => bin _,fun bad => (bad.slideBad s).slideBad t⟩

end Classification
