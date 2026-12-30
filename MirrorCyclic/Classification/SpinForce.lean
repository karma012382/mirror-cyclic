import MirrorCyclic.Classification.UpperSpin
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
theorem Fan.unshift (M : Fan f (slide g t) p i z) : Fan f g p i z := by
  have back {V : K n} (m : Mark f (slide g t) p i z V) : ∃ W, Mark f g p i z W ∧ V=W*E (z* -t) := by
    obtain ⟨k,L,lk,ik,hL,dL,eq,rfl⟩ := m
    refine ⟨_,⟨_,_,lk,ik,hL,dL,eq,rfl⟩,?_⟩
    rw [slideRatio,mulShift,mul_mul_mul_comm,← Eadd,← add_mul,eq]
  obtain ⟨U,V,L,R,ne⟩ := M
  obtain ⟨_,x,hx⟩ := back L
  obtain ⟨_,y,hy⟩ := back R
  exact ⟨_,_,x,y,fun h => ne (hx.trans (by rw [h,hy]))⟩

theorem spinForce (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (p2 : p≠2) (q2 : q≠2) (lk : Live f k) (ik : i≤v p k) (ll : Live f l) (jl : j≤v q l)
    (pos : 0<v 2 l) (high : ∀ w, Live f w → i≤v p w → v 2 w≤v 2 l)
    (top : ∀ w, Live f w → i≤v p w → ∀ s : ℕ, s.Prime → s≠2 → v s w≤v s k) :
    ∃ z, O z=2^v 2 l ∧ Fan f g p i z := by
  by_contra! no
  obtain ⟨t,P⟩ := sideLow e.rev d q2 ll jl pos
  obtain ⟨s,A⟩ := spinLevel P a.pr p2 k ik
    (fun z o m => no z (by rw [o,Nat.sub_add_cancel pos]) m.unshift)
  rw [Nat.sub_add_cancel pos] at A
  apply (a.bad.slideBad t).slideBad s
  apply orbitFix A a.ax a.level lk (by rw [dropSelf Nat.prime_two];exact Nat.sub_eq_zero_of_le (high _ lk ik))
  intro w lw iw
  apply vord.mpr
  intro r pr
  by_cases r2 : r=2
  · subst r;rw [dropSelf Nat.prime_two,Nat.sub_eq_zero_of_le (high _ lw iw)];omega
  rw [dropPow Nat.prime_two _ r2,dropPow Nat.prime_two _ r2]
  exact top _ lw iw r pr r2

theorem noTopFan (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (q2 : q≠2) (ll : Live f l) (jl : v q l=j) (pos : 0<v 2 l)
    (below : ∀ w, Live f w → i≤v p w → ∀ s : ℕ, s.Prime → s≠2 → s≠q → 0<v s l → v s l<v s w)
    (oz : O z=2^v 2 l) (m : Fan f g p i z) : False := by
  obtain ⟨c,C,F,E⟩ := exactFan e.second d ll jl
  obtain ⟨t,at',et⟩ := component Nat.prime_two c
  have U : O z=O t := by
    rw [oz,pureOrd Nat.prime_two at' ((vdiff et).symm.trans (E _ Nat.prime_two q2.symm))]
  have cp (s : ℕ) (pr : s.Prime) (ne : s≠2) : v s (c-t)=v s c := by
    rw [sub_eq_add_neg,vstill (at'.neg _ pr ne)]
  have reach : Reach f 2 (y-(c-t)) := by
    have vy := d.ax 2 Nat.prime_two q2.symm
    have dy := vsub 2 y (c-t)
    apply doubleCover ll _ (.inr (by omega))
    intro s pr
    refine (vsub ..).trans (max_le (vord.mp (axisDiv d.ax (d.level.trans jl.symm).le) s pr) ?_)
    by_cases ne : s=2
    · subst s;rw [et];omega
    rw [cp _ pr ne]
    by_cases nq : s=q
    · subst s;rw [C.1];omega
    rw [E _ pr nq]
  have fix : Fixed f g (c-t) := by
    intro a b c' d' la lb lc ld eq eq'
    exact packetUnique e.rev d.bad reach
      ⟨[a,b],by simp [ok];exact ⟨la,lb⟩,by simp,by simp [eq],by simp [muls]⟩
      ⟨[c',d'],by simp [ok];exact ⟨lc,ld⟩,by simp,by simp [eq'],by simp [muls]⟩
  have shift (w : ZMod n) (lw : Live f w) (iw : i≤v p w) :
      Live f (w+(c-t)) ∧ i≤v p (w+(c-t)) := by
    have ok (s : ℕ) (pr : s.Prime) : v s (c-t)=0 ∨ v s (c-t)<v s w := by
      by_cases ne : s=2
      · subst s;exact .inl et
      rw [cp _ pr ne]
      by_cases nq : s=q
      · subst s;exact .inl C.1
      rw [E _ pr nq]
      exact or_iff_not_imp_left.mpr fun h => below w lw iw s pr ne nq (by omega)
    refine ⟨underShell lw ok,?_⟩
    rcases ok p a.pr with h|h
    · rwa [vstill h]
    rwa [vleft h]
  have clash := (m.orbit U).generalMove e.first fix shift
  rw [add_sub_cancel] at clash
  exact e.exclude clash.flex F.flex (by decide) (by decide)

end Classification
