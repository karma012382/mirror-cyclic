import MirrorCyclic.Classification.Shell
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n}
theorem uv (u : (ZMod n)ˣ) (p : ℕ) (z : ZMod n) : v p (u.val*z)=v p z := by
  rw [mul_comm]
  exact le_antisymm (vmul _ _ _) (by simpa [mul_assoc] using vmul p (z*u.val) u⁻¹.val)

theorem Bad.shellBad (a : Bad f g x) (o : O x=O y) : Bad f g y := by
  obtain ⟨u,rfl⟩ := unitSame o
  obtain ⟨r,s,w,k,hr,hs,hw,hk,e,d,ne⟩ := a.witness
  intro c
  apply ne
  apply (aut u).injective
  rw [map_mul,map_mul,ratioU,ratioU,ratioU,ratioU]
  exact c _ _ _ _ (liveU hr u.isUnit) (liveU hs u.isUnit) (liveU hw u.isUnit) (liveU hk u.isUnit)
    (by rw [← mul_add,e]) (by rw [← mul_add,d])

structure Fail (f g : Word n) (p i : ℕ) (x : ZMod n) : Prop where
  pr : p.Prime
  pos : 0< i
  ax : axis p x
  level : v p x=i
  bad : Bad f g x
  low : ∀ z, axis p z → v p z< i → Fixed f g z

theorem Fail.hit (A : Fail f g p i x) : ∃ k, Live f k ∧ i ≤ v p k := by
  obtain ⟨a,b,_,_,l,r,_,_,e,_⟩ := A.bad.witness
  have u := vadd p a b
  rw [e,A.level] at u
  exact (le_max_iff.mp u).elim (fun h => ⟨_,l,h⟩) (fun h => ⟨_,r,h⟩)

theorem failOf (bf : Binary f) (bg : Binary g) (e : Norm f g) (bad : ∀ t, ¬∀ x, f x=g (x+t)) :
    ∃ p i x, Fail f g p i x := by
  classical
  obtain ⟨p,pp,z,az,_,bz⟩ := primeFail bf bg e bad
  let S := univ.filter (fun k => axis p k ∧ Bad f g k)
  obtain ⟨w,hw,min⟩ := exists_min_image S (v p) ⟨z,mem_filter.mpr ⟨mem_univ _,az,bz⟩⟩
  obtain ⟨ax,bw⟩ := (mem_filter.mp hw).2
  refine ⟨p,_,w,pp,?_,ax,rfl,bw,?_⟩
  · by_contra! l
    obtain rfl : w=0 := zeroV fun q hq => by
      by_cases eq : q=p
      · subst q;omega
      exact ax q hq eq
    apply bw
    intro a b c d ha _ hc _ u v
    rw [eq_neg_of_add_eq_zero_right u,eq_neg_of_add_eq_zero_right v,e.inv ha,e.inv hc]
  intro k ak hk
  by_contra bk
  exact not_le.mpr hk (min k (mem_filter.mpr ⟨mem_univ _,ak,bk⟩))

theorem Fail.atLevel (A : Fail f g p i x) (a : axis p z) (l : v p z=i) : Bad f g z := by
  apply A.bad.shellBad
  apply vsame
  intro q hq
  by_cases w : q=p
  · subst q;rw [A.level,l]
  rw [A.ax q hq w,a q hq w]

theorem noSameAux (e : Exchange f g h) (a : Fail f g p i x) (c : Fail f h p j y) (le : i ≤ j) : False := by
  obtain ⟨k,hk,w⟩ := c.hit
  apply e.separate a.bad c.bad
  have up (q : ℕ) (hq : q.Prime) : v q (y-x)≤v q k := by
    apply (vsub _ _ _).trans
    by_cases d : q=p
    · subst q; rw [c.level,a.level];omega
    rw [a.ax q hq d,c.ax q hq d];omega
  rcases (up 2 Nat.prime_two).eq_or_lt with z|z
  · exact tripleCover hk up z
  exact (doubleCover hk up (.inr z)).weaken (by decide)

theorem noSame (e : Exchange f g h) (a : Fail f g p i x) (c : Fail f h q j y) : p≠q := by
  rintro rfl
  exact (le_total i j).elim (noSameAux e a c) (noSameAux e.rev c a)

theorem separateLevels (e : Exchange f g h) (a : Fail f g p i x) (c : Fail f h q j y)
    (hz : Live f z) (u : i ≤ v p z) (w : j ≤ v q z) : False := by
  have up (r : ℕ) (hr : r.Prime) : v r (y-x)≤v r z := by
    apply (vsub _ _ _).trans
    apply max_le
    · by_cases d : r=q
      · subst r;rw [c.level];exact w
      rw [c.ax r hr d];omega
    by_cases d : r=p
    · subst r;rw [a.level];exact u
    rw [a.ax r hr d];omega
  apply e.separate a.bad c.bad
  rcases (up 2 Nat.prime_two).eq_or_lt with z|z
  · exact tripleCover hz up z
  exact (doubleCover hz up (.inr z)).weaken (by decide)

end Classification
