import MirrorCyclic.Classification.Slope
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

def Aligned (f g : Word n) (t : ZMod n) (b : ℕ) :=
  ∀ p, Nat.Prime p → ∀ x y, Live f x → Live f y → axis p (x-y) →
    v 3 (x-y) ≤ b → phase f g t x=phase f g t y

theorem alignAll (e : Norm f g) (good : Good f g) (top : Peak f 3 b) :
    ∃ t, Aligned f g t (b-1) := by
  obtain ⟨s,hs,_⟩ := top.1
  have pick (p : ℕ) : ∃ a : ℕ, p.Prime → ∀ x y, Live f x → Live f y → axis p (x-y) →
      v 3 (x-y)≤b-1 → ratio f g x=ratio f g y * E ((x-y)*(a:ZMod n)) := by
    by_cases pp : p.Prime
    · by_cases h : p=3
      · subst p
        obtain ⟨a,u⟩ := localAdjust e pp good (smallWalk pp top (Nat.sub_le b 1) (by omega))
        exact ⟨a,fun _ x y hx hy ax v => u x y hx hy ((va pp).mpr ⟨ax,v⟩)⟩
      obtain ⟨_,z⟩ := peaksOf hs p
      obtain ⟨i,_,r,path⟩ := allWalk pp z h
      obtain ⟨a,u⟩ := localAdjust e pp good path
      exact ⟨a,fun _ x y hx hy ax _ => u x y hx hy ((va pp).mpr ⟨ax,r x y hx hy ax⟩)⟩
    exact ⟨0,fun h => False.elim (pp h)⟩
  choose a u using pick
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset a (fun p => p^n.factorization p) n.primeFactors
    (fun p h => pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun p h q k w => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors h)
      (Nat.prime_of_mem_primeFactors k) w)
  refine ⟨z,fun p pp x y hx hy ax l => ?_⟩
  have r : z ≡ a p [MOD O (x-y)] := by
    by_cases h : p ∣ n
    · exact (hz p (Nat.mem_primeFactors.mpr ⟨pp,h,NeZero.ne n⟩)).of_dvd
        ((va pp).mpr ⟨ax,vbound _ _⟩)
    have a0 := vbound (x-y) p
    rw [Nat.factorization_eq_zero_of_not_dvd h] at a0
    exact Nat.modEq_one.of_dvd (by simpa using (va pp).mpr ⟨ax,a0⟩)
  rw [phaseRatio,phaseRatio,u p pp x y hx hy ax l,← (modOrd _).mpr r,
    div_eq_div_iff (Enz _) (Enz _),mul_assoc,← Eadd,← add_mul,sub_add_cancel]

-- Split one coordinate at a time, retaining the occupied order at every step.
theorem Aligned.same (al : Aligned f g t b) (hx : Live f x) (hy : Live f y)
    (o : O x=O y) (low : v 3 (x-y)≤b) : phase f g t x = phase f g t y := by
  classical
  suffices step : ∀ S : Finset ℕ, ∀ a : ZMod n, Live f a → O a=O y → v 3 (a-y)≤b →
      (∀ p : ℕ, p.Prime → p∉S → v p (a-y)=0) → phase f g t a = phase f g t y by
    apply step n.primeFactors x hx o low
    intro p pp hp
    exact Nat.eq_zero_of_le_zero ((vbound _ p).trans (Nat.factorization_eq_zero_of_not_dvd
      (fun h => hp (Nat.mem_primeFactors.mpr ⟨pp,h,NeZero.ne n⟩))).le)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a _ _ _ h
    rw [sub_eq_zero.mp (zeroV fun p pp => h p pp (notMem_empty _))]
  | @insert p S _ ih =>
    intro a ha oa la h
    by_cases pp : p.Prime
    · obtain ⟨r,ar,er⟩ := component pp (a-y)
      have eq : a-r-y=a-y-r := by abel
      have rp : v p (a-r-y)=0 := by rw [eq,er]
      have rv (q : ℕ) (hq : q.Prime) (ne : q≠p) : v q (a-r-y)=v q (a-y) := by
        rw [eq,sub_eq_add_neg,vstill (ar.neg q hq ne)]
      have same : O (a-r)=O y := by
        apply vsame
        intro q hq
        by_cases ne : q=p
        · subst q; exact vdiff rp
        rw [sub_eq_add_neg,vstill (ar.neg q hq ne),v,oa];rfl
      have live := shell hy same.symm
      have ar3 : v 3 r≤b := by
        by_cases ne : 3=p
        · subst p; rw [← vdiff er];exact la
        rw [ar 3 (by decide) ne];omega
      refine (al p pp a (a-r) ha live (by simpa) (by simpa)).trans (ih _ live same ?_ ?_)
      · by_cases ne : 3=p
        · subst p;omega
        rw [rv 3 (by decide) ne];exact la
      intro q hq nq
      by_cases ne : q=p
      · subst q;exact rp
      rw [rv q hq ne];exact h q hq (by simp [nq,ne])
    exact ih _ ha oa la fun q hq nq => h q hq (by have : q≠p := fun w => pp (w ▸ hq);simp [this,nq])

theorem Fixed.phaseEq {a c d s : ZMod n} (r : Fixed f g s) (t : ZMod n)
    (hx : Live f x) (ha : Live f a) (hc : Live f c) (hd : Live f d) (e : x+a=s) (w : c+d=s) :
    phase f g t x * phase f g t a=phase f g t c * phase f g t d := by
  simp only [phaseRatio,div_mul_div_comm,← Eadd,← add_mul,e,w,r _ _ _ _ hx ha hc hd e w]

theorem squareLow (e : Norm f g) (al : Aligned f g t b) (hx : Live f x) (l : v 3 x ≤ b) :
    phase f g t x * phase f g t x=1 := by
  have m := al.same hx (negLive hx) (by simp [O]) (by rw [sub_neg_eq_add,vtwice];exact l)
  exact (congrArg (phase f g t x * ·) m).trans (e.pinv t hx)

theorem squarePair (e : Norm f g) (good : Good f g) (a : Peak f 3 b)
    (al : Aligned f g t (b-1)) (hx : Live f x) (hy : Live f y) (l : v 3 (x+y)≤b-1) :
    (phase f g t x * phase f g t x) * (phase f g t y * phase f g t y)=1 := by
  by_cases lx : v 3 x ≤ b-1
  · have z := vsub 3 (x+y) x
    rw [add_sub_cancel_left] at z
    rw [squareLow e al hx lx,squareLow e al hy (by omega),one_mul]
  have xl := a.2 _ hx
  have yl := a.2 _ hy
  have yy := vsub 3 (x+y) y
  rw [add_sub_cancel_right] at yy
  obtain ⟨r,ar,er⟩ := component (by decide : Nat.Prime 3) (x+x)
  have aux (k : ZMod n) (hk : Live f k) (vk : v 3 k=b) (h : v 3 (k+k-r)≤b-1)
      :
      Live f (r-k) ∧ phase f g t (r-k)=phase f g t k := by
    have eq : v 3 (k-(r-k))≤b-1 := by rw [show k-(r-k)=k+k-r by abel];exact h
    have same : O (r-k)=O k := by
      apply vsame
      intro q hq
      by_cases ne : q=3
      · subst q
        have w := vleft (show v 3 (-(k-(r-k))) < v 3 k by rw [vneg];omega)
        simpa using w
      rw [sub_eq_add_neg,add_comm,vstill (ar q hq ne),vneg]
    have act := shell hk same.symm
    exact ⟨act,(al.same hk act same.symm eq).symm⟩
  obtain ⟨hu,eu⟩ := aux x hx (by omega) (by omega)
  have ny : v 3 (-y+-y-r)≤b-1 := by
    rw [show -y+-y-r=(x+x-r)-((x+y)+(x+y)) by abel]
    exact (vsub _ _ _).trans (max_le (by omega) (by rw [vtwice];exact l))
  obtain ⟨hw,ew⟩ := aux (-y) (negLive hy) (by rw [vneg];omega) ny
  have eq := (good 3 (by decide) _ ar).phaseEq t hx hu (negLive hy) hw (by abel) (by abel)
  rw [eu,ew] at eq
  rw [eq,mul_mul_mul_comm,mul_comm (phase f g t (-y)),e.pinv t hy,one_mul]

end Classification
