import MirrorCyclic.Classification.OddUnion
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {r s : ℕ} {k l w u c : ZMod n}
def Many (q r s : ℕ) (k : ZMod n) := 2≤v q k+v r k+v s k
theorem quadCover (D : Quad n p q r s) (pk : v p k=1) (pl : v p l=1)
    (nk : ¬Incl q r s k l) (nl : ¬Incl q r s l k) (mk : Many q r s k) (ml : Many q r s l)
    (u : ZMod n) :
    ∃ b c, (b=k ∨ b=l) ∧ (c=k ∨ c=l) ∧
      ∀ t : ℕ, t.Prime → t≠2 → SumAt t (v t b) (v t c) (v t u) := by
  have K := D.hi k;have L := D.hi l;have U := D.hi u
  unfold Incl at nk nl;unfold Many at mk ml
  by_cases ik : Incl q r s u k
  · unfold Incl at ik
    refine ⟨k,k,.inl rfl,.inl rfl,fun t pt ne => .inr (.inr ⟨rfl,?_,.inl ne⟩)⟩
    by_cases tp : t=p
    · subst t;omega
    exact D.off _ _ ik.1 ik.2.1 ik.2.2 t pt ne tp
  by_cases il : Incl q r s u l
  · unfold Incl at il
    refine ⟨l,l,.inr rfl,.inr rfl,fun t pt ne => .inr (.inr ⟨rfl,?_,.inl ne⟩)⟩
    by_cases tp : t=p
    · subst t;omega
    exact D.off _ _ il.1 il.2.1 il.2.2 t pt ne tp
  unfold Incl at ik il
  refine ⟨k,l,.inl rfl,.inr rfl,?_⟩
  intro t pt ne
  by_cases dn : t ∣ n
  · rcases (D.all _ pt dn).resolve_left ne with t|t|t|t <;> subst_vars <;> unfold SumAt <;> omega
  rw [lacks _ dn,lacks _ dn,lacks _ dn];unfold SumAt;omega

theorem twoMany (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤2) (bf : Binary f) (bh : Binary h)
    (pair : ∀ {z w}, Live f z → Live f w → z+w=y → 1<v 2 z)
    (lk : Live f k) (ll : Live f l) (pk : v p k=1) (pl : v p l=1)
    (nk : ¬Incl q r s k l) (nl : ¬Incl q r s l k) (mk : Many q r s k) (ml : Many q r s l) : False := by
  have k2 : v 2 k=0 := by have := lt_of_not_ge (separateLevels e a d lk pk.ge);omega
  have l2 : v 2 l=0 := by have := lt_of_not_ge (separateLevels e a d ll pl.ge);omega
  have act {b : ZMod n} (w : b=k ∨ b=l) : Live f b ∧ v 2 b=0 ∧ (O b=O k ∨ O b=O l) := by
    rcases w with rfl|rfl
    · exact ⟨lk,k2,.inl rfl⟩
    exact ⟨ll,l2,.inr rfl⟩
  have cv := quadCover D pk pl nk nl mk ml
  have cov (u : ZMod n) (du : v 2 u=0) : Covers k l u := by
    obtain ⟨b,c,wb,wc,E⟩ := cv u
    obtain ⟨z,zb,zc⟩ := sumShell b c u (by
      intro t pt
      by_cases ne : t=2
      · subst t;rw [(act wb).2.1,(act wc).2.1,du];unfold SumAt;omega
      exact E t pt ne)
    exact ⟨z,u-z,by rw [zb];exact (act wb).2.2,by rw [zc];exact (act wc).2.2,add_sub_cancel ..⟩
  obtain ⟨t,P⟩ := oddUnion e a lk pk ll k2 l2 cov
  have od := ((oddV k).mpr k2).mul ((oddV l).mpr l2)
  apply highGap d bf bh (by omega) od P _ pair
  · intro w _ _ t pt ne
    rw [dropV _ (mul_ne_zero (op k).ne' (op l).ne'),Nat.factorization_mul (op k).ne' (op l).ne',add_apply]
    change v t w-(v t k+v t l)=0
    have := D.hi k;have := D.hi l;have := D.hi w
    unfold Incl at nk nl;unfold Many at mk ml
    by_cases dn : t ∣ n
    · rcases D.all _ pt dn with h|h|h|h|h <;> subst t <;> omega
    rw [lacks _ dn,Nat.zero_sub]
  intro c lc dc
  obtain ⟨b,u,hb,hu,E⟩ := cv (x+c)
  exact levelHit e a d D.p2 (act hb).1 (act hu).1 lc (by rw [(act hb).2.1];decide)
    (by rw [(act hu).2.1];decide) dc E

end Classification
