import MirrorCyclic.Classification.Exchange
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

def SumAt (p a b c : ℕ) : Prop :=
  (a<b ∧ c=b) ∨ (b<a ∧ c=a) ∨ (a=b ∧ c≤a ∧ (p≠2 ∨ a=0 ∨ c<a))

theorem sumAt (p : ℕ) (x y : ZMod n) : SumAt p (v p x) (v p y) (v p (x+y)) := by
  rcases lt_trichotomy (v p x) (v p y) with e|e|e
  · exact .inl ⟨e,vright e⟩
  · refine .inr (.inr ⟨e,(vadd _ _ _).trans (max_le le_rfl e.ge),?_⟩)
    by_cases w : p=2
    · subst p
      by_cases h : v 2 x=0
      · exact .inr (.inl h)
      exact .inr (.inr (lowerTwo rfl e.symm (by omega)))
    exact .inl w
  exact .inr (.inl ⟨e,vleft e⟩)
theorem pickAxis (pp : p.Prime) (h : b ≤ n.factorization p) :
    ∃ z : ZMod n, axis p z ∧ v p z=b := by
  obtain ⟨z,eq⟩ := genAxis (n:=n) pp h
  exact ⟨_,((va pp).mp (dvd_of_eq eq)).1,le_antisymm ((va pp).mp (dvd_of_eq eq)).2 ((vd pp).mp (dvd_of_eq eq.symm))⟩

theorem vdouble (pp : p.Prime) (odd : p≠2) (z : ZMod n) : v p (z+z)=v p z := by
  have h : 2<p := by have := pp.two_le;omega
  simpa [mul_two,Nat.factorization_eq_zero_of_lt h] using vnat p 2 (by decide) z

theorem localSum (pp : p.Prime) (a b : ℕ) (ha : a≤n.factorization p) (hb : b≤n.factorization p)
    (h : SumAt p a b (v p z)) : ∃ w, v p w=a ∧ v p (z-w)=b := by
  rcases h with ⟨lt,eq⟩|⟨lt,eq⟩|⟨rfl,le,u⟩
  · obtain ⟨s,_,es⟩ := pickAxis (n:=n) pp ha
    exact ⟨s,es,by rw [sub_eq_add_neg,vleft (by rw [vneg];omega : v p (-s)<v p z),eq]⟩
  · obtain ⟨s,_,es⟩ := pickAxis (n:=n) pp hb
    exact ⟨z-s,by rw [sub_eq_add_neg,vleft (by rw [vneg];omega : v p (-s)<v p z),eq],by simpa⟩
  rcases le.eq_or_lt with eq|lt
  · by_cases l : a=0
    · exact ⟨0,by simp [l],by simpa⟩
    exact ⟨-z,by rw [vneg,eq],by rw [sub_neg_eq_add,vdouble pp (by omega),eq]⟩
  obtain ⟨s,_,es⟩ := pickAxis (n:=n) pp ha
  exact ⟨s,es,by rw [sub_eq_add_neg,vright (by rw [vneg];omega : v p z < v p (-s)),vneg,es]⟩

theorem sumShell (x y z : ZMod n)
    (h : ∀ p : ℕ, p.Prime → SumAt p (v p x) (v p y) (v p z)) :
    ∃ w, O w=O x ∧ O (z-w)=O y := by
  have step (S : Finset ℕ) : ∃ w : ZMod n, ∀ p ∈ S, Nat.Prime p → v p w=v p x ∧ v p (z-w)=v p y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert p S hp ih =>
      obtain ⟨w,hw⟩ := ih
      by_cases pp : p.Prime
      · obtain ⟨k,ka,kb⟩ := localSum pp _ _ (vbound x p) (vbound y p) (h p pp)
        obtain ⟨r,ar,er⟩ := component pp (k-w)
        refine ⟨w+r,fun q hq hpr => ?_⟩
        by_cases ne : q=p
        · subst q
          rw [show k-w-r=k-(w+r) by abel] at er
          have l : v p (z-(w+r)-(z-k))=0 := by rw [show z-(w+r)-(z-k)=k-(w+r) by abel,er]
          exact ⟨(vdiff er).symm.trans ka,(vdiff l).trans kb⟩
        have e := hw q ((mem_insert.mp hq).resolve_left ne) hpr
        rw [vstill (ar q hpr ne),show z-(w+r)=z-w+ -r by abel,vstill (ar.neg q hpr ne)]
        exact e
      exact ⟨w,fun q hq pr => hw q ((mem_insert.mp hq).resolve_left (fun e => pp (e ▸ pr))) pr⟩
  obtain ⟨w,hw⟩ := step n.primeFactors
  have all (p : ℕ) (pp : p.Prime) : v p w=v p x ∧ v p (z-w)=v p y := by
    by_cases d : p ∣ n
    · exact hw p (Nat.mem_primeFactors.mpr ⟨pp,d,NeZero.ne n⟩) pp
    have ze (j : ZMod n) : v p j=0 := Nat.eq_zero_of_le_zero ((vbound j p).trans
      (Nat.factorization_eq_zero_of_not_dvd d).le)
    simp [ze]
  exact ⟨w,vsame fun p pp => (all p pp).1,vsame fun p pp => (all p pp).2⟩

theorem twoCover (hx : Live f x) (hy : Live f y)
    (h : ∀ p : ℕ, p.Prime → SumAt p (v p x) (v p y) (v p z)) : Reach f 2 z := by
  obtain ⟨w,wa,wb⟩ := sumShell _ _ _ h
  simpa using twoR (shell hx wa.symm) (shell hy wb.symm)

theorem doubleCover (hx : Live f x)
    (h : ∀ p : ℕ, p.Prime → v p z ≤ v p x) (dy : v 2 x=0 ∨ v 2 z < v 2 x) : Reach f 2 z := by
  apply twoCover hx hx
  intro p pp
  exact .inr (.inr ⟨rfl,h p pp,or_iff_not_imp_left.mpr fun ne => by rw [not_not.mp ne];exact dy⟩)

theorem tripleCover (hx : Live f x)
    (h : ∀ p : ℕ, p.Prime → v p z ≤ v p x) (dy : v 2 z = v 2 x) : Reach f 3 z := by
  have w : Reach f 2 (z-x) := by
    apply doubleCover hx (fun p pp => (vsub p z x).trans (max_le (h _ pp) le_rfl))
    by_cases e : v 2 x=0
    · exact .inl e
    rw [sub_eq_add_neg]
    exact .inr (lowerTwo dy (vneg 2 x) (by omega))
  simpa using (oneR hx).add w

end Classification
