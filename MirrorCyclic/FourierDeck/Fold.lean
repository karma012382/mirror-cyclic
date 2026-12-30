import MirrorCyclic.FourierDeck.Shape
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2200
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FourierDeck
open Finset IsCyclotomicExtension DeckFiber Witness2880
variable {n : ℕ} [NeZero n]
attribute [local instance 2000] CyclotomicField.algebra

variable {p q A B C D : ℕ} {f g : Word n} {t s : Slope n} {a b c d : ZMod n}
def L (p : ℕ) (x : ZMod n) := O ((p : ZMod n)*x)
theorem lLeft (pp : p.Prime) (e : O a=p^2*A) : L p a=p*A := by
  rw [L,O,← nsmul_eq_mul,addOrderOf_nsmul]
  change O a / (O a).gcd p = p*A
  rw [e,sq,mul_assoc,Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right ..),Nat.mul_div_cancel_left _ pp.pos]
theorem lRight (pp : p.Prime) (co : p.Coprime (q*C)) (e : O c=q*C ∨ O c=p*(q*C)) :
    L p c=q*C := by
  rw [L,O,← nsmul_eq_mul,addOrderOf_nsmul]
  change O c / (O c).gcd p = q*C
  rcases e with e|e
  · rw [e,co.symm.gcd_eq_one,Nat.div_one]
  rw [e,Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right ..),Nat.mul_div_cancel_left _ pp.pos]

structure FourRows (f : Word n) (p q A B C D : ℕ) : Prop extends Shape n p q A B C D where
  a : ∃ x, Live f x ∧ L p x=p*A
  b : ∃ x, Live f x ∧ L p x=p*B
  c : ∃ x, Live f x ∧ L p x=q*C
  d : ∃ x, Live f x ∧ L p x=q*D
  left : ∀ x, Live f x → p ∣ L p x → L p x=p*A ∨ L p x=p*B
  right : ∀ x, Live f x → q ∣ L p x → L p x=q*C ∨ L p x=q*D

theorem form (H : Both f t s) (neg : ¬PosOdd n) (pp : p.Prime) (qq : q.Prime)
    (v : Gap f t (p^2) a b) (w : Gap f s q c d) :
    ∃ A B C D, Shape n p q A B C D ∧ L p a=p*A ∧ L p b=p*B ∧ L p c=q*C ∧ L p d=q*D := by
  have o := H.orders pp qq (by decide : 0<2) (by decide : 0<1) v (by simpa using w)
  obtain ⟨A,B,C,D,h,la,lb,lc,ld⟩ := shape o neg
  have co := h.co.coprime_mul_right.coprime_mul_right
  rw [mul_right_comm q C D] at co
  have cd := co.coprime_mul_right_right
  rw [mul_right_comm q D C] at co
  exact ⟨_,_,_,_,h,lLeft pp la,lLeft pp lb,lRight pp co.coprime_mul_right_right lc,lRight pp cd ld⟩

theorem fourRows (H : Both f t s) (neg : ¬PosOdd n) (pp : p.Prime) (qq : q.Prime)
    (v : Gap f t (p^2) a b) (w : Gap f s q c d) :
    ∃ A B C D, FourRows f p q A B C D := by
  obtain ⟨A,B,C,D,h,e1,e2,e3,e4⟩ := form H neg pp qq v w
  have mult {i j k l : ZMod n} (u : Gap f t (p^2) i j) (z : Gap f s q k l) :
      L p i*L p j*(L p k*L p l)=q*n := by
    obtain ⟨R,S,T,U,h,r,s,t,z⟩ := form H neg pp qq u z
    rw [r,s,t,z,h.size,sq]; ac_rfl
  have eq := mult v w
  have pos (x : ZMod n) : 0 < L p x := op _
  refine ⟨A,B,C,D,h,⟨a,v.left.1,e1⟩,⟨b,v.right.1,e2⟩,⟨c,w.left.1,e3⟩,⟨d,w.right.1,e4⟩,?_,?_⟩
  · intro x hx px
    have ax : Active f (p^2) x := ⟨hx,(foldP x pp).mp px⟩
    by_cases e : t x ≡ t b [MOD p^2]
    · have g : Gap f t (p^2) a x := ⟨v.left,ax,fun u => v.diff (u.trans e)⟩
      exact Or.inr ((Nat.eq_of_mul_eq_mul_left (pos a)
        (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pos c) (pos d)) ((mult g w).trans eq.symm))).trans e2)
    have g : Gap f t (p^2) x b := ⟨ax,v.right,e⟩
    exact Or.inl ((Nat.eq_of_mul_eq_mul_right (pos b)
      (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pos c) (pos d)) ((mult g w).trans eq.symm))).trans e1)
  · intro x hx qx
    have co := h.co.coprime_mul_right.coprime_mul_right.coprime_mul_right_right.coprime_mul_right_right
    have ax : Active f q x := ⟨hx,(foldQ x qq co).mp qx⟩
    by_cases e : s x ≡ s d [MOD q]
    · have g : Gap f s q c x := ⟨w.left,ax,fun u => w.diff (u.trans e)⟩
      exact Or.inr ((Nat.eq_of_mul_eq_mul_left (pos c)
        (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos a) (pos b)) ((mult v g).trans eq.symm))).trans e4)
    have g : Gap f s q x d := ⟨ax,w.right,e⟩
    exact Or.inl ((Nat.eq_of_mul_eq_mul_right (pos d)
      (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos a) (pos b)) ((mult v g).trans eq.symm))).trans e3)

theorem barDir (u : Data f g) : Dir 3 f (bar f) := by
  intro l len hz
  have h := u.tr l (by omega) hz
  rw [← u.dir _ len hz,← u.rev _ len hz] at h
  exact (add_left_cancel h).symm

theorem localSlope (od : Odd n) (ch : Chart f g t) (u : Dir 3 f g)
    (ha : Live f a) (hb : Live f b) (d : O a ∣ O b) : t a ≡ t b [MOD O a] := by
  obtain ⟨l,hl,dl,el,wl⟩ := pair od ch hb (minusO a d)
  have o : ok f (a::l) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact ha
    exact hl x h
  have z := ch.fix o (u _ (by simp;omega) (by simp [el]))
  rw [show wt t (a::l)=val t a + wt t l by simp [wt],wl,val,neg_mul,← sub_eq_add_neg,sub_eq_zero] at z
  exact (modOrd a).mp z

theorem align (H : Both f t s) (neg : ¬PosOdd n) (bin : Binary f) (pp : p.Prime) (qq : q.Prime)
    (v : Gap f t (p^2) a b) (w : Gap f s q c d) :
    ∀ x, Live f x → p ∣ O x → Plus t s x ≡ Plus t s a [MOD p] := by
  intro x hx px
  have ax : Active f (p^1) x := ⟨hx,by simpa⟩
  have aa : Active f (p^1) a := ⟨v.left.1,dvd_trans (pow_dvd_pow _ (by decide : 1≤2)) v.left.2⟩
  have ww : Gap f s (q^1) c d := by simpa
  apply Nat.ModEq.add
  · by_contra k
    have g : Gap f t (p^1) x a := ⟨ax,aa,by simpa using k⟩
    have e := H.height neg bin pp qq (by decide) (by decide) g ww
    omega
  · by_contra k
    have g : Gap f s p x a := ⟨⟨hx,px⟩,⟨v.left.1,by simpa using aa.2⟩,k⟩
    exact H.apart v g v.left.1 v.left.2 g.right.2

end FourierDeck
