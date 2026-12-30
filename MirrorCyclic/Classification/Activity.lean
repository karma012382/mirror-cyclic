import MirrorCyclic.Classification.TallCorner
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {A B T : ZMod n} {a : ℕ}
def Along (p : ℕ) (T : ZMod n) := ∀ k : ZMod n, k*T≠0 → 0<v p k
def Act (f : Word n) (p : ℕ) (x : ZMod n) := ∃ T, Along p T ∧ f x ≠ f (x+T)
theorem Along.sub (u : Along p A) (w : Along p B) : Along p (A-B) := by
  intro k h
  by_contra! no
  have ha : k*A=0 := by_contra (fun l => (not_lt_of_ge no) (u k l))
  have hb : k*B=0 := by_contra (fun l => (not_lt_of_ge no) (w k l))
  exact h (by rw [mul_sub,ha,hb,sub_zero])

theorem Act.shift (a : Act f p x) (le : Along p T) : Act f p (x+T) := by
  obtain ⟨A,h,u⟩ := a
  by_cases e : f (x+T)=f x
  · exact ⟨A-T,h.sub le,by rw [e,show x+T+(A-T)=x+A by abel];exact u⟩
  exact ⟨0-T,(show Along p (0:ZMod n) by simp [Along]).sub le,by simpa using e⟩

theorem Act.move (a : Act f p x)
    (kill : ∀ k, Live f k → 0<v p k → k*T=0) : Act f p (x+T) := by
  obtain ⟨A,h,u⟩ := a
  have R := rectangle A T (f:=f) (fun k lk => or_iff_not_imp_left.mpr fun e => kill k lk (h k e)) x
  exact ⟨A,h,by rw [add_right_comm];omega⟩

theorem Act.step (pp : p.Prime) (sp : n.factorization p≤1) (a : Act f p x)
    (cut : ∀ k, Live f k → 0<v p k → O k ∣ m*p) (j : ZMod n) : Act f p (x+m*j) := by
  obtain ⟨u,au,du⟩ := component pp ((m:ZMod n)*j)
  have opu : O u ∣ p^1 := (va pp).mpr ⟨au,(vbound _ _).trans sp⟩
  rw [pow_one,ord_dvd] at opu
  have van (w : ZMod n) (l : v p w=0) (h : w*(p:ZMod n)=0) : w=0 := by
    have d : O w ∣ p^1 := by rw [pow_one,ord_dvd,h]
    apply zeroV
    intro t pt
    by_cases ne : t=p
    · rwa [ne]
    exact ((va pp).mp d).1 t pt ne
  have al : Along p u := by
    intro k ne
    by_contra! no
    exact ne (van _ (by have := vmul p k u;omega) (by rw [mul_assoc,opu,mul_zero]))
  rw [show x+m*j=x+(m*j-u)+u by abel]
  apply Act.shift _ al
  apply a.move
  intro k lk pk
  have eq := (ord_dvd ..).mp (cut k lk pk)
  apply van
  · rw [mul_comm];have := vmul p ((m:ZMod n)*j-u) k;omega
  rw [Nat.cast_mul] at eq
  rw [mul_sub,sub_mul,mul_assoc k u,opu,mul_zero,sub_zero,← mul_assoc,mul_right_comm,mul_assoc k,eq,zero_mul]

theorem actMeet (pp : p.Prime) (qq : q.Prime) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
    (A : Act f p x) (B : Act g q y)
    (cf : ∀ k, Live f k → 0<v p k → O k ∣ (4*a)*p)
    (cg : ∀ k, Live g k → 0<v q k → O k ∣ (4*b)*q)
    (co : a.Coprime b) (u : x.val%4=y.val%4) : ∃ z, Act f p z ∧ Act g q z := by
  obtain ⟨v,d⟩ := (show x.val ≡ y.val [MOD 4] from u).dvd
  have diff := congrArg (Int.cast : ℤ → ZMod n) d
  push_cast at diff;rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at diff
  have bez := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab a b)
  rw [co.gcd_eq_one] at bez;push_cast at bez
  refine ⟨_,A.step pp sp cf (a.gcdA b*v),?_⟩
  have eq : x+↑(4*a)*(↑(a.gcdA b)*v)=y+↑(4*b)*(-↑(a.gcdB b)*v) := by
    push_cast;linear_combination -diff - 4*(v:ZMod n)*bez
  rw [eq];exact B.step qq sq cg _

end Classification
