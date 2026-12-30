import MirrorCyclic.FourierDeck.Orders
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

variable {f : Word n} {a b x y : ZMod n} {p i m : ℕ}
def Binary (f : Word n) := ∀ x, f x=0 ∨ f x=1

theorem readBin (hn : 0<n) (X : Fin n → Bool) : Binary (raw (n:=n) (Construction.read hn X)) := by
  intro x
  unfold raw Construction.read
  split <;> simp

theorem rectangle (A B : ZMod n) (h : ∀ k, Live f k → k*A=0 ∨ k*B=0) (x : ZMod n) :
    f x + f (x+A+B) = f (x+A) + f (x+B) := by
  apply Nat.cast_injective (R:=K n)
  apply mul_left_cancel₀ n0
  rw [Nat.cast_add,Nat.cast_add,mul_add,mul_add,← inv,← inv,← inv,← inv,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hk : Live f k
  · rcases h k hk with ha|hb
    · simp only [mul_neg,mul_add,ha,add_zero,add_comm]
    · simp only [mul_neg,mul_add,hb,add_zero,add_comm]
  simp [not_ne_iff.mp hk]

theorem transfer (A B : ZMod n) (h : ∀ k, Live f k → k*A=0 ∨ k*B=0)
    (e : f x ≠ f (x+A)) : f (x+B) ≠ f (x+B+A) := by
  have a := rectangle A B h x
  rw [add_right_comm x] at a
  omega

theorem changed (hx : Live f x) (ne : x*a≠0) : ∃ y, f y≠f (y+a) := by
  by_contra! h
  have e := shift f x a
  simp_rw [add_comm a _,← h] at e
  have c : ft f x * 1=ft f x * E (x * -a) := (mul_one _).trans e
  exact ne (by simpa using Eone.mp (mul_left_cancel₀ (show ft f x ≠ 0 from hx) c).symm)

theorem axis (pp : Nat.Prime p) (hi : 0 < i) (u : Active f (p^i) a) :
    ∃ A : ZMod n, (∀ x, x*A≠0 → p^i ∣ O x) ∧ ∃ x, f x≠f (x+A) := by
  let m := (n/p^n.factorization p)*p^(i-1)
  have dn := dvd_trans u.2 (on a)
  have le := (pp.pow_dvd_iff_le_factorization (NeZero.ne _)).mp dn
  have dp : p^n.factorization p ∣ n := (pp.pow_dvd_iff_le_factorization (NeZero.ne _)).mpr le_rfl
  have mp : m≠0 := Nat.mul_ne_zero
    (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dp) (NeZero.pos n)).ne' (pow_ne_zero _ pp.ne_zero)
  have mv : m.factorization p = i-1 := by
    unfold m
    rw [Nat.factorization_mul (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dp) (NeZero.pos n)).ne'
      (pow_ne_zero _ pp.ne_zero),Nat.factorization_div dp,Nat.factorization_pow,Nat.factorization_pow]
    simp [pp.factorization_self]
  refine ⟨m,?_,changed u.1 (fun e => ?_)⟩
  · intro x v
    by_contra bad
    apply v
    apply (ord_dvd x m).mp
    apply (Nat.factorization_le_iff_dvd (op x).ne' mp).mp
    intro q
    by_cases w : q=p
    · subst q
      rw [mv]
      rw [pp.pow_dvd_iff_le_factorization (op x).ne'] at bad
      omega
    have k := (Nat.factorization_le_iff_dvd (op x).ne' (NeZero.ne n)).mpr (on x) q
    apply le_trans k
    have l : (n/p^n.factorization p).factorization q = n.factorization q := by
      rw [Nat.factorization_div dp,Nat.factorization_pow,pp.factorization]
      simp [Ne.symm w]
    rw [← l]
    exact (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dp)
      (NeZero.pos n)).ne' mp).mpr (dvd_mul_right _ _) q
  · have w := (pp.pow_dvd_iff_le_factorization mp).mp (dvd_trans u.2 ((ord_dvd a m).mpr e))
    omega

theorem copProd {s : Finset (ZMod n)} {m : ℕ} (h : ∀ x ∈ s, m.Coprime (O x)) :
    m.Coprime (∏ x ∈ s, O x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx]
    exact (h x (mem_insert_self _ _)).mul_right (ih fun y hy => h y (mem_insert_of_mem hy))

theorem bitgrid {a b c d : ℕ} (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1) (e : a+d=b+c) (ab : a≠b) (ac : a≠c) : False := by
  let A : Bool → ℕ := fun i => if i then b else a
  let B : Bool → ℕ := fun j => if j then c else a
  let F : Bool → Bool → Bool := fun i j => decide ((if i then (if j then d else b)
    else (if j then c else a))=1)
  have r : ∀ i j, bit (F i j)+a=A i+B j := by
    intro i j
    cases i <;> cases j <;> simp [F,A,B,bit] <;> split <;> omega
  exact ac (Construction.rectangle A B F a r (fun u => ab (u false true)) false true)

theorem meeting {q j : ℕ} (pp : p.Prime) (qq : q.Prime) (hi : 0 < i) (hj : 0 < j)
    (u : Active f (p^i) a) (v : Active f (q^j) b)
    (sep : ∀ k, Active f (p^i) k → ¬q^j ∣ O k)
    (h : ∀ x y, Active f (p^i) x → Active f (q^j) y → Nat.Coprime (O x) (O y)) :
    ∃ z A B, f z≠f (z+A) ∧ f z≠f (z+B) ∧ f z + f (z+A+B) = f (z+A)+f (z+B) := by
  classical
  obtain ⟨A,hA,x,ex⟩ := axis pp hi u
  obtain ⟨B,hB,y,ey⟩ := axis qq hj v
  let U := univ.filter (Active f (p^i))
  let V := univ.filter (Active f (q^j))
  let r := ∏ i ∈ U, O i
  let s := ∏ i ∈ V, O i
  have co : r.Coprime s := copProd (s:=V) fun j hj =>
    (copProd (s:=U) fun i hi => (h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2).symm).symm
  have co' : IsCoprime (r : ZMod n) (s : ZMod n) := by simpa using co.isCoprime.map (Int.castRingHom (ZMod n))
  obtain ⟨l,w,e⟩ := co'
  let t := (y-x)*l
  let z := (x-y)*w
  have eq : y+z*s = x+t*r := by
    have u := congrArg ((y-x)*·) e
    dsimp [z,t]
    linear_combination -u
  have cx := transfer A (t*r) (f:=f) (fun k hk => by
    by_cases a : k*A=0
    · exact Or.inl a
    right
    rw [mul_comm t,← mul_assoc,(ord_dvd k r).mp
      (dvd_prod_of_mem O (mem_filter.mpr ⟨mem_univ k,hk,hA k a⟩)),zero_mul]) ex
  have cy := transfer B (z*s) (f:=f) (fun k hk => by
    by_cases a : k*B=0
    · exact Or.inl a
    right
    rw [mul_comm z,← mul_assoc,(ord_dvd k s).mp
      (dvd_prod_of_mem O (mem_filter.mpr ⟨mem_univ k,hk,hB k a⟩)),zero_mul]) ey
  rw [eq] at cy
  have w := rectangle A B (f:=f) (fun k hk => or_iff_not_imp_left.mpr fun d =>
    Classical.byContradiction fun e => sep k ⟨hk,hA k d⟩ (hB k e)) (x+t*r)
  exact ⟨x+t*r,A,B,cx,cy,w⟩

theorem mixed {q j : ℕ} (bin : Binary f) (pp : p.Prime) (qq : q.Prime) (hi : 0 < i) (hj : 0 < j)
    (u : Active f (p^i) a) (v : Active f (q^j) b)
    (sep : ∀ k, Active f (p^i) k → ¬q^j ∣ O k) :
    ∃ x y, Active f (p^i) x ∧ Active f (q^j) y ∧ ¬Nat.Coprime (O x) (O y) := by
  classical
  by_contra! h
  obtain ⟨z,A,B,cx,cy,w⟩ := meeting pp qq hi hj u v sep h
  exact bitgrid (bin z) (bin (z+A)) (bin (z+B)) (bin (z+A+B)) w cx cy

end FourierDeck
