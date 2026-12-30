import MirrorCyclic.Classification.Cube
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {A B C : ZMod n} {a b c r : ℕ}
theorem activeFlip (_cap : n.factorization 2≤1) (M : ℕ) (eq : n=2*M) (od : Odd M)
    (uni : ∀ k l, Live f k → Live f l → k*A≠0 → l*A≠0 → v 2 k=v 2 l)
    (nz : f x ≠ f (x+A)) : f (x+M)≠f (x+M+A) := by
  have unit (k : ZMod n) : E (k* -(M:ZMod n))=1 ↔ v 2 k=0 := by
    rw [Eone,mul_neg,neg_eq_zero,← ord_dvd]
    constructor
    · intro d
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun e => (Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr (e.trans d))
    intro v0
    have co : (O k).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => by have := (Nat.prime_two.dvd_iff_one_le_factorization (op k).ne').mp h;unfold v at v0;omega)).symm
    exact co.dvd_of_dvd_mul_left (by rw [← eq];exact on k)
  have split (k : ZMod n) : E (k* -(M:ZMod n))=1 ∨ E (k* -(M:ZMod n))= -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [sq,← Eadd,← mul_add,← two_mul,mul_neg,← Nat.cast_ofNat (R:=ZMod n) (n:=2),← Nat.cast_mul,
      ← eq,ZMod.natCast_self,neg_zero,mul_zero,E0,one_pow]
  by_cases h : ∃ k, Live f k ∧ k*A≠0 ∧ v 2 k=0
  · obtain ⟨k,hk,kA,kv⟩ := h
    have s : plus (slide f A) (slide f M)=plus f (slide f (M+A)) := by
      apply ft_ext;intro l
      simp only [ft_plus,ft_sl,neg_add,mul_add,Eadd]
      by_cases hl : Live f l
      · by_cases u : l*A=0
        · rw [mul_neg l A,u,neg_zero,E0];ring
        rw [(unit l).mpr ((uni l k hl hk u kA).trans kv)];ring
      rw [not_ne_iff.mp hl];ring
    have a := congrFun s x;simp only [plus,slide,← add_assoc] at a;omega
  have s : plus f (slide f M)=plus (slide f A) (slide f (M+A)) := by
    apply ft_ext;intro l
    simp only [ft_plus,ft_sl,neg_add,mul_add,Eadd]
    by_cases hl : Live f l
    · by_cases u : l*A=0
      · rw [mul_neg l A,u,neg_zero,E0];ring
      rw [(split l).resolve_left fun a => h ⟨_,hl,u,(unit l).mp a⟩];ring
    rw [not_ne_iff.mp hl];ring
  have a := congrFun s x;simp only [plus,slide,← add_assoc] at a;omega

theorem antiSlots (cap : n.factorization 2≤1)
    (bf : Binary f) (AB : DisjointAt f A B) (AC : DisjointAt f A C) (BC : DisjointAt f B C)
    (la : f x≠f (x+A)) (lb : f y≠f (y+B))
    (aa : 1<a) (ab : a.Coprime b) (ac : a.Coprime c)
    (da : A*a=0) (db : B*b=0) (dc : C*c=0)
    (trivial : ∀ k, Live f k → k*A=0 → k*B=0 → k*C=0 → O k ∣ 2)
    (uni : ∀ k l, Live f k → Live f l → k*A≠0 → l*A≠0 → v 2 k=v 2 l) : False := by
  let F := total3 f a b c A B C
  have per : Period F 2 := by
    apply (spectral _).mpr
    intro k hk
    obtain ⟨u,l⟩ := rowKill hk da
    obtain ⟨v,m⟩ := rowKill u db
    obtain ⟨w,r⟩ := rowKill v dc
    exact trivial k w l m r
  have sep (x : ZMod n) (h : f x≠f (x+A)) : F x≠F y := by
    intro eq
    apply totTest bf AB AC h aa ab ac
    change a ∣ F x
    rw [eq];unfold F
    rw [totSwap,totFlat bf AB.sym BC lb];exact dvd_mul_right ..
  obtain ⟨t,M,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  have le : t≤1 := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne n)).mp (show 2^t ∣ n by rw [eq];exact dvd_mul_right ..)
    omega
  have each (x : ZMod n) (h : f x≠f (x+A)) : f (x+1)≠f (x+1+A) ∨ F (x+1)≠F y := by
    have e : ∃ k : ℕ, (if t=0 then n else M)=1+2*k := by
      split
      · subst t;simp at eq;rw [eq];obtain ⟨k,hk⟩ := od;exact ⟨k,by omega⟩
      obtain ⟨k,hk⟩ := od;exact ⟨k,by omega⟩
    obtain ⟨k,hk⟩ := e
    have l : f (x+↑(if t=0 then n else M))≠f (x+↑(if t=0 then n else M)+A) := by
      split
      · simpa using h
      exact activeFlip cap M (by rw [show t=1 by omega,pow_one] at eq;exact eq) od uni h
    rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_one,← add_assoc] at l
    exact .inr (by have q := sep _ l;rw [periodAdd per] at q;exact q)
  have v := (each x la).elim (sep _) id
  have either : F y=F x ∨ F y=F (x+1) := by
    have u := periodAdd per x ((y-x).val/2)
    have w := periodAdd per (x+1) ((y-x).val/2)
    have q : y=x+↑((y-x).val%2)+↑(2:ℕ)*↑((y-x).val/2) := by
      rw [add_assoc,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val];abel
    rcases (by omega : (y-x).val%2=0 ∨ (y-x).val%2=1) with h|h
    · rw [h,Nat.cast_zero,add_zero] at q;exact .inl (by rw [q];exact u)
    rw [h,Nat.cast_one] at q;exact .inr (by rw [q];exact w)
  exact either.elim (Ne.symm (sep x la)) (Ne.symm v)

end Classification
