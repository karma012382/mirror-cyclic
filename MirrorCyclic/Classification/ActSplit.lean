import MirrorCyclic.Classification.Activity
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
def SplitAt (f : Word n) (p : ℕ) (A B : ZMod n) :=
  ∀ k, Live f k → 0<v p k → (k*A=0 ↔ k*B≠0)
theorem SplitAt.flip (d : SplitAt f p A B) : SplitAt f p B A := by
  intro k lk pk;have := d k lk pk;tauto

theorem splitIdentity (da : A*a=0) (db : B*b=0) (d : SplitAt f p A B)
    (h : Along p T) (x : ZMod n) :
    b*row f a A (x+T)+a*row f b B (x+T)+(a*b)*f x=
    b*row f a A x+a*row f b B x+(a*b)*f (x+T) := by
  let U := row f a A;let V := row f b B
  let W := plus (scale b U) (scale a V)
  have eq : plus (slide W T) (scale (a*b) f)=plus W (scale (a*b) (slide f T)) := by
    apply ft_ext;intro k
    conv_lhs => rw [ft_plus,ft_sl,ft_sc]
    conv_rhs => rw [ft_plus,ft_sc,ft_sl]
    by_cases l : k*T=0
    · rw [mul_neg,l,neg_zero,E0,mul_one,mul_one]
    have r : ft W k=(↑(a*b:ℕ):K n)*ft f k := by
      unfold W U V;rw [ft_plus,ft_sc,ft_sc,Nat.cast_mul]
      by_cases lk : Live f k
      · by_cases va : k*A=0
        · rw [ft_keep _ _ va,ft_kill _ b ((d k lk (h k l)).mp va) (by rw [mul_assoc,db,mul_zero])];ring
        have vb : k*B=0 := by_contra (fun u => va ((d k lk (h k l)).mpr u))
        rw [ft_keep _ _ vb,ft_kill _ a va (by rw [mul_assoc,da,mul_zero])];ring
      rw [ft_row,ft_row,not_ne_iff.mp lk];ring
    rw [r,mul_assoc,add_comm]
  exact congrFun eq x

theorem splitFull (bf : Binary f) (da : A*a=0) (db : B*b=0) (co : a.Coprime b)
    (ap : 0<a) (d : SplitAt f p A B) (h : Along p T)
    (ne : row f a A x≠row f a A (x+T)) :
    row f a A x=a*f x ∧ row f a A (x+T)=a*f (x+T) := by
  have eq := splitIdentity da db d h x
  have c : b*row f a A (x+T) ≡ b*row f a A x [MOD a] := by
    simp only [mul_assoc] at eq
    simpa [Nat.ModEq,Nat.add_mod] using congrArg (· % a) eq
  have sat := Nat.ModEq.cancel_left_of_coprime co c
  have u := saturate A T bf x ne sat
  have v := saturate A (-T) bf (x+T) (by simpa using ne.symm) (by simpa using sat.symm)
  have full (s : ZMod n) (t : row f a A s=0 ∨ row f a A s=a) : row f a A s=a*f s := by
    unfold row
    simpa using (sum_congr (rfl : range a=range a) (fun i hi => extreme bf ap t i (mem_range.mp hi)) :
      ∑ i ∈ range a, f (s+A*i)=∑ _i ∈ range a, f s)
  exact ⟨full _ u,full _ v⟩

theorem splitDisjoint (bf : Binary f) (da : A*a=0) (db : B*b=0) (co : a.Coprime b)
    (ap : 0<a) (bp : 0<b) (d : SplitAt f p A B)
    (u : Act (row f a A) p x) (w : Act (row f b B) p x) : False := by
  have no (x T : ZMod n) (h : Along p T) (l : row f a A x≠row f a A (x+T))
      (r : row f b B x≠row f b B (x+T)) : False := by
    obtain ⟨u,v⟩ := splitFull bf da db co ap d h l
    obtain ⟨j,k⟩ := splitFull bf db da co.symm bp d.flip h r
    have e := splitIdentity da db d h x
    rw [u,v,j,k,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,mul_comm b a] at e
    rw [u,v] at l
    have := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ap bp) (show a*b*f x=a*b*f (x+T) by omega)
    exact l (by rw [this])
  obtain ⟨S,hs,ls⟩ := u;obtain ⟨T,ht,lt⟩ := w
  by_cases u : row f b B x=row f b B (x+S)
  · by_cases w : row f a A x=row f a A (x+T)
    · apply no (x+S) (T-S) (ht.sub hs)
      · rw [show x+S+(T-S)=x+T by abel,← w];exact ls.symm
      rw [show x+S+(T-S)=x+T by abel,← u];exact lt
    exact no _ _ ht w lt
  exact no _ _ hs ls u

end Classification
