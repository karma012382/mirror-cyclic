import MirrorCyclic.Classification.HighExclude
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w : ZMod n} {r : ℕ} {V : K n}
theorem Pass.hop (P : Pass f g (2^b)) (lk : Live f k) (hi : b<v 2 k) (dx : O x ∣ 2^b) :
    Live f (k+x) ∧ ratio f g (k+x)=ratio f g k := by
  obtain ⟨ax,vx⟩ := (va Nat.prime_two).mp dx
  have H := shiftShell lk ax (vleft (vx.trans_lt hi))
  exact ⟨H,P.pair _ _ H lk (by rw [dropAdd,drop0.mpr dx,add_zero])⟩

theorem Pass.hopList (P : Pass f g (2^b)) (L : List (ZMod n)) (okL : ok f L)
    (hi : b<v 2 L.sum) (dx : O x ∣ 2^b) :
    ∃ T, ok f T ∧ T.length=L.length ∧ T.sum=L.sum+x ∧ muls f g T=muls f g L := by
  induction L with
  | nil => simp at hi
  | cons k l ih =>
    have lk := okL k (by simp)
    have ol : ok f l := fun t h => okL t (by simp [h])
    simp only [List.sum_cons] at hi
    by_cases h : b<v 2 k
    · obtain ⟨L,R⟩ := P.hop lk h dx
      exact ⟨(k+x)::l,by intro t ht;rcases List.mem_cons.mp ht with rfl|u;assumption;exact ol _ u,
        rfl,by simp [add_right_comm],by simp [muls,R]⟩
    obtain ⟨T,o,len,s,prod⟩ := ih ol (by have := vadd 2 k l.sum;omega)
    exact ⟨k::T,by intro t ht;rcases List.mem_cons.mp ht with rfl|u;assumption;exact o _ u,
      by simp [len],by simp [s,add_assoc],by unfold muls at prod;simp [muls,prod]⟩

theorem Mark.topShift (M : Mark f g p i z V) (P : Pass f g (2^b))
    (pp : p.Prime) (p2 : p≠2) (hi : b<v 2 z) (eq : dropF (2^b) z=dropF (2^b) w) :
    Mark f g p i w V := by
  have dx : O (w-z) ∣ 2^b := drop0.mp (by rw [dropSub,eq,sub_self])
  obtain ⟨k,l,lk,ik,ol,len,s,prod⟩ := M
  by_cases h : b<v 2 k
  · obtain ⟨L,R⟩ := P.hop lk h dx
    refine ⟨_,l,L,?_,ol,len,by rw [add_right_comm,s];abel,by rw [R,prod]⟩
    rw [vstill (((va Nat.prime_two).mp dx).1 p pp p2)]
    exact ik
  obtain ⟨T,o,d,t,r⟩ := P.hopList l ol (by have := vadd 2 k l.sum;rw [s] at this;omega) dx
  exact ⟨k,T,lk,ik,o,by omega,by rw [t,← add_assoc,s];abel,by rw [r,prod]⟩

theorem Pass.nullMark (P : Pass f g m) (M : Mark f g p i z V) (e : dropF m z=0) : V=1 := by
  obtain ⟨a,l,la,_,hl,len,s,rfl⟩ := M
  subst z
  rcases l with _|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩
  · simp only [List.sum_nil,add_zero] at e
    have t := P.tri a a a la la la (by rw [e,zero_add])
    simpa [muls] using (mul_left_cancel₀ (P.norm.nz la) (t.trans (mul_one _).symm))
  · have lb := hl b (by simp)
    simp only [List.sum_cons,List.sum_nil,add_zero,dropAdd] at e
    have step := P.pair a (-b) la (negLive lb) (by rw [dropNeg];exact eq_neg_of_add_eq_zero_left e)
    simp only [muls,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,step];rw [mul_comm,P.norm.inv lb]
  · have lb := hl b (by simp);have lc := hl c (by simp)
    simp only [List.sum_cons,List.sum_nil,add_zero,dropAdd,← add_assoc] at e
    have step := P.tri a b (-c) la lb (negLive lc) (by rw [dropNeg];exact eq_neg_of_add_eq_zero_left e)
    simp only [muls,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rw [step,mul_comm,P.norm.inv lc]
  simp at len

end Classification
