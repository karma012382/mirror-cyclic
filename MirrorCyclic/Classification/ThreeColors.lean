import MirrorCyclic.Classification.Antipode
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {k l w : ZMod n} {r s : ℕ}
theorem threeColors (e : Exchange f g (bar g)) (a : Fail f g 3 2 x)
    (lk : Live f k) (ll : Live f l) (lw : Live f w)
    (kl : Construction.disj (Color f 3 (L 3 k)) (Color f 3 (L 3 l)))
    (kw : Construction.disj (Color f 3 (L 3 k)) (Color f 3 (L 3 w)))
    (lw' : Construction.disj (Color f 3 (L 3 l)) (Color f 3 (L 3 w))) : False := by
  obtain ⟨s,P⟩ := lowFlat e.first a
  obtain ⟨t,Q⟩ := lowPass e a
  let b := (s+t).val
  let u := ZMod.castHom a.dv (ZMod 3) (-1-(b:ZMod n))
  have transport (z k : ZMod n) (v : Live (slice f 3 z) k) : Live (slice f 3 (-1-(b:ZMod n)-z)) k := by
    have L : Live (slice (slide (bar g) t.val) 3 z) k := by rw [ZMod.natCast_zmod_val];exact (Q.sliceNorm z).live v
    have H := reflectSlice L
    apply (P.sliceNorm _).rev.live
    have eq : slice (slide g s) 3 (-1-(b:ZMod n)-z)=slice g 3 (-1-(↑t.val:ZMod n)-z) := by
      funext i;unfold slice slide b;rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];congr 1;ring
    rw [show (3:ℕ)^(2-1)=3 by decide,eq];exact H
  have labels (t : ZMod n) (l : Live f t) : Construction.labelSet 3 u.val (Color f 3 (L 3 t)) :=
    label a.dv ⟨_,l,rfl⟩ transport rfl
  obtain ⟨i,hi,I⟩ := Construction.representative (labels k lk)
  obtain ⟨j,hj,J⟩ := Construction.representative (labels l ll)
  obtain ⟨m,hm,M⟩ := Construction.representative (labels w lw)
  have same : ∀ s x y z : Fin 3, Witness121275.orbit 3 s x=Witness121275.orbit 3 s y ∨
      Witness121275.orbit 3 s x=Witness121275.orbit 3 s z ∨ Witness121275.orbit 3 s y=Witness121275.orbit 3 s z := by decide
  rcases same ⟨u.val,u.val_lt⟩ ⟨i,hi⟩ ⟨j,hj⟩ ⟨m,hm⟩ with t|t|t
  · exact kl _ I (t.symm ▸ J)
  · exact kw _ I (t.symm ▸ M)
  exact lw' _ J (t.symm ▸ M)

theorem auxStep (f : Word n) (pp : p.Prime) (i : ℕ) :
    ∃ A : ZMod n, ∃ j : ℕ, A*(↑(p^j):ZMod n)=0 ∧ (∀ w, Live f w → (w*A=0 ↔ v p w ≤ i)) := by
  by_cases h : ∃ w, Live f w ∧ i<v p w
  · obtain ⟨w,l,j⟩ := h
    obtain ⟨A,t,_,da,ta,_⟩ := stepAxis pp l j
    exact ⟨A,t,da,fun w _ => ta w⟩
  push Not at h
  exact ⟨0,0,by simp,fun w l => by simp [h w l]⟩

theorem noSplit (bf : Binary f) (cap : n.factorization 2≤1)
    (pp : p.Prime) (qq : q.Prime) (rr : r.Prime) (pq : p≠q) (pr : p≠r)
    (lk : Live f k) (ik : i<v p k) (ll : Live f l) (jl : j<v q l)
    (sep : ∀ z, Live f z → (i<v p z → v q z≤j ∧ v r z≤b ∧ v 2 z=v 2 k) ∧
      (j<v q z → v r z≤b) ∧ (v p z≤ i → v q z≤j → v r z≤b → O z ∣ 2)) : False := by
  obtain ⟨A,a,aa,da,ta,x,la⟩ := stepAxis pp lk ik
  obtain ⟨B,c,_,db,tb,y,lb⟩ := stepAxis qq ll jl
  obtain ⟨C,d,dc,tc⟩ := auxStep f rr b
  apply antiSlots cap bf (A:=A) (B:=B) (C:=C) _ _ _ la lb aa
    (Nat.coprime_pow_primes _ _ pp qq pq) (Nat.coprime_pow_primes _ _ pp rr pr) da db dc
  · exact fun t l x y z => (sep _ l).2.2 ((ta _).mp x) ((tb _).mp y) ((tc _ l).mp z)
  · intro u w hu hw a b
    simp only [Ne,ta] at a b;rw [(sep u hu).1 (by omega)|>.2.2,(sep w hw).1 (by omega)|>.2.2]
  · intro t l;rw [ta,tb];have := (sep t l).1;omega
  · intro t l;rw [ta,tc t l];have := (sep t l).1;omega
  intro t l;rw [tb,tc t l];have := (sep t l).2.1;omega

end Classification
