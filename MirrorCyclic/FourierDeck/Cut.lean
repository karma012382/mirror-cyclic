import MirrorCyclic.FourierDeck.Phase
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

variable {f g : Word n} {t s : Slope n} {p q i j : ℕ} {a b c d : ZMod n}

def Active (f : Word n) (m : ℕ) (x : ZMod n) := Live f x ∧ m ∣ O x
structure Gap (f : Word n) (t : Slope n) (m : ℕ) (a b : ZMod n) : Prop where
  left : Active f m a
  right : Active f m b
  diff : ¬t a ≡ t b [MOD m]

theorem Gap.rev {m : ℕ} (h : Gap f t m a b) : Gap f t m b a :=
  ⟨h.right,h.left,fun z => h.diff z.symm⟩

theorem Gap.replace {m : ℕ} (h : Gap f t m a b) {x : ZMod n} (xw : Active f m x) :
    ∃ y, Gap f t m x y := by
  by_cases e : t x ≡ t a [MOD m]
  · exact ⟨b,xw,h.right,fun k => h.diff (e.symm.trans k)⟩
  exact ⟨a,xw,h.left,e⟩

theorem allPowers {a b m : ℕ}
    (h : ∀ p k : ℕ, p.Prime → p^k ∣ m → a ≡ b [MOD p^k]) : a ≡ b [MOD m] := by
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  exact fun p k pp d => Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp (h p k pp d))

theorem selectMax (f : Word n) (p : ℕ) :
    ∃ x : ZMod n, ∀ y, Live f y → Live f x ∧ (O y).factorization p ≤ (O x).factorization p := by
  classical
  let l := univ.filter (Live f)
  by_cases h : l.Nonempty
  · obtain ⟨x,hx,m⟩ := exists_max_image l (fun y => (O y).factorization p) h
    exact ⟨x,fun y hy => ⟨(mem_filter.mp hx).2,m y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩⟩
  exact ⟨0,fun y hy => False.elim (h ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩)⟩

theorem pureGap (chart : Chart f g t) (dir : Dir 3 f g) (bad : ∀ z, ¬∀ x, f x=g (x+z)) :
    ∃ p i, Nat.Prime p ∧ 0 < i ∧ ∃ a b, Gap f t (p^i) a b := by
  classical
  by_contra no
  choose pick hp using selectMax f
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset (fun p => t (pick p))
    (fun p => p ^ n.factorization p) n.primeFactors
    (fun p h => pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun p h q k u => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors h)
      (Nat.prime_of_mem_primeFactors k) u)
  apply bad z
  apply move
  intro x
  by_cases hx : Live f x
  · rw [chart.point hx]
    apply congrArg
    apply congrArg E
    apply (modOrd x).mpr
    apply allPowers
    intro p k pp d
    by_cases k0 : k=0
    · simp [k0,Nat.modEq_one]
    have pn := dvd_trans (dvd_trans (dvd_pow_self p k0) d) (on x)
    have zz := (hz p (Nat.mem_primeFactors.mpr ⟨pp,pn,NeZero.ne n⟩)).of_dvd
      (pow_dvd_pow p ((pp.pow_dvd_iff_le_factorization (NeZero.ne n)).mp (dvd_trans d (on x))))
    refine Nat.ModEq.trans ?_ zz.symm
    by_contra w
    have v := hp p x hx
    exact no ⟨p,k,pp,Nat.pos_of_ne_zero k0,x,pick p,⟨hx,d⟩,
      ⟨v.1,(pp.pow_dvd_iff_le_factorization (op _).ne').mpr
        (le_trans ((pp.pow_dvd_iff_le_factorization (op x).ne').mp d) v.2)⟩,w⟩
  have hg : ¬ Live g x := fun v => hx (liveD (f:=g) (g:=f) (fun l a b => (dir l a b).symm) v)
  rw [not_ne_iff.mp hx,not_ne_iff.mp hg,zero_mul]

def Pack (f : Word n) (t : Slope n) (m : ℕ) (z r : ZMod n) :=
  ∃ l : List (ZMod n), ok f l ∧ l.length≤m ∧ l.sum=z ∧ wt t l=r
def Vary (f : Word n) (t : Slope n) (m : ℕ) (z : ZMod n) :=
  ∃ x y, Pack f t m z x ∧ Pack f t m z y ∧ x≠y

theorem Pack.add {k l : ℕ} {x y z r : ZMod n} (a : Pack f t k x y) (b : Pack f t l z r) :
    Pack f t (k+l) (x+z) (y+r) := by
  obtain ⟨u,hu,du,rfl,rfl⟩ := a
  obtain ⟨v,hv,dv,rfl,rfl⟩ := b
  refine ⟨u++v,fun i hi => (List.mem_append.mp hi).elim (hu i) (hv i),
    by simpa using Nat.add_le_add du dv,by simp,by simp [wt]⟩

theorem incompatible (h : Agree f t s) {k l : ℕ} (m : k+l≤7) {z : ZMod n}
    (a : Vary f t k z) (b : Vary f s l z) (sm : k+k≤7) : False := by
  obtain ⟨_,_,⟨u,hu,du,eu,rfl⟩,⟨v,hv,dv,ev,rfl⟩,ne⟩ := a
  have uv := (h _ _ hu hv ((Nat.add_le_add du dv).trans sm) (eu.trans ev.symm)).resolve_left ne
  have fixed (x : ZMod n) (p : Pack f s l z x) : wt s u=x := by
    obtain ⟨w,hw,dw,ew,rfl⟩ := p
    rcases h _ _ hu hw ((Nat.add_le_add du dw).trans m) (eu.trans ew.symm) with e|e
    · exact uv.trans ((h _ _ hv hw ((Nat.add_le_add dv dw).trans m) (ev.trans ew.symm)).resolve_left
        (fun d => ne (e.trans d.symm)))
    exact e
  obtain ⟨x,y,a,b,c⟩ := b
  exact c ((fixed _ a).symm.trans (fixed _ b))

theorem moveOne (od : Odd n) (ch : Chart f g t) (ha : Live f a) {z : ZMod n} (d : O z ∣ O a) :
    ∃ x, O x ∣ O a ∧ Pack f t 1 x (x*t a) ∧ Pack f t 1 (x+z) ((x+z)*t a) := by
  obtain ⟨v,rfl⟩ := span d
  obtain ⟨u,hu,hv⟩ := twoUnits od v
  have one (b : ZMod n) (hb : IsUnit b) : Pack f t 1 (b*a) (b*a*t a) :=
    ⟨[b*a],by simpa [ok] using liveU ha hb,by simp,by simp,by simp [wt,ch.mul ha hb]⟩
  refine ⟨u*a,by rw [ord_dvd,mul_assoc,(ord_dvd a _).mp (dvd_refl _),mul_zero],one u hu,?_⟩
  rw [show u*a+a*v=(v+u)*a by ring]
  exact one _ hv

theorem pair (od : Odd n) (ch : Chart f g t) (ha : Live f a) {z : ZMod n} (d : O z ∣ O a) :
    Pack f t 2 z (z*t a) := by
  obtain ⟨v,rfl⟩ := span d
  obtain ⟨u,hu,hv⟩ := twoUnits od v
  have h : IsUnit (-u) := hu.neg
  refine ⟨[(v+u)*a,-u*a],?_,by simp,by simp;ring,?_⟩
  · simp only [ok,List.mem_cons,List.not_mem_nil,or_false]
    rintro i (rfl|rfl)
    · exact liveU ha hv
    exact liveU ha h
  simp only [wt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,ch.mul ha hv,ch.mul ha h]
  ring

end FourierDeck
