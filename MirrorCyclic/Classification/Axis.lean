import MirrorCyclic.Classification.Level
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

theorem zeroV (h : ∀ p : ℕ, p.Prime → v p x=0) : x=0 := by
  have e : O x ∣ O (0 : ZMod n) := vord.mpr fun p pp => by rw [h _ pp,vzero]
  rw [ord_dvd] at e
  simpa [O] using e

theorem component (pp : p.Prime) (x : ZMod n) :
    ∃ y, axis p y ∧ v p (x-y)=0 := by
  let m := p^n.factorization p
  have cop : Nat.Coprime m (n/m) := (Nat.coprime_ordCompl pp (NeZero.ne n)).pow_left _
  have e : m.lcm (n/m)=n := cop.lcm_eq_mul.trans (Nat.ordProj_mul_ordCompl_eq_self ..)
  obtain ⟨y,z,hy,hz,eq⟩ := sumO (pow_pos pp.pos _) (show O x ∣ m.lcm (n/m) by rw [e];exact on _)
  refine ⟨y,((va pp).mp hy).1,?_⟩
  rw [eq,add_sub_cancel_left]
  exact Nat.factorization_eq_zero_of_not_dvd (fun h => Nat.not_dvd_ordCompl pp (NeZero.ne n) (dvd_trans h hz))

theorem levelTest (pp : p.Prime) (hb : b ≤ n.factorization p) :
    ∃ T : ZMod n, ∀ x, x*T=0 ↔ v p x ≤ b := by
  let a := n.factorization p - b
  have d : p^a ∣ n := (pp.pow_dvd_iff_le_factorization (NeZero.ne n)).mpr (Nat.sub_le _ _)
  refine ⟨↑(n / p^a),fun x => ?_⟩
  rw [← ord_dvd,← Nat.factorization_prime_le_iff_dvd (op x).ne'
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) d) (pow_pos pp.pos _)).ne',Nat.factorization_div d,pp.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.single_apply]
  constructor
  · intro h
    have l := h p pp
    simp only [ite_true] at l
    unfold a at l
    unfold v; omega
  intro h q hq
  split
  next e => subst q; unfold a; unfold v at h; omega
  simpa [v] using vbound x q

theorem lowerTwo (a : v 2 x = b) (c : v 2 y = b) (hb : 0<b) : v 2 (x+y) < b := by
  obtain ⟨T,hT⟩ := levelTest (n:=n) Nat.prime_two (b:=b-1) (by have := vbound x 2;omega)
  have val (k : ZMod n) (h : v 2 k=b) : E (k*T)= -1 := by
    have s : E (k*T) * E (k*T)=1 := by
      rw [← Eadd,← add_mul,← mul_two,Eone,hT]
      simpa [h] using (mulV Nat.prime_two k).le
    have l : E (k*T)≠1 := by rw [Ne,Eone,hT];omega
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr l)
    rw [mul_zero]
    linear_combination s
  have eq : (x+y)*T=0 := by rw [← Eone,add_mul,Eadd,val x a,val y c];simp
  have := (hT _).mp eq
  omega

theorem vtwice (x : ZMod n) : v 3 (x+x)=v 3 x := by
  simpa [mul_two, Nat.factorization_eq_zero_of_lt (by decide : 2<3)] using vnat 3 2 (by decide) x

def Peak (f : Word n) (p b : ℕ) :=
  (∃ x, Live f x ∧ v p x=b) ∧ ∀ x, Live f x → v p x ≤ b
theorem peaksOf (l : Live f x) (p : ℕ) : ∃ b, Peak f p b := by
  obtain ⟨y,h⟩ := selectMax f p
  exact ⟨_,⟨y,(h _ l).1,rfl⟩,fun z hz => (h z hz).2⟩

-- At each of three translates there is at most one forbidden residue.
theorem threePlaces (pp : p.Prime) (big : 5≤p) (a : Peak f p b)
    (u : axis p x) (w : axis p y) (hx : v p x≤b) (hy : v p y≤b) :
    ∃ z, Live f z ∧ Live f (z+x) ∧ Live f (z+y) := by
  obtain ⟨⟨s,hs,es⟩,_⟩ := a
  by_cases hb : b=0
  · exact ⟨s,hs,shiftShell hs u (vstill (by omega)),shiftShell hs w (vstill (by omega))⟩
  obtain ⟨r,ar,er⟩ := component pp s
  have hr : v p r=b := (vdiff er).symm.trans es
  let z := fun j : ℕ => s-r+r*(j:ZMod n)
  have good (k : ZMod n) (ak : axis p k) (hk : v p k ≤ b) (j : ℕ)
      (hj : v p (z j+k) ≥ b) : Live f (z j+k) := by
    have rj := vmul p r (j:ZMod n)
    have u1 := vadd p (s-r) (r*(j:ZMod n))
    have u2 := vadd p (z j) k
    rw [show z j+k=s+(r*(j:ZMod n)-r+k) by unfold z;abel]
    apply shiftShell hs (((ar.mul _).sub ar).add ak)
    rw [show s+(r*(j:ZMod n)-r+k)=z j+k by unfold z;abel]
    unfold z at *; omega
  have one (j : ℕ) (a : 1≤j) (c : j≤3) : Live f (z j) := by
    have m := vnat p j (by omega) r
    rw [Nat.factorization_eq_zero_of_lt (by omega),hr,Nat.sub_zero] at m
    have eq : v p (z j)=b := (vright (x:=s-r) (by rw [er,m];omega)).trans m
    simpa using good 0 (by intro q _ _;simp) (by simp) j (by simp [eq])
  have two (k : ZMod n) (ak : axis p k) (hk : v p k ≤ b) (i j : ℕ)
      (d : i<j) (a : j≤3) : Live f (z i+k) ∨ Live f (z j+k) := by
    have m := vnat p (j-i) (by omega) r
    rw [Nat.factorization_eq_zero_of_lt (by omega),hr,Nat.sub_zero,Nat.cast_sub d.le,
      show r*((j:ZMod n)-i)=z j+k-(z i+k) by unfold z;ring] at m
    have t := vsub p (z j+k) (z i+k)
    exact Or.imp (good k ak hk i) (good k ak hk j) (by omega)
  have step (k : ZMod n) (ak : axis p k) (hk : v p k ≤ b) :
      (Live f (z 1+k) ∧ Live f (z 2+k)) ∨ (Live f (z 1+k) ∧ Live f (z 3+k)) ∨
      (Live f (z 2+k) ∧ Live f (z 3+k)) := by
    have a := two k ak hk 1 2 (by decide) (by decide)
    have c := two k ak hk 1 3 (by decide) (by decide)
    have d := two k ak hk 2 3 (by decide) (by decide)
    rcases a with a|a
    · exact (d.imp (And.intro a) (And.intro a)).imp_right Or.inl
    rcases c with c|c
    · exact .inl ⟨c,a⟩
    exact .inr (.inr ⟨a,c⟩)
  have finishPair (i j : ℕ) (a : 1 ≤ i) (d : i<j) (e : j≤3)
      (r : Live f (z i+x) ∧ Live f (z j+x)) : ∃ z, Live f z ∧ Live f (z+x) ∧ Live f (z+y) :=
    (two y w hy i j d e).elim (fun h => ⟨_,one i a (by omega),r.1,h⟩) (fun h => ⟨_,one j (by omega) e,r.2,h⟩)
  exact (step x u hx).elim (finishPair 1 2 (by decide) (by decide) (by decide))
    (Or.elim · (finishPair 1 3 (by decide) (by decide) (by decide)) (finishPair 2 3 (by decide) (by decide) (by decide)))

end Classification
