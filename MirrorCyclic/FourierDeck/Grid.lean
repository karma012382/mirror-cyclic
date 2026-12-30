import MirrorCyclic.FourierDeck.Average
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

variable {p a b : ℕ} {T : ZMod n} {f : Word n}

theorem rowBound (bin : Binary f) (b : ℕ) (h x : ZMod n) : row f b h x≤b := by
  simpa [row] using sum_le_sum (s:=range b) (f:=fun i : ℕ => f (x+h*i)) (g:=fun _ => 1)
    (fun i _ => by rcases bin (x+h*i) with u|u <;> omega)

theorem extreme (bin : Binary f) (pb : 0 < b) {h x : ZMod n}
    (e : row f b h x=0 ∨ row f b h x=b) (i : ℕ) (hi : i<b) : f (x+h*i)=f x := by
  have lo (u : ℕ) (_ : u ∈ range b) : 0≤f (x+h*u) := Nat.zero_le _
  have up (u : ℕ) (_ : u ∈ range b) : f (x+h*u)≤1 := by rcases bin (x+h*u) with w|w <;> omega
  have zero := mem_range.mpr pb
  have pos := mem_range.mpr hi
  rcases e with e|e
  · have z := (sum_eq_sum_iff_of_le lo).mp (by rw [sum_const_zero];exact e.symm)
    simpa using (z i pos).symm.trans (z 0 zero)
  · have z := (sum_eq_sum_iff_of_le up).mp (by simpa [row] using e)
    simpa using (z i pos).trans (z 0 zero).symm

theorem Grid.flat (G : Grid f p a b T) (bin : Binary f) :
    ∃ x, ∀ t : ZMod n, ∀ i : ℕ, i<b → f (x+T*t+(p*a)*i)=f (x+T*t) := by
  obtain ⟨k,hk,ne,eq⟩ := G.hot
  let R := row f b (p*a)
  have u : Live R k := by
    have e : k*(p*a)=0 := by simpa using (hitA G.pp G.ha G.ab G.hb eq).1
    unfold Live R
    rw [ft_keep f b e]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr G.hb.ne_zero) hk
  obtain ⟨x,hx⟩ := changed u ne
  have cong (t : ZMod n) : R x ≡ R (x+T*t) [MOD b] := by
    have e := G.identity t x
    apply Nat.ModEq.cancel_left_of_coprime (G.ha.coprime_iff_not_dvd.mpr
      (fun u => G.ab ((Nat.prime_dvd_prime_iff_eq G.ha G.hb).mp u))).symm.gcd_eq_one
    have c := congrArg (fun z : ℕ => z%b) e
    simp only [Nat.add_mod, Nat.mul_mod_right,
      Nat.mod_eq_zero_of_dvd (show b ∣ a*b*f (x+T*t) from dvd_mul_of_dvd_left (dvd_mul_left ..) _),
      Nat.mod_eq_zero_of_dvd (show b ∣ a*b*f x from dvd_mul_of_dvd_left (dvd_mul_left ..) _),
      Nat.zero_add,Nat.add_zero,Nat.mod_mod] at c
    exact c
  refine ⟨x,fun t i hi => extreme bin G.hb.pos ?_ i hi⟩
  have bound (z) : R z≤b := rowBound bin _ _ _
  have base : R x=0 ∨ R x=b := by
    have c := cong 1
    rw [mul_one] at c
    by_cases e : R x=b
    · exact .inr e
    have l := bound x
    by_cases v : R (x+T)=b
    · rw [v,Nat.ModEq,Nat.mod_self,Nat.mod_eq_of_lt (by omega : R x < b)] at c
      exact .inl c
    exact False.elim (hx (c.eq_of_lt_of_lt (by omega) (by have := bound (x+T); omega)))
  have d := (cong t).dvd_iff (dvd_refl b) |>.mp (by rcases base with z|z <;> simp [z])
  change R (x+T*t)=0 ∨ R (x+T*t)=b
  by_cases u : R (x+T*t)=0
  · exact .inl u
  exact .inr (Nat.le_antisymm (bound _) (Nat.le_of_dvd (Nat.pos_of_ne_zero u) d))

def diff (f : Word n) (T z : ZMod n) : ℤ := f (z+T) - (f z : ℤ)

theorem Grid.lift (G : Grid f p a b T) (z w : ZMod n) (h : ∀ k, O k=p*a ∨ O k=p*b → k*w=0) :
    diff f T (z+w)=diff f T z := by
  have e := rectangle T w (f:=f) (fun k hk => or_iff_not_imp_left.mpr fun v => h k (G.support k hk v)) z
  rw [add_right_comm z] at e
  unfold diff
  omega

theorem cube (T U V : ZMod n) (h : ∀ k, Live f k → k*T=0 ∨ k*U=0 ∨ k*V=0)
    (z : ZMod n) : diff f T (z+U+V) + diff f T z = diff f T (z+U) + diff f T (z+V) := by
  have e : f (z+U+V+T) + f (z+T) + f (z+U) + f (z+V) =
      f (z+U+V) + f z + f (z+U+T) + f (z+V+T) := by
    apply Nat.cast_injective (R:=K n)
    apply mul_left_cancel₀ n0
    simp only [Nat.cast_add,mul_add,← inv,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    by_cases l : Live f k
    · rcases h k l with w|w|w <;> simp only [mul_neg,mul_add,w,add_zero] <;> abel
    simp [not_ne_iff.mp l]
  unfold diff
  omega

theorem Grid.periodic (G : Grid f p a b T) (bin : Binary f)
    (co : IsCoprime T (p : ZMod n)) : ∀ y : ZMod n, diff f T (y+p*a) = diff f T y := by
  obtain ⟨x,flat⟩ := G.flat bin
  have e (t j : ZMod n) : diff f T (x+T*t+p*a*j)=diff f T (x+T*t) := by
    obtain ⟨u,rfl⟩ := ZMod.natCast_zmod_surjective j
    have h (i : ℕ) (hi : i<b) : diff f T (x+T*t+p*a*i)=diff f T (x+T*t) := by
      unfold diff
      rw [add_right_comm _ ((p : ZMod n)*a*i) T,show x+T*t+T=x+T*(t+1) by ring,flat _ _ hi,flat _ _ hi]
    rw [← Nat.mod_add_div u b,Nat.cast_add,Nat.cast_mul,mul_add,← add_assoc]
    refine Eq.trans (G.lift _ _ ?_) (h _ (Nat.mod_lt _ G.hb.pos))
    intro k hk
    have m : k*(↑(p*a*b) : ZMod n)=0 := by
      apply (ord_dvd k _).mp
      rcases hk with hk|hk <;> rw [hk]
      · exact dvd_mul_right ..
      rw [mul_right_comm];exact dvd_mul_right ..
    rw [Nat.cast_mul,Nat.cast_mul] at m
    rw [show k*(↑p*↑a*(↑b*↑(u / b))) = k*(↑p*↑a*↑b)*↑(u/b) by ring,m,zero_mul]
  have co' : IsCoprime (a : ZMod n) (b : ZMod n) := by
    simpa using ((Nat.coprime_primes G.ha G.hb).mpr G.ab).isCoprime.map (Int.castRingHom (ZMod n))
  obtain ⟨r,s,rs⟩ := co
  obtain ⟨u,v,uv⟩ := co'
  intro y
  let t := r*(y-x)
  let j := s*u*(y-x)
  let k := s*v*(y-x)
  have eq : y=x+T*t+p*a*j+p*b*k := by
    unfold t j k
    linear_combination -(y-x)*rs - (y-x)*s*p*uv
  have h := cube T (p*b*k) (p*a) (f:=f) (fun l hl =>
    or_iff_not_imp_left.mpr fun ne => by
      rcases G.support l hl ne with v|v
      · exact Or.inr (by rw [← Nat.cast_mul,← ord_dvd,v])
      left
      rw [← mul_assoc,← Nat.cast_mul,(ord_dvd l _).mp (by rw [v]),zero_mul])
      (x+T*t+p*a*j)
  have d : diff f T (x+T*t+p*a*j+p*a)=diff f T (x+T*t+p*a*j) := by
    rw [show x+T*t+p*a*j+p*a=x+T*t+p*a*(j+1) by ring,e,e]
  rw [eq]
  omega

theorem Grid.impossible (G : Grid f p a b T) (bin : Binary f)
    (co : IsCoprime T (p : ZMod n)) : False := by
  obtain ⟨k,hk,ht,he⟩ := G.cold
  have eq : plus (slide (slide f T) (p*a)) f = plus (slide f (p*a)) (slide f T) := by
    funext y
    have u := G.periodic bin co y
    unfold diff at u
    unfold plus slide
    omega
  have v := congrArg (fun F => ft F k) eq
  rw [ft_plus,ft_plus,ft_sl,ft_sl,ft_sl] at v
  have ab := (hitA G.pp G.hb (Ne.symm G.ab) G.ha he).2.1
  have r : E (k* -((p : ZMod n)*(a : ZMod n))) ≠ 1 := by simpa using ab
  have s : E (k* -T) ≠ 1 := by simpa using ht
  exact mul_ne_zero (mul_ne_zero (show ft f k ≠ 0 from hk) (sub_ne_zero.mpr s)) (sub_ne_zero.mpr r)
    (by linear_combination v)

end FourierDeck
