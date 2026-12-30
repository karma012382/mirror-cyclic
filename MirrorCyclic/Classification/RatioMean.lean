import MirrorCyclic.Classification.Boundary
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {a b : ℕ} {A B T : ZMod n}

theorem meanEdge (da : A*a=0) (db : B*b=0) (co : a.Coprime b)
    (twin : ∀ k, Live f k → k*T≠0 → (k*A=0 ↔ k*B=0)) (x : ZMod n) :
    row f a A (x+T) ≡ row f a A x [MOD a] := by
  let U := row f a A
  let V := row f b B
  have eq : plus (scale b (slide U T)) (scale a V)=plus (scale b U) (scale a (slide V T)) := by
    apply ft_ext
    intro k
    rw [ft_plus,ft_sc,ft_sc,ft_sl,ft_plus,ft_sc,ft_sc,ft_sl]
    by_cases h : k*T=0
    · rw [mul_neg,h,neg_zero,E0,mul_one,mul_one]
    have r : (b : K n)*ft U k=(a : K n)*ft V k := by
      by_cases hk : Live f k
      · by_cases u : k*A=0
        · unfold U V
          rw [ft_keep _ _ u,ft_keep _ _ ((twin k hk h).mp u),mul_left_comm]
        unfold U V
        rw [ft_kill f a u (by rw [mul_assoc,da,mul_zero]),
          ft_kill f b (mt (twin k hk h).mpr u) (by rw [mul_assoc,db,mul_zero]),mul_zero,mul_zero]
      unfold U V;rw [ft_row,ft_row,not_ne_iff.mp hk];ring
    rw [← mul_assoc,← mul_assoc (a:K n),r,add_comm]
  have u := congrFun eq x
  change b*U (x+T)+a*V x=b*U x+a*V (x+T) at u
  have l : b*U (x+T) ≡ b*U x [MOD a] := by
    simpa [Nat.ModEq,Nat.add_mod] using congrArg (· % a) u
  exact Nat.ModEq.cancel_left_of_coprime co l

theorem saturate (A T : ZMod n) (bf : Binary f) (x : ZMod n)
    (diff : row f a A x ≠ row f a A (x+T))
    (eq : row f a A (x+T) ≡ row f a A x [MOD a]) :
    row f a A x=0 ∨ row f a A x=a := by
  have u := rowBound bf a A x
  have v := rowBound bf a A (x+T)
  unfold Nat.ModEq at eq
  rcases u.eq_or_lt with e|e
  · exact .inr e
  rw [Nat.mod_eq_of_lt e] at eq
  rcases v.eq_or_lt with l|l
  · rw [l,Nat.mod_self] at eq;exact .inl eq.symm
  rw [Nat.mod_eq_of_lt l] at eq;omega

theorem meanConst (qq : q.Prime) (sq : n.factorization q=1)
    (bf : Binary f) (aa : 1<a) (small : Little (row f a A) q)
    (hk : Live (row f a A) x) (vk : 0<v q x)
    (eq : ∀ t z : ZMod n, (∀ k : ZMod n, k*t≠0 → 0<v q k) →
      row f a A (z+t) ≡ row f a A z [MOD a]) :
    ∀ z, f (z+A)=f z := by
  let M := n/q
  let g := row f a A
  have cop : q.Coprime M := qq.coprime_iff_not_dvd.mpr (by
    have h := Nat.not_dvd_ordCompl qq (NeZero.ne n)
    simpa [sq] using h)
  have kd : q ∣ O x := by rw [small _ hk vk];exact dvd_mul_left ..
  have dn := kd.trans (on x)
  have inactive (s : ZMod n) (u : v q s=0) : O s ∣ M := by
    have cp : q.Coprime (O s) := qq.coprime_iff_not_dvd.mpr (by
      intro h
      have := (qq.dvd_iff_one_le_factorization (op s).ne').mp h;unfold v at u;omega)
    exact cp.symm.dvd_of_dvd_mul_left (by unfold M;rw [Nat.mul_div_cancel' dn];exact on s)
  have non : ¬Period g M := fun p => qq.coprime_iff_not_dvd.mp cop (kd.trans ((spectral M).mp p x hk))
  unfold Period at non
  push Not at non
  obtain ⟨z,ne⟩ := non
  have sum : Period (plus g (slide g q)) M := by
    apply (spectral M).mpr
    intro s l
    rw [Live,ft_plus,ft_sl] at l
    by_cases nz : 0<v q s
    swap
    · exact inactive _ (by omega)
    have d := small s (by intro h;apply l;change ft g s=0 at h;rw [h,zero_mul,add_zero]) nz
    have sqr : E (s* -(q:ZMod n)) ^ 2=1 := by
      rw [← Ep,show s* -(q:ZMod n)*(↑(2:ℕ):ZMod n)= -(s*(↑(2*q:ℕ):ZMod n)) by push_cast;ring,
        (ord_dvd ..).mp (dvd_of_eq d),neg_zero,E0]
    have neg : E (s* -(q:ZMod n)) ≠ 1 := by
      rw [Ne,Eone,mul_neg,neg_eq_zero,← ord_dvd,d]
      exact fun t => absurd (Nat.le_of_dvd qq.pos t) (by have := qq.pos;omega)
    have m1 := (sq_eq_one_iff.mp sqr).resolve_left neg
    exact (l (by rw [m1,mul_neg_one,add_neg_cancel])).elim
  have every (x : ZMod n) (s : ℕ) (u : x=z+(q:ZMod n)*s) : g x≠g (x+M) := by
    subst x
    induction s with
    | zero => simpa
    | succ i ih =>
      rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,add_right_comm _ (q:ZMod n)]
      have h := sum (z+q*i)
      simp only [plus,slide] at h
      omega
  have step (x t : ZMod n) : g (x+M*t) ≡ g x [MOD a] := by
    apply eq
    intro s h
    by_contra! u
    exact h (by rw [← mul_assoc,(ord_dvd ..).mp (inactive s (by omega)),zero_mul])
  intro w
  have bez := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab q M)
  rw [cop.gcd_eq_one] at bez;push_cast at bez
  let u := (q.gcdA M:ZMod n)*(w-z)
  let t := (q.gcdB M:ZMod n)*(w-z)
  let y := z+(q:ZMod n)*u
  have ey : w=y+M*t := by unfold y u t;linear_combination (w-z)*bez
  have sat := saturate A M bf y (every y u.val (by rw [ZMod.natCast_zmod_val])) (by simpa using step y 1)
  have h : row f a A w=0 ∨ row f a A w=a := by
    have e : g w ≡ g y [MOD a] := ey.symm ▸ step y t
    have b := rowBound bf a A w
    change g w ≤ a at b
    change g y=0 ∨ g y=a at sat
    have l : g w%a=0 := by unfold Nat.ModEq at e;rcases sat with s|s <;> simp [e,s]
    exact b.eq_or_lt.elim Or.inr fun lt => Or.inl ((Nat.mod_eq_of_lt lt).symm.trans l)
  simpa using extreme bf (show 0<a by omega) h 1 aa

end Classification
