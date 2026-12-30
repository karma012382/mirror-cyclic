import MirrorCyclic.FourierDeck.Slice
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

variable {f : Word n} {t : Slope n} {p b : ℕ} {x y k z : ZMod n}

structure Reflection (f : Word n) (t : Slope n) (p b : ℕ) : Prop where
  odd : Odd n
  pp : Nat.Prime p
  ch : Chart f (bar f) t
  dir : Dir 3 f (bar f)
  align : ∀ x, Live f x → p ∣ O x → t x ≡ b [MOD p]

def adj (t : Slope n) (b : ℕ) (x : ZMod n) := val t x - x*b
theorem Reflection.compat (R : Reflection f t p b) (hx : Live f x) (hy : Live f y)
    (e : (p : ZMod n)*x=p*y) (u : O x ∣ O y) : adj t b x=adj t b y := by
  have d : O (x-y) ∣ p := by rw [ord_dvd,mul_comm,mul_sub,e,sub_self]
  have d' := subO x y u (dvd_refl _)
  have v : t y ≡ b [MOD O (x-y)] := by
    rcases R.pp.eq_one_or_self_of_dvd _ d with h|h
    · rw [h]; exact Nat.modEq_one
    rw [h] at d' ⊢
    exact R.align y hy d'
  have a := (modOrd x).mpr (localSlope R.odd R.ch R.dir hx hy u)
  have c := (modOrd (x-y)).mpr v
  unfold adj val
  rw [a]
  linear_combination c

theorem Reflection.common (R : Reflection f t p b) (hx : Live f x) (hy : Live f y)
    (e : (p : ZMod n)*x=p*y) : adj t b x=adj t b y := by
  have d : O x ∣ O y ∨ O y ∣ O x := by
    have u := foldD x R.pp
    rw [e] at u
    rcases u with u|u <;> rcases foldD y R.pp with v|v <;> rw [u,v] <;>
      first | exact .inl (dvd_refl _) | exact .inl (dvd_mul_left _ _) | exact .inr (dvd_mul_left _ _)
  exact d.elim (R.compat hx hy e) (fun m => (R.compat hy hx e.symm m).symm)

theorem Reflection.transport (R : Reflection f t p b) (z k : ZMod n) (h : Live (slice f p z) k) :
    Live (slice f p (-1-b-z)) k := by
  obtain ⟨x,hx,rfl⟩ := preimage h
  apply reflectSlice
  refine slice_same (y:=adj t b x) ?_ ?_ h
  · intro y hy e
    rw [ft_sl,R.ch.point hy,mul_assoc,← Eadd,← R.common hy hx e,adj,mul_neg,sub_eq_add_neg]
  intro y no v
  unfold Live at v
  rw [ft_sl,reflect] at v
  have l : Live f (-y) := left_ne_zero_of_mul (left_ne_zero_of_mul v)
  exact no (by simpa using negLive l)

theorem noGrid {a c : ℕ} (pp : Nat.Prime p) (ha : Nat.Prime a) (hc : Nat.Prime c) (ac : a≠c)
    (bin : Binary f) (sup : ∀ k, Live f k → p ∣ O k → O k=p*a ∨ O k=p*c)
    (ax : Live f x) (ex : O x=p*a) (ay : Live f y) (ey : O y=p*c) : False := by
  let r := n / p^n.factorization p
  have co : p.Coprime r := Nat.coprime_ordCompl pp (NeZero.ne _)
  have dv (k : ZMod n) (e : p ∣ O k) : k*(r : ZMod n) ≠ 0 :=
    fun h => pp.coprime_iff_not_dvd.mp co (dvd_trans e ((ord_dvd _ _).mpr h))
  have sk (k : ZMod n) (h : k*(r : ZMod n) ≠ 0) : p ∣ O k := by
    by_contra v
    have cr := (pp.coprime_iff_not_dvd.mpr v).symm.pow_right (n.factorization p)
    have pw := (pp.pow_dvd_iff_le_factorization (NeZero.ne n)).mpr (le_refl _)
    apply h
    apply (ord_dvd _ _).mp
    apply cr.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' pw]
    exact on k
  have g : Grid f p a c r := ⟨pp,ha,hc,ac,fun k h r => sup k h (sk k r),
    ⟨x,ax,dv _ (by rw [ex];exact dvd_mul_right ..),ex⟩,
    ⟨y,ay,dv _ (by rw [ey];exact dvd_mul_right ..),ey⟩⟩
  exact g.impossible bin (by simpa using co.symm.isCoprime.map (Int.castRingHom (ZMod n)))

theorem solo {a c m : ℕ} (pp : Nat.Prime p) (ha : Nat.Prime a) (hc : Nat.Prime c) (ac : a≠c)
    (bin : Binary f) (sup : ∀ k, Live f k → p ∣ L m k → L m k=p*a ∨ L m k=p*c) :
    Construction.disj (Color f m (p*a)) (Color f m (p*c)) := by
  rintro i ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
  refine noGrid pp ha hc ac (fun _ => bin _) ?_ hx ex hy ey
  intro k hk u
  obtain ⟨j,hj,rfl⟩ := preimage hk
  exact sup j hj u

end FourierDeck
