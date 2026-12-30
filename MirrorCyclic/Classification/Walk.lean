import MirrorCyclic.Classification.Axis
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

def Best (f : Word n) (p b : ℕ) :=
  (∀ x y, Live f x → Live f y → axis p (x-y) → v p (x-y)≤b) ∧
  (∃ h, O h=p^b ∧ ∀ k, O k ∣ p^b → ∃ z, Live f z ∧ Live f (z+h) ∧ Live f (z+h+k))

theorem genAxis (pp : p.Prime) (d : b ≤ n.factorization p) :
    ∃ h : ZMod n, O h=p^b := ⟨_,generator ((pp.pow_dvd_iff_le_factorization (NeZero.ne n)).mpr d)⟩

theorem smallWalk (pp : p.Prime) (a : Peak f p b) (l : i≤b) (lt : i<b ∨ b=0) :
    ∃ h, O h=p^i ∧ ∀ k, O k ∣ p^i → ∃ z, Live f z ∧ Live f (z+h) ∧ Live f (z+h+k) := by
  obtain ⟨x,hx,ex⟩ := a.1
  obtain ⟨h,eh⟩ := genAxis (n:=n) pp (l.trans (ex.ge.trans (vbound x p)))
  have step (z : ZMod n) (hz : O z ∣ p^i) : Live f (x+z) := by
    obtain ⟨az,wz⟩ := (va pp).mp hz
    apply shiftShell hx az
    rcases lt with e|e
    · exact vleft (by omega)
    exact vstill (by omega)
  refine ⟨h,eh,fun k hk => ⟨x,hx,step h (dvd_of_eq eh),?_⟩⟩
  rw [add_assoc]
  exact step _ (by rw [ord_dvd,add_mul,(ord_dvd ..).mp (dvd_of_eq eh),(ord_dvd ..).mp hk,zero_add])

theorem allWalk (pp : p.Prime) (a : Peak f p b) (neq : p≠3) : ∃ i, i≤b ∧ Best f p i := by
  have up (x y) (hx : Live f x) (hy : Live f y) : v p (x-y)≤b :=
    (vsub _ _ _).trans (max_le (a.2 x hx) (a.2 y hy))
  obtain ⟨s,hs,es⟩ := a.1
  by_cases big : 5≤p
  · obtain ⟨h,eh⟩ := genAxis (n:=n) pp (es.ge.trans (vbound s p))
    refine ⟨b,le_rfl,fun x y l r _ => up x y l r,h,eh,fun k hk => ?_⟩
    obtain ⟨u,hu⟩ := (va pp).mp (dvd_of_eq eh)
    obtain ⟨w,hw⟩ := (va pp).mp hk
    rw [show (fun z => Live f z ∧ Live f (z+h) ∧ Live f (z+h+k)) =
        fun z => Live f z ∧ Live f (z+h) ∧ Live f (z+(h+k)) by simp [add_assoc]]
    exact threePlaces pp big a u (u.add w) hu ((vadd _ _ _).trans (max_le hu hw))
  obtain rfl : p=2 := by have := pp.two_le; have : p≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ pp); omega
  by_cases low : ∀ x y, Live f x → Live f y → axis 2 (x-y) → v 2 (x-y)≤b-1
  · exact ⟨_,Nat.sub_le b 1,low,smallWalk pp a (Nat.sub_le b 1) (by omega)⟩
  push Not at low
  obtain ⟨x,y,l,r,u,t⟩ := low
  have ex := a.2 x l
  have ey := a.2 y r
  have lim := vsub 2 x y
  have hb : 0<b := by omega
  have diff : v 2 x≠v 2 y := by
    intro e
    have h := lowerTwo (y:=-y) (show v 2 x=b by omega) (by rw [vneg];omega) hb
    rw [← sub_eq_add_neg] at h
    omega
  obtain ⟨z,h,lz,zh,ah,vz,vh⟩ : ∃ z h, Live f z ∧ Live f (z+h) ∧ axis 2 h ∧
      v 2 z < b ∧ v 2 h=b := by
    rcases lt_or_gt_of_ne diff with e|e
    · exact ⟨x,y-x,l,by simpa using r,by simpa using u.neg,by omega,by rw [← neg_sub x y,vneg];omega⟩
    exact ⟨y,x-y,r,by simpa using l,u,by omega,by omega⟩
  have act (k : ZMod n) (ak : axis 2 k) (ek : v 2 k=b) : Live f (z+k) := by
    apply shell zh
    apply vsame
    intro q hq
    by_cases e : q=2
    · subst q; rw [vright (by omega : v 2 z < v 2 h),vright (by omega : v 2 z < v 2 k),ek,vh]
    rw [vstill (ah q hq e),vstill (ak q hq e)]
  refine ⟨b,le_rfl,fun x y l r _ => up x y l r,h,
    Nat.dvd_antisymm ((va pp).mpr ⟨ah,vh.le⟩) ((vd pp).mpr vh.ge),?_⟩
  intro k hk
  obtain ⟨ak,ek⟩ := (va pp).mp hk
  rcases ek.eq_or_lt with e|e
  · refine ⟨z+ -h,act _ ah.neg (by rw [vneg,vh]),by simpa using lz,by simpa using act _ ak e⟩
  exact ⟨z,lz,zh,by rw [add_assoc]; exact act _ (ah.add ak) ((vleft (by omega : v 2 k < v 2 h)).trans vh)⟩

end Classification
