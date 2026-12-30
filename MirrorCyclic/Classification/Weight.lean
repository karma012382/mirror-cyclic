import MirrorCyclic.Classification.Rank
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

open Construction (Factors OP)
variable {F : Factors}
def mass7 (F : Factors) (n : ℕ) := n.factorization F.a+n.factorization F.b+n.factorization F.c+n.factorization F.d+n.factorization F.e+n.factorization F.f+n.factorization F.g
omit [NeZero n] in
theorem mass7Mul (F : Factors) (u : n≠0) (w : m≠0) :
    mass7 F (n*m) = mass7 F n + mass7 F m := by
  simp only [mass7,Nat.factorization_mul u w,add_apply];omega
theorem Canonical.total (C : Canonical n F) : mass7 F n=F.weight := by
  rw [mass7,C.ha,C.hb,C.hc,C.hd,C.he,C.hf,C.hg];rfl

theorem Canonical.labels (C : Canonical n F) (no : F.w=0) (pp : OP p) (dn : p ∣ n) :
    p=F.a ∨ p=F.b ∨ p=F.c ∨ p=F.d ∨ p=F.e ∨ p=F.f := by
  by_contra! h
  have := C.top6 p pp (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
  have := ((FourierDeck.prime pp).dvd_iff_one_le_factorization (NeZero.ne n)).mp dn
  omega
theorem Canonical.labels3 (C : Canonical n F) (no : F.l=0) (pp : OP p) (dn : p ∣ n) :
    p=F.a ∨ p=F.b ∨ p=F.c := by
  by_contra! h
  have := C.top3 p pp h.1 h.2.1 h.2.2
  have := ((FourierDeck.prime pp).dvd_iff_one_le_factorization (NeZero.ne n)).mp dn
  omega
theorem Canonical.single (C : Canonical n F) (no : F.w=0) (pp : OP p) (dn : p ∣ n) :
    mass7 F p=1 := by
  unfold mass7
  rw [(FourierDeck.prime pp).factorization]
  simp only [Finsupp.single_apply]
  rcases C.labels no pp dn with h|h|h|h|h|h
  · rw [h];simp [F.ab.symm,F.ac.symm,F.ad.symm,F.ae.symm,F.af.symm,F.ag.symm]
  · rw [h];simp [F.ab,F.bc.symm,F.bd.symm,F.be.symm,F.bf.symm,F.bg.symm]
  · rw [h];simp [F.ac,F.bc,F.cd.symm,F.ce.symm,F.cf.symm,F.cg.symm]
  · rw [h];simp [F.ad,F.bd,F.cd,F.de.symm,F.df.symm,F.dg.symm]
  · rw [h];simp [F.ae,F.be,F.ce,F.de,F.ef.symm,F.eg.symm]
  · rw [h];simp [F.af,F.bf,F.cf,F.df,F.ef,F.fg.symm]

theorem Canonical.four (C : Canonical n F) (h : Construction.Four n) : 1≤F.l := by
  obtain ⟨a,b,c,d,A,B,D,E,ab,ac,ad,bc,bd,cd,dv⟩ := h
  by_contra! z
  have pick {p : ℕ} (u : OP p) (d' : p ∣ a*b*c*d) := C.labels3 (by omega) u (d'.trans dv)
  have ha := pick A (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)
  have hb := pick B (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
  have hc := pick D (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have hd := pick E (dvd_mul_left ..)
  omega

theorem Canonical.large (C : Canonical n F) (no : F.w=0) (odd : Odd n) (hr : 7≤m)
    (dn : m ∣ n) : 1≤mass7 F m ∧ (mass7 F m=1 → m.Prime) := by
  have pick {s : ℕ} (h : 1<s) (d : s ∣ n) : 1≤mass7 F s := by
    obtain ⟨p,pp,dp⟩ := Construction.divisorPrime (Construction.oddFactor (Nat.odd_iff.mp odd) d) h
    obtain ⟨r,rfl⟩ := dp
    rw [mass7Mul (m:=r) F (FourierDeck.prime pp).ne_zero (by rintro rfl;simp at h),
      C.single no pp ((dvd_mul_right ..).trans d)];omega
  refine ⟨pick (by omega) dn,fun h => ?_⟩
  obtain ⟨p,pp,r,rfl⟩ := Construction.divisorPrime (Construction.oddFactor (Nat.odd_iff.mp odd) dn) (by omega : 1<m)
  by_cases r1 : r=1
  · rw [r1,mul_one];exact FourierDeck.prime pp
  have r0 : r≠0 := by rintro rfl;simp at hr
  have l := pick (s:=r) (by omega) ((dvd_mul_left ..).trans dn)
  rw [mass7Mul _ (FourierDeck.prime pp).ne_zero r0,C.single no pp ((dvd_mul_right ..).trans dn)] at h
  omega

end Classification
