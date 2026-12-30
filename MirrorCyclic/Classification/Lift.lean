import MirrorCyclic.Classification.Chain
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n}
@[simp] theorem dropOne (k : ZMod n) : dropF 1 k=k := by simp [dropF]
theorem Pass.matchOne (P : Pass f g 1) (hk : Live f k) (hl : Live f l) (od : v 2 k=0)
    (d : O l ∣ O k) (fit : ratio f g k=E (k*t)) : ratio f g l=E (l*t) := by
  simpa using P.oddMatch (t:=t) hk hl (by simpa using od) (by simpa using d) (by simpa using fit)

theorem Pass.onSum (P : Pass f g 1) (hk : Live f k) (od : v 2 k=0) (d : O x ∣ O k)
    (fit : ratio f g k=E (k*t)) : ∃ u w, Live f u ∧ Live f w ∧ u+w=x ∧
    ratio f g u*ratio f g w=E (x*t) := by
  have c (s : ℕ) (pr : s.Prime) : SumAt s (v s k) (v s k) (v s x) :=
    .inr (.inr ⟨rfl,vord.mp d s pr,or_iff_not_imp_left.mpr fun ne => .inl (by rw [not_not.mp ne,od])⟩)
  obtain ⟨z,az,bz⟩ := sumShell _ _ _ c
  have l := shell hk az.symm
  have r := shell hk bz.symm
  refine ⟨_,_,l,r,by simp,?_⟩
  rw [P.matchOne hk l od (dvd_of_eq az) fit,P.matchOne hk r od (dvd_of_eq bz) fit,← Eadd,← add_mul,add_sub_cancel]

theorem cap1 (cap : n.factorization 2≤1) (d : Fail f h 2 j y) : j=1 := by
  have := d.pos;have := (vbound y 2).trans cap;have := d.level;omega

theorem axisDiv (ax : axis p x) (h : v p x≤v p k) : O x ∣ O k := by
  apply vord.mpr
  intro s pr
  by_cases eq : s=p
  · rwa [eq]
  rw [ax _ pr eq];omega

theorem taller (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (cap : n.factorization 2≤1) :
    ∃ k l, Live f k ∧ Live f l ∧ i ≤ v p k ∧ v p k ≤ v p l ∧ ¬O k ∣ O l ∧ ¬O l ∣ O k ∧
      ∀ u, axis p u → v p u=v p k → Bad f g u := by
  obtain ⟨s,P⟩ := lowPass e.rev d
  rw [cap1 cap d,Nat.sub_self,pow_zero] at P
  let G := slide g s
  have od (r : ZMod n) (lr : Live f r) (ir : i ≤ v p r) : v 2 r=0 := by
    have := lt_of_not_ge (fun le => separateLevels e a d lr ir le)
    have := cap1 cap d;omega
  have chart (r : ZMod n) (lr : Live f r) (ir : i ≤ v p r) : ∃ t, ratio f G r=E (r*t) := by
    simpa [G] using P.oddChart lr (by simpa using od r lr ir)
  have pick (r w : ZMod n) (lr : Live f r) (lw : Live f w) (eq : r+w=x) :
      ∃ k t, Live f k ∧ i ≤ v p k ∧ ratio f G k=E (k*t) ∧ ratio f G r*ratio f G w=E (x*t) := by
    rcases dominant a.ax a.level eq with ⟨ir,dv⟩|⟨iw,dv⟩
    · obtain ⟨t,fit⟩ := chart r lr ir
      exact ⟨r,t,lr,ir,fit,by rw [P.matchOne lr lw (od r lr ir) dv fit,fit,← Eadd,← add_mul,eq]⟩
    obtain ⟨t,fit⟩ := chart w lw iw
    exact ⟨w,t,lw,iw,fit,by rw [P.matchOne lw lr (od w lw iw) dv fit,fit,← Eadd,← add_mul,eq]⟩
  obtain ⟨r,w,r',w',lr,lw,lr',lw',eq,eq',ne⟩ := (a.bad.slideBad s).witness
  obtain ⟨k,t,hk,ik,fk,ek⟩ := pick r w lr lw eq
  obtain ⟨l,b,hl,il,fl,el⟩ := pick r' w' lr' lw' eq'
  have dif : E (x*t)≠E (x*b) := fun h => ne (ek.trans (h.trans el.symm))
  have descend {z : ZMod n} (iz : i ≤ v p z) (eq : E (z*t)=E (z*b)) : False := by
    obtain ⟨u,r⟩ := span (axisDiv a.ax (a.level.le.trans iz))
    exact dif (congrArg E (by rw [r,mul_right_comm,Einj eq,mul_right_comm]))
  have nl : ¬ O k ∣ O l := fun dv => descend ik (fk.symm.trans (P.matchOne hl hk (od l hl il) dv fl))
  have nk : ¬ O l ∣ O k := fun dv => descend il ((P.matchOne hk hl (od k hk ik) dv fk).symm.trans fl)
  have both (u : ZMod n) (au : axis p u) (lo : i ≤ v p u) (uk : v p u≤v p k) (ul : v p u≤v p l) :
      Bad f g u := by
    obtain ⟨r,w,lr,lw,eq,er⟩ := P.onSum hk (od k hk ik) (axisDiv au uk) fk
    obtain ⟨r',w',lr',lw',eq',er'⟩ := P.onSum hl (od l hl il) (axisDiv au ul) fl
    have bad : Bad f G u := fun F => descend lo (er.symm.trans ((F _ _ _ _ lr lw lr' lw' eq eq').trans er'))
    intro fixed
    apply bad
    intro r w r' w' lr lw lr' lw' eq eq'
    unfold G
    rw [slideRatio,slideRatio,slideRatio,slideRatio,mul_mul_mul_comm (ratio f g r),
      mul_mul_mul_comm (ratio f g r'),← Eadd,← Eadd,← add_mul,← add_mul,eq,eq',fixed _ _ _ _ lr lw lr' lw' eq eq']
  rcases le_total (v p k) (v p l) with le|le
  · exact ⟨k,l,hk,hl,ik,le,nl,nk,fun u au vu => both u au (by omega) vu.le (by omega)⟩
  exact ⟨l,k,hl,hk,il,le,nk,nl,fun u au vu => both u au (by omega) (by omega) vu.le⟩

end Classification
