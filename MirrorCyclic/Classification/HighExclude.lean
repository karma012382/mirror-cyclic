import MirrorCyclic.Classification.LowExclude
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h G : Word n} {k l w u : ZMod n} {r : ℕ}
theorem liftOne (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (unit : j=1) :
    ∃ k l, Live f k ∧ Live f l ∧ i ≤ v p k ∧ v p k ≤ v p l ∧ ¬O k ∣ O l ∧ ¬O l ∣ O k ∧
      ∀ u, axis p u → v p u=v p k → Bad f g u := by
  obtain ⟨s,P⟩ := lowPass e.rev d
  rw [unit,Nat.sub_self,pow_zero] at P
  let G := slide g s
  have od (r : ZMod n) (lr : Live f r) (ir : i ≤ v p r) : v 2 r=0 := by
    have := lt_of_not_ge (fun le => separateLevels e a d lr ir le)
    have := unit;omega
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


theorem highExclude (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (sp : n.factorization p≤2) (cap : n.factorization 2≤2) (bf : Binary f) (bh : Binary h) : False := by
  have pair {z w : ZMod n} (lz : Live f z) (lw : Live f w) (eq : z+w=y) : j<v 2 z := by
    by_contra! le
    have z2 : v 2 z≠j := lowExclude e a d D sq sr sp cap bf lz lw eq
    have w2 : v 2 w≠j := lowExclude e a d D sq sr sp cap bf lw lz ((add_comm ..).trans eq)
    have H := sumAt 2 z w;rw [eq,d.level] at H;unfold SumAt at H;omega
  obtain ⟨z,w,_,_,lz,lw,_,_,eq,_⟩ := d.bad.witness
  have jp := d.pos;have jz := pair lz lw eq;have := vbound z 2
  have unit : j=1 := by omega
  obtain ⟨k,l,lk,ll,ik,kl,nk,nl,bad⟩ := liftOne e a d unit
  have k2 := lt_of_not_ge (separateLevels e a d lk ik)
  have l2 := lt_of_not_ge (separateLevels e a d ll (ik.trans kl))
  have p0 (w : ZMod n) (lw : Live f w) (hi : j<v 2 w) : v p w=0 := by
    have := lt_of_not_ge (fun h => separateLevels e a d lw h hi.le);omega
  have side {q r : ℕ} (D : Trio n p q r) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
      (qk : v q l<v q k) : False := by
    have q1 := vbound k q
    by_cases rpos : 0<v r k
    · apply oddShort e a d bf bh (by omega) lk ik (by omega) pair
      intro u lu hi;have := p0 u lu hi;have := vbound u q;have := vbound u r
      exact oddLe D _ _ (by omega) (by omega) (by omega)
    have stop (w : ZMod n) (lw : Live f w) (hi : j<v 2 w) : v q w=0 := by
      by_contra! no
      have dx : v 2 (y-w)=v 2 w := by
        rw [sub_eq_add_neg,vright (by rw [d.level,vneg];omega : v 2 y<v 2 (-w)),vneg]
      have same : O (y-w)=O w := by
        apply vsame;intro s pr
        by_cases ne : s=2
        · rwa [ne]
        rw [sub_eq_add_neg,add_comm,vstill (d.ax s pr ne),vneg]
      have ly := shell lw same.symm
      exact aboveHit e a d lk k2 bad ly lw (sub_add_cancel _ _) (D.off _ _ (by omega) (by omega))
    by_cases yes : ∃ t, Live f t ∧ 0<v p t ∧ 0<v r t
    · obtain ⟨t,lt,pt,rt⟩ := yes
      have t2 := lt_of_not_ge (separateLevels e a d lt pt)
      apply oddShort e a d bf bh (by omega) lt pt (by omega) pair
      intro u lu hi;have := p0 u lu hi;have := stop u lu hi;have := vbound u r
      exact oddLe D _ _ (by omega) (by omega) (by omega)
    push Not at yes
    obtain ⟨a',b',⟨la,pa⟩,⟨lb,db⟩,ne⟩ := mixed bf a.pr d.pr (by decide : 0<(1:ℕ)) (by decide : 0<(2:ℕ))
      ⟨lk,(vd a.pr).mpr ik⟩ ⟨lz,(vd d.pr).mpr (by omega)⟩
      (fun _ u t => separateLevels e a d u.1 ((vd a.pr).mp u.2) (by have := (vd d.pr).mp t;omega))
    have ib := (vd d.pr).mp db;have ia := (vd a.pr).mp pa
    have ra := yes a' la ia;have pb := p0 b' lb (by omega);have qb := stop b' lb (by omega)
    have da := lt_of_not_ge (separateLevels e a d la ia)
    apply ne
    apply Nat.coprime_of_dvd
    intro t pt ta tb
    have h1 : 1≤v t a' := (pt.dvd_iff_one_le_factorization (op a').ne').mp ta
    have h2 : 1≤v t b' := (pt.dvd_iff_one_le_factorization (op b').ne').mp tb
    rcases D.all t pt (ta.trans (on a')) with h|h|h|h <;> subst t <;> omega
  by_cases a1 : v q l<v q k
  · exact side D sq sr a1
  by_cases b1 : v r l<v r k
  · exact side D.swap sr sq b1
  exact nk (D.divBy _ _ (by omega) kl (by omega) (by omega))

end Classification
