import MirrorCyclic.Classification.Unseen
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {s k l w u : ZMod n} {r : ℕ}
theorem realFork (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y) :
    ∃ s k l t u, i≤v p k ∧ i≤v p l ∧ Fork f (slide g s) (2^(j-1)) x k l t u := by
  let m := 2^(j-1)
  obtain ⟨s,P⟩ := lowPass e.rev d
  let G := slide g s
  have pick (r w : ZMod n) (lr : Live f r) (lw : Live f w) (eq : r+w=x) :
      ∃ k t, Live f k ∧ i ≤ v p k ∧ ratio f G k=E (dropF m k*t) ∧
        ratio f G r*ratio f G w=E (dropF m x*t) := by
    rcases dominant a.ax a.level eq with ⟨ir,dv⟩|⟨iw,dv⟩
    · have od := cutDy e a d lr ir
      obtain ⟨t,fit⟩ := P.oddChart lr od
      exact ⟨r,t,lr,ir,fit,by rw [P.oddMatch lr lw od (dropDiv m dv) fit,fit,← Eadd,← add_mul,← dropAdd,eq]⟩
    have od := cutDy e a d lw iw
    obtain ⟨t,fit⟩ := P.oddChart lw od
    exact ⟨w,t,lw,iw,fit,by rw [P.oddMatch lw lr od (dropDiv m dv) fit,fit,← Eadd,← add_mul,← dropAdd,eq]⟩
  obtain ⟨r,w,r',w',lr,lw,lr',lw',eq,eq',ne⟩ := (a.bad.slideBad s).witness
  obtain ⟨k,t,hk,ik,fk,ek⟩ := pick r w lr lw eq
  obtain ⟨l,b,hl,il,fl,el⟩ := pick r' w' lr' lw' eq'
  exact ⟨s,k,l,t,b,ik,il,P,hk,hl,cutDy e a d hk ik,cutDy e a d hl il,fk,fl,
    fun h => ne (ek.trans (h.trans el.symm))⟩


theorem liftBoth (a : Fail f g p i x) (p2 : p≠2) (F : Fork f (slide g s) m x k l t u)
    (ik : i≤v p k) (kl : v p k≤v p l) (az : axis p z) (zk : v p z=v p k) : Bad f g z := by
  let G := slide g s
  have dy := az _ Nat.prime_two p2.symm
  have pick {k t : ZMod n} (lk : Live f k) (le : v p z≤v p k)
      (fit : ratio f G k=E (dropF m k*t)) :
      ∃ r w, Live f r ∧ Live f w ∧ r+w=z ∧ ratio f G r*ratio f G w=E (dropF m z*t) := by
    obtain ⟨r,ar,br⟩ := sumShell k k z (fun q pq => .inr (.inr ⟨rfl,vord.mp (axisDiv az le) q pq,
      or_iff_not_imp_left.mpr fun ne => by rw [not_not.mp ne];omega⟩))
    have lr := shell lk ar.symm;have lw := shell lk br.symm
    refine ⟨_,_,lr,lw,by simp,?_⟩
    rw [F.pass.orbitEq lk lr (Nat.dvd_antisymm (dropDiv _ (dvd_of_eq ar.symm)) (dropDiv _ (dvd_of_eq ar))) fit,
      F.pass.orbitEq lk lw (Nat.dvd_antisymm (dropDiv _ (dvd_of_eq br.symm)) (dropDiv _ (dvd_of_eq br))) fit,
      ← Eadd,← add_mul,← dropAdd,add_sub_cancel]
  obtain ⟨r,w,lr,lw,eq,fr⟩ := pick F.lk zk.le F.fit
  obtain ⟨r',w',lr',lw',eq',fr'⟩ := pick F.ll (zk.le.trans kl) F.fit'
  intro fixed
  have c : ratio f G r*ratio f G w=ratio f G r'*ratio f G w' := by
    unfold G
    rw [slideRatio,slideRatio,slideRatio,slideRatio,mul_mul_mul_comm (ratio f g r),
      mul_mul_mul_comm (ratio f g r'),← Eadd,← Eadd,← add_mul,← add_mul,eq,eq',fixed _ _ _ _ lr lw lr' lw' eq eq']
  obtain ⟨b,v⟩ := span (dropDiv m (axisDiv a.ax (show v p x≤v p z by rw [a.level,zk];omega)))
  exact F.dif (congrArg E (by rw [v,mul_right_comm,Einj (fr.symm.trans (c.trans fr')),mul_right_comm]))

theorem highOff (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (F : Fork f (slide g s) (2^(j-1)) x k l t u)
    (ik : i≤v p k) (kl : v p k≤v p l)
    (lw : Live f w) (hi : j<v 2 w)
    (le : ∀ r : ℕ, r.Prime → r≠2 → r≠p → v r k≤v r w) : False := by
  have dx : v 2 (y-w)=v 2 w := by
    rw [sub_eq_add_neg,vright (by rw [d.level,vneg];omega : v 2 y<v 2 (-w)),vneg]
  have same : O (y-w)=O w := by
    apply vsame;intro s pr
    by_cases ne : s=2
    · rwa [ne]
    rw [sub_eq_add_neg,add_comm,vstill (d.ax s pr ne),vneg]
  have ly := shell lw same.symm
  exact aboveHit e a d F.lk (lt_of_not_ge (separateLevels e a d F.lk ik))
    (fun _ => liftBoth a (noSame e a d) F ik kl) ly lw (sub_add_cancel _ _) le

end Classification
