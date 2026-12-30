import MirrorCyclic.Classification.Slots
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u c : ZMod n} {r : ℕ}
structure Fork (f g : Word n) (m : ℕ) (x k l : ZMod n) (t u : ZMod n) : Prop where
  pass : Pass f g m
  lk : Live f k
  ll : Live f l
  od : v 2 (dropF m k)=0
  od' : v 2 (dropF m l)=0
  fit : ratio f g k=E (dropF m k*t)
  fit' : ratio f g l=E (dropF m l*u)
  dif : E (dropF m x*t)≠E (dropF m x*u)
theorem Fork.rev (F : Fork f g m x k l t u) : Fork f g m x l k u t :=
  ⟨F.pass,F.ll,F.lk,F.od',F.od,F.fit',F.fit,F.dif.symm⟩
theorem Fork.noMiddle (F : Fork f g m x k l t u) (hw : Live f w)
    (dw : O (dropF m x) ∣ O (dropF m w)) (dk : O (dropF m w) ∣ O (dropF m k))
    (dl : O (dropF m w) ∣ O (dropF m l)) : False := by
  obtain ⟨a,eq⟩ := span dw
  have e := Einj ((F.pass.oddMatch F.lk hw F.od dk F.fit).symm.trans
    (F.pass.oddMatch F.ll hw F.od' dl F.fit'))
  exact F.dif (congrArg E (by rw [eq,mul_right_comm,e,mul_right_comm]))

theorem forks (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y) :
    ∃ G k l t u, i≤v p k ∧ i≤v p l ∧ Fork f G (2^(j-1)) x k l t u := by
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
  exact ⟨G,k,l,t,b,ik,il,P,hk,hl,cutDy e a d hk ik,cutDy e a d hl il,fk,fl,
    fun h => ne (ek.trans (h.trans el.symm))⟩

theorem offDiff (F : Fork f g m x k l t u) (hw : Live f w)
    (hz : O (dropF m x) ∣ O z)
    (ha : O c=O (dropF m k)) (hb : O (dropF m w-c)=O (dropF m l))
    (ha' : O (c-z)=O (dropF m k)) (hb' : O (dropF m w-(c-z))=O (dropF m l)) : False := by
  have each (a : ZMod n) (ka : O a=O (dropF m k)) (la : O (dropF m w-a)=O (dropF m l)) :
      E (a*t+(dropF m w-a)*u)=ratio f g w := by
    obtain ⟨s,hs,es⟩ := liftPoint F.lk m ka.symm
    obtain ⟨b,lb,eb⟩ := liftPoint F.ll m la.symm
    rw [← F.pass.tri s b w hs lb hw (by rw [es,eb,add_sub_cancel]),
      F.pass.orbitEq F.lk hs (by rw [es,ka]) F.fit,F.pass.orbitEq F.ll lb (by rw [eb,la]) F.fit',
      ← Eadd,es,eb]
  have e := Einj ((each c ha hb).trans (each (c-z) ha' hb').symm)
  have q : z*t=z*u := by linear_combination e
  obtain ⟨a,eq⟩ := span hz
  exact F.dif (congrArg E (by rw [eq,mul_right_comm,q,mul_right_comm]))

end Classification
