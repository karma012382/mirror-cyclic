import MirrorCyclic.Classification.Rivals
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r : ℕ}

structure High (f : Word n) (j : ℕ) : Prop where
  jp : 0<j
  ax : ∀ k, Live f k → j<v 2 k → axis 2 k
  miss : ∀ k, Live f k → v 2 k=j → ¬ axis 2 k
  pair : ∀ k l, Live f k → Live f l → axis 2 (k+l) → v 2 (k+l)=j → j<v 2 k

theorem highSquare (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (sp : n.factorization p≤1) (sq : n.factorization q≤1)
    (sr : n.factorization r≤1) : High f j := by
  have ip := a.one sp
  have u (k : ZMod n) (l : Live f k) := extraGap e a d D sp sq sr l
  have w (k : ZMod n) (l : Live f k) := extraGap e a d D.swap sp sr sq l
  refine ⟨d.pos,?_,?_,?_⟩
  · intro k l gt s pr ne
    by_cases dn : s ∣ n
    · rcases (D.all _ pr dn).resolve_left ne with h|h|h
      · subst s;have := lt_of_not_ge (fun le => separateLevels e a d l le gt.le);omega
      · rw [h,(u _ l).1 gt]
      rw [h,(w _ l).1 gt]
    exact lacks _ dn
  · intro k l eq az
    have := (u _ l).2 eq
    rw [az _ D.qq D.q2] at this;omega
  intro k l lk ll ax vj
  have bad := d.atLevel ax vj
  have pair (s : ℕ) (pr : s.Prime) (ne : s≠2) := offPair ax (show k+l=k+l from rfl) pr ne
  by_contra! le
  have le' : v 2 l≤j := by
    by_contra! gt
    have := vright (by omega : v 2 k<v 2 l);omega
  have one : v 2 k=j ∨ v 2 l=j := by have := vadd 2 k l;omega
  have qk : v q k=1 := one.elim (u k lk).2 (fun h => (pair q D.qq D.q2).trans ((u l ll).2 h))
  obtain ⟨t,lt,pt,qt,rt⟩ := rival e a d D sp sq sr
  obtain ⟨z,az,ez⟩ := component a.pr t
  have m := (liftBad e.first a lt pt ez (fun s pr ne => by rw [sub_eq_add_neg,vstill (az.neg _ pr ne)])).2
  have low := lt_of_not_ge (fun le => separateLevels e a d lt pt.ge le)
  have v2 : v 2 (t-z)=v 2 t := by rw [sub_eq_add_neg,vstill (az.neg _ Nat.prime_two D.p2.symm)]
  have vq : v q (t-z)=1 := by rw [sub_eq_add_neg,vstill (az.neg _ D.qq D.pq.symm),qt]
  have vr : v r (t-z)=0 := by rw [sub_eq_add_neg,vstill (az.neg _ D.rr D.rp),rt]
  apply m.block3 e bad
  apply twoCover lk ll
  intro s pr
  by_cases s2 : s=2
  · subst s
    rw [sub_eq_add_neg,vleft (by rw [vneg,vj];omega : v 2 (-(t-z))<v 2 (k+l))]
    exact sumAt 2 k l
  rw [sub_eq_add_neg,add_comm (k+l),vstill (ax _ pr s2),vneg]
  refine .inr (.inr ⟨pair _ pr s2,?_,.inl s2⟩)
  by_cases dn : s ∣ n
  · rcases (D.all _ pr dn).resolve_left s2 with h|h|h <;> subst s <;> omega
  rw [lacks _ dn];omega

theorem highCap (H : High f j) (d : Fail f h 2 j y) (bf : Binary f) (bg : Binary g)
    (P : Pass f g (2^b)) (bad : Bad f g y) (bj : b<j)
    (cap : ∀ k, Live f k → v 2 k≤b+3) : False := by
  obtain ⟨u,w,_,_,lu,lw,_,_,eq,_⟩ := d.bad.witness
  have hi := H.pair u w lu lw (by rw [eq];exact d.ax) (by rw [eq];exact d.level)
  obtain ⟨r,⟨k,hk,kr⟩,up⟩ := peaksOf lu 2
  have jr := hi.trans_le (up _ lu)
  let m := 2^b
  have keep (x : ZMod n) : axis 2 (dropF m x) ↔ axis 2 x := by
    unfold axis m
    exact ⟨fun a q pr ne => by rw [← dropPow (i:=b) Nat.prime_two q ne];exact a _ pr ne,
      fun a q pr ne => by rw [dropPow Nat.prime_two q ne,a q pr ne]⟩
  have bk : O (dropF m k)=2^(r-b) := pureOrd Nat.prime_two ((keep k).mpr (H.ax k hk (by omega)))
    (by unfold m;rw [dropSelf Nat.prime_two,kr])
  obtain ⟨z,l⟩ := occurs m hk
  have top (t : ZMod n) (lt : Live (slice f m z) t) : v 2 t ≤ r-b := by
    obtain ⟨c,hc,rfl⟩ := preimage lt
    change v 2 (dropF (2^b) c) ≤ _
    rw [dropSelf Nat.prime_two];exact Nat.sub_le_sub_right (up c hc) _
  have miss (t : ZMod n) (lt : Live (slice f m z) t) : O t ≠ 2^(j-b) := by
    obtain ⟨c,hc,rfl⟩ := preimage lt
    intro o
    obtain ⟨ac,le⟩ := (va Nat.prime_two).mp (dvd_of_eq o)
    have ge := (vd Nat.prime_two).mp (dvd_of_eq o.symm)
    change v 2 (dropF (2^b) c) ≤ _ at le
    change _ ≤ v 2 (dropF (2^b) c) at ge
    rw [dropSelf Nat.prime_two] at le ge
    exact H.miss c hc (by omega) ((keep c).mp ac)
  have ax (t : ZMod n) (lt : Live (slice f m z) t) (jt : j-b<v 2 t) : axis 2 t := by
    obtain ⟨c,hc,rfl⟩ := preimage lt
    change j-b<v 2 (dropF (2^b) c) at jt
    rw [dropSelf Nat.prime_two] at jt
    exact (keep c).mpr (H.ax c hc (by omega))
  obtain ⟨t,vf⟩ := shortFit (fun _ => bf _) (fun _ => bg _) (P.sliceNorm z)
    top miss ax (by omega) (by omega) (by have := cap k hk;omega) bk
  have rk := P.fromSlice hk l vf
  have all (c : ZMod n) (hc : Live f c) (l : j<v 2 c) :
      ratio f g c=E (dropF m c*t) :=
    P.matchTop hk hc bk ((va Nat.prime_two).mpr ⟨(keep c).mpr (H.ax c hc l),
      by rw [dropSelf Nat.prime_two];exact Nat.sub_le_sub_right (up _ hc) _⟩) rk
  have each (c r : ZMod n) (hc : Live f c) (hr : Live f r) (eq : c+r=y) :
      ratio f g c*ratio f g r=E (dropF m y*t) := by
    rw [all c hc (H.pair c r hc hr (by rw [eq];exact d.ax) (by rw [eq];exact d.level)),
      all r hr (H.pair r c hr hc (by rw [add_comm,eq];exact d.ax) (by rw [add_comm,eq];exact d.level)),
      ← Eadd,← add_mul,← dropAdd,eq]
  exact bad fun c r u w hc hr hu hw l m => (each c r hc hr l).trans (each u w hu hw m).symm

end Classification
