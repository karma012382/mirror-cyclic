import MirrorCyclic.Classification.ShortFit
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {w k : ZMod n}
structure Duo (n p q : ℕ) : Prop where
  pp : p.Prime
  qq : q.Prime
  pq : p≠q
  p2 : p≠2
  q2 : q≠2
  all : ∀ r : ℕ, r.Prime → r ∣ n → r=2 ∨ r=p ∨ r=q

structure Barrier (f : Word n) (p q i j b : ℕ) : Prop where
  duo : Duo n p q
  ip : 0< i
  jp : 0<j
  bp : 0<b
  anchor : ∃ k, Live f k ∧ i ≤ v p k ∧ v q k=b
  gap : ∀ w, Live f w → j ≤ v 2 w →
    v p w< i ∧ (v 2 w=j → b<v q w) ∧ (j<v 2 w → v q w<b)
  upper : ∃ w, Live f w ∧ j<v 2 w
  deny : ∃ t z : ZMod n, axis 2 t ∧ v 2 t=j ∧ v 2 z<j ∧ v p z=0 ∧ v q z=b ∧ ¬Reach f 2 (t-z)

theorem avoidEqual (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Duo n p q) (l : Live f k) (ik : i ≤ v p k) (u : Live f w) (jw : v 2 w=j) :
    v q k<v q w := by
  by_contra! le
  obtain ⟨t,at',et⟩ := component Nat.prime_two w
  let r := w-t+y
  have oth (s : ℕ) (ps : s.Prime) (ne : s≠2) : v s r=v s w := by
    unfold r
    rw [vstill (d.ax s ps ne),sub_eq_add_neg,vstill (at'.neg s ps ne)]
  have l2 : v 2 r=j := by unfold r;rw [add_comm,vstill et,d.level]
  have hr : Live f r := by
    apply shell u
    apply vsame
    intro s ps
    by_cases ne : s=2
    · subst s;rw [l2,jw]
    exact (oth s ps ne).symm
  have z2 : v 2 (y-x-r)=0 := by
    rw [show y-x-r= -(w-t)+ -x by unfold r;abel,vstill (a.ax.neg 2 Nat.prime_two D.p2.symm),vneg,et]
  have lw := lt_of_not_ge (fun h => separateLevels e a d u h jw.ge)
  have small (s : ℕ) (ps : s.Prime) : v s (y-x-r)≤v s k := by
    by_cases dn : s ∣ n
    · rcases D.all s ps dn with rfl|w1|w1
      · rw [z2];omega
      · subst s;have q1 := vsub p (y-x) r
        have q2 := vsub p y x
        rw [oth p ps D.p2] at q1
        rw [d.ax p ps D.p2,a.level] at q2;omega
      subst s;have q1 := vsub q (y-x) r
      have q2 := vsub q y x
      rw [oth q ps D.q2] at q1
      rw [d.ax q ps D.q2,a.ax q ps D.pq.symm] at q2;omega
    rw [lacks _ dn];omega
  have s := doubleCover l small (by omega)
  apply e.separate a.bad d.bad
  simpa using (oneR hr).add s

theorem barrier (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Duo n p q) : ∃ b, Barrier f p q i j b := by
  obtain ⟨z,c,m⟩ := oddFan e.first a D.p2
  have z2 := ctxSmall e a d c
  obtain ⟨zp,k,hk,ik,np⟩ := c
  have zq := np q D.qq D.pq.symm
  have qpos : 0<v q k := by
    by_contra! h
    have az : axis 2 z := by
      intro r pr ne
      by_cases dn : r ∣ n
      · rcases (D.all r pr dn).resolve_left ne with eq|eq
        · rw [eq,zp]
        rw [eq];omega
      exact lacks _ dn
    exact m.block e d.bad (d.atLevel (d.ax.sub az)
      (by rw [sub_eq_add_neg,vleft (by rw [vneg,d.level];exact z2 : v 2 (-z)<v 2 y),d.level])).reach
  have cut (w : ZMod n) (l : Live f w) (u : j ≤ v 2 w) : v p w < i :=
    lt_of_not_ge fun t => separateLevels e a d l t u
  have big (w : ZMod n) (l : Live f w) (u : j<v 2 w) : v q w<v q k := by
    by_contra! t
    apply m.block e d.bad
    have gm : v 2 (y-z)=j := by rw [sub_eq_add_neg,vleft (by rw [vneg,d.level];omega : v 2 (-z)<v 2 y),d.level]
    apply doubleCover l _ (.inr (by omega))
    intro r pr
    by_cases dn : r ∣ n
    · rcases D.all r pr dn with rfl|w1|w1
      · omega
      · subst r;have h1 := vsub p y z
        rw [d.ax p pr D.p2,zp] at h1;omega
      subst r;have h1 := vsub q y z
      rw [d.ax q pr D.q2,zq] at h1;omega
    rw [lacks _ dn];omega
  refine ⟨v q k,D,a.pos,d.pos,qpos,⟨k,hk,ik,rfl⟩,
    fun w l u => ⟨cut w l u,avoidEqual e a d D hk ik l,big w l⟩,?_,⟨y,z,d.ax,d.level,z2,zp,zq,m.block e d.bad⟩⟩
  by_contra! no
  obtain ⟨u,r,_,_,lu,lr,_,_,ur,_⟩ := d.bad.witness
  have su := no u lu
  have sr := no r lr
  have s := vadd 2 u r
  rw [ur,d.level] at s
  apply m.block e d.bad
  apply twoCover lu lr
  intro w pw
  have T := sumAt w u r
  rw [ur] at T
  by_cases w2 : w=2
  · subst w
    rw [sub_eq_add_neg,vleft (by rw [vneg,d.level];omega : v 2 (-z)<v 2 y)]
    exact T
  have sw := d.ax w pw w2
  have same : v w u=v w r := by
    rw [sw] at T
    unfold SumAt at T;omega
  rw [sub_eq_add_neg,add_comm,vstill sw,vneg]
  refine .inr (.inr ⟨same,?_,.inl w2⟩)
  by_cases dn : w ∣ n
  · rcases (D.all w pw dn).resolve_left w2 with h|h
    · rw [h,zp];omega
    subst w
    rcases (by omega : v 2 u=j ∨ v 2 r=j) with h|h
    · have := avoidEqual e a d D hk ik lu h;omega
    have := avoidEqual e a d D hk ik lr h;omega
  rw [lacks _ dn];omega

end Classification
