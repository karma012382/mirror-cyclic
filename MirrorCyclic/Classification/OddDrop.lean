import MirrorCyclic.Classification.Final
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l u w : ZMod n} {r s : ℕ}
theorem allThree (e : Exchange f g h) (a : Fail f g p i x) : Pass f h 1 := by
  obtain ⟨s,P⟩ := lowPass e a
  refine ⟨e.second,fun x y _ _ eq => by rw [dropOne,dropOne] at eq;rw [eq],?_⟩
  intro k l w lk ll lw eq
  simp only [dropOne] at eq
  have t := P.tri _ _ _ lk ll lw (by rw [← dropAdd,eq])
  rw [slideRatio,slideRatio,slideRatio,mul_mul_mul_comm,← Eadd,← add_mul,eq] at t
  exact mul_right_cancel₀ (Enz _) t

theorem oddDrop (e : Exchange f g h) (a : Fail f g p i x)
    (lk : Live f k) (ik : i ≤ v p k) (od : v 2 k=0) : ∃ t, Pass f (slide h t) (O k) := by
  have P := allThree e a
  obtain ⟨t,H⟩ := P.oddChart lk (by rwa [dropOne])
  rw [dropOne] at H
  refine ⟨t,descendPass e.second ?_⟩
  intro z V d rep
  obtain ⟨u,w,lu,lw,eq,m⟩ := P.onSum lk od d H
  have reach : Reach f 2 (x-z) := doubleCover lk
    (fun s pr => (vsub ..).trans (max_le (vord.mp (axisDiv a.ax (a.level.le.trans ik)) s pr)
      (vord.mp d s pr))) (.inl od)
  exact packetUnique e a.bad reach rep
    ⟨[u,w],by simp [ok];exact ⟨lu,lw⟩,by simp,by simp [eq],by simp [muls,m]⟩

theorem directHit (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (lk : Live f k) (ik : i ≤ v p k) (lw : Live f w) (w2 : v 2 w=j)
    (le : ∀ r : ℕ, r.Prime → r≠2 → v r w≤v r k) : False := by
  have odd := noSame e a d
  have k2 := lt_of_not_ge (separateLevels e a d lk ik)
  apply levelHit e a d odd lk lk lw k2 k2 w2
  intro r pr r2
  exact .inr (.inr ⟨rfl,(vadd ..).trans (max_le
    (vord.mp (axisDiv a.ax (a.level.le.trans ik)) r pr) (le r pr r2)),.inl r2⟩)

theorem topHit (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (lk : Live f k) (ik : v p k=i) (lw : Live f w) (gt : j<v 2 w)
    (le : ∀ r : ℕ, r.Prime → r≠2 → r≠p → v r k≤v r w) : False := by
  obtain ⟨z,c,m,e1⟩ := exactFan e.first a lk ik
  have z2 := ctxSmall e a d c
  have dy := vsub 2 y z;rw [d.level] at dy
  apply m.block e d.bad
  apply doubleCover lw _ (.inr (by omega))
  intro t pr
  by_cases ne : t=2
  · subst t;omega
  rw [sub_eq_add_neg,add_comm,vstill (d.ax _ pr ne),vneg]
  by_cases tp : t=p
  · subst t;rw [c.1];omega
  rw [e1 t pr tp];exact le t pr ne tp

end Classification
