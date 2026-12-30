import MirrorCyclic.Classification.HighDrop
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {s k l w : ZMod n} {r : ℕ}
theorem addPower (e : Exchange f g h) (a : Fail f g p i x)
    (p2 : p≠2) (lk : Live f k) (ik : i≤v p k) (qq : q.Prime) (rq : r.Prime) (ne : r≠q)
    (od : Odd (r*q^b)) (md : r*q^b ∣ O k) (P : Pass f (slide h s) (q^b)) (walk : Moves f (q^b) r) :
    ∃ t, Pass f (slide h t) (r*q^b) := by
  let m := q^b
  let H := slide h s
  have R (z : ZMod n) (d : O (dropF m z) ∣ r) : Reach f 2 (x-z) ∧ v 2 z=0 ∧ O z ∣ O k := by
    have D : O z ∣ r*m := drop0.mp (by rw [← dropTwice];exact drop0.mpr d)
    have vzt : v 2 z=0 := (oddV z).mp (by
      rw [Nat.odd_iff] at od ⊢
      have n2 : ¬2 ∣ O z := fun h => by have u := h.trans D;unfold m at u;omega
      omega)
    have dy : v 2 (x-z)=0 := by
      rw [sub_eq_add_neg,vstill (by rwa [vneg] : v 2 (-z)=0),a.ax _ Nat.prime_two p2.symm]
    exact ⟨doubleCover lk (fun t pt =>
      (vsub ..).trans (max_le (vord.mp (axisDiv a.ax (a.level.le.trans ik)) t pt)
        (vord.mp (D.trans md) t pt))) (by omega),vzt,D.trans md⟩
  have move (z y : ZMod n) (d : O (dropF m z) ∣ r) (eq : dropF m z=dropF m y) (lo : v q y=0)
      (u : K n) (rep : Rep f H 3 z u) : Rep f H 3 y u := by
    obtain ⟨reach,dz,div⟩ := R z d
    obtain ⟨l,al,bl⟩ := sumShell k k z (fun t pt => .inr (.inr ⟨rfl,vord.mp div t pt,
      or_iff_not_imp_left.mpr fun w => by rw [not_not.mp w];omega⟩))
    have ll := shell lk al.symm;have lz := shell lk bl.symm
    have diff : O (z-y) ∣ q^b := drop0.mp (by rw [dropSub];exact sub_eq_zero.mpr eq)
    have ly : Live f (y-l) := by
      apply shell lk;apply vsame;intro t pr
      by_cases tq : t=q
      · subst t;rw [sub_eq_add_neg,add_comm,vstill lo,vneg];unfold v;rw [al]
      rw [show y-l=z-l+ -(z-y) by abel,vstill (((va qq).mp diff).1.neg t pr tq)]
      unfold v;rw [bl]
    have uni := packetUnique (e.secondShift s) a.bad reach rep
      (show Rep f H 3 z (ratio f H l*ratio f H (z-l)) from
        ⟨[l,z-l],by simp [ok];exact ⟨ll,lz⟩,by simp,by simp,by simp [muls]⟩)
    have fit : ratio f H (z-l)=ratio f H (y-l) :=
      P.pair _ _ lz ly (by rw [dropSub,dropSub];unfold m at eq;rw [eq])
    exact ⟨[l,y-l],by simp [ok];exact ⟨ll,ly⟩,by simp,by simp,by simp [muls,← fit,uni]⟩
  have U : Uniform f H m r := by
    intro z w u v dz eq A B
    obtain ⟨c,ac,ec⟩ := component qq z
    have lc : O c ∣ m := by
      apply (va qq).mpr
      have q0 := ((va (i:=1) rq).mp (by simpa using dz : O (dropF m z) ∣ r^1)).1 q qq ne.symm
      unfold m at q0;rw [dropSelf qq] at q0
      exact ⟨ac,by rw [← vdiff ec];omega⟩
    have dc : dropF m z=dropF m (z-c) := by rw [dropSub,drop0.mpr lc,sub_zero]
    exact packetUnique (e.secondShift s) a.bad (R _ (by rwa [← dc])).1
      (move _ _ dz dc ec u A) (move _ _ (by rwa [← eq]) (eq.symm.trans dc) ec v B)
  obtain ⟨t,T⟩ := extendPass P U ((dvd_mul_right r m).trans (md.trans (on k))) walk
  exact ⟨t+s,by rw [show slide h (t+s)=slide (slide h s) t by funext x;simp [slide,add_assoc]];exact T⟩

end Classification
