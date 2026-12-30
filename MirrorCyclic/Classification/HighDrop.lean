import MirrorCyclic.Classification.Stop24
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
theorem highDrop (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (bf : Binary f) (bh : Binary h) (cap : n.factorization 2≤3)
    (lz : Live f z) (iz : i≤v p z) (od : Odd m) (md : m ∣ O z) (u : Pass f (slide h s) m)
    (pair : ∀ {k l}, Live f k → Live f l → k+l=y → j<v 2 k)
    (le : ∀ k, Live f k → j<v 2 k → axis 2 (dropF m k)) : False := by
  obtain ⟨w,vv,_,_,lw,lv,_,_,eq,_⟩ := d.bad.witness
  have vw := pair lw lv eq
  have upper {k : ZMod n} (lk : Live f k) (hi : j<v 2 k) : axis 2 (dropF m k) := le k lk hi
  obtain ⟨r,⟨k,hk,kr⟩,up⟩ := peaksOf lw 2
  have jr := vw.trans_le (up _ lw)
  have bk : O (dropF m k)=2^r := pureOrd Nat.prime_two (upper hk (by omega)) ((dropDy od _).trans kr)
  obtain ⟨zz,l⟩ := occurs m hk
  have hi : ∀ t, Live (slice f m zz) t → v 2 t≤r := by
    intro t h
    obtain ⟨c,hc,rfl⟩ := preimage h
    exact (dropDy od c).le.trans (up c hc)
  have miss : ∀ t, Live (slice f m zz) t → O t≠2^j := by
    intro t h
    obtain ⟨c,hc,rfl⟩ := preimage h
    intro o
    change O (dropF m c)=_ at o
    have t : v 2 c=j := by rw [← dropDy od c];exact (((va Nat.prime_two).mp (dvd_of_eq o)).2).antisymm ((vd Nat.prime_two).mp (dvd_of_eq o.symm))
    apply directHit e a d lz iz hc t
    intro r pr ne
    change (O c).factorization r ≤ (O z).factorization r
    have cm : (O c).factorization r≤m.factorization r := by
      have H := ((va Nat.prime_two).mp (dvd_of_eq o)).1 r pr ne
      rw [dropV _ (by have := Nat.odd_iff.mp od;omega)] at H
      exact Nat.sub_eq_zero_iff_le.mp H
    exact cm.trans ((Nat.factorization_prime_le_iff_dvd (by have := Nat.odd_iff.mp od;omega) (op z).ne').mpr md _ pr)
  have ax : ∀ t, Live (slice f m zz) t → j<v 2 t → axis 2 t := by
    intro t h
    obtain ⟨c,hc,rfl⟩ := preimage h
    exact fun t => upper hc (t.trans_le (dropDy od c).le)
  obtain ⟨t,vf⟩ := shortFit (fun _ => bf _) (fun _ => bh _) (u.sliceNorm zz)
    hi miss ax d.pos jr (kr.ge.trans ((vbound _ _).trans cap)) bk
  have rk := u.fromSlice hk l vf
  have all (c : ZMod n) (hc : Live f c) (l : j<v 2 c) :
      ratio f (slide h s) c=E (dropF m c*t) :=
    u.matchTop hk hc bk ((va Nat.prime_two).mpr ⟨upper hc l,(dropDy od _).le.trans (up _ hc)⟩) rk
  have each (c r : ZMod n) (hc : Live f c) (hr : Live f r) (eq : c+r=y) :
      ratio f (slide h s) c*ratio f (slide h s) r=E (dropF m y*t) := by
    rw [all c hc (pair hc hr eq),all r hr (pair hr hc ((add_comm ..).trans eq)),
      ← Eadd,← add_mul,← dropAdd,eq]
  apply d.bad.slideBad s
  exact fun c r u w hc hr hu hw l m => (each c r hc hr l).trans (each u w hu hw m).symm



theorem smallPower (e : Exchange f g h) (a : Fail f g p i x)
    (p2 : p≠2) (lk : Live f k) (ik : i≤v p k) (qq : q.Prime) (q2 : q≠2) (lt : b<v q k) :
    ∃ t, Pass f (slide h t) (q^b) := by
  apply quotient e a.bad (((vd qq).mpr lt.le).trans (on k)) (a:=k)
  · intro w dw
    obtain ⟨A,L⟩ := (va qq).mp dw
    exact shiftShell lk A (vleft (L.trans_lt lt))
  intro w dw
  have dy : v 2 (x-w)=0 := by rw [sub_eq_add_neg,vstill (((va qq).mp dw).1.neg _ Nat.prime_two q2.symm),a.ax _ Nat.prime_two p2.symm]
  apply doubleCover lk _ (by omega)
  intro s pr
  exact (vsub ..).trans (max_le (vord.mp (axisDiv a.ax (a.level.le.trans ik)) s pr)
    (vord.mp (dw.trans ((vd qq).mpr lt.le)) s pr))


end Classification
