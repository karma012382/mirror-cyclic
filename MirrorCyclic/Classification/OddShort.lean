import MirrorCyclic.Classification.OddDrop
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w : ZMod n} {r : ℕ}
theorem aboveHit (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (hk : Live f k) (k2 : v 2 k<j) (bad : ∀ u, axis p u → v p u=v p k → Bad f g u)
    (hz : Live f z) (hw : Live f w) (eq : z+w=y)
    (le : ∀ r : ℕ, r.Prime → r≠2 → r≠p → v r k≤v r w) : False := by
  have p2 := noSame e a d
  obtain ⟨s,as,es⟩ := component a.pr k
  have reach : Reach f 2 (y- -s-k) := by
    rw [show y- -s-k=y+ -(k-s) by abel]
    apply twoCover hz hw
    intro r pr
    by_cases ne : r=2
    · subst r
      have u := sumAt 2 z w
      rw [eq] at u
      rwa [vleft (by rw [vneg,sub_eq_add_neg,vstill (as.neg 2 pr p2.symm),d.level];exact k2 : v 2 (-(k-s))<v 2 y)]
    rw [add_comm,vstill (d.ax r pr ne),vneg]
    refine .inr (.inr ⟨offPair d.ax eq pr ne,?_,.inl ne⟩)
    rw [offPair d.ax eq pr ne]
    by_cases rp : r=p
    · subst r;rw [es];omega
    rw [sub_eq_add_neg,vstill (as.neg r pr rp)]
    exact le _ pr ne rp
  exact e.separate (bad (-s) as.neg (by rw [vneg,← vdiff es])) d.bad (by simpa using (oneR hk).add reach)


theorem oddShort (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (bf : Binary f) (bh : Binary h) (cap : n.factorization 2≤3)
    (lz : Live f z) (iz : i≤v p z) (z2 : v 2 z=0)
    (pair : ∀ {k l}, Live f k → Live f l → k+l=y → j<v 2 k)
    (le : ∀ k, Live f k → j<v 2 k → ∀ r : ℕ, r.Prime → r≠2 → v r k≤v r z) : False := by
  let m := O z
  have od := (oddV z).mpr z2
  obtain ⟨s,u⟩ := oddDrop e a lz iz z2
  obtain ⟨w,vv,_,_,lw,lv,_,_,eq,_⟩ := d.bad.witness
  have vw := pair lw lv eq
  have upper {k : ZMod n} (lk : Live f k) (hi : j<v 2 k) : axis 2 (dropF m k) := by
    intro r pr ne
    rw [dropV _ (op z).ne'];exact Nat.sub_eq_zero_of_le (le k lk hi r pr ne)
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
    have := ((va Nat.prime_two).mp (dvd_of_eq o)).1 r pr ne
    rw [dropV _ (op z).ne'] at this
    exact Nat.sub_eq_zero_iff_le.mp this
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


end Classification
