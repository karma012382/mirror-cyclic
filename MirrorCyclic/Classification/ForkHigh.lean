import MirrorCyclic.Classification.OddShort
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
theorem oddLe (D : Trio n p q r) (k l : ZMod n)
    (pk : v p k≤v p l) (qk : v q k≤v q l) (rk : v r k≤v r l)
    (t : ℕ) (pr : t.Prime) (ne : t≠2) : v t k≤v t l := by
  by_cases tp : t=p
  · rwa [tp]
  exact D.off _ _ qk rk _ pr ne tp

theorem lineCut (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (bound : n.factorization p≤ i) (sr : n.factorization r≤1) :
    ∃ k l, Live f k ∧ Live f l ∧ v p k=i ∧ v p l=i ∧ v r k=0 ∧ v r l=1 ∧ v q l<v q k := by
  obtain ⟨G,k,l,t,u,ik,il,F⟩ := forks e a d
  have pk : v p k=i := ik.antisymm ((vbound k p).trans bound) |>.symm
  have pl : v p l=i := il.antisymm ((vbound l p).trans bound) |>.symm
  have cmp (k l : ZMod n) (od : v 2 (dropF (2^(j-1)) k)=0)
      (pk : v p k=i) (pl : v p l=i) (q : v q k≤v q l) (r : v r k≤v r l) :
      O (dropF (2^(j-1)) k) ∣ O (dropF (2^(j-1)) l) := by
    apply D.divBy _ _ (by omega) <;> rw [dropV _ (by positivity),dropV _ (by positivity)] <;> omega
  have nk : ¬(v q k≤v q l ∧ v r k≤v r l) := fun h =>
    F.noMiddle F.lk (dropDiv _ (axisDiv a.ax (a.level.trans pk.symm).le)) (dvd_refl _) (cmp k l F.od pk pl h.1 h.2)
  have nl : ¬(v q l≤v q k ∧ v r l≤v r k) := fun h =>
    F.rev.noMiddle F.ll (dropDiv _ (axisDiv a.ax (a.level.trans pl.symm).le)) (dvd_refl _) (cmp l k F.od' pl pk h.1 h.2)
  have := vbound k r;have := vbound l r
  by_cases r0 : v r k=0
  · exact ⟨k,l,F.lk,F.ll,pk,pl,r0,by omega,by omega⟩
  exact ⟨l,k,F.ll,F.lk,pl,pk,by omega,by omega,by omega⟩

theorem unpaired (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (lk : Live f k) (pk : v p k=i) (lz : Live f z) (lw : Live f w)
    (eq : z+w=y) (dz : v 2 z=j) : v r k≠v r z := by
  intro t
  have k2 := lt_of_not_ge (separateLevels e a d lk pk.ge)
  rcases le_total (v q z) (v q k) with le|le
  · have pz := lt_of_not_ge fun h => separateLevels e a d lz h dz.ge
    exact directHit e a d lk pk.ge lz dz (oddLe D _ _ (by omega) le t.ge)
  apply aboveHit e a d lk k2 (fun u au eu => a.atLevel au (eu.trans pk)) lw lz ((add_comm ..).trans eq)
  exact D.off _ _ le t.le

theorem capTrio (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Trio n p q r) (bound : n.factorization p≤ i) (sr : n.factorization r≤1)
    (sq : n.factorization q≤2) (cap : n.factorization 2≤3) (bf : Binary f) (bh : Binary h) : 2≤j ∧ j<n.factorization 2 := by
  obtain ⟨k,l,hk,hl,pk,pl,rk,rl,ql⟩ := lineCut e a d D bound sr
  have pair {z w : ZMod n} (lz : Live f z) (lw : Live f w) (eq : z+w=y) : j<v 2 z := by
    have no {z w : ZMod n} (lz : Live f z) (lw : Live f w) (eq : z+w=y) (dz : v 2 z=j) : False := by
      have := unpaired e a d D hk pk lz lw eq dz
      have := unpaired e a d D hl pl lz lw eq dz;have := vbound z r;omega
    by_contra! le
    have z2 : v 2 z≠j := no lz lw eq
    have w2 : v 2 w≠j := no lw lz ((add_comm ..).trans eq)
    have H := sumAt 2 z w;rw [eq,d.level] at H;unfold SumAt at H;omega
  obtain ⟨z,w,_,_,lz,lw,_,_,eq,_⟩ := d.bad.witness
  refine ⟨?_,(pair lz lw eq).trans_le (vbound z 2)⟩
  by_contra! low
  have a2 := lt_of_not_ge (separateLevels e a d hk pk.ge)
  have b2 := lt_of_not_ge (separateLevels e a d hl pl.ge)
  have hi (u : ZMod n) (lu : Live f u) (ju : j<v 2 u) :
      v p u< i ∧ v q u<v q k ∧ (v q u<v q l ∨ v r u=0) := by
    have x := lt_of_not_ge (fun le => separateLevels e a d lu le ju.le)
    have y : ¬(v q k≤v q u ∧ v r k≤v r u) := fun t => topHit e a d hk pk lu ju (D.off _ _ t.1 t.2)
    have z : ¬(v q l≤v q u ∧ v r l≤v r u) := fun t => topHit e a d hl pl lu ju (D.off _ _ t.1 t.2)
    omega
  by_cases no : v q l=0
  · apply oddShort e a d bf bh cap hk pk.ge (by omega) pair
    intro u lu ju;have := hi u lu ju
    exact oddLe D _ _ (by omega) (by omega) (by omega)
  apply oddShort e a d bf bh cap hl pl.ge (by omega) pair
  intro u lu ju;have := hi u lu ju;have := vbound u r
  by_cases q2 : v q u≤v q l
  · exact oddLe D _ _ (by omega) q2 (by omega)
  have := vbound k q
  omega

end Classification
