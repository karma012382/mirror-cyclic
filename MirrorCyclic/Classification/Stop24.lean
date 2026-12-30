import MirrorCyclic.Classification.Fit12
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {k l w : ZMod n}
theorem stop24 (d : Fail f h 2 2 y) (e : Norm f h) (bf : Binary f) (bh : Binary h)
    (pair : ∀ {z w}, Live f z → Live f w → z+w=y → 2<v 2 z)
    (high : ∀ k, Live f k → 2<v 2 k → O (dropF (2^1) k)=12) : False := by
  obtain ⟨t,Q⟩ := lowFlat e d
  obtain ⟨k,l,_,_,lk,ll,_,_,eq,_⟩ := d.bad.witness
  have o := high _ lk (pair lk ll eq)
  obtain ⟨z,hz⟩ := occurs (2^1) lk
  have cut (u : ZMod n) (lu : Live (slice f (2^1) z) u) (dy : 1<v 2 u) : O u=12 := by
    obtain ⟨w,lw,rfl⟩ := preimage lu
    change 1<v 2 (dropF (2^1) w) at dy
    rw [dropSelf Nat.prime_two] at dy
    exact high w lw (by omega)
  obtain ⟨s,H⟩ := fit12 (fun _ => bf _) (fun _ => bh _) (Q.sliceNorm z) cut o
  have fit := Q.fromSlice lk hz H
  have all (w : ZMod n) (lw : Live f w) (hi : 2<v 2 w) : ratio f (slide h t) w=E (dropF (2^1) w*s) := by
    obtain ⟨a,ha⟩ := unitSame (o.trans (high w lw hi).symm)
    have u : dropF (2^1) (a.val*k)=dropF (2^1) w := by rw [← ha];unfold dropF;ring
    rw [← Q.pair _ _ (liveU lk a.isUnit) lw u,← ratioU,fit,autE,← mul_assoc,ha]
  apply d.bad.slideBad t
  intro a b c r la lb lc lr ab cr
  rw [all a la (pair la lb ab),all b lb (pair lb la ((add_comm ..).trans ab)),
    all c lc (pair lc lr cr),all r lr (pair lr lc ((add_comm ..).trans cr)),
    ← Eadd,← Eadd,← add_mul,← add_mul,← dropAdd,← dropAdd,ab,cr]

end Classification
