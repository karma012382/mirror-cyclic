import MirrorCyclic.Classification.LittleFit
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

theorem littleStop (P : Pass f g m) (bf : Binary f) (bg : Binary g)
    (ay : axis q y) (vy : v q y=1) (bad : Bad f g y)
    (qq : q.Prime) (sq : n.factorization q=1) (tiny : q=3 ∨ q=5)
    (qm : ¬ q ∣ m) (active : ∀ k, Live f k → 0<v q k → O (dropF m k)=2*q) : False := by
  have q2 : q≠2 := by omega
  have both (k l : ZMod n) (hk : Live f k) (hl : Live f l) (eq : k+l=y) :
      (0<v q k ∨ 0<v q l) ∧ (O (dropF m k)=2*q ∨ O (dropF m k)=2) := by
    have h := vadd q k l
    rw [eq,vy] at h
    refine ⟨by omega,?_⟩
    by_cases vk : 0<v q k
    · exact .inl (active _ hk vk)
    have o := active _ hl (by omega)
    have dy : v 2 (dropF m l)=1 := by
      change (O _).factorization _=_
      rw [o,Nat.factorization_mul (by decide) qq.ne_zero,add_apply,Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd ((Nat.prime_two.coprime_iff_not_dvd.mp
          (Nat.coprime_two_left.mpr (qq.odd_of_ne_two q2)))),add_zero]
    have a : axis q (dropF m y) := by unfold dropF;rw [mul_comm];exact ay.mul _
    have e : dropF m k+dropF m l=dropF m y := by rw [← dropAdd,eq]
    have ax : axis 2 (dropF m k) := by
      intro s pr ne
      by_cases q' : s=q
      · subst s;rw [dropPure qq _ qm];omega
      rw [offPair a e pr q']
      change (O _).factorization _=_
      rw [o,Nat.factorization_mul (by decide) qq.ne_zero,add_apply,Nat.factorization_eq_zero_of_not_dvd
        (show ¬ s ∣ 2 from fun d => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)),
        Nat.factorization_eq_zero_of_not_dvd (show ¬ s ∣ q from fun d => q' ((Nat.prime_dvd_prime_iff_eq pr qq).mp d)),zero_add]
    exact .inr (by simpa using pureOrd Nat.prime_two ax ((offPair a e Nat.prime_two q2.symm).trans dy))
  obtain ⟨k,hk,vk⟩ : ∃ k, Live f k ∧ 0<v q k := by
    obtain ⟨k,l,_,_,hk,hl,_,_,eq,_⟩ := bad.witness
    exact (both k l hk hl eq).1.elim (fun h => ⟨_,hk,h⟩) (fun h => ⟨_,hl,h⟩)
  obtain ⟨z,l⟩ := occurs m hk
  have little : Little (slice f m z) q := by
    intro w hw pw
    obtain ⟨c,hc,rfl⟩ := preimage hw
    change 0<v q (dropF m c) at pw
    rw [dropPure qq m qm] at pw
    exact active _ hc pw
  obtain ⟨t,⟨w,hw,ow⟩,fit⟩ := littleFit (fun _ => bf _) (fun _ => bg _) (P.sliceNorm z) qq sq tiny little l
    (by change 0<v q (dropF m k);rwa [dropPure qq m qm])
  have atK := P.fromSlice hk l (fit _ (by rw [active _ hk vk];exact fun d => absurd (Nat.le_of_dvd qq.pos d) (by have := qq.pos;omega)))
  obtain ⟨c,hc,rfl⟩ := preimage hw
  change O (dropF m c)=2 at ow
  have atC := P.fromSlice hc hw (fit _ (by rw [ow];exact fun d => q2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two qq).mp d).symm))
  have each (r s : ZMod n) (hr : Live f r) (hs : Live f s) (eq : r+s=y) : ratio f g r=E (dropF m r*t) := by
    rcases (both r s hr hs eq).2 with h|h
    · exact P.orbitEq hk hr ((active _ hk vk).trans h.symm) atK
    exact P.orbitEq hc hr (ow.trans h.symm) atC
  have mul (r s : ZMod n) (hr : Live f r) (hs : Live f s) (eq : r+s=y) :
      ratio f g r*ratio f g s=E (dropF m y*t) := by
    rw [each r s hr hs eq,each s r hs hr ((add_comm ..).trans eq),← Eadd,← add_mul,← dropAdd,eq]
  exact bad fun r s a b hr hs ha hb u v => (mul r s hr hs u).trans (mul a b ha hb v).symm

end Classification
