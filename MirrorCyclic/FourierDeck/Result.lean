import MirrorCyclic.FourierDeck.Break
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2200
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FourierDeck
open Finset IsCyclotomicExtension DeckFiber Witness2880
variable {n : ℕ} [NeZero n]
attribute [local instance 2000] CyclotomicField.algebra

variable {M a h : ℕ} {f g : Word n}

theorem firstClash (d : Dir 3 f g) (b : ∀ t, ¬∀ x, f x=g (x+t)) (eq : n=2^a*M)
    (u : Fits f g M) : ∃ i<a, Break f g (2^i*M) := by
  obtain ⟨i,hi,p,q⟩ := firstBreak (a:=a) u (by rw [← eq];exact noFit b)
  rw [pow_succ',mul_assoc] at q
  exact ⟨i,hi,breaks d p q⟩

theorem dyadicClash [NeZero M] (d : M ∣ n) (v : Data f g)
    (l : ¬ Distant (push d f) (push d g)) (eq : n=2^a*M) :
    ∃ i<a, Break f g (2^i*M) ∨ Break f (bar g) (2^i*M) := by
  by_cases r : ∀ t, ¬∀ x, push d f x=push d g (x+t)
  · have u := mt (And.intro r) l
    have w := not_forall.mp u
    obtain ⟨t,e⟩ := w
    have s := not_not.mp e
    rw [← pushBar] at s
    obtain ⟨i,hi,p⟩ := firstClash v.rev v.opp eq (fitsOdd d t s)
    exact ⟨i,hi,.inr p⟩
  obtain ⟨t,e⟩ := not_forall.mp r
  obtain ⟨i,hi,p⟩ := firstClash v.dir v.bad eq (fitsOdd d t (not_not.mp e))
  exact ⟨i,hi,.inl p⟩

structure Highest (f g : Word n) (h : ℕ) : Prop where
  twice : Period f (2*h) ∧ Period g (2*h)
  active : ∃ k, Upper f h k ∧ Upper g h k
  physical : PairWave f h ∧ PairWave g h
  direct : Miss f g h
  reflected : Miss f (bar g) h
  spectralSign : ∀ k, Live f k → E (k*(h:ZMod n))=if O k ∣ h then 1 else -1

theorem highest (d : Data f g) (x : Binary f) (y : Binary g) (p : Period f (2*h))
    (q : ¬Period f h) : Highest f g h := by
  have v := p.twin d.dir
  refine ⟨⟨p,v⟩,?_,⟨wave x p,wave y v⟩,mismatch p d.dir d.bad,mismatch p d.rev d.opp,fun _ => sign p⟩
  rw [spectral] at q
  push Not at q
  obtain ⟨k,w,z⟩ := q
  have t := (spectral _).mp p k w
  exact ⟨k,⟨w,t,z⟩,⟨liveD d.dir w,t,z⟩⟩

def Residue (f g : Word n) (a M : ℕ) := (∃ i<a, Highest f g (2^i*M)) ∧
  (∃ j<a, Break f g (2^j*M) ∨ Break f (bar g) (2^j*M))

theorem even_bridge (gate : Construction.Gate7to3 n) (ha : 1≤a) (od : Odd M) (eq : n=2^a*M)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) (bad : ¬Construction.Cong hn X Y) :
    Alloc a M ∨ Residue (raw (n:=n) (Construction.read hn X)) (raw (Construction.read hn Y)) a M := by
  have hm : 0<M := by have := Nat.odd_iff.mp od;omega
  have : NeZero M := ⟨hm.ne'⟩
  have d : M ∣ n := ⟨_,eq.trans (mul_comm ..)⟩
  let f : Word n := raw (Construction.read hn X)
  let g : Word n := raw (Construction.read hn Y)
  have v : Data f g := extract gate hn X Y e bad
  by_cases h : Period f M
  · exact Or.inl (allocated ha od ((odd_complete od).mpr (shrink hn hm d X Y e bad h (h.twin v.dir))))
  by_cases l : Distant (push d f) (push d g)
  · exact .inl (odd_image_alloc d ha od hn X Y e l)
  have p : Period f (2^a*M) := by rw [← eq,spectral];exact fun k _ => on k
  obtain ⟨i,hi,r,s⟩ := descend p h
  rw [pow_succ',mul_assoc] at r
  exact .inr ⟨⟨i,hi,highest v (readBin hn X) (readBin hn Y) r s⟩,dyadicClash d v l eq⟩

theorem top_iff (od : Odd M) (i : ℕ) (k : ZMod n) :
    Upper f (2^i*M) k ↔ Live f k ∧ O k ∣ 2^(i+1)*M ∧ 2^(i+1) ∣ O k := by
  unfold Upper
  rw [← mul_assoc,← pow_succ']
  exact and_congr_right fun _ => and_congr_right fun h => layerDvd od h


namespace Pure
-- A rectangle with two independent rises of at least two has a vertex at least four.
theorem rise {x y : ℕ} (v : x+2≤y) : 2≤y :=
  Nat.le_trans (Nat.le_add_left 2 x) v
theorem corner {x y z : ℕ} (v : x+2≤y) (w : y+2≤z) : 4≤z :=
  Nat.le_trans (Nat.add_le_add_right (rise v) 2) w
theorem small {x y z : ℕ} (v : x+2≤y) (w : y+2≤z) (u : z≤3) : False :=
  Nat.not_succ_le_self 3 (Nat.le_trans (corner v w) u)
end Pure

end FourierDeck
