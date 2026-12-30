import MirrorCyclic.Classification.DoubleAll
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
theorem fullRise (e : Exchange f g h) (a : Fail f g p i x)
    (p2 : p≠2) (lk : Live f k) (ik : i≤v p k) (dy : v 2 k=b+1)
    (cover : ∀ z, O z=2^(b+1) → Reach f 2 (x-z)) :
    ∃ t, Pass f (slide h t) (2^(b+1)) := by
  obtain ⟨s,P⟩ := sideLow e a p2 lk ik (by omega)
  rw [dy,Nat.add_sub_cancel] at P
  obtain ⟨t,U⟩ := spinSign (p:=3) (i:=0) P Nat.prime_three (by decide)
    (fun z oz M => by
      obtain ⟨_,_,L,R,ne⟩ := M.flex
      exact ne (packetUnique (e.secondShift s) a.bad (cover _ oz) L R))
  refine ⟨t+s,?_⟩
  rw [show slide h (t+s)=slide (slide h s) t by funext x;simp [slide,add_assoc]]
  apply descendPass P.norm
  rintro z u dz ⟨l,hl,len,eq,rfl⟩
  cases l with
  | nil => simp at eq;subst z;simp [muls]
  | cons k l =>
    apply U _ _ dz
    refine ⟨k,l,hl k (by simp),Nat.zero_le _,fun r h => hl r (by simp [h]),?_,eq,?_⟩
    · simp at len;omega
    simp [muls]

theorem mixCover (a : Fail f g p i x) (p2 : p≠2) (lk : Live f k) (ik : i≤v p k)
    (ll : Live f l) (dy : v 2 l<v 2 k)
    (matchO : ∀ r : ℕ, r.Prime → r≠2 → v r k=v r l) (oz : O z=2^v 2 k) :
    Reach f 2 (x-z) := by
  obtain ⟨az,vz⟩ := (va Nat.prime_two).mp (dvd_of_eq oz)
  have vz' := (vd Nat.prime_two).mp (dvd_of_eq oz.symm)
  apply twoCover lk ll
  intro r pr
  by_cases ne : r=2
  · subst r;rw [sub_eq_add_neg,add_comm,vstill (a.ax _ pr p2.symm),vneg]
    exact .inr (.inl ⟨dy,by omega⟩)
  rw [sub_eq_add_neg,vstill (az.neg _ pr ne)]
  exact .inr (.inr ⟨matchO _ pr ne,vord.mp (axisDiv a.ax (a.level.le.trans ik)) r pr,.inl ne⟩)

theorem forceLittle (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Trio n p q r) (sp : n.factorization p≤2) (sq : n.factorization q≤1) (sr : n.factorization r≤1)
    (_cap : n.factorization 2≤3) (tiny : q=3 ∨ q=5) (bf : Binary f) (bh : Binary h)
    (P : Pass f (slide h t) 4) (high : ∀ w, Live f w → 0<v q w → v 2 w=3) : False := by
  obtain ⟨l,ll,jl⟩ := d.hit
  have eq : n.factorization q=1 := by have := vbound l q;omega
  apply littleStop P bf (fun _ => bh _) d.ax d.level (d.bad.slideBad t) d.pr eq tiny (by rcases tiny with rfl|rfl <;> decide)
  intro w lw iw
  obtain ⟨_,_,_,hi⟩ := pSplit e a d D sp sq sr
  have val (s : ℕ) (ne : s≠2) : v s (dropF 4 w)=v s w := dropPow (i:=2) Nat.prime_two s ne w
  apply ord2q d.pr D.q2
  · change v 2 (dropF (2^2) w)=1;rw [dropSelf Nat.prime_two,high _ lw iw]
  · rw [val _ D.q2];have := vbound w q;omega
  intro s pr s2 nq
  rw [val _ s2]
  by_cases dn : s ∣ n
  · rcases D.two _ pr dn s2 with t|t|t
    · subst s;have := lt_of_not_ge fun u => separateLevels e a d lw u iw;omega
    · contradiction
    rw [t,(hi _ lw iw).1]
  exact lacks _ dn

end Classification
