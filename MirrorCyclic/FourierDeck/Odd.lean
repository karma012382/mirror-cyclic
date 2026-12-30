import MirrorCyclic.FourierDeck.Reflect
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

variable {f g : Word n} {p q A B C D b : ℕ} {t s : Slope n} {a u c d : ZMod n}

theorem FourRows.cross (h : FourRows f p q A B C D) (bin : Binary f) {r l : ℕ}
    (pr : p ∣ r) (ql : q ∣ l) : Construction.disj (Color f p r) (Color f p l) := by
  rintro i ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  have sep (z : ZMod n) (hz : Live (slice f p i) z) (dp : p ∣ O z) : O z ∣ p*A*B := by
    obtain ⟨k,hk,rfl⟩ := preimage hz
    change L p k ∣ _
    rcases h.left k hk dp with u|u <;> rw [u]
    · exact dvd_mul_right ..
    rw [mul_right_comm]; exact dvd_mul_right ..
  have sep' (z : ZMod n) (hz : Live (slice f p i) z) (dq : q ∣ O z) : O z ∣ q*C*D := by
    obtain ⟨k,hk,rfl⟩ := preimage hz
    change L p k ∣ _
    rcases h.right k hk dq with u|u <;> rw [u]
    · exact dvd_mul_right ..
    rw [mul_right_comm]; exact dvd_mul_right ..
  have co := h.co.symm.coprime_mul_right.coprime_mul_right
  obtain ⟨k,j,ak,aj,ne⟩ := mixed (f:=slice f p i) (a:=x) (b:=y) (fun _ => bin _)
    (prime h.pp) (prime h.qq) (by decide : 0<1) (by decide : 0<1)
    ⟨hx,by simpa⟩ ⟨hy,by simpa⟩ (fun k v e => by
      rw [pow_one] at e
      exact (prime h.qq).coprime_iff_not_dvd.mp co (dvd_trans e (sep k v.1 (by simpa using v.2))))
  exact ne (Nat.Coprime.of_dvd_right (sep' j aj.1 (by simpa using aj.2))
    (Nat.Coprime.of_dvd_left (sep k ak.1 (by simpa using ak.2)) h.co))

theorem FourRows.layers (h : FourRows f p q A B C D) (bin : Binary f) (R : Reflection f t p b) :
    Construction.Layers p := by
  have : NeZero p := ⟨R.pp.ne_zero⟩
  have pn : p ∣ n := by rw [h.size,sq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  let z : ZMod p := ZMod.castHom pn (ZMod p) (-1-(b : ZMod n))
  have l (r : ℕ) (hr : ∃ x, Live f x ∧ L p x=r) : Construction.labelSet p z.val (Color f p r) :=
    label pn hr R.transport rfl
  exact ⟨z.val,_,_,_,_,z.val_lt,l _ h.a,l _ h.b,l _ h.c,l _ h.d,
    solo R.pp (prime h.x) (prime h.y) h.ab bin h.left,
    h.cross bin (dvd_mul_right ..) (dvd_mul_right ..),h.cross bin (dvd_mul_right ..) (dvd_mul_right ..),
    h.cross bin (dvd_mul_right ..) (dvd_mul_right ..),h.cross bin (dvd_mul_right ..) (dvd_mul_right ..),
    solo (prime h.qq) (prime h.z) (prime h.w) h.cd bin h.right⟩

theorem noSmall (H : Both f t s) (neg : ¬PosOdd n) (bin : Binary f)
    (pp : p.Prime) (qq : q.Prime) (lo : p=3 ∨ p=5)
    (v : Gap f t (p^2) a u) (w : Gap f s q c d)
    (ch : Chart f (bar f) (Plus t s)) (dir : Dir 3 f (bar f)) : False := by
  obtain ⟨_,_,_,_,h⟩ := fourRows H neg pp qq v w
  have R : Reflection f (Plus t s) p (Plus t s a) := ⟨H.odd,pp,ch,dir,align H neg bin pp qq v w⟩
  exact Construction.noLayers (Or.inr lo) (h.layers bin R)

theorem Data.positive (D : Data f g) (od : Odd n) (bin : Binary f) : PosOdd n := by
  by_contra neg
  obtain ⟨t,s,H,ht,hs,⟨p,i,pp,hi,a,b,v⟩,q,j,qq,hj,c,d,w⟩ := D.both od
  have ch := mirrorChart D ht hs
  rcases H.height neg bin pp qq hi hj v w with ⟨rfl,rfl,lo⟩|⟨rfl,rfl,lo⟩
  · rw [pow_one] at w
    exact noSmall H neg bin pp qq lo v w ch (barDir D)
  rw [pow_one] at v
  have eq : Plus t s=Plus s t := funext fun _ => Nat.add_comm .. 
  rw [eq] at ch
  exact noSmall H.rev neg bin qq pp lo w v ch (barDir D)

theorem necessity (gate : Construction.Gate7to3 n) (od : Odd n) (hn : 0<n) (X Y : Fin n → Bool)
    (e : Construction.Same7 hn X Y) (bad : ¬Construction.Cong hn X Y) : PosOdd n :=
  (extract gate hn X Y e bad).positive od (readBin hn X)

def Mirror7Collision (n : ℕ) := ∃ (hn : 0<n) (X Y : Fin n → Bool),
    Construction.Same7 hn X Y ∧ ¬ Construction.Cong hn X Y

omit [NeZero n] in
theorem odd_iff (gate : Construction.Gate7to3 n) (od : Odd n) : PosOdd n ↔ Mirror7Collision n := by
  have : NeZero n := ⟨by have := Nat.odd_iff.mp od; omega⟩
  constructor
  · intro h
    obtain ⟨hn,X,Y,e,_,v⟩ := suff h
    exact ⟨hn,X,Y,e,v⟩
  rintro ⟨hn,X,Y,e,v⟩
  exact necessity gate od hn X Y e v

omit [NeZero n] in
theorem odd_iff_card8 (gate : Construction.Gate7to3 n) (od : Odd n) : PosOdd n ↔ Construction.Mirror7 n := by
  have : NeZero n := ⟨by have := Nat.odd_iff.mp od; omega⟩
  refine ⟨suff,?_⟩
  rintro ⟨hn,X,Y,e,_,v⟩
  exact (odd_iff gate od).mpr ⟨hn,X,Y,e,v⟩

end FourierDeck
