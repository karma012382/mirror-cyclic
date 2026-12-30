import MirrorCyclic.FourierDeck.Minimum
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

variable {M a : ℕ} {f g : Word n}
def Period (f : Word n) (h : ℕ) := ∀ x, f x=f (x+h)

theorem spectral (h : ℕ) : Period f h ↔ ∀ k, Live f k → O k ∣ h := by
  constructor
  · intro u k hk
    rw [ord_dvd]
    by_contra ne
    obtain ⟨x,hx⟩ := changed hk ne
    exact hx (u x)
  intro u
  apply move
  intro k
  by_cases hk : Live f k
  · rw [(ord_dvd ..).mp (u k hk),Eone.mpr rfl,mul_one]
  simp [not_ne_iff.mp hk]

theorem Period.per {F : ℕ → ℕ} (p : Construction.Per n F) (u : Period (raw (n:=n) F) M) : Construction.Per M F := by
  have l (x : ℕ) : F x=F (x+M) := by rw [← raw_nat p x,← raw_nat p (x+M),Nat.cast_add,u (x : ZMod n)]
  have step (x i : ℕ) : F x=F (x+M*i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,← add_assoc,← l,← ih]
  intro x
  simpa [Nat.mod_add_div] using step (x%M) (x/M)

theorem flipReduce {F : ℕ → ℕ} (hn : 0<n) (hm : 0<M) (d : M ∣ n) (p : Construction.Per M F) :
    Construction.flip n F=Construction.flip M F := by
  funext x
  apply Construction.extmod p
  have z {m : ℕ} (pos : 0<m) : x+Construction.rev m x+1 ≡ 0 [MOD m] := by
    show _ %m = _%m
    rw [Nat.add_mod,Construction.revSum pos,Nat.add_mod_mod, Nat.sub_add_cancel pos,Nat.mod_self,Nat.zero_mod]
  have t := ((z hn).of_dvd d).trans (z hm).symm
  exact (Nat.ModEq.refl x).add_left_cancel ((Nat.ModEq.refl 1).add_right_cancel t)

theorem repeated {F : ℕ → ℕ} (hm : 0<M) (p : Construction.Per M F) (a : ℕ) (P : List ℕ) :
    Construction.met (M*a) F P = a * Construction.met M F P := by
  unfold Construction.met moment
  rw [Construction.divsum hm,tot_range,tot_range,mul_sum]
  apply sum_congr rfl
  intro i _
  have q := Construction.metPer p P
  rw [tot_range]
  have t (j : ℕ) := Construction.extmod q (x:=i+M*j) (y:=i) (by simp)
  simp [t]

theorem shrink (hn : 0<n) (hm : 0<M) (d : M ∣ n) (X Y : Fin n → Bool)
    (e : Construction.Same7 hn X Y) (bad : ¬Construction.Cong hn X Y)
    (x : Period (raw (n:=n) (Construction.read hn X)) M) (y : Period (raw (n:=n) (Construction.read hn Y)) M) :
    Mirror7Collision M := by
  have px := x.per (Construction.readPer hn X)
  have py := y.per (Construction.readPer hn Y)
  have r := Construction.rd hm px (Construction.readBin hn X)
  have s := Construction.rd hm py (Construction.readBin hn Y)
  refine ⟨hm,Construction.bitSet (Construction.read hn X),Construction.bitSet (Construction.read hn Y),?_,?_⟩
  · intro P hp
    unfold Construction.deck
    rw [r,s]
    have l := e P hp
    have dd {F : ℕ → ℕ} (p : Construction.Per M F) : Construction.D n F P=n/M * Construction.D M F P := by
      unfold Construction.D
      rw [flipReduce hn hm d p,← Nat.mul_div_cancel' d,repeated hm p,repeated hm (Construction.flipP M F),mul_add]
      simp [Nat.mul_div_cancel_left _ hm]
    unfold Construction.deck at l
    rw [dd px,dd py] at l
    exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hn d) hm) l
  intro c
  apply bad
  unfold Construction.Cong at *
  rw [r,s] at c
  rw [flipReduce hn hm d py]
  exact c

def Alloc (a M : ℕ) := ∃ i j s r p b c, i+j=a ∧ Construction.Allocation i j M s r p b c
theorem allocated (ha : 1≤a) (odd : Odd M) (pos : PosOdd M) : Alloc a M := by
  obtain ⟨p,b,c,q,d,e,m,hp,hb,hc,hq,hd,he,bc,_,co,hm,s⟩ := pos
  have eq : M=p*b*c*m*(q*d*e) := s.trans (by ac_rfl)
  have v := Nat.odd_iff.mp odd
  have t : 27 ≤ q*d*e := Nat.mul_le_mul (Nat.mul_le_mul hq.ge hd.ge) he.ge
  refine ⟨a-1,1,m,q*d*e,p,b,c,by omega,?_,?_,le_rfl,
    Construction.oddFactor v ⟨_,s⟩,Construction.oddFactor v ⟨_,eq.trans (mul_comm ..)⟩,hp,hb,hc,bc,co,eq⟩
  · exact le_trans (by omega : 4≤m) (Nat.le_mul_of_pos_left m (by positivity))
  simp only [pow_one];omega

end FourierDeck
