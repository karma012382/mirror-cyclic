import MirrorCyclic.FourierDeck.Push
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
open Construction (OP)

def Distant (f g : Word n) :=
  (∀ t, ¬∀ x, f x=g (x+t)) ∧ (∀ t, ¬∀ x, f x=bar g (x+t))

theorem weightedSix (od : Odd n) (e : Weighted7 f g) (b : Distant f g) : Construction.Six n := by
  obtain ⟨_,_,H,_,_,⟨_,_,pp,hi,_,_,v⟩,_,_,qq,hj,_,_,w⟩ := (directData od e.trace b.1 b.2).both od
  exact Construction.private_budget (H.orders pp qq hi hj v w)

theorem weighted_any (od : Odd n) (e : Weighted7 f g) (b : Distant f g) : 17325≤n := by
  obtain ⟨p,a,b,q,c,d,hp,ha,hb,hq,hc,hd,ab,cd,co,dv⟩ := weightedSix od e b
  rw [mul_assoc p,mul_assoc q] at co
  have s := co.coprime_mul_left.coprime_mul_left_right
  have u := fifteen hp hq (Construction.distinctOfCo hp co.coprime_mul_right.coprime_mul_right_right)
  have v := fourMin ha hb hc hd ab (Construction.distinctOfCo ha s.coprime_mul_right.coprime_mul_right_right)
    (Construction.distinctOfCo ha s.coprime_mul_right.coprime_mul_left_right)
    (Construction.distinctOfCo hb s.coprime_mul_left.coprime_mul_right_right)
    (Construction.distinctOfCo hb s.coprime_mul_left.coprime_mul_left_right) cd
  apply le_trans _ (Nat.le_of_dvd (NeZero.pos n) dv)
  rw [show p*a*b*(q*c*d)=p*q*(a*b*c*d) by ac_rfl]
  exact Nat.mul_le_mul u v

theorem sixAlloc (ha : 1≤a) (od : Odd M) (six : Construction.Six M) : Alloc a M := by
  obtain ⟨p,x,y,q,c,d,hp,hx,hy,hq,hc,hd,xy,cd,co,k,sz⟩ := six
  have o := Nat.odd_iff.mp od
  have hk : 0<k := by
    by_contra! h
    rw [show k=0 by omega,mul_zero] at sz
    omega
  have use {p x y q d c : ℕ} (hp : OP p) (hx : OP x) (hy : OP y) (hq : OP q) (hd : OP d)
      (xy : x≠y) (hi : 7≤c) (co : Nat.Coprime (p*x*y) c) (sz : M=p*x*y*(q*d*k)*c) : Alloc a M := by
    have m : 9≤q*d*k := le_trans (Nat.mul_le_mul hq.ge hd.ge) (Nat.le_mul_of_pos_right _ hk)
    refine ⟨a-1,1,q*d*k,c,p,x,y,by omega,?_,?_,le_rfl,
      Construction.oddFactor o ⟨p*x*y*c,sz.trans (by ac_rfl)⟩,Construction.oddFactor o ⟨_,sz.trans (mul_comm ..)⟩,
      hp,hx,hy,xy,co,sz⟩
    · exact le_trans (by omega : 4≤q*d*k) (Nat.le_mul_of_pos_left _ (by positivity))
    simp only [pow_one];omega
  have t := co.coprime_mul_left.coprime_mul_left_right
  rcases big hx hy hd xy (Construction.distinctOfCo hx co.coprime_mul_right.coprime_mul_left.coprime_mul_left_right)
    (Construction.distinctOfCo hy t) with u|u|u
  · exact use hq hc hd hp hy cd u co.symm.coprime_mul_right_right.coprime_mul_left_right (sz.trans (by ac_rfl))
  · exact use hq hc hd hp hx cd u co.symm.coprime_mul_left_right (sz.trans (by ac_rfl))
  exact use hp hx hy hq hc xy u co.coprime_mul_left_right (sz.trans (by ac_rfl))

theorem odd_image_alloc [NeZero M] (d : M ∣ n) (ha : 1≤a) (od : Odd M) (hn : 0<n)
    (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y)
    (bad : Distant (push d (raw (Construction.read hn X))) (push d (raw (Construction.read hn Y)))) : Alloc a M :=
  sixAlloc ha od (weightedSix od ((identical hn X Y e).project d).weight bad)

end FourierDeck
