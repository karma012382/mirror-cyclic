import MirrorCyclic.FourierDeck.Width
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

open Construction (OP)
variable {a b c d : ℕ} {f g : Word n}
theorem fifteen (ha : OP a) (hb : OP b) (ab : a≠b) : 15≤a*b := by
  have := ha.ge; have := hb.ge; have := ha.odd; have := hb.odd
  rcases (by omega : 5≤a ∨ 5≤b) with u|u
  · exact Nat.mul_le_mul u hb.ge
  exact Nat.mul_le_mul ha.ge u

theorem triple (ha : OP a) (hb : OP b) (hc : OP c) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    105≤a*b*c := by
  rcases big ha hb hc ab ac bc with u|u|u
  · rw [mul_assoc];exact Nat.mul_le_mul u (fifteen hb hc bc)
  · rw [mul_right_comm]; exact Nat.mul_le_mul (fifteen ha hc ac) u
  exact Nat.mul_le_mul (fifteen ha hb ab) u

theorem fourMin (ha : OP a) (hb : OP b) (hc : OP c) (hd : OP d)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    1155≤a*b*c*d := by
  have l {x : ℕ} (h : OP x) : x=3 ∨ x=5 ∨ x=7 ∨ 11≤x := by
    have u : x≠9 := fun e => (show ¬Nat.Prime 9 by decide) (e ▸ prime h)
    have := h.ge; have := h.odd
    omega
  have := l ha; have := l hb; have := l hc; have := l hd
  rcases (by omega : 11≤a ∨ 11≤b ∨ 11≤c ∨ 11≤d) with u|u|u|u
  · rw [show a*b*c*d=b*c*d*a by ac_rfl]
    exact Nat.mul_le_mul (triple hb hc hd bc bd cd) u
  · rw [show a*b*c*d=a*c*d*b by ac_rfl]
    exact Nat.mul_le_mul (triple ha hc hd ac ad cd) u
  · rw [mul_right_comm]
    exact Nat.mul_le_mul (triple ha hb hd ab ad bd) u
  exact Nat.mul_le_mul (triple ha hb hc ab ac bc) u

theorem minimum (od : Odd n) (h : Trace f g) (bad : ∀ t, ¬∀ x, f x=g (x+t))
    (opp : ∀ t, ¬∀ x, f x=bar g (x+t)) (small : ∀ x, f x≤3) : 51975≤n := by
  obtain ⟨p,a,b,q,c,d,m,hp,ha,hb,hq,hc,hd,ab,cd,co,hm,eq⟩ := (directData od h bad opp).weighted od small
  rw [mul_assoc p,mul_assoc q] at co
  have s := co.coprime_mul_left.coprime_mul_left_right
  have u := fifteen hp hq (Construction.distinctOfCo hp co.coprime_mul_right.coprime_mul_right_right)
  have v := fourMin ha hb hc hd ab (Construction.distinctOfCo ha s.coprime_mul_right.coprime_mul_right_right)
    (Construction.distinctOfCo ha s.coprime_mul_right.coprime_mul_left_right)
    (Construction.distinctOfCo hb s.coprime_mul_left.coprime_mul_right_right)
    (Construction.distinctOfCo hb s.coprime_mul_left.coprime_mul_left_right) cd
  rw [eq,show p*a*b*(q*c*d)=p*q*(a*b*c*d) by ac_rfl]
  exact Nat.mul_le_mul hm (Nat.mul_le_mul u v)

def Weighted7 (f g : Word n) := ∀ P : List (ZMod n), P.length≤7 →
  card f P + card (bar f) P=card g P + card (bar g) P

theorem Weighted7.trace (h : Weighted7 f g) : Trace f g := by
  intro l hl hz
  have v := scanExt (l:=l) (F:=fun p => card f p+card (bar f) p)
    (G:=fun p => card g p+card (bar g) p) (fun P hp => h P (by omega))
  rw [scanBoth,scanBoth,scanEq _ hz,scanEq _ hz,scanEq _ hz,scanEq _ hz,← mul_add,← mul_add] at v
  exact mul_left_cancel₀ n0 v

theorem weighted_lower (od : Odd n) (h : Weighted7 f g) (bad : ∀ t, ¬∀ x, f x=g (x+t))
    (opp : ∀ t, ¬∀ x, f x=bar g (x+t)) (small : ∀ x, f x≤3) : 51975≤n :=
  minimum od h.trace bad opp small

end FourierDeck
