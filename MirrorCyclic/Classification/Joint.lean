import MirrorCyclic.Classification.DyFull
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {A P k : ZMod n} {M : ℕ}
def jU (f : Word n) (A P : ZMod n) := plus f (slide f (P+A))
def jV (f : Word n) (A P : ZMod n) := plus (slide f P) (slide f A)
theorem mixedNe :
    ft (jU f A P) k ≠ ft (jV f A P) k ↔ Live f k ∧ k*A≠0 ∧ k*P≠0 := by
  rw [← sub_ne_zero]
  simp only [jU,jV,ft_plus,ft_sl,neg_add,mul_add,Eadd]
  rw [show ∀ a b c : CyclotomicField n ℚ, a+a*(b*c)-(a*b+a*c)=a*((c-1)*(b-1)) by intros;ring]
  simp only [mul_ne_zero_iff,sub_ne_zero,Ne,Eone,mul_neg,neg_eq_zero,Live]

theorem jointShift (eq : n=2^b*M) (od : Odd M)
    (cut : (∀ k, Live f k → k*A≠0 → k*P≠0 → v 2 k≤1) ∨
      (∀ k, Live f k → k*A≠0 → k*P≠0 → v 2 k=2))
    (u : jU f A P x ≠ jV f A P x) :
    jU f A P (x+↑(2*M)) ≠ jV f A P (x+↑(2*M)) := by
  let T : ZMod n := ↑(2*M)
  let U := jU f A P
  let V := jV f A P
  rcases cut with lo|hi
  · have same : plus (slide U T) V=plus U (slide V T) := by
      apply ft_ext;intro l
      simp only [ft_plus,ft_sl]
      by_cases ne : ft U l=ft V l
      · rw [ne,add_comm]
      obtain ⟨ll,la,lp⟩ := mixedNe.mp ne
      have e : l*T=0 := (ord_dvd ..).mp (levelBound eq l 1 (lo l ll la lp))
      rw [mul_neg,e,neg_zero,E0,mul_one,mul_one]
    have s := congrFun same x
    change U x≠V x at u
    change U (x+T)≠V (x+T)
    simp only [plus,slide] at s;omega
  have same : plus U (slide U T)=plus V (slide V T) := by
    apply ft_ext;intro l
    simp only [ft_plus,ft_sl]
    by_cases ne : ft U l=ft V l
    · rw [ne]
    obtain ⟨ll,la,lp⟩ := mixedNe.mp ne
    have d := hi l ll la lp
    have split : E (l* -T)=1 ∨ E (l* -T)= -1 := by
      apply eq_or_eq_neg_of_sq_eq_sq
      have zero : l*(2*T)=0 := by
        rw [show 2*T=(↑(2^2*M : ℕ):ZMod n) by unfold T;push_cast;ring,← ord_dvd]
        exact levelBound eq l 2 d.le
      rw [sq,← Eadd,← mul_add,← two_mul,mul_neg,mul_neg,zero,neg_zero,E0,one_pow]
    have no : E (l* -T)≠1 := by
      rw [Ne,Eone,mul_neg,neg_eq_zero,show T=(↑(2*M):ZMod n) by rfl,← ord_dvd]
      intro a
      have := ((vd Nat.prime_two).mpr d.ge).trans a
      have := Nat.odd_iff.mp od;omega
    rw [split.resolve_left no];ring
  have s := congrFun same x
  change U x≠V x at u
  change U (x+T)≠V (x+T)
  simp only [plus,slide] at s;omega

end Classification
