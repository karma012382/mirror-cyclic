import MirrorCyclic.FourierDeck.Fold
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

variable {p a b : ℕ} {x y T : ZMod n} {f : Word n}
def slide (f : Word n) (t : ZMod n) : Word n := fun x => f (x+t)
def row (f : Word n) (b : ℕ) (h : ZMod n) : Word n :=
  fun z => ∑ i ∈ range b, f (z+h*i)
def plus (f g : Word n) : Word n := fun x => f x + g x
def scale (a : ℕ) (f : Word n) : Word n := fun x => a*f x

theorem ft_ext {f g : Word n} (e : ∀ k, ft f k=ft g k) : f=g := by
  funext x
  apply Nat.cast_injective (R:=K n)
  apply mul_left_cancel₀ n0
  rw [← inv,← inv]
  exact sum_congr rfl fun k _ => by rw [e]

theorem ft_sl (f : Word n) (t k : ZMod n) : ft (slide f t) k = ft f k * E (k* -t) := by
  rw [← shift]
  unfold ft slide
  apply sum_congr rfl
  intro i _
  rw [add_comm t]

theorem ft_plus (f g : Word n) (k : ZMod n) : ft (plus f g) k=ft f k+ft g k := by
  simp only [ft,plus,Nat.cast_add,add_mul,sum_add_distrib]
theorem ft_sc (a : ℕ) (f : Word n) (k : ZMod n) : ft (scale a f) k= a* ft f k := by
  simp only [ft,scale,Nat.cast_mul,mul_assoc,mul_sum]

theorem Ep (x : ZMod n) (i : ℕ) : E (x*(i : ZMod n))=E x ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ,mul_add,mul_one,Eadd,ih,pow_succ]

theorem ft_row (f : Word n) (b : ℕ) (h k : ZMod n) :
    ft (row f b h) k = ft f k * ∑ i ∈ range b, E (k* -h)^i := by
  rw [mul_sum,ft]
  simp only [row,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change ft (slide f (h*i)) k = ft f k * _
  rw [ft_sl,← Ep, mul_assoc,neg_mul]

theorem ft_keep (f : Word n) (b : ℕ) {h k : ZMod n} (hk : k*h=0) :
    ft (row f b h) k= b* ft f k := by
  rw [ft_row]
  simp [hk,mul_comm]

theorem ft_kill (f : Word n) (b : ℕ) {h k : ZMod n} (hk : k*h≠0) (hb : k*h*b=0) :
    ft (row f b h) k=0 := by
  rw [ft_row]
  have h1 : E (k* -h)≠1 := by simpa using hk
  have t := geom_sum_mul (E (k* -h)) b
  rw [← Ep,mul_neg,neg_mul,hb,neg_zero,E0,sub_self] at t
  rw [mul_neg,(mul_eq_zero.mp t).resolve_right (by simpa using sub_ne_zero.mpr h1),mul_zero]

theorem hitA (pp : p.Prime) (ha : a.Prime) (ab : a≠b) (hb : b.Prime) {k : ZMod n}
    (e : O k=p*a) : k*(↑(p*a) : ZMod n)=0 ∧ k*(↑(p*b) : ZMod n)≠0 ∧
      k*(↑(p*b) : ZMod n)*(a : ZMod n)=0 := by
  rw [← ord_dvd,Ne,← ord_dvd,mul_assoc,← Nat.cast_mul,← ord_dvd,e]
  exact ⟨dvd_refl _,fun h => ab ((Nat.prime_dvd_prime_iff_eq ha hb).mp
    (Nat.dvd_of_mul_dvd_mul_left pp.pos h)),by rw [mul_right_comm];exact dvd_mul_right ..⟩

structure Grid (f : Word n) (p a b : ℕ) (T : ZMod n) : Prop where
  pp : p.Prime
  ha : a.Prime
  hb : b.Prime
  ab : a≠b
  support : ∀ k, Live f k → k*T≠0 → O k=p*a ∨ O k=p*b
  hot : ∃ k, Live f k ∧ k*T≠0 ∧ O k=p*a
  cold : ∃ k, Live f k ∧ k*T≠0 ∧ O k=p*b

theorem Grid.identity (G : Grid f p a b T) (r z : ZMod n) :
    a*b*f (z+T*r) + (a*row f b (p*a) z + b*row f a (p*b) z) =
    a*b*f z + (a*row f b (p*a) (z+T*r)+b*row f a (p*b) (z+T*r)) := by
  let S := plus (scale a (row f b (p*a))) (scale b (row f a (p*b)))
  let R := scale (a*b) f
  suffices e : plus (slide R (T*r)) S=plus R (slide S (T*r)) from congrFun e z
  apply ft_ext
  intro k
  rw [ft_plus,ft_plus R,ft_sl,ft_sl]
  by_cases e : k*T=0
  · rw [mul_neg,← mul_assoc,e,zero_mul,neg_zero,E0,mul_one,mul_one]
  have u : ft R k = ft S k := by
    dsimp only [S,R]
    rw [ft_sc,ft_plus,ft_sc,ft_sc,Nat.cast_mul]
    by_cases hk : Live f k
    · rcases G.support k hk e with w|w
      · obtain ⟨l,m,t⟩ := hitA G.pp G.ha G.ab G.hb w
        rw [ft_keep f b (by simpa using l),ft_kill f a (by simpa using m) (by simpa using t)];ring
      · obtain ⟨l,m,t⟩ := hitA G.pp G.hb (Ne.symm G.ab) G.ha w
        rw [ft_keep f a (by simpa using l),ft_kill f b (by simpa using m) (by simpa using t)];ring
    simp [ft_row,not_ne_iff.mp hk]
  rw [u,add_comm]

end FourierDeck
