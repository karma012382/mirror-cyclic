import MirrorCyclic.Classification.Spread
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {r s M L : ℕ}
theorem jointSlots (eq : n=2^L*M) (od : Odd M)
    (bf : Binary f) (pp : p.Prime) (qq : q.Prime) (rr : r.Prime) (ss : s.Prime) (s2 : s≠2)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (hitA : ∃ k, Live f k ∧ i<v p k ∧ 0<v s k) (hitB : ∃ k, Live f k ∧ j<v q k ∧ 0<v s k)
    (hitC : ∃ k, Live f k ∧ b<v r k)
    (sep : ∀ k, Live f k →
      ((i<v p k → v q k≤j ∧ v r k≤b) ∧ (j<v q k → v r k≤b) ∧
      (v p k≤ i → v q k≤j → v r k≤b → O k ∣ 8)))
    (ma : (∀ k, Live f k → i<v p k → 0<v s k → v 2 k≤1) ∨ (∀ k, Live f k → i<v p k → 0<v s k → v 2 k=2))
    (mb : (∀ k, Live f k → j<v q k → 0<v s k → v 2 k≤1) ∨ (∀ k, Live f k → j<v q k → 0<v s k → v 2 k=2)) : False := by
  obtain ⟨u,lu,iu,su⟩ := hitA
  obtain ⟨w,lw,jw,sw⟩ := hitB
  obtain ⟨k,lk,bk⟩ := hitC
  obtain ⟨P,_,_,_,tp,_⟩ := stepAxis ss lu su
  obtain ⟨A,a',aa,da,ta,_⟩ := stepAxis pp lu iu
  obtain ⟨B,b',bb,db,tb,_⟩ := stepAxis qq lw jw
  obtain ⟨C,c',_,dc,tc,z,lc⟩ := stepAxis rr lk bk
  let a := p^a';let d := q^b';let c := r^c'
  have AB : DisjointAt f A B := by intro t l;rw [ta,tb];have := (sep _ l).1;omega
  have AC : DisjointAt f A C := by intro t l;rw [ta,tc];have := (sep _ l).1;omega
  have BC : DisjointAt f B C := by intro t l;rw [tb,tc];have := (sep _ l).2.1;omega
  have ab : a.Coprime d := Nat.coprime_pow_primes _ _ pp qq pq
  have ac : a.Coprime c := Nat.coprime_pow_primes _ _ pp rr pr
  have bc : d.Coprime c := Nat.coprime_pow_primes _ _ qq rr qr
  let F := total3 f a d c A B C
  have per : Period F 8 := by
    apply (spectral _).mpr
    intro k hk
    obtain ⟨u,l⟩ := rowKill hk da
    obtain ⟨v,m⟩ := rowKill u db
    obtain ⟨w,r⟩ := rowKill v dc
    exact (sep k w).2.2 ((ta _).mp l) ((tb _).mp m) ((tc _).mp r)
  have xy (x y : ZMod n) (la : f x≠f (x+A)) (lb : f y≠f (y+B)) : F x≠F y := by
    intro eq
    apply totTest bf AB AC la aa ab ac
    change a ∣ F x
    rw [eq];unfold F
    rw [totSwap,totFlat bf AB.sym BC lb];exact dvd_mul_right ..
  have xz (x : ZMod n) (la : f x≠f (x+A)) : F x≠F z := by
    intro eq
    apply totTest bf AB AC la aa ab ac
    change a ∣ F x
    rw [eq];unfold F
    rw [totTurn,totSwap,totFlat bf AC.sym BC.sym lc];exact dvd_mul_right ..
  have yz (y : ZMod n) (lb : f y≠f (y+B)) : F y≠F z := by
    intro eq
    apply totTest bf AB.sym BC lb bb ab.symm bc
    rw [totSwap];change d ∣ F y
    rw [eq];unfold F
    rw [totTurn,totSwap,totFlat bf AC.sym BC.sym lc];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _


  have flat (x : ZMod n) : F (x+P)=F x := by
    suffices slide F P=F from congrFun this x
    apply ft_ext;intro l;rw [ft_sl]
    by_cases hl : Live F l
    · have d := (spectral _).mp per _ hl
      have h := (va (i:=3) Nat.prime_two).mp d
      rw [mul_neg,(tp l).mpr (h.1 _ ss s2).le,neg_zero,E0,mul_one]
    rw [not_ne_iff.mp hl,zero_mul]
  obtain ⟨x,Lx⟩ := spread eq od per flat lu (A:=A) (by rw [Ne,ta];omega)
    (by rw [Ne,tp];omega) (by simpa only [Ne,ta,tp,not_le] using ma)
  obtain ⟨y,Ly⟩ := spread eq od per flat lw (A:=B) (by rw [Ne,tb];omega)
    (by rw [Ne,tp];omega) (by simpa only [Ne,tb,tp,not_le] using mb)
  have hx : z.val%2≠x.val%2 := by
    intro h;obtain ⟨u,a,c⟩ := Lx z h;exact xz u a c
  have hy : z.val%2≠y.val%2 := by
    intro h;obtain ⟨u,a,c⟩ := Ly z h;exact yz u a c
  obtain ⟨u,a,c⟩ := Lx x rfl
  obtain ⟨w,b,d⟩ := Ly x (by omega)
  exact xy u w a b (c.trans d.symm)

end Classification
