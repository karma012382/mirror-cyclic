import MirrorCyclic.Classification.FourSlots
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {M r : ℕ}
theorem fivePoints (eq : n=2^2*M) (od : Odd M)
    (bf : Binary f) (pp : p.Prime) (qq : q.Prime) (rr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (hitA : ∃ k, Live f k ∧ i<v p k) (hitB : ∃ k, Live f k ∧ j<v q k)
    (hitC : ∃ k, Live f k ∧ b<v r k)
    (sep : ∀ k, Live f k →
      ((i<v p k → v q k≤j ∧ v r k≤b) ∧ (j<v q k → v r k≤b) ∧
      (v p k≤ i → v q k≤j → v r k≤b → O k ∣ 4)))
    (ma : (∀ k, Live f k → i<v p k → 0<v 2 k) ∨ (∀ k, Live f k → i<v p k → v 2 k≤1))
    (mb : (∀ k, Live f k → j<v q k → 0<v 2 k) ∨ (∀ k, Live f k → j<v q k → v 2 k≤1)) : False := by
  obtain ⟨u,lu,iu⟩ := hitA
  obtain ⟨w,lw,jw⟩ := hitB
  obtain ⟨k,lk,bk⟩ := hitC
  obtain ⟨A,a',aa,da,ta,x,la⟩ := stepAxis pp lu iu
  obtain ⟨B,b',bb,db,tb,y,lb⟩ := stepAxis qq lw jw
  obtain ⟨C,c',_,dc,tc,z,lc⟩ := stepAxis rr lk bk
  let a := p^a';let d := q^b';let c := r^c'
  have AB : DisjointAt f A B := by intro t l;rw [ta,tb];have := (sep _ l).1;omega
  have AC : DisjointAt f A C := by intro t l;rw [ta,tc];have := (sep _ l).1;omega
  have BC : DisjointAt f B C := by intro t l;rw [tb,tc];have := (sep _ l).2.1;omega
  have ab : a.Coprime d := Nat.coprime_pow_primes _ _ pp qq pq
  have ac : a.Coprime c := Nat.coprime_pow_primes _ _ pp rr pr
  have bc : d.Coprime c := Nat.coprime_pow_primes _ _ qq rr qr
  let F := total3 f a d c A B C
  have per : Period F 4 := by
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

  obtain ⟨x',la',dx⟩ := fourStep eq od la (by simpa only [Ne,ta,not_le] using ma)
  obtain ⟨y',lb',dy⟩ := fourStep eq od lb (by simpa only [Ne,tb,not_le] using mb)
  have diff {x y : ZMod n} (h : F x≠F y) : x.val%4≠y.val%4 := fun e => h (fourEqual _ per _ _ e)
  have := diff (xy x y la lb);have := diff (xy x' y la' lb)
  have := diff (xy x y' la lb');have := diff (xy x' y' la' lb')
  have := diff (xz x la);have := diff (xz x' la')
  have := diff (yz y lb);have := diff (yz y' lb')
  omega

end Classification
