import MirrorCyclic.Classification.TriSlots
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {A B C : ZMod n} {a b c r : ℕ}
theorem reflectSlots (sym : LowReflection f 3) (bf : Binary f) (AB : DisjointAt f A B) (AC : DisjointAt f A C) (BC : DisjointAt f B C)
    (la : f x≠f (x+A)) (lb : f y≠f (y+B)) (lc : f z≠f (z+C))
    (aa : 1<a) (bb : 1<b) (ab : a.Coprime b) (ac : a.Coprime c) (bc : b.Coprime c)
    (da : A*a=0) (db : B*b=0) (dc : C*c=0)
    (trivial : ∀ k, Live f k → k*A=0 → k*B=0 → k*C=0 → O k ∣ 3) : False := by
  let F := total3 f a b c A B C
  obtain ⟨per,s,eq⟩ := totalSym da db dc trivial sym
  obtain ⟨a',b',two⟩ := threeOrbit F per s eq
  have xy : F x≠F y := by
    intro eq
    apply totTest bf AB AC la aa ab ac
    change a ∣ F x
    rw [eq];unfold F
    rw [totSwap,totFlat bf AB.sym BC lb];exact dvd_mul_right ..
  have xz : F x≠F z := by
    intro eq
    apply totTest bf AB AC la aa ab ac
    change a ∣ F x
    rw [eq];unfold F
    rw [totTurn,totSwap,totFlat bf AC.sym BC.sym lc];exact dvd_mul_right ..
  have yz : F y≠F z := by
    intro eq
    apply totTest bf AB.sym BC lb bb ab.symm bc
    rw [totSwap];change b ∣ F y
    rw [eq];unfold F
    rw [totTurn,totSwap,totFlat bf AC.sym BC.sym lc];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  rcases two x with h|h <;> rcases two y with k|k <;> rcases two z with u|u <;> grind

theorem reflectedThree (sym : LowReflection f 3) (bf : Binary f) (pp : p.Prime) (qq : q.Prime) (rr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (hitA : ∃ k, Live f k ∧ i<v p k) (hitB : ∃ k, Live f k ∧ j<v q k)
    (hitC : ∃ k, Live f k ∧ b<v r k)
    (sep : ∀ k, Live f k →
      ((i<v p k → v q k≤j ∧ v r k≤b) ∧ (j<v q k → v r k≤b) ∧
      (v p k≤ i → v q k≤j → v r k≤b → O k ∣ 3))) : False := by
  obtain ⟨u,lu,iu⟩ := hitA
  obtain ⟨w,lw,jw⟩ := hitB
  obtain ⟨k,lk,bk⟩ := hitC
  obtain ⟨A,a,aa,da,ta,x,la⟩ := stepAxis pp lu iu
  obtain ⟨B,b',bb,db,tb,y,lb⟩ := stepAxis qq lw jw
  obtain ⟨C,c,_,dc,tc,z,lc⟩ := stepAxis rr lk bk
  apply reflectSlots sym bf (A:=A) (B:=B) (C:=C) _ _ _ la lb lc aa bb
    (Nat.coprime_pow_primes _ _ pp qq pq) (Nat.coprime_pow_primes _ _ pp rr pr)
    (Nat.coprime_pow_primes _ _ qq rr qr) da db dc
  · exact fun t l x y z => (sep _ l).2.2 ((ta _).mp x) ((tb _).mp y) ((tc _).mp z)
  · intro t l;rw [ta,tb];have := (sep t l).1;omega
  · intro t l;rw [ta,tc];have := (sep t l).1;omega
  intro t l;rw [tb,tc];have := (sep t l).2.1;omega


end Classification
