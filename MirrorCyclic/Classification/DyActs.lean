import MirrorCyclic.Classification.QuadOdd
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {a r s M : ℕ} {A B T k l w t' : ZMod n}
theorem dyActs (D : Quad n p q r s) (cap : n.factorization 2≤2) (bf : Binary f)
    (eq : n=2^2*M) (od : Odd M)
    (lk : Live f k) (pk : v p k=1) (rk : v r k=1) (sk : v s k=0)
    (lm : Live f t') (pm : v p t'=1) (sm : v s t'=1) (rm : v r t'=0)
    (ll : Live f l) (jl : 0<v q l) (rl : v r l=0)
    (twin : ∀ w, Live f w → 0<v q w → v r w=v s w)
    (shape : ∀ w, Live f w → 0<v p w → v r w+v s w=1)
    (sep : ∀ w, Live f w → 0<v p w → v q w=0)
    (low : ∀ w, Live f w → 0<v p w → v 2 w≤1) : False := by
  obtain ⟨A,i,ai,da,ta,_⟩ := stepAxis D.rr lk (show 0<v r k by omega)
  obtain ⟨B,j,bj,db,tb,_⟩ := stepAxis D.ss lm (show 0<v s t' by omega)
  have co := Nat.coprime_pow_primes i j D.rr D.ss D.rs
  have sp := D.simple p D.pp D.p2;have sq := D.simple q D.qq D.q2
  have split : SplitAt f p A B := by intro w lw iw;rw [ta,Ne,tb];have := shape w lw iw;omega
  let U := row f (r^i) A;let V := row f (s^j) B
  apply threeActs (r:=s) (s:=r) D.pp D.qq sp sq ((Nat.coprime_primes D.rr D.ss).mpr D.rs).symm U V
  · intro w hw iw;obtain ⟨lw,rw'⟩ := rowKill hw da
    exact quadSlots D cap (by have := (ta _).mp rw';omega) (sep w lw iw)
  · intro w hw iw;obtain ⟨lw,rw'⟩ := rowKill hw db
    exact quadSlots D.turn cap (by have := (tb _).mp rw';omega) (sep w lw iw)
  · intro w hw iw;obtain ⟨lw,rw'⟩ := rowKill hw da
    have := (ta _).mp rw';have := twin w lw iw;have := (show v p w=0 by by_contra! h;have := sep w lw (by omega);omega)
    exact bareSlots D cap (by omega) (by omega) (by omega)
  · intro w hw iw;obtain ⟨lw,rw'⟩ := rowKill hw db
    have := (tb _).mp rw';have := twin w lw iw;have := (show v p w=0 by by_contra! h;have := sep w lw (by omega);omega)
    exact bareSlots D cap (by omega) (by omega) (by omega)
  · have L : Live U t' := by
      unfold U Live;rw [ft_keep _ _ ((ta _).mpr rm.le)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) lm
    apply twoActs eq od D.pp L pm.ge
    exact .inr fun _ hw iw => low _ (rowKill hw da).1 iw
  · have L : Live V k := by
      unfold V Live;rw [ft_keep _ _ ((tb _).mpr sk.le)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) lk
    apply twoActs eq od D.pp L pk.ge
    exact .inr fun _ hw iw => low _ (rowKill hw db).1 iw
  · have L : Live U l := by
      unfold U Live;rw [ft_keep _ _ ((ta _).mpr rl.le)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ll
    obtain ⟨T,_,_,_,test,z,diff⟩ := stepAxis D.qq L jl
    have tt : Along q T := fun w ne => lt_of_not_ge (mt (test w).mpr ne)
    exact ⟨z,⟨T,tt,diff⟩,⟨T,tt,twinChange da db (by omega)
      (fun w lw h => by rw [ta,tb,twin w lw (tt w h)]) z diff⟩⟩
  · exact fun _ => splitDisjoint bf da db co (by omega) (by omega) split
  · exact fun _ => actConflict bf da db co (by omega) split sep
  exact fun _ => actConflict bf db da co.symm (by omega) split.flip sep


end Classification
