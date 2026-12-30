import MirrorCyclic.Classification.QuadSlots
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {a r s M : ℕ} {A B T k l w : ZMod n}
theorem needCrown (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤2) (bf : Binary f) (big : 5≤r)
    (eq : n=2^2*M) (od : Odd M) : Crown f p r s := by
  by_contra C
  obtain ⟨k,lk,pk,rk,sk⟩ := solo D a C
  obtain ⟨m,lm,pm,sm,rm⟩ := solo D.turn a (fun t => C t.turn)
  have twin (w : ZMod n) (lw : Live f w) (iw : 0<v q w) : v r w=v s w := by
    have := D.hi w
    by_contra! ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact distinctAll e a d D lm pm.ge lw iw (by omega) (by omega)
    exact distinctAll e a d D lk pk.ge lw iw (by omega) (by omega)
  obtain ⟨l,ll,jl,rl⟩ := tallCorner e a d D C big twin
  have sl := (twin l ll jl).symm.trans rl
  have shape (w : ZMod n) (lw : Live f w) (pw : 0<v p w) : v r w+v s w=1 := by
    have := D.hi w
    have u : ¬(v r w=0 ∧ v s w=0) := fun t =>
      distinctAll e a d D lw pw ll jl (t.1.trans rl.symm) (t.2.trans sl.symm)
    by_contra! no
    apply C
    exact ⟨w,lw,pw,fun z _ _ => by have := D.hi z;omega⟩
  obtain ⟨A,i,ai,da,ta,_⟩ := stepAxis D.rr lk (show 0<v r k by omega)
  obtain ⟨B,j,bj,db,tb,_⟩ := stepAxis D.ss lm (show 0<v s m by omega)
  have co := Nat.coprime_pow_primes i j D.rr D.ss D.rs
  have sp := D.simple p D.pp D.p2;have sq := D.simple q D.qq D.q2
  have split : SplitAt f p A B := by intro w lw iw;rw [ta,Ne,tb];have := shape w lw iw;omega
  have sep (w : ZMod n) (lw : Live f w) (pw : 0<v p w) : v q w=0 := by
    have := lt_of_not_ge (separateLevels e a d lw pw);omega
  let U := row f (r^i) A;let V := row f (s^j) B
  apply threeActs (r:=s) (s:=r) D.pp D.qq sp sq ((Nat.coprime_primes D.rr D.ss).mpr D.rs).symm U V
  · intro w hw iw;obtain ⟨lw,rw'⟩ := rowKill hw da
    exact quadSlots D cap (by have := (ta _).mp rw';omega) (sep w lw iw)
  · intro w hw iw;obtain ⟨lw,rw'⟩ := rowKill hw db
    exact quadSlots D.turn cap (by have := (tb _).mp rw';omega) (sep w lw iw)
  · intro w hw iw;obtain ⟨lw,rw'⟩ := rowKill hw da
    have := (ta _).mp rw';have := twin w lw iw;have := lt_of_not_ge (separateLevels e.rev d a lw iw)
    exact bareSlots D cap (by omega) (by omega) (by omega)
  · intro w hw iw;obtain ⟨lw,rw'⟩ := rowKill hw db
    have := (tb _).mp rw';have := twin w lw iw;have := lt_of_not_ge (separateLevels e.rev d a lw iw)
    exact bareSlots D cap (by omega) (by omega) (by omega)
  · have L : Live U m := by
      unfold U Live;rw [ft_keep _ _ ((ta _).mpr rm.le)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) lm
    apply twoActs eq od D.pp L pm.ge
    exact (underCut e a d D cap ll jl rl sl (fun w lw iw => by have := shape w lw iw;omega) da).imp_right
      fun h => h.resolve_right fun ⟨w,_,t,l⟩ => (not_lt_of_ge ((ta w).mp t)) l
  · have L : Live V k := by
      unfold V Live;rw [ft_keep _ _ ((tb _).mpr sk.le)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) lk
    apply twoActs eq od D.pp L pk.ge
    exact (underCut e a d D.turn cap ll jl sl rl (fun w lw iw => by have := shape w lw iw;omega) db).imp_right
      fun h => h.resolve_right fun ⟨w,_,t,l⟩ => (not_lt_of_ge ((tb w).mp t)) l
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

theorem oddFourAll (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h q 1 y)
    (D : Quad n p q r s) (cap : n.factorization 2≤2) (bf : Binary f)
    (eq : n=2^2*M) (od : Odd M) : False := by
  by_cases big : 5≤r
  · exact crownClash e a d D (needCrown e a d D cap bf big eq od)
      (needCrown e.rev d a D.flip cap bf big eq od)
  have bs : 5≤s := by
    have := Nat.odd_iff.mp (D.rr.odd_of_ne_two D.r2);have := Nat.odd_iff.mp (D.ss.odd_of_ne_two D.s2)
    have := D.rs;have := D.rr.two_le;have := D.ss.two_le;omega
  exact crownClash e a d D.turn (needCrown e a d D.turn cap bf bs eq od)
    (needCrown e.rev d a D.flip.turn cap bf bs eq od)

end Classification
