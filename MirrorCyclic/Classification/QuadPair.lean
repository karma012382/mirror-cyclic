import MirrorCyclic.Classification.LowTwin
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h G : Word n} {r s M : ℕ} {k l w u c : ZMod n}
def Incl (q r s : ℕ) (k l : ZMod n) := v q k≤v q l ∧ v r k≤v r l ∧ v s k≤v s l
theorem quadApart (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Quad n p q r s) (F : Fork f G (2^(j-1)) x k l t u)
    (pk : v p k=1) (pl : v p l=1) : ¬Incl q r s k l := by
  rintro ⟨i,j',b⟩
  apply F.noMiddle F.lk (dropDiv _ (axisDiv a.ax (by rw [a.level,pk]))) (dvd_refl _)
  apply D.divBy
  · rw [cutDy e a d F.lk pk.ge];omega
  all_goals rw [dropV _ (by positivity),dropV _ (by positivity)];omega

theorem pairAnti (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Quad n p q r s) (lk : Live f k) (pk : v p k=1)
    (lz : Live f z) (lw : Live f w) (eq : z+w=y) (z2 : v 2 z=j) :
    ¬Incl q r s k z ∧ ¬Incl q r s z k := by
  have L := lt_of_not_ge (separateLevels e a d lk pk.ge)
  have Z := lt_of_not_ge (fun h => separateLevels e a d lz h z2.ge)
  constructor
  · rintro ⟨u,v,t⟩
    exact aboveHit e a d lk L (fun b ab eb => a.atLevel ab (eb.trans pk)) lw lz
      ((add_comm ..).trans eq) (D.off _ _ u v t)
  rintro ⟨u,v,t⟩
  apply directHit e a d lk pk.ge lz z2
  intro b pb ne
  by_cases bp : b=p
  · subst b;omega
  exact D.off _ _ u v t b pb ne bp

theorem quadPair (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Quad n p q r s) (cap : n.factorization 2≤2) (bf : Binary f)
    (hn : n=2^2*M) (od : Odd M)
    (lz : Live f z) (lw : Live f w) (eq : z+w=y) (z2 : v 2 z=j) : False := by
  obtain ⟨G,k,l,t,u,ik,il,F⟩ := forks e a d
  obtain ⟨pk,qk,rk,sk⟩ := D.hi k
  obtain ⟨pl,ql,rl,sl⟩ := D.hi l
  obtain ⟨pz,qz,rz,sz⟩ := D.hi z
  have nk := quadApart e a d D F (by omega) (by omega)
  have nl := quadApart e a d D F.rev (by omega) (by omega)
  have N := pairAnti e a d D F.lk (by omega) lz lw eq z2
  have L := pairAnti e a d D F.ll (by omega) lz lw eq z2
  have T := bits ⟨v q k,Nat.lt_succ_of_le qk⟩ ⟨v r k,Nat.lt_succ_of_le rk⟩ ⟨v s k,Nat.lt_succ_of_le sk⟩
    ⟨v q l,Nat.lt_succ_of_le ql⟩ ⟨v r l,Nat.lt_succ_of_le rl⟩ ⟨v s l,Nat.lt_succ_of_le sl⟩
    ⟨v q z,Nat.lt_succ_of_le qz⟩ ⟨v r z,Nat.lt_succ_of_le rz⟩ ⟨v s z,Nat.lt_succ_of_le sz⟩
    nk nl N.1 N.2 L.1 L.2
  rcases T with ⟨h1,h2,h3⟩|⟨h1,h2,h3,h4⟩
  · apply levelHit e a d D.p2 F.lk F.ll lz (lt_of_not_ge (separateLevels e a d F.lk ik))
      (lt_of_not_ge (separateLevels e a d F.ll il)) z2
    intro t pr t2
    by_cases dn : t ∣ n
    · rcases (D.all _ pr dn).resolve_left t2 with h|h|h|h
      · subst t;have := D.hi (x+z);unfold SumAt;omega
      · subst t;rw [add_comm,vstill (a.ax _ pr D.pq.symm)]
        exact bitSum _ D.q2 _ _ _ qk ql qz h1
      · subst t;rw [add_comm,vstill (a.ax _ pr D.pr.symm)]
        exact bitSum _ D.r2 _ _ _ rk rl rz h2
      subst t;rw [add_comm,vstill (a.ax _ pr D.ps.symm)]
      exact bitSum _ D.s2 _ _ _ sk sl sz h3
    rw [lacks _ dn,lacks _ dn,lacks _ dn];exact .inr (.inr ⟨rfl,le_rfl,.inl t2⟩)
  dsimp only at h1 h2 h3 h4
  unfold Incl at nk nl
  have step {q r s : ℕ} (D : Quad n p q r s)
      (h1 : v q k+v q l+v q z=1) (h2 : v r k+v r l+v r z=1) (h3 : v s k+v s l+v s z=1)
      (zq : v q z=1) (zr : v r z=0) (zs : v s z=0) : False := by
    have nk := quadApart e a d D F (by omega) (by omega)
    have nl := quadApart e a d D F.rev (by omega) (by omega)
    unfold Incl at nk nl
    by_cases rk : v r k=1
    · exact noTrident e a d D cap bf hn od F (by omega) (by omega) rk (by omega)
        (by omega) (by omega) (by omega) (by omega) lz z2 zq zr zs lw eq
    exact noTrident e a d D.turn cap bf hn od F (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) lz z2 zq zs zr lw eq
  rcases (by omega : v q z=1 ∨ v r z=1 ∨ v s z=1) with iq|ir|is'
  · exact step D h1 h2 h3 iq (by omega) (by omega)
  · exact step D.middle h2 h1 h3 ir (by omega) (by omega)
  exact step D.turn.middle h3 h1 h2 is' (by omega) (by omega)

end Classification
