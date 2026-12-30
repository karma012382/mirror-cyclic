import MirrorCyclic.Classification.SingleQuad
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {h : Word n} {r s M : ℕ} {k l w u c : ZMod n}
theorem quadDy (e : Exchange f g h) (a : Fail f g p 1 x) (d : Fail f h 2 j y)
    (D : Quad n p q r s) (cap : n.factorization 2≤2) (bf : Binary f) (bh : Binary h)
    (hn : n=2^2*M) (od : Odd M) : False := by
  have pair {z w : ZMod n} (lz : Live f z) (lw : Live f w) (eq : z+w=y) : j<v 2 z := by
    by_contra! le
    have nz : v 2 z≠j := quadPair e a d D cap bf hn od lz lw eq
    have nw : v 2 w≠j := quadPair e a d D cap bf hn od lw lz ((add_comm ..).trans eq)
    have H := sumAt 2 z w;rw [eq,d.level] at H;unfold SumAt at H;omega
  obtain ⟨z,w,_,_,lz,lw,_,_,eq,_⟩ := d.bad.witness
  have j1 : j=1 := by have := d.pos;have := pair lz lw eq;have := vbound z 2;omega
  subst j
  obtain ⟨G,k,l,t,u,ik,il,F⟩ := forks e a d
  have pk : v p k=1 := by have := D.hi k;omega
  have pl : v p l=1 := by have := D.hi l;omega
  have nk := quadApart e a d D F pk pl
  have nl := quadApart e a d D F.rev pl pk
  by_cases mk : Many q r s k
  · by_cases ml : Many q r s l
    · exact twoMany e a d D cap bf bh pair F.lk F.ll pk pl nk nl mk ml
    exact singleQuad e a d D cap bf bh pair F.ll F.lk pl pk nl nk ml
  exact singleQuad e a d D cap bf bh pair F.lk F.ll pk pl nk nl mk

theorem quadAll (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    {A B C D : ℕ} (K : Quad n A B C D) (cap : n.factorization 2≤2) (bf : Binary f) (bg : Binary g) (bh : Binary h) (eq : n=2^2*M) (od : Odd M) : False := by
  have ne := noSame e a d
  by_cases p2 : p=2
  · subst p
    obtain ⟨_,_,_,T⟩ := K.first _ d.pr d.dv ne.symm
    obtain rfl := T.isOne d
    exact quadDy e.rev d a T cap bf bg eq od
  obtain ⟨_,_,_,T⟩ := K.first _ a.pr a.dv p2
  obtain rfl := T.isOne a
  by_cases q2 : q=2
  · subst q
    exact quadDy e a d T cap bf bh eq od
  obtain ⟨_,_,U⟩ := T.second _ d.pr d.dv q2 ne.symm
  obtain rfl := U.flip.isOne d
  exact oddFourAll e a d U cap bf eq od

omit [NeZero n] in
theorem fourSquare (D : Quad n p q r s) (cap : n.factorization 2≤2)
    (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_cases small : n.factorization 2≤1
  · exact squareFour D small hn X Y e
  obtain ⟨b,M,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have b2 : b=2 := by
    have o := Nat.odd_iff.mp od
    have hf : n.factorization 2=b := by
      rw [eq,Nat.factorization_mul (by positivity) (by omega),Nat.prime_two.factorization_pow,
        add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd (by omega),Nat.add_zero]
    omega
  subst b
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,_,_,bf,bg,bh,E,a,d⟩ := from7 hn X Y e bad
  exact quadAll E a d D cap bf bg bh eq od

end Classification
