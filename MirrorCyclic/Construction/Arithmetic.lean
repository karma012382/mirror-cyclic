import MirrorCyclic.Construction.Table
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

-- Leading exponents, in descending order, zero padded up to seven.
-- At seven distinct odd primes the rest is irrelevant to all rows.
structure Factors where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  i : Nat
  j : Nat
  k : Nat
  l : Nat
  u : Nat
  v : Nat
  w : Nat
  s : Nat
  tail : Nat
  stop : w=0 → tail=1
  sort : i≥j ∧ j≥k ∧ k≥l ∧ l≥u ∧ u≥v ∧ v≥w
  pa : OP a
  pb : OP b
  pc : OP c
  pd : OP d
  pe : OP e
  pf : OP f
  pg : OP g
  ab : a≠b
  ac : a≠c
  ad : a≠d
  ae : a≠e
  af : a≠f
  ag : a≠g
  bc : b≠c
  bd : b≠d
  be : b≠e
  bf : b≠f
  bg : b≠g
  cd : c≠d
  ce : c≠e
  cf : c≠f
  cg : c≠g
  de : d≠e
  df : d≠f
  dg : d≠g
  ef : e≠f
  eg : e≠g
  fg : f≠g

namespace Factors
variable (F : Factors)
def number := 2^F.s*F.a^F.i*F.b^F.j*F.c^F.k*F.d^F.l*F.e^F.u*F.f^F.v*F.g^F.w*F.tail
def weight := F.i+F.j+F.k+F.l+F.u+F.v+F.w
def capped := min F.i 2+min F.j 2+min F.k 2+min F.l 2+min F.u 2+min F.v 2+min F.w 2
def smallPair := F.b≤5 ∧ F.c≤5
def E := F.l=0 ∧ F.k=1 ∧ F.j=1 ∧ F.smallPair
def exceptionF := F.l=0 ∧ F.k=1 ∧ F.j=1 ∧ F.i=3 ∧ F.a=3
def positive :=
  (F.s=0 ∧ F.l≥1 ∧ F.capped≥6 ∧ F.weight≥7 ∧ (F.weight≥8 ∨ F.i≤2 ∨ F.a≥7)) ∨
  (F.s=1 ∧ F.k≥1 ∧ F.weight≥5 ∧ ¬F.E ∧ ¬F.exceptionF) ∨
  (F.s=2 ∧ F.k≥1 ∧ F.weight≥5) ∨
  (F.s=3 ∧ F.k≥1 ∧ F.weight≥4 ∧ ¬(F.E ∧ F.i=2)) ∨
  (F.s=4 ∧ F.j≥1 ∧ F.weight≥4 ∧ ¬(F.k=0 ∧ F.j=1 ∧ F.i=3 ∧ F.a=3)) ∨
  (F.s=5 ∧ F.j≥1 ∧ F.weight≥4) ∨
  (F.s≥6 ∧ F.j≥1 ∧ F.weight≥3)

def divs (s i j k l u v w : Nat) := s≤F.s ∧ i≤F.i ∧ j≤F.j ∧ k≤F.k ∧ l≤F.l ∧
  u≤F.u ∧ v≤F.v ∧ w≤F.w

theorem factor {s i j k l u v w : Nat} (h : F.divs s i j k l u v w) :
    2^s*F.a^i*F.b^j*F.c^k*F.d^l*F.e^u*F.f^v*F.g^w ∣ F.number := by
  obtain ⟨s1,i1,j1,kOne,l1,u1,v1,w1⟩ := h
  unfold number
  apply Nat.dvd_trans _ (Nat.dvd_mul_right _ _)
  repeat' first | apply Nat.mul_dvd_mul | apply Nat.pow_dvd_pow; assumption

theorem oA (h : F.divs 0 1 1 1 1 1 1 1) : HasPrimitive F.number := by
  have gee := F.pe.ge; have ode := F.pe.odd
  have neef := F.ef
  have neeg := F.eg
  have gef := F.pf.ge; have odf := F.pf.odd
  have nefg := F.fg
  have geg := F.pg.ge; have odg := F.pg.odd
  have y : (F.e<F.f ∧ F.f<F.g) ∨ (F.e<F.g ∧ F.g<F.f) ∨ (F.f<F.e ∧ F.e<F.g) ∨ (F.f<F.g ∧ F.g<F.e) ∨ (F.g<F.e ∧ F.e<F.f) ∨ (F.g<F.f ∧ F.f<F.e) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.o1111111 F.a F.b F.c F.d F.e F.f F.g F.pa F.pb F.pc F.pd F.pe F.pf F.pg F.ab F.ac F.ad F.ae F.af F.ag F.bc F.bd F.be F.bf F.bg F.cd F.ce F.cf F.cg F.de F.df F.dg F.ef F.eg F.fg h0 h1,?_⟩
    rw [show F.a*F.b*F.c*F.d*F.e*F.f*F.g=2^0*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^1 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o1111111 F.a F.b F.c F.d F.e F.g F.f F.pa F.pb F.pc F.pd F.pe F.pg F.pf F.ab F.ac F.ad F.ae F.ag F.af F.bc F.bd F.be F.bg F.bf F.cd F.ce F.cg F.cf F.de F.dg F.df F.eg F.ef (Ne.symm F.fg) h0 h1,?_⟩
    rw [show F.a*F.b*F.c*F.d*F.e*F.g*F.f=2^0*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^1 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o1111111 F.a F.b F.c F.d F.f F.e F.g F.pa F.pb F.pc F.pd F.pf F.pe F.pg F.ab F.ac F.ad F.af F.ae F.ag F.bc F.bd F.bf F.be F.bg F.cd F.cf F.ce F.cg F.df F.de F.dg (Ne.symm F.ef) F.fg F.eg h0 h1,?_⟩
    rw [show F.a*F.b*F.c*F.d*F.f*F.e*F.g=2^0*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^1 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o1111111 F.a F.b F.c F.d F.f F.g F.e F.pa F.pb F.pc F.pd F.pf F.pg F.pe F.ab F.ac F.ad F.af F.ag F.ae F.bc F.bd F.bf F.bg F.be F.cd F.cf F.cg F.ce F.df F.dg F.de F.fg (Ne.symm F.ef) (Ne.symm F.eg) h0 h1,?_⟩
    rw [show F.a*F.b*F.c*F.d*F.f*F.g*F.e=2^0*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^1 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o1111111 F.a F.b F.c F.d F.g F.e F.f F.pa F.pb F.pc F.pd F.pg F.pe F.pf F.ab F.ac F.ad F.ag F.ae F.af F.bc F.bd F.bg F.be F.bf F.cd F.cg F.ce F.cf F.dg F.de F.df (Ne.symm F.eg) (Ne.symm F.fg) F.ef h0 h1,?_⟩
    rw [show F.a*F.b*F.c*F.d*F.g*F.e*F.f=2^0*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^1 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o1111111 F.a F.b F.c F.d F.g F.f F.e F.pa F.pb F.pc F.pd F.pg F.pf F.pe F.ab F.ac F.ad F.ag F.af F.ae F.bc F.bd F.bg F.bf F.be F.cd F.cg F.cf F.ce F.dg F.df F.de (Ne.symm F.fg) (Ne.symm F.eg) (Ne.symm F.ef) h0 h1,?_⟩
    rw [show F.a*F.b*F.c*F.d*F.g*F.f*F.e=2^0*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^1 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem oB (h : F.divs 0 2 1 1 1 1 1 0) : HasPrimitive F.number := by
  have ged := F.pd.ge; have odd := F.pd.odd
  have nede := F.de
  have nedf := F.df
  have gee := F.pe.ge; have ode := F.pe.odd
  have neef := F.ef
  have gef := F.pf.ge; have odf := F.pf.odd
  have y : (F.d<F.e ∧ F.e<F.f) ∨ (F.d<F.f ∧ F.f<F.e) ∨ (F.e<F.d ∧ F.d<F.f) ∨ (F.e<F.f ∧ F.f<F.d) ∨ (F.f<F.d ∧ F.d<F.e) ∨ (F.f<F.e ∧ F.e<F.d) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.o211111 F.a F.b F.c F.d F.e F.f F.pa F.pb F.pc F.pd F.pe F.pf F.ab F.ac F.ad F.ae F.af F.bc F.bd F.be F.bf F.cd F.ce F.cf F.de F.df F.ef h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.c*F.d*F.e*F.f=2^0*F.a^2*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o211111 F.a F.b F.c F.d F.f F.e F.pa F.pb F.pc F.pd F.pf F.pe F.ab F.ac F.ad F.af F.ae F.bc F.bd F.bf F.be F.cd F.cf F.ce F.df F.de (Ne.symm F.ef) h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.c*F.d*F.f*F.e=2^0*F.a^2*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o211111 F.a F.b F.c F.e F.d F.f F.pa F.pb F.pc F.pe F.pd F.pf F.ab F.ac F.ae F.ad F.af F.bc F.be F.bd F.bf F.ce F.cd F.cf (Ne.symm F.de) F.ef F.df h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.c*F.e*F.d*F.f=2^0*F.a^2*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o211111 F.a F.b F.c F.e F.f F.d F.pa F.pb F.pc F.pe F.pf F.pd F.ab F.ac F.ae F.af F.ad F.bc F.be F.bf F.bd F.ce F.cf F.cd F.ef (Ne.symm F.de) (Ne.symm F.df) h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.c*F.e*F.f*F.d=2^0*F.a^2*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o211111 F.a F.b F.c F.f F.d F.e F.pa F.pb F.pc F.pf F.pd F.pe F.ab F.ac F.af F.ad F.ae F.bc F.bf F.bd F.be F.cf F.cd F.ce (Ne.symm F.df) (Ne.symm F.ef) F.de h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.c*F.f*F.d*F.e=2^0*F.a^2*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o211111 F.a F.b F.c F.f F.e F.d F.pa F.pb F.pc F.pf F.pe F.pd F.ab F.ac F.af F.ae F.ad F.bc F.bf F.be F.bd F.cf F.ce F.cd (Ne.symm F.ef) (Ne.symm F.df) (Ne.symm F.de) h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.c*F.f*F.e*F.d=2^0*F.a^2*F.b^1*F.c^1*F.d^1*F.e^1*F.f^1*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem oC (h : F.divs 0 2 2 1 1 1 0 0) : HasPrimitive F.number := by
  have gec := F.pc.ge; have odc := F.pc.odd
  have necd := F.cd
  have nece := F.ce
  have ged := F.pd.ge; have odd := F.pd.odd
  have nede := F.de
  have gee := F.pe.ge; have ode := F.pe.odd
  have y : (F.c<F.d ∧ F.d<F.e) ∨ (F.c<F.e ∧ F.e<F.d) ∨ (F.d<F.c ∧ F.c<F.e) ∨ (F.d<F.e ∧ F.e<F.c) ∨ (F.e<F.c ∧ F.c<F.d) ∨ (F.e<F.d ∧ F.d<F.c) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.o22111 F.a F.b F.c F.d F.e F.pa F.pb F.pc F.pd F.pe F.ab F.ac F.ad F.ae F.bc F.bd F.be F.cd F.ce F.de h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.b*F.c*F.d*F.e=2^0*F.a^2*F.b^2*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o22111 F.a F.b F.c F.e F.d F.pa F.pb F.pc F.pe F.pd F.ab F.ac F.ae F.ad F.bc F.be F.bd F.ce F.cd (Ne.symm F.de) h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.b*F.c*F.e*F.d=2^0*F.a^2*F.b^2*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o22111 F.a F.b F.d F.c F.e F.pa F.pb F.pd F.pc F.pe F.ab F.ad F.ac F.ae F.bd F.bc F.be (Ne.symm F.cd) F.de F.ce h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.b*F.d*F.c*F.e=2^0*F.a^2*F.b^2*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o22111 F.a F.b F.d F.e F.c F.pa F.pb F.pd F.pe F.pc F.ab F.ad F.ae F.ac F.bd F.be F.bc F.de (Ne.symm F.cd) (Ne.symm F.ce) h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.b*F.d*F.e*F.c=2^0*F.a^2*F.b^2*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o22111 F.a F.b F.e F.c F.d F.pa F.pb F.pe F.pc F.pd F.ab F.ae F.ac F.ad F.be F.bc F.bd (Ne.symm F.ce) (Ne.symm F.de) F.cd h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.b*F.e*F.c*F.d=2^0*F.a^2*F.b^2*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o22111 F.a F.b F.e F.d F.c F.pa F.pb F.pe F.pd F.pc F.ab F.ae F.ad F.ac F.be F.bd F.bc (Ne.symm F.de) (Ne.symm F.ce) (Ne.symm F.cd) h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.b*F.e*F.d*F.c=2^0*F.a^2*F.b^2*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem oD (h : F.divs 0 2 2 2 1 0 0 0) : HasPrimitive F.number := by
  have gea := F.pa.ge; have oda := F.pa.odd
  have neab := F.ab
  have neac := F.ac
  have geb := F.pb.ge; have odb := F.pb.odd
  have nebc := F.bc
  have gec := F.pc.ge; have odc := F.pc.odd
  have y : (F.a<F.b ∧ F.b<F.c) ∨ (F.a<F.c ∧ F.c<F.b) ∨ (F.b<F.a ∧ F.a<F.c) ∨ (F.b<F.c ∧ F.c<F.a) ∨ (F.c<F.a ∧ F.a<F.b) ∨ (F.c<F.b ∧ F.b<F.a) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.o2221 F.a F.b F.c F.d F.pa F.pb F.pc F.pd F.ab F.ac F.ad F.bc F.bd F.cd h0 h1,?_⟩
    rw [show F.a*F.a*F.b*F.b*F.c*F.c*F.d=2^0*F.a^2*F.b^2*F.c^2*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o2221 F.a F.c F.b F.d F.pa F.pc F.pb F.pd F.ac F.ab F.ad (Ne.symm F.bc) F.cd F.bd h0 h1,?_⟩
    rw [show F.a*F.a*F.c*F.c*F.b*F.b*F.d=2^0*F.a^2*F.b^2*F.c^2*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o2221 F.b F.a F.c F.d F.pb F.pa F.pc F.pd (Ne.symm F.ab) F.bc F.bd F.ac F.ad F.cd h0 h1,?_⟩
    rw [show F.b*F.b*F.a*F.a*F.c*F.c*F.d=2^0*F.a^2*F.b^2*F.c^2*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o2221 F.b F.c F.a F.d F.pb F.pc F.pa F.pd F.bc (Ne.symm F.ab) F.bd (Ne.symm F.ac) F.cd F.ad h0 h1,?_⟩
    rw [show F.b*F.b*F.c*F.c*F.a*F.a*F.d=2^0*F.a^2*F.b^2*F.c^2*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o2221 F.c F.a F.b F.d F.pc F.pa F.pb F.pd (Ne.symm F.ac) (Ne.symm F.bc) F.cd F.ab F.ad F.bd h0 h1,?_⟩
    rw [show F.c*F.c*F.a*F.a*F.b*F.b*F.d=2^0*F.a^2*F.b^2*F.c^2*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o2221 F.c F.b F.a F.d F.pc F.pb F.pa F.pd (Ne.symm F.bc) (Ne.symm F.ac) F.cd (Ne.symm F.ab) F.bd F.ad h0 h1,?_⟩
    rw [show F.c*F.c*F.b*F.b*F.a*F.a*F.d=2^0*F.a^2*F.b^2*F.c^2*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem oE (h : F.divs 0 3 1 1 1 1 0 0) (v : 7≤F.a) : HasPrimitive F.number := by
  have h0 := v
  refine ⟨_,_, Primitive.o31111 F.a F.b F.c F.d F.e F.pa F.pb F.pc F.pd F.pe F.ab F.ac F.ad F.ae F.bc F.bd F.be F.cd F.ce F.de h0,?_⟩
  rw [show F.a*F.a*F.a*F.b*F.c*F.d*F.e=2^0*F.a^3*F.b^1*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
  exact F.factor h

theorem oF (h : F.divs 0 3 2 1 1 0 0 0) (v : 7≤F.a) : HasPrimitive F.number := by
  have h0 := v
  refine ⟨_,_, Primitive.o3211 F.a F.b F.c F.d F.pa F.pb F.pc F.pd F.ab F.ac F.ad F.bc F.bd F.cd h0,?_⟩
  rw [show F.a*F.a*F.a*F.b*F.b*F.c*F.d=2^0*F.a^3*F.b^2*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
  exact F.factor h

theorem oG (h : F.divs 0 4 1 1 1 1 0 0) (v : F.a≤5) : HasPrimitive F.number := by
  have h0 := v
  refine ⟨_,_, Primitive.o41111 F.a F.b F.c F.d F.e F.pa F.pb F.pc F.pd F.pe F.ab F.ac F.ad F.ae F.bc F.bd F.be F.cd F.ce F.de h0,?_⟩
  rw [show F.a*F.a*F.a*F.a*F.b*F.c*F.d*F.e=2^0*F.a^4*F.b^1*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
  exact F.factor h

theorem oH (h : F.divs 0 4 2 1 1 0 0 0) (v : F.a≤5) : HasPrimitive F.number := by
  have h0 := v
  refine ⟨_,_, Primitive.o4211 F.a F.b F.c F.d F.pa F.pb F.pc F.pd F.ab F.ac F.ad F.bc F.bd F.cd h0,?_⟩
  rw [show F.a*F.a*F.a*F.a*F.b*F.b*F.c*F.d=2^0*F.a^4*F.b^2*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
  exact F.factor h

theorem oI (h : F.divs 0 3 3 1 1 0 0 0) : HasPrimitive F.number := by
  have gea := F.pa.ge; have oda := F.pa.odd
  have neab := F.ab
  have geb := F.pb.ge; have odb := F.pb.odd
  have y : (F.a=3 ∧ F.b=5) ∨ (F.b=3 ∧ F.a=5) ∨ (7≤F.a) ∨ (7≤F.b) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩|h0|h0
  · refine ⟨_,_, Primitive.o3311 F.a F.b F.c F.d F.pa F.pb F.pc F.pd F.ab F.ac F.ad F.bc F.bd F.cd h0 h1,?_⟩
    rw [show F.a*F.a*F.a*F.b*F.b*F.b*F.c*F.d=2^0*F.a^3*F.b^3*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o3311 F.b F.a F.c F.d F.pb F.pa F.pc F.pd (Ne.symm F.ab) F.bc F.bd F.ac F.ad F.cd h0 h1,?_⟩
    rw [show F.b*F.b*F.b*F.a*F.a*F.a*F.c*F.d=2^0*F.a^3*F.b^3*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.o3211 F.a F.b F.c F.d F.pa F.pb F.pc F.pd F.ab F.ac F.ad F.bc F.bd F.cd h0,?_⟩
    rw [show F.a*F.a*F.a*F.b*F.b*F.c*F.d=2^0*F.a^3*F.b^2*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor (by unfold divs at *; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)
  · refine ⟨_,_, Primitive.o3211 F.b F.a F.c F.d F.pb F.pa F.pc F.pd (Ne.symm F.ab) F.bc F.bd F.ac F.ad F.cd h0,?_⟩
    rw [show F.b*F.b*F.b*F.a*F.a*F.c*F.d=2^0*F.a^2*F.b^3*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor (by unfold divs at *; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)

theorem aA (h : F.divs 1 1 1 1 1 1 0 0) : HasPrimitive F.number := by
  have gec := F.pc.ge; have odc := F.pc.odd
  have necd := F.cd
  have nece := F.ce
  have ged := F.pd.ge; have odd := F.pd.odd
  have nede := F.de
  have gee := F.pe.ge; have ode := F.pe.odd
  have y : (F.c<F.d ∧ F.d<F.e) ∨ (F.c<F.e ∧ F.e<F.d) ∨ (F.d<F.c ∧ F.c<F.e) ∨ (F.d<F.e ∧ F.e<F.c) ∨ (F.e<F.c ∧ F.c<F.d) ∨ (F.e<F.d ∧ F.d<F.c) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.e1a F.a F.b F.c F.d F.e F.pa F.pb F.pc F.pd F.pe F.ab F.ac F.ad F.ae F.bc F.bd F.be F.cd F.ce F.de h0 h1,?_⟩
    rw [show 2*F.a*F.b*F.c*F.d*F.e=2^1*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1a F.a F.b F.c F.e F.d F.pa F.pb F.pc F.pe F.pd F.ab F.ac F.ae F.ad F.bc F.be F.bd F.ce F.cd (Ne.symm F.de) h0 h1,?_⟩
    rw [show 2*F.a*F.b*F.c*F.e*F.d=2^1*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1a F.a F.b F.d F.c F.e F.pa F.pb F.pd F.pc F.pe F.ab F.ad F.ac F.ae F.bd F.bc F.be (Ne.symm F.cd) F.de F.ce h0 h1,?_⟩
    rw [show 2*F.a*F.b*F.d*F.c*F.e=2^1*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1a F.a F.b F.d F.e F.c F.pa F.pb F.pd F.pe F.pc F.ab F.ad F.ae F.ac F.bd F.be F.bc F.de (Ne.symm F.cd) (Ne.symm F.ce) h0 h1,?_⟩
    rw [show 2*F.a*F.b*F.d*F.e*F.c=2^1*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1a F.a F.b F.e F.c F.d F.pa F.pb F.pe F.pc F.pd F.ab F.ae F.ac F.ad F.be F.bc F.bd (Ne.symm F.ce) (Ne.symm F.de) F.cd h0 h1,?_⟩
    rw [show 2*F.a*F.b*F.e*F.c*F.d=2^1*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1a F.a F.b F.e F.d F.c F.pa F.pb F.pe F.pd F.pc F.ab F.ae F.ad F.ac F.be F.bd F.bc (Ne.symm F.de) (Ne.symm F.ce) (Ne.symm F.cd) h0 h1,?_⟩
    rw [show 2*F.a*F.b*F.e*F.d*F.c=2^1*F.a^1*F.b^1*F.c^1*F.d^1*F.e^1*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem aB (h : F.divs 1 2 1 1 1 0 0 0) : HasPrimitive F.number := by
  have geb := F.pb.ge; have odb := F.pb.odd
  have nebc := F.bc
  have nebd := F.bd
  have gec := F.pc.ge; have odc := F.pc.odd
  have necd := F.cd
  have ged := F.pd.ge; have odd := F.pd.odd
  have y : (F.b<F.c ∧ F.c<F.d) ∨ (F.b<F.d ∧ F.d<F.c) ∨ (F.c<F.b ∧ F.b<F.d) ∨ (F.c<F.d ∧ F.d<F.b) ∨ (F.d<F.b ∧ F.b<F.c) ∨ (F.d<F.c ∧ F.c<F.b) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.e1b F.a F.b F.c F.d F.pa F.pb F.pc F.pd F.ab F.ac F.ad F.bc F.bd F.cd h0 h1,?_⟩
    rw [show 2*F.a*F.a*F.b*F.c*F.d=2^1*F.a^2*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1b F.a F.b F.d F.c F.pa F.pb F.pd F.pc F.ab F.ad F.ac F.bd F.bc (Ne.symm F.cd) h0 h1,?_⟩
    rw [show 2*F.a*F.a*F.b*F.d*F.c=2^1*F.a^2*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1b F.a F.c F.b F.d F.pa F.pc F.pb F.pd F.ac F.ab F.ad (Ne.symm F.bc) F.cd F.bd h0 h1,?_⟩
    rw [show 2*F.a*F.a*F.c*F.b*F.d=2^1*F.a^2*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1b F.a F.c F.d F.b F.pa F.pc F.pd F.pb F.ac F.ad F.ab F.cd (Ne.symm F.bc) (Ne.symm F.bd) h0 h1,?_⟩
    rw [show 2*F.a*F.a*F.c*F.d*F.b=2^1*F.a^2*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1b F.a F.d F.b F.c F.pa F.pd F.pb F.pc F.ad F.ab F.ac (Ne.symm F.bd) (Ne.symm F.cd) F.bc h0 h1,?_⟩
    rw [show 2*F.a*F.a*F.d*F.b*F.c=2^1*F.a^2*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1b F.a F.d F.c F.b F.pa F.pd F.pc F.pb F.ad F.ac F.ab (Ne.symm F.cd) (Ne.symm F.bd) (Ne.symm F.bc) h0 h1,?_⟩
    rw [show 2*F.a*F.a*F.d*F.c*F.b=2^1*F.a^2*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem aC (h : F.divs 1 2 2 1 0 0 0 0) : HasPrimitive F.number := by
  have gea := F.pa.ge; have oda := F.pa.odd
  have neab := F.ab
  have neac := F.ac
  have geb := F.pb.ge; have odb := F.pb.odd
  have nebc := F.bc
  have gec := F.pc.ge; have odc := F.pc.odd
  have y : (F.a<F.b ∧ 7≤F.c) ∨ (F.b<F.a ∧ 7≤F.c) ∨ (F.a<F.b ∧ F.c<7) ∨ (F.b<F.a ∧ F.c<7) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.e1c F.a F.b F.c F.pa F.pb F.pc F.ab F.ac F.bc h0 h1,?_⟩
    rw [show 2*F.a*F.a*F.b*F.b*F.c=2^1*F.a^2*F.b^2*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1c F.b F.a F.c F.pb F.pa F.pc (Ne.symm F.ab) F.bc F.ac h0 h1,?_⟩
    rw [show 2*F.b*F.b*F.a*F.a*F.c=2^1*F.a^2*F.b^2*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1d F.a F.b F.c F.pa F.pb F.pc F.ab F.ac F.bc h0 h1,?_⟩
    rw [show 2*F.a*F.a*F.b*F.b*F.c=2^1*F.a^2*F.b^2*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1d F.b F.a F.c F.pb F.pa F.pc (Ne.symm F.ab) F.bc F.ac h0 h1,?_⟩
    rw [show 2*F.b*F.b*F.a*F.a*F.c=2^1*F.a^2*F.b^2*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem aD (h : F.divs 1 3 1 1 0 0 0 0) (v : 5≤F.a ∧ ¬F.smallPair) : HasPrimitive F.number := by
  have gea := F.pa.ge; have oda := F.pa.odd
  have neab := F.ab
  have neac := F.ac
  have geb := F.pb.ge; have odb := F.pb.odd
  have nebc := F.bc
  have gec := F.pc.ge; have odc := F.pc.odd
  unfold smallPair at v
  have y : (5≤F.a ∧ F.b<F.c ∧ 7≤F.c) ∨ (5≤F.a ∧ F.c<F.b ∧ 7≤F.b) := by omega
  rcases y with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩
  · refine ⟨_,_, Primitive.e1e F.a F.b F.c F.pa F.pb F.pc F.ab F.ac F.bc h0 h1 h2,?_⟩
    rw [show 2*F.a*F.a*F.a*F.b*F.c=2^1*F.a^3*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1e F.a F.c F.b F.pa F.pc F.pb F.ac F.ab (Ne.symm F.bc) h0 h1 h2,?_⟩
    rw [show 2*F.a*F.a*F.a*F.c*F.b=2^1*F.a^3*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem aE (h : F.divs 1 4 1 1 0 0 0 0) (v : F.a=3) : HasPrimitive F.number := by
  have gea := F.pa.ge; have oda := F.pa.odd
  have neab := F.ab
  have neac := F.ac
  have geb := F.pb.ge; have odb := F.pb.odd
  have nebc := F.bc
  have gec := F.pc.ge; have odc := F.pc.odd
  have y : (F.a=3 ∧ F.b<F.c) ∨ (F.a=3 ∧ F.c<F.b) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.e1f F.a F.b F.c F.pa F.pb F.pc F.ab F.ac F.bc h0 h1,?_⟩
    rw [show 2*F.a*F.a*F.a*F.a*F.b*F.c=2^1*F.a^4*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e1f F.a F.c F.b F.pa F.pc F.pb F.ac F.ab (Ne.symm F.bc) h0 h1,?_⟩
    rw [show 2*F.a*F.a*F.a*F.a*F.c*F.b=2^1*F.a^4*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem bA (h : F.divs 2 3 1 1 0 0 0 0) : HasPrimitive F.number := by
  have gea := F.pa.ge; have oda := F.pa.odd
  have neab := F.ab
  have neac := F.ac
  have geb := F.pb.ge; have odb := F.pb.odd
  have nebc := F.bc
  have gec := F.pc.ge; have odc := F.pc.odd
  have y : (5≤F.a ∧ F.b<F.c ∧ 7≤F.c) ∨ (5≤F.a ∧ F.c<F.b ∧ 7≤F.b) ∨ (7≤F.a ∧ F.b=3 ∧ F.c=5) ∨ (7≤F.a ∧ F.c=3 ∧ F.b=5) ∨ (F.a=3 ∧ F.b<F.c) ∨ (F.a=3 ∧ F.c<F.b) := by omega
  rcases y with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.e1e F.a F.b F.c F.pa F.pb F.pc F.ab F.ac F.bc h0 h1 h2,?_⟩
    rw [show 2*F.a*F.a*F.a*F.b*F.c=2^1*F.a^3*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor (by unfold divs at *; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)
  · refine ⟨_,_, Primitive.e1e F.a F.c F.b F.pa F.pc F.pb F.ac F.ab (Ne.symm F.bc) h0 h1 h2,?_⟩
    rw [show 2*F.a*F.a*F.a*F.c*F.b=2^1*F.a^3*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor (by unfold divs at *; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)
  · refine ⟨_,_, Primitive.e2a F.a F.b F.c F.pa F.pb F.pc F.ab F.ac F.bc h0 h1 h2,?_⟩
    rw [show 2*2*F.a*F.a*F.a*F.b*F.c=2^2*F.a^3*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e2a F.a F.c F.b F.pa F.pc F.pb F.ac F.ab (Ne.symm F.bc) h0 h1 h2,?_⟩
    rw [show 2*2*F.a*F.a*F.a*F.c*F.b=2^2*F.a^3*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e2b F.a F.b F.c F.pa F.pb F.pc F.ab F.ac F.bc h0 h1,?_⟩
    rw [show 2*2*F.a*F.a*F.a*F.b*F.c=2^2*F.a^3*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e2b F.a F.c F.b F.pa F.pc F.pb F.ac F.ab (Ne.symm F.bc) h0 h1,?_⟩
    rw [show 2*2*F.a*F.a*F.a*F.c*F.b=2^2*F.a^3*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem cA (h : F.divs 3 2 1 1 0 0 0 0) (v : ¬F.smallPair) : HasPrimitive F.number := by
  have geb := F.pb.ge; have odb := F.pb.odd
  have nebc := F.bc
  have gec := F.pc.ge; have odc := F.pc.odd
  unfold smallPair at v
  have y : (F.b<F.c ∧ 7≤F.c) ∨ (F.c<F.b ∧ 7≤F.b) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.e3a F.a F.b F.c F.pa F.pb F.pc F.ab F.ac F.bc h0 h1,?_⟩
    rw [show 2*2*2*F.a*F.a*F.b*F.c=2^3*F.a^2*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e3a F.a F.c F.b F.pa F.pc F.pb F.ac F.ab (Ne.symm F.bc) h0 h1,?_⟩
    rw [show 2*2*2*F.a*F.a*F.c*F.b=2^3*F.a^2*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem cB (h : F.divs 3 1 1 1 1 0 0 0) : HasPrimitive F.number := by
  have geb := F.pb.ge; have odb := F.pb.odd
  have nebc := F.bc
  have nebd := F.bd
  have gec := F.pc.ge; have odc := F.pc.odd
  have necd := F.cd
  have ged := F.pd.ge; have odd := F.pd.odd
  have y : (F.b<F.c ∧ F.c<F.d) ∨ (F.b<F.d ∧ F.d<F.c) ∨ (F.c<F.b ∧ F.b<F.d) ∨ (F.c<F.d ∧ F.d<F.b) ∨ (F.d<F.b ∧ F.b<F.c) ∨ (F.d<F.c ∧ F.c<F.b) := by omega
  rcases y with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
  · refine ⟨_,_, Primitive.e3b F.a F.b F.c F.d F.pa F.pb F.pc F.pd F.ab F.ac F.ad F.bc F.bd F.cd h0 h1,?_⟩
    rw [show 2*2*2*F.a*F.b*F.c*F.d=2^3*F.a^1*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e3b F.a F.b F.d F.c F.pa F.pb F.pd F.pc F.ab F.ad F.ac F.bd F.bc (Ne.symm F.cd) h0 h1,?_⟩
    rw [show 2*2*2*F.a*F.b*F.d*F.c=2^3*F.a^1*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e3b F.a F.c F.b F.d F.pa F.pc F.pb F.pd F.ac F.ab F.ad (Ne.symm F.bc) F.cd F.bd h0 h1,?_⟩
    rw [show 2*2*2*F.a*F.c*F.b*F.d=2^3*F.a^1*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e3b F.a F.c F.d F.b F.pa F.pc F.pd F.pb F.ac F.ad F.ab F.cd (Ne.symm F.bc) (Ne.symm F.bd) h0 h1,?_⟩
    rw [show 2*2*2*F.a*F.c*F.d*F.b=2^3*F.a^1*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e3b F.a F.d F.b F.c F.pa F.pd F.pb F.pc F.ad F.ab F.ac (Ne.symm F.bd) (Ne.symm F.cd) F.bc h0 h1,?_⟩
    rw [show 2*2*2*F.a*F.d*F.b*F.c=2^3*F.a^1*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e3b F.a F.d F.c F.b F.pa F.pd F.pc F.pb F.ad F.ac F.ab (Ne.symm F.cd) (Ne.symm F.bd) (Ne.symm F.bc) h0 h1,?_⟩
    rw [show 2*2*2*F.a*F.d*F.c*F.b=2^3*F.a^1*F.b^1*F.c^1*F.d^1*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem dA (h : F.divs 4 3 1 0 0 0 0 0) (v : 5≤F.a) : HasPrimitive F.number := by
  have h0 := v
  refine ⟨_,_, Primitive.e4a F.a F.b F.pa F.pb F.ab h0,?_⟩
  rw [show 2*2*2*2*F.a*F.a*F.a*F.b=2^4*F.a^3*F.b^1*F.c^0*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
  exact F.factor h

theorem dB (h : F.divs 4 2 2 0 0 0 0 0) : HasPrimitive F.number := by
  have gea := F.pa.ge; have oda := F.pa.odd
  have neab := F.ab
  have geb := F.pb.ge; have odb := F.pb.odd
  have y : (F.a<F.b) ∨ (F.b<F.a) := by omega
  rcases y with h0|h0
  · refine ⟨_,_, Primitive.e4b F.a F.b F.pa F.pb F.ab h0,?_⟩
    rw [show 2*2*2*2*F.a*F.a*F.b*F.b=2^4*F.a^2*F.b^2*F.c^0*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e4b F.b F.a F.pb F.pa (Ne.symm F.ab) h0,?_⟩
    rw [show 2*2*2*2*F.b*F.b*F.a*F.a=2^4*F.a^2*F.b^2*F.c^0*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem dC (h : F.divs 4 2 1 1 0 0 0 0) (v : F.smallPair) : HasPrimitive F.number := by
  have gea := F.pa.ge; have oda := F.pa.odd
  have neab := F.ab
  have neac := F.ac
  have geb := F.pb.ge; have odb := F.pb.odd
  have nebc := F.bc
  have gec := F.pc.ge; have odc := F.pc.odd
  unfold smallPair at v
  have y : (7≤F.a ∧ F.b=3 ∧ F.c=5) ∨ (7≤F.a ∧ F.c=3 ∧ F.b=5) := by omega
  rcases y with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩
  · refine ⟨_,_, Primitive.e4c F.a F.b F.c F.pa F.pb F.pc F.ab F.ac F.bc h0 h1 h2,?_⟩
    rw [show 2*2*2*2*F.a*F.a*F.b*F.c=2^4*F.a^2*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h
  · refine ⟨_,_, Primitive.e4c F.a F.c F.b F.pa F.pc F.pb F.ac F.ab (Ne.symm F.bc) h0 h1 h2,?_⟩
    rw [show 2*2*2*2*F.a*F.a*F.c*F.b=2^4*F.a^2*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
    exact F.factor h

theorem dD (h : F.divs 4 4 1 0 0 0 0 0) (v : F.a=3) : HasPrimitive F.number := by
  have h0 := v
  refine ⟨_,_, Primitive.e4d F.a F.b F.pa F.pb F.ab h0,?_⟩
  rw [show 2*2*2*2*F.a*F.a*F.a*F.a*F.b=2^4*F.a^4*F.b^1*F.c^0*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
  exact F.factor h

theorem eA (h : F.divs 5 3 1 0 0 0 0 0) (v : F.a=3) : HasPrimitive F.number := by
  have h0 := v
  refine ⟨_,_, Primitive.e5a F.a F.b F.pa F.pb F.ab h0,?_⟩
  rw [show 2*2*2*2*2*F.a*F.a*F.a*F.b=2^5*F.a^3*F.b^1*F.c^0*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
  exact F.factor h

theorem fA (h : F.divs 6 2 1 0 0 0 0 0) : HasPrimitive F.number := by
  refine ⟨_,_, Primitive.e6a F.a F.b F.pa F.pb F.ab,?_⟩
  rw [show 2*2*2*2*2*2*F.a*F.a*F.b=2^6*F.a^2*F.b^1*F.c^0*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
  exact F.factor h

theorem fB (h : F.divs 6 1 1 1 0 0 0 0) : HasPrimitive F.number := by
  refine ⟨_,_, Primitive.e6b F.a F.b F.c F.pa F.pb F.pc F.ab F.ac F.bc,?_⟩
  rw [show 2*2*2*2*2*2*F.a*F.b*F.c=2^6*F.a^1*F.b^1*F.c^1*F.d^0*F.e^0*F.f^0*F.g^0 by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; try ac_rfl]
  exact F.factor h


theorem oddRows (h : F.l≥1 ∧ F.capped≥6 ∧ F.weight≥7 ∧ (F.weight≥8 ∨ F.i≤2 ∨ F.a≥7)) :
    HasPrimitive F.number := by
  obtain ⟨l,cap,wt,t⟩ := h
  have ord := F.sort
  unfold weight at wt t
  by_cases g : F.w≥1
  · exact F.oA (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
  by_cases f : F.v≥1
  · exact F.oB (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
  by_cases e : F.u≥1
  · by_cases r : F.j≥2
    · exact F.oC (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
    by_cases z : 7≤F.a
    · exact F.oE (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) z
    exact F.oG (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) (by have := F.pa.odd; omega)
  by_cases d : F.k≥2
  · exact F.oD (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
  by_cases r : F.j≥3
  · exact F.oI (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
  have j : F.j≥2 := by
    unfold capped at cap
    have b := Nat.min_le_left F.i 2
    have c := Nat.min_le_right F.i 2
    omega
  by_cases z : 7≤F.a
  · exact F.oF (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) z
  exact F.oH (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) (by have := F.pa.odd; omega)

theorem evenRows (t : F.s≥1) (k : F.k≥1) (w : F.weight≥5)
    (guard : F.s=1 → ¬F.E ∧ ¬F.exceptionF) : HasPrimitive F.number := by
  have ord := F.sort
  unfold weight at w
  by_cases a : F.u≥1
  · exact F.aA (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
  by_cases b : F.l≥1
  · exact F.aB (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
  by_cases c : F.j≥2
  · exact F.aC (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
  by_cases d : F.s≥2
  · exact F.bA (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
  obtain ⟨u,v⟩ := guard (by omega)
  unfold E at u
  unfold exceptionF at v
  have ni : ¬F.smallPair := fun z => u ⟨by omega,by omega,by omega,z⟩
  by_cases p : F.a=3
  · exact F.aE (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) p
  exact F.aD (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) ⟨by have := F.pa.ge; have := F.pa.odd; omega,ni⟩

theorem laterRows (s : F.s≥4) (j : F.j≥1) (w : F.weight≥4)
    (guard : F.s=4 → ¬(F.k=0 ∧ F.j=1 ∧ F.i=3 ∧ F.a=3)) : HasPrimitive F.number := by
  have ord := F.sort
  by_cases h : F.weight≥5 ∧ F.k≥1
  · exact F.evenRows (by omega) h.2 h.1 (by intro; omega)
  unfold weight at h w
  by_cases u : F.l≥1
  · exact F.cB (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
  by_cases k : F.k≥1
  · by_cases n : F.smallPair
    · exact F.dC (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) n
    exact F.cA (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) n
  by_cases v : F.j≥2
  · exact F.dB (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
  by_cases p : F.a=3
  · by_cases z : F.s=4
    · have := guard z
      exact F.dD (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) p
    exact F.eA (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) p
  exact F.dA (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) (by have := F.pa.ge; have := F.pa.odd; omega)

theorem arithmetic (h : F.positive) : HasPrimitive F.number := by
  have ord := F.sort
  rcases h with ⟨_,o⟩|⟨s,k,w,e⟩|⟨s,k,w⟩|⟨s,k,w,t⟩|⟨s,j,w,t⟩|⟨s,j,w⟩|⟨s,j,w⟩
  · exact F.oddRows o
  · exact F.evenRows (by omega) k w (fun _ => e)
  · exact F.evenRows (by omega) k w (by intro; omega)
  · by_cases z : F.weight≥5
    · exact F.evenRows (by omega) k z (by intro; omega)
    unfold weight at w z
    by_cases l : F.l≥1
    · exact F.cB (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
    exact F.cA (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega) (fun e => t ⟨⟨by omega,by omega,by omega,e⟩,by omega⟩)
  · exact F.laterRows (by omega) j w (fun _ => t)
  · exact F.laterRows (by omega) j w (by intro; omega)
  · unfold weight at w
    by_cases k : F.k≥1
    · exact F.fB (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)
    exact F.fA (by unfold divs; repeat' first | apply And.intro | exact Nat.zero_le _ | omega)

theorem numeric_rows (hn : 1≤F.number) (h : F.positive) : Mirror7 F.number :=
  basis_implies_mirror7_collision hn (F.arithmetic h)

end Factors

-- A numeric factor presentation is enough. The seven-prime case can have a tail.
def PosTable1 (n : Nat) : Prop := ∃ F : Factors, F.number=n ∧ F.positive

theorem arithmetic_reduction {n : Nat} (h : PosTable1 n) : HasPrimitive n := by
  obtain ⟨F,rfl,hF⟩ := h
  exact F.arithmetic hF

theorem table1_implies_mirror7_collision {n : Nat} (hn : 1≤n) (h : PosTable1 n) :
    Mirror7 n :=
  basis_implies_mirror7_collision hn (arithmetic_reduction h)

theorem table1_R_ge_eight {n k : Nat} (hn : 1≤n) (h : PosTable1 n)
    (ok : Reconstructs n k) : 8≤k :=
  basis_R_ge_eight hn (arithmetic_reduction h) ok
end Construction
