import MirrorCyclic.Classification.Double
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

open Construction (Factors OP)
theorem fresh (n : ℕ) (S : Finset ℕ) :
    ∃ p, OP p ∧ p ∉ S ∧ ∀ q : ℕ, OP q → q ∉ S → n.factorization q≤n.factorization p := by
  classical
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (S.sup id+3)
  have op : OP p := ⟨by omega,pp.eq_two_or_odd.resolve_left (by omega), (Nat.prime_def.mp pp).2⟩
  have ne : p∉S := fun t => by have u : p≤S.sup id := le_sup (f:=id) t;omega
  let T := (insert p n.primeFactors).filter (fun q => OP q ∧ q∉S)
  obtain ⟨q,hq,maxi⟩ := T.exists_max_image (fun s => n.factorization s)
    ⟨p,mem_filter.mpr ⟨mem_insert_self ..,op,ne⟩⟩
  obtain ⟨a,b⟩ := (mem_filter.mp hq).2
  refine ⟨q,a,b,fun s ps h => ?_⟩
  by_cases dn : s ∣ n ∧ n≠0
  · exact maxi s (mem_filter.mpr ⟨mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨FourierDeck.prime ps,dn⟩),ps,h⟩)
  by_cases nz : n=0
  · simp [nz]
  rw [Nat.factorization_eq_zero_of_not_dvd (fun d => dn ⟨d,nz⟩)];omega

def Rank (F : Factors) (s : ℕ) :=
  if s=2 then F.s else if s=F.a then F.i else if s=F.b then F.j else if s=F.c then F.k else if s=F.d then F.l else if s=F.e then F.u else if s=F.f then F.v else if s=F.g then F.w else 0
def core (F : Factors) := 2^F.s*F.a^F.i*F.b^F.j*F.c^F.k*F.d^F.l*F.e^F.u*F.f^F.v*F.g^F.w
theorem coreNe (F : Factors) : core F ≠ 0 := by
  have ha := (FourierDeck.prime F.pa).pos
  have hb := (FourierDeck.prime F.pb).pos
  have hc := (FourierDeck.prime F.pc).pos
  have hd := (FourierDeck.prime F.pd).pos
  have he := (FourierDeck.prime F.pe).pos
  have hf := (FourierDeck.prime F.pf).pos
  have hg := (FourierDeck.prime F.pg).pos
  unfold core;positivity
theorem coreRank (F : Factors) (s : ℕ) : (core F).factorization s=Rank F s := by
  have ha := (FourierDeck.prime F.pa).pos
  have hb := (FourierDeck.prime F.pb).pos
  have hc := (FourierDeck.prime F.pc).pos
  have hd := (FourierDeck.prime F.pd).pos
  have he := (FourierDeck.prime F.pe).pos
  have hf := (FourierDeck.prime F.pf).pos
  have hg := (FourierDeck.prime F.pg).pos
  unfold core
  repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
  rw [Nat.prime_two.factorization_pow,(FourierDeck.prime F.pa).factorization_pow,(FourierDeck.prime F.pb).factorization_pow,(FourierDeck.prime F.pc).factorization_pow,(FourierDeck.prime F.pd).factorization_pow,(FourierDeck.prime F.pe).factorization_pow,(FourierDeck.prime F.pf).factorization_pow,(FourierDeck.prime F.pg).factorization_pow]
  simp only [add_apply,Finsupp.single_apply,Rank]
  have na : F.a≠2 := by have := F.pa.ge;omega
  have nb : F.b≠2 := by have := F.pb.ge;omega
  have nc : F.c≠2 := by have := F.pc.ge;omega
  have nd : F.d≠2 := by have := F.pd.ge;omega
  have ne : F.e≠2 := by have := F.pe.ge;omega
  have nf : F.f≠2 := by have := F.pf.ge;omega
  have ng : F.g≠2 := by have := F.pg.ge;omega
  have nab := F.ab
  have nac := F.ac
  have nad := F.ad
  have nae := F.ae
  have naf := F.af
  have nag := F.ag
  have nbc := F.bc
  have nbd := F.bd
  have nbe := F.be
  have nbf := F.bf
  have nbg := F.bg
  have ncd := F.cd
  have nce := F.ce
  have ncf := F.cf
  have ncg := F.cg
  have nde := F.de
  have ndf := F.df
  have ndg := F.dg
  have nef := F.ef
  have neg := F.eg
  have nfg := F.fg
  by_cases e2 : s=2
  · subst s;simp [na.symm,nb.symm,nc.symm,nd.symm,ne.symm,nf.symm,ng.symm]
  by_cases ea : s=F.a
  · subst s;simp [na,nab,nac,nad,nae,naf,nag]
  by_cases eb : s=F.b
  · subst s;simp [nb,nab.symm,nbc,nbd,nbe,nbf,nbg]
  by_cases ec : s=F.c
  · subst s;simp [nc,nac.symm,nbc.symm,ncd,nce,ncf,ncg]
  by_cases ed : s=F.d
  · subst s;simp [nd,nad.symm,nbd.symm,ncd.symm,nde,ndf,ndg]
  by_cases ee : s=F.e
  · subst s;simp [ne,nae.symm,nbe.symm,nce.symm,nde.symm,nef,neg]
  by_cases ef : s=F.f
  · subst s;simp [nf,naf.symm,nbf.symm,ncf.symm,ndf.symm,nef.symm,nfg]
  by_cases eg : s=F.g
  · subst s;simp [ng,nag.symm,nbg.symm,ncg.symm,ndg.symm,neg.symm,nfg.symm]
  simp [e2,ea,eb,ec,ed,ee,ef,eg]

structure Canonical (n : ℕ) (F : Factors) : Prop where
  num : F.number=n
  dy : n.factorization 2=F.s
  ha : n.factorization F.a=F.i
  hb : n.factorization F.b=F.j
  hc : n.factorization F.c=F.k
  hd : n.factorization F.d=F.l
  he : n.factorization F.e=F.u
  hf : n.factorization F.f=F.v
  hg : n.factorization F.g=F.w
  top0 : ∀ q : ℕ, OP q → n.factorization q≤F.i
  top1 : ∀ q : ℕ, OP q → q≠F.a → n.factorization q≤F.j
  top2 : ∀ q : ℕ, OP q → q≠F.a → q≠F.b → n.factorization q≤F.k
  top3 : ∀ q : ℕ, OP q → q≠F.a → q≠F.b → q≠F.c → n.factorization q≤F.l
  top4 : ∀ q : ℕ, OP q → q≠F.a → q≠F.b → q≠F.c → q≠F.d → n.factorization q≤F.u
  top5 : ∀ q : ℕ, OP q → q≠F.a → q≠F.b → q≠F.c → q≠F.d → q≠F.e → n.factorization q≤F.v
  top6 : ∀ q : ℕ, OP q → q≠F.a → q≠F.b → q≠F.c → q≠F.d → q≠F.e → q≠F.f → n.factorization q≤F.w

theorem toOP (pp : p.Prime) (p2 : p≠2) : OP p :=
  ⟨by have := pp.two_le;omega,pp.eq_two_or_odd.resolve_left p2,(Nat.prime_def.mp pp).2⟩

omit [NeZero n] in
theorem canonical (hn : 0<n) : ∃ F, Canonical n F := by
  obtain ⟨a,pa,na,ma⟩ := fresh n ∅
  obtain ⟨b,pb,nb,mb⟩ := fresh n {a}
  simp only [mem_singleton] at nb
  obtain ⟨c,pc,nc,mc⟩ := fresh n {a,b}
  simp only [mem_insert,mem_singleton,not_or] at nc
  obtain ⟨d,pd,nd,md⟩ := fresh n {a,b,c}
  simp only [mem_insert,mem_singleton,not_or] at nd
  obtain ⟨e,pe,ne,me⟩ := fresh n {a,b,c,d}
  simp only [mem_insert,mem_singleton,not_or] at ne
  obtain ⟨f,pf,nf,mf⟩ := fresh n {a,b,c,d,e}
  simp only [mem_insert,mem_singleton,not_or] at nf
  obtain ⟨g,pg,ng,mg⟩ := fresh n {a,b,c,d,e,f}
  simp only [mem_insert,mem_singleton,not_or] at ng
  have Ra (q : ℕ) (pq : OP q)  : n.factorization q≤n.factorization a :=
    ma q pq (by simp [])
  have Rb (q : ℕ) (pq : OP q) (qa : q≠a) : n.factorization q≤n.factorization b :=
    mb q pq (by simp [qa])
  have Rc (q : ℕ) (pq : OP q) (qa : q≠a) (qb : q≠b) : n.factorization q≤n.factorization c :=
    mc q pq (by simp [qa,qb])
  have Rd (q : ℕ) (pq : OP q) (qa : q≠a) (qb : q≠b) (qc : q≠c) : n.factorization q≤n.factorization d :=
    md q pq (by simp [qa,qb,qc])
  have Re (q : ℕ) (pq : OP q) (qa : q≠a) (qb : q≠b) (qc : q≠c) (qd : q≠d) : n.factorization q≤n.factorization e :=
    me q pq (by simp [qa,qb,qc,qd])
  have Rf (q : ℕ) (pq : OP q) (qa : q≠a) (qb : q≠b) (qc : q≠c) (qd : q≠d) (qe : q≠e) : n.factorization q≤n.factorization f :=
    mf q pq (by simp [qa,qb,qc,qd,qe])
  have Rg (q : ℕ) (pq : OP q) (qa : q≠a) (qb : q≠b) (qc : q≠c) (qd : q≠d) (qe : q≠e) (qf : q≠f) : n.factorization q≤n.factorization g :=
    mg q pq (by simp [qa,qb,qc,qd,qe,qf])
  let F : Factors := ⟨a,b,c,d,e,f,g,n.factorization a,n.factorization b,n.factorization c,n.factorization d,n.factorization e,n.factorization f,n.factorization g,n.factorization 2,1,
    fun _ => rfl,⟨Ra b pb,
      Rb c pc nc.1,
      Rc d pd nd.1 nd.2.1,
      Rd e pe ne.1 ne.2.1 ne.2.2.1,
      Re f pf nf.1 nf.2.1 nf.2.2.1 nf.2.2.2.1,
      Rf g pg ng.1 ng.2.1 ng.2.2.1 ng.2.2.2.1 ng.2.2.2.2.1⟩,
    pa,pb,pc,pd,pe,pf,pg,
    Ne.symm nb,
    Ne.symm nc.1,
    Ne.symm nd.1,
    Ne.symm ne.1,
    Ne.symm nf.1,
    Ne.symm ng.1,
    Ne.symm nc.2,
    Ne.symm nd.2.1,
    Ne.symm ne.2.1,
    Ne.symm nf.2.1,
    Ne.symm ng.2.1,
    Ne.symm nd.2.2,
    Ne.symm ne.2.2.1,
    Ne.symm nf.2.2.1,
    Ne.symm ng.2.2.1,
    Ne.symm ne.2.2.2,
    Ne.symm nf.2.2.2.1,
    Ne.symm ng.2.2.2.1,
    Ne.symm nf.2.2.2.2,
    Ne.symm ng.2.2.2.2.1,
    Ne.symm ng.2.2.2.2.2⟩
  have div : core F ∣ n := by
    rw [← Nat.factorization_prime_le_iff_dvd (coreNe F) hn.ne']
    intro s _
    rw [coreRank,Rank]
    split_ifs <;> first | exact Nat.zero_le _ | subst s;exact le_rfl
  have stop : F.w=0 → n/core F=1 := by
    intro z
    have eq : n ∣ core F := by
      rw [← Nat.factorization_prime_le_iff_dvd hn.ne' (coreNe F)]
      intro s pr
      rw [coreRank,Rank]
      split_ifs <;> try (subst s;exact le_rfl)
      have t := Rg s (toOP pr (by assumption)) (by exact (by assumption : s≠F.a)) (by exact (by assumption : s≠F.b)) (by exact (by assumption : s≠F.c)) (by exact (by assumption : s≠F.d)) (by exact (by assumption : s≠F.e)) (by exact (by assumption : s≠F.f))
      exact t.trans (show n.factorization g≤0 from z.le)
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero (coreNe F)) (by rw [one_mul];exact Nat.dvd_antisymm eq div)
  let G := { F with tail := n/core F, stop := stop }
  refine ⟨G,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Ra,Rb,Rc,Rd,Re,Rf,Rg⟩
  exact Nat.mul_div_cancel' div

end Classification
