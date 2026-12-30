import MirrorCyclic.Classification.Gate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {l r : List (ZMod n)} {u w : K n}
def muls (f g : Word n) (l : List (ZMod n)) := (l.map (ratio f g)).prod
@[simp] theorem muls_app (f g : Word n) (l r : List (ZMod n)) :
    muls f g (l++r)=muls f g l*muls f g r := by simp [muls]
theorem okApp (a : ok f l) (c : ok f r) : ok f (l++r) :=
  fun i hi => (List.mem_append.mp hi).elim (a i) (c i)
theorem liveProd (a : ok f l) : W f l≠0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨x,hx,e⟩ := List.mem_map.mp h
  exact a x hx e
theorem Norm.pterms (e : Norm f g) (a : ok f l) : muls f g l≠0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
  exact e.nz (a x hx) eq
theorem ratioProd (f g : Word n) (l : List (ZMod n)) : muls f g l = W g l / W f l := by
  induction l with
  | nil => simp [W,muls]
  | cons x l ih =>
    rw [Wcons,Wcons,show muls f g (x::l)=ratio f g x*muls f g l from rfl,ih,ratio,div_mul_div_comm]
def oppList (l : List (ZMod n)) := l.map (-·)
theorem oppSum (l : List (ZMod n)) : (oppList l).sum= -l.sum := by
  induction l with
  | nil => simp [oppList]
  | cons x l ih => simp [oppList] at ih ⊢;rw [ih];abel
theorem oppOk (a : ok f l) : ok f (oppList l) := by
  intro x m
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  exact negLive (a _ hy)
theorem Norm.oprod (e : Norm f g) (a : ok f l) :
    muls f g l*muls f g (oppList l)=1 := by
  induction l with
  | nil => simp [muls,oppList]
  | cons x l ih =>
    have q := ih (fun i hi => a i (List.mem_cons_of_mem _ hi))
    change ratio f g x*muls f g l*(ratio f g (-x)*muls f g (oppList l))=1
    rw [mul_mul_mul_comm,e.inv (a x (by simp)),q,one_mul]

structure Exchange (f g h : Word n) : Prop where
  first : Norm f g
  second : Norm f h
  test : ∀ l r, ok f l → ok f r → l.length+r.length≤7 → l.sum=r.sum →
    muls f g l=muls f g r ∨ muls f h l=muls f h r

theorem Exchange.rev (e : Exchange f g h) : Exchange f h g :=
  ⟨e.second,e.first,fun l r a b c d => (e.test l r a b c d).symm⟩

theorem exchange (d : Data f g) : Exchange f g (bar g) := by
  refine ⟨norms d.dir,norms d.rev,fun l r a c len eq => ?_⟩
  have step (j : Word n) (e : Norm f j) (u : W f (l++oppList r)=W j (l++oppList r)) :
      muls f j l=muls f j r := by
    apply mul_right_cancel₀ (e.pterms (oppOk c))
    rw [← muls_app,e.oprod c,ratioProd,← u,div_self (liveProd (okApp a (oppOk c)))]
  exact (FourierDeck.split d (l:=l++oppList r) (by simpa [oppList]) (by rw [List.sum_append,oppSum,eq,add_neg_cancel])).imp
    (step g (norms d.dir)) (step (bar g) (norms d.rev))

def Rep (f g : Word n) (i : ℕ) (x : ZMod n) (u : K n) :=
  ∃ l, ok f l ∧ l.length≤ i ∧ l.sum=x ∧ muls f g l=u
def Flex (f g : Word n) (i : ℕ) (x : ZMod n) :=
  ∃ u w, Rep f g i x u ∧ Rep f g i x w ∧ u≠w
def Reach (f : Word n) (i : ℕ) (x : ZMod n) := ∃ l, ok f l ∧ l.length≤ i ∧ l.sum=x
theorem oneR (h : Live f x) : Reach f 1 x := ⟨[x],by simpa [ok],by simp,by simp⟩
theorem twoR (a : Live f x) (c : Live f y) : Reach f 2 (x+y) :=
  ⟨[x,y],by simp [ok];grind,by simp,by simp⟩
theorem Reach.add (a : Reach f i x) (c : Reach f j y) : Reach f (i+j) (x+y) := by
  obtain ⟨l,hl,len,rfl⟩ := a
  obtain ⟨r,hr,dr,rfl⟩ := c
  exact ⟨l++r,okApp hl hr,by simpa using Nat.add_le_add len dr,by simp⟩
theorem Reach.weaken (a : Reach f i x) (h : i ≤ j) : Reach f j x := by
  obtain ⟨l,hl,hx,eq⟩ := a
  exact ⟨_,hl,hx.trans h,eq⟩
theorem Reach.neg (a : Reach f i x) : Reach f i (-x) := by
  obtain ⟨l,hl,len,rfl⟩ := a
  exact ⟨_,oppOk hl,by simpa [oppList],oppSum _⟩
theorem Rep.add (a : Rep f g i x u) (c : Rep f g j y w) : Rep f g (i+j) (x+y) (u*w) := by
  obtain ⟨l,hl,len,rfl,rfl⟩ := a
  obtain ⟨r,hr,dr,rfl,rfl⟩ := c
  exact ⟨l++r,okApp hl hr,by simpa using Nat.add_le_add len dr,by simp,by simp⟩
theorem Flex.raise (a : Flex f g i x) (e : Norm f g) (c : Reach f j y) : Flex f g (i+j) (x+y) := by
  obtain ⟨u,w,p,q,ne⟩ := a
  obtain ⟨l,hl,len,rfl⟩ := c
  have s : Rep f g j l.sum (muls f g l) := ⟨l,hl,len,rfl,rfl⟩
  exact ⟨_,_,p.add s,q.add s,fun h => ne (mul_right_cancel₀ (e.pterms hl) h)⟩

theorem Exchange.exclude (e : Exchange f g h) (a : Flex f g i x) (c : Flex f h j x)
    (u : i+i≤7) (w : i+j≤7) : False := by
  obtain ⟨_,_,⟨l,hl,dl,el,rfl⟩,⟨r,hr,dr,er,rfl⟩,ne⟩ := a
  have eq := (e.test l r hl hr (by omega) (el.trans er.symm)).resolve_left ne
  have fixed (z : K n) (k : Rep f h j x z) : muls f h l=z := by
    obtain ⟨m,hm,dm,em,rfl⟩ := k
    rcases e.test l m hl hm (by omega) (el.trans em.symm) with v|v
    · exact eq.trans ((e.test r m hr hm (by omega) (er.trans em.symm)).resolve_left
        (fun q => ne (v.trans q.symm)))
    exact v
  obtain ⟨_,_,r,s,t⟩ := c
  exact t ((fixed _ r).symm.trans (fixed _ s))

theorem Bad.witness (h : Bad f g x) : ∃ a b c d, Live f a ∧ Live f b ∧ Live f c ∧ Live f d ∧
    a+b=x ∧ c+d=x ∧ ratio f g a * ratio f g b ≠ ratio f g c * ratio f g d := by
  unfold Bad Fixed at h;push Not at h;exact h
theorem repPair (a : Live f x) (c : Live f y) : Rep f g 2 (x+y) (ratio f g x * ratio f g y) :=
  ⟨[x,y],by simp [ok];grind,by simp,by simp,by simp [muls]⟩
theorem Bad.flex (h : Bad f g x) : Flex f g 2 x := by
  obtain ⟨a,b,c,d,A,B,C,D,l,r,ne⟩ := h.witness
  exact ⟨_,_,l ▸ repPair A B,r ▸ repPair C D,ne⟩
theorem Bad.reach (h : Bad f g x) : Reach f 2 x := by
  obtain ⟨_,_,_,_,A,B,_,_,l,_⟩ := h.witness
  exact l ▸ twoR A B
theorem Exchange.separate (e : Exchange f g h) (a : Bad f g x) (c : Bad f h y) (k : Reach f 3 (y-x)) : False :=
  e.rev.exclude c.flex (by simpa using a.flex.raise e.first k) (by decide) (by decide)

end Classification
