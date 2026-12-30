import MirrorCyclic.Classification.Failure
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {a d s : ZMod n} {u w : K n} {h : Word n}
def Mark (f g : Word n) (p i : ℕ) (z : ZMod n) (u : K n) :=
  ∃ k l, Live f k ∧ i ≤ v p k ∧ ok f l ∧ l.length≤2 ∧ k+l.sum=z ∧ ratio f g k*muls f g l=u
def Fan (f g : Word n) (p i : ℕ) (z : ZMod n) :=
  ∃ u w, Mark f g p i z u ∧ Mark f g p i z w ∧ u≠w

theorem mark2 (a : Live f x) (b : Live f y) (l : i ≤ v p x) :
    Mark f g p i (x+y) (ratio f g x * ratio f g y) :=
  ⟨x,[y],a,l,by simpa [ok],by simp,by simp,by simp [muls]⟩
theorem mark3 (a : Live f x) (b : Live f y) (c : Live f z) (l : i ≤ v p x) :
    Mark f g p i (x+y+z) (ratio f g x * ratio f g y * ratio f g z) :=
  ⟨x,[y,z],a,l,by simp [ok];grind,by simp,by simp [add_assoc],by simp [muls,mul_assoc]⟩
theorem Mark.toRep (m : Mark f g p i z u) : Rep f g 3 z u := by
  obtain ⟨k,l,hk,_,hl,len,rfl,rfl⟩ := m
  refine ⟨k::l,?_,by simp;omega,rfl,rfl⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h
  · exact hk
  exact hl _ h

theorem Fan.flex (a : Fan f g p i z) : Flex f g 3 z := by
  obtain ⟨_,_,r,s,ne⟩ := a
  exact ⟨_,_,r.toRep,s.toRep,ne⟩
theorem fanEq (a : ¬Fan f g p i z) (u1 : Mark f g p i z u) (u2 : Mark f g p i z w) : u=w :=
  by_contra fun ne => a ⟨_,_,u1,u2,ne⟩

theorem mapProd (a : (ZMod n)ˣ) (f g : Word n) (l : List (ZMod n)) :
    muls f g (l.map (a.val*·)) = aut a (muls f g l) := by
  induction l with
  | nil => simp [muls]
  | cons k l ih =>
    change ratio f g (a.val*k)*muls f g (l.map (a.val*·)) = aut a (ratio f g k*muls f g l)
    rw [ih,map_mul,ratioU]
theorem mapSum (a : (ZMod n)ˣ) (l : List (ZMod n)) : (l.map (a.val*·)).sum = a.val*l.sum := by
  induction l with
  | nil => simp
  | cons k l ih => simp [ih,mul_add]
theorem Mark.unit (m : Mark f g p i z u) (a : (ZMod n)ˣ) :
    Mark f g p i (a.val*z) (aut a u) := by
  obtain ⟨k,l,hk,b,hl,len,rfl,rfl⟩ := m
  refine ⟨_,l.map (a.val*·),liveU hk a.isUnit,by rwa [uv],?_,by simpa,by rw [mapSum,mul_add],?_⟩
  · intro r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    exact liveU (hl _ hy) a.isUnit
  rw [mapProd,map_mul,ratioU]

theorem Fan.orbit (m : Fan f g p i z) (o : O z=O s) : Fan f g p i s := by
  obtain ⟨a,rfl⟩ := unitSame o
  obtain ⟨_,_,r,w,ne⟩ := m
  exact ⟨_,_,r.unit a,w.unit a,fun h => ne ((aut a).injective h)⟩

theorem Fan.move (m : Fan f g p i z) (e : Norm f g) (b : Fail f g p i x)
    (a : axis p s) (l : v p s< i) : Fan f g p i (z+s) := by
  obtain ⟨u,w,⟨k,r,hk,ik,hr,dr,er,ur⟩,⟨j,q,hj,ij,hq,dq,eq,wq⟩,ne⟩ := m
  have rk := vleft (show v p s<v p k by omega)
  have rj := vleft (show v p s<v p j by omega)
  have hk' := shiftShell hk a rk
  have hj' := shiftShell hj a rj
  let c := ratio f g (k+s) / ratio f g k
  have edge := edgeOf e (b.low s a l) hk hk' c (mul_div_cancel₀ _ (e.nz hk)).symm
  refine ⟨u*c,w*c,⟨_,r,hk',by omega,hr,dr,by rw [add_right_comm,er],?_⟩,
    ⟨_,q,hj',by omega,hq,dq,by rw [add_right_comm,eq],?_⟩,
    fun d => ne (mul_right_cancel₀ (div_ne_zero (e.nz hk') (e.nz hk)) d)⟩
  · rw [edge k hk hk',mul_right_comm,ur]
  rw [edge j hj hj',mul_right_comm,wq]

theorem Fan.block (m : Fan f g p i z) (e : Exchange f g h) (a : Bad f h y)
    (q : Reach f 2 (y-z)) : False :=
  e.rev.exclude a.flex (by simpa using m.flex.raise e.first q) (by decide) (by decide)

end Classification
