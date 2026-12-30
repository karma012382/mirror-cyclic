import MirrorCyclic.Construction.Split
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {m g a b k q c d r : Nat}
theorem transport {T U : Type} {f f' : U → Nat → Nat} {v v' : T → Nat → Nat}
    (s : T → U) (p : Same k 4 f f')
    (e : ∀ x i, v x i=f (s x) i) (e' : ∀ x i, v' x i=f' (s x) i) :
    Same k 4 v v' := by
  intro xs h
  have lift {f : U → Nat → Nat} {v : T → Nat → Nat}
      (eq : ∀ x i, v x i=f (s x) i) : moment k v xs=moment k f (xs.map s) := by
    apply totEq
    intro i _
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,prod,prod,ih,eq]
  rw [lift e,lift e']
  exact p _ (by rw [List.length_map]; exact h)

theorem invT (hr : 6≤r) (x y : Nat) (h : (x+y+1)%(2*r)=0%(2*r)) :
    x%(2*r)=rev (2*r) y := by
  have hn : 0<2*r := by omega
  have v : (x+y)%(2*r)=2*r-1 := by
    rw [←Nat.mod_add_mod] at h
    have u := Nat.mod_lt (x+y) hn
    by_cases l : (x+y)%(2*r)+1<2*r
    · rw [Nat.mod_eq_of_lt l,Nat.zero_mod] at h; omega
    omega
  rw [←Nat.mod_eq_of_lt (revLt hn y)]
  apply addCancel hn (z:=y)
  rw [v,Nat.add_comm (rev _ _),revSum hn]

def evenBlock (hm : 4≤m) (hr : 6≤r) : Block m (2*r) where
  pos := by omega
  val := fun v _ => ec r v
  per := by intro v _; cases v; exact tp _; exact flipP (2*r) (tooth r)
  bin := by
    intro v _ i
    cases v <;> simp only [ec,flip,tooth,Bool.false_eq_true,ite_false,ite_true] <;>
      split <;> simp
  phase := 0
  sym := by
    intro v _ _ x y _ h
    cases v
    · exact (tp r x).symm.trans (congrArg (tooth r) (invT hr x y h))
    · rw [Nat.add_comm x] at h
      exact (congrArg (tooth r) (invT hr y x h).symm).trans (tp r y)
  low := transport Prod.snd (evenSame hr) (fun _ _ => rfl) (fun _ _ => rfl)
  test := [(2,0),(2,1),(2,r+2),(2,r+4)]
  size := rfl
  live := by
    intro t h
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> dsimp <;> omega
  high := by
    have eq (v : Bool) : moment (2*r) (fun t : Tile => fun i => ec r v (i+t.2))
        [(2,0),(2,1),(2,r+2),(2,r+4)] = tot (2*r) (teeth4 r v) := by
      apply totEq
      intro i _
      simp only [prod,teeth4,Nat.add_zero,Nat.mul_one]
    rw [eq,eq,erase hr]
    exact Ne.symm (survives hr)

def second (m q c d : Nat) (v : Bool) (l i : Nat) :=
  if l=2 ∨ l+2=m then window (q*c) q (i+1)
  else window (q*d) q (i+2*bit v)

def whichB (m : Nat) (t : Tile) : Sum Nat Nat :=
  if t.1=2 ∨ t.1+2=m then .inl (t.2+1) else .inr t.2

theorem tagB (m q c d : Nat) (v : Bool) (t : Tile) (i : Nat) :
    second m q c d v t.1 (i+t.2) = oddCol q c d (2*bit v) (whichB m t) i := by
  unfold second whichB
  split
  · rw [Nat.add_assoc]; rfl
  · rw [Nat.add_right_comm]; rfl

theorem wp_restrict {m n : Nat} (d : m ∣ n) (g i : Nat) : window m g (i%n)=window m g i :=
  extmod (wp _ _) (Nat.mod_mod_of_dvd _ d)

def oddBlock (hm : 7≤m) (C : Core q c d) : Block m (q*c*d) where
  pos := C.pos
  val := second m q c d
  per := by
    intro v l i
    unfold second
    split
    · exact wred (Nat.dvd_mul_right _ _) _ _ _
    · exact wred (dvB ..) _ _ _
  bin := by
    intro v l i
    unfold second window
    split <;> split <;> simp
  phase := q-2
  sym := by
    intro v l r x y e h
    have q3 := C.hg; have ca := Nat.mul_le_mul_left q C.ha; have da := Nat.mul_le_mul_left q C.hb
    have eq : (x+y+2)%(q*c*d)=(q-1)%(q*c*d) := by
      rw [show x+y+2=1+(x+y+1) by omega,show q-1=1+(q-2) by omega]
      exact plusEq h _
    unfold second
    by_cases z : l=2 ∨ l+2=m
    · rw [ite_eq_left z,ite_eq_left (by omega : r=2 ∨ r+2=m)]
      apply windowFlip (by omega) (by omega)
      rw [show x+1+(y+1)=x+y+2 by omega]
      exact reduceEq (Nat.dvd_mul_right _ _) eq
    · rw [ite_eq_right z,ite_eq_right (by omega : ¬(r=2 ∨ r+2=m))]
      apply windowFlip (by omega) (by omega)
      rw [show x+2*bit v+(y+2*bit (!v))=x+y+2 by cases v <;> simp [bit] <;> omega]
      exact reduceEq (dvB ..) eq
  low := transport (whichB m) (oddSame C _ _) (tagB m q c d false) (tagB m q c d true)
  test := [(2,0),(2,1),(3,1),(3,2)]
  size := rfl
  live := by
    intro t h
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> dsimp <;> omega
  high := by
    have h (v : Bool) : moment (q*c*d) (fun t : Tile => fun i => second m q c d v t.1 (i+t.2))
        [(2,0),(2,1),(3,1),(3,2)] = tot (q*c*d) (four q c d (2*bit v)) := by
      have p : Per (q*c*d) (four q c d (2*bit v)) := by
        intro i
        unfold four
        rw [wp_restrict (Nat.dvd_mul_right _ _) q i,wred (Nat.dvd_mul_right _ _),
          wred (dvB ..),Nat.add_assoc (i%_),wred (dvB ..),Nat.add_assoc i (2*bit v)]
      rw [←rotate C.pos p 1]
      apply totEq
      intro i _
      simp only [prod,second,four,true_or,ite_true,
        ite_eq_right (by omega : ¬(3=2 ∨ 3+2=m)),Nat.add_zero,Nat.mul_one,Nat.mul_assoc]
      rw [show i+2+2*bit v=i+1+2*bit v+1 by omega]
    rw [h,h,fourCount C _ (by decide),fourCount C _ (by decide)]
    have := C.hg
    change q-1≠q-2
    omega

theorem evenFamily (hm : 4≤m) (A : Core g a b) (hr : 6≤r)
    (cop : Nat.Coprime (g*a*b) (2*r)) : Mirror7 (m*(g*a*b*(2*r))) :=
  combine (evenBlock hm hr) A hm cop

theorem oddFamily (hm : 7≤m) (A : Core g a b) (C : Core q c d)
    (cop : Nat.Coprime (g*a*b) (q*c*d)) : Mirror7 (m*(g*a*b*(q*c*d))) :=
  combine (oddBlock hm C) A (by omega) cop

end Construction
