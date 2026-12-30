import MirrorCyclic.Construction.Deck
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {m k g a b : Nat}
abbrev Tile := Nat × Nat
def active (m l : Nat) : Bool := decide (2≤l ∧ l+1<m)
def slot (m : Nat) (x : Tile) := x.1+m*x.2

structure Block (m k : Nat) where
  pos : 0<k
  val : Bool → Nat → Nat → Nat
  per : ∀ v l, Per k (val v l)
  bin : ∀ v l, Binary (val v l)
  phase : Nat
  sym : ∀ v l r x y, l+r=m → (x+y+1)%k=phase%k → val v l x=val (!v) r y
  low : Same k 4 (fun t : Tile => fun i => val false t.1 (i+t.2))
    (fun t : Tile => fun i => val true t.1 (i+t.2))
  test : List Tile
  size : test.length=4
  live : ∀ t, t ∈ test → 2≤t.1 ∧ t.1+1<m
  high : moment k (fun t : Tile => fun i => val false t.1 (i+t.2)) test ≠
    moment k (fun t : Tile => fun i => val true t.1 (i+t.2)) test

variable (B : Block m k)
def row (g a b : Nat) (u v : Bool) (l i : Nat) :=
  if active m l then B.val v l i
  else if l=0 then window (g*a) g i else window (g*b) g (i+DeckFiber.bit u)

def signal (g a b : Nat) (u v : Bool) (x : Nat) := row B g a b u v (x%m) (x/m)
def tag (m r t : Nat) : Sum (Sum Nat Nat) Tile :=
  if active m r then .inr (r,t) else if r=0 then .inl (.inl t) else .inl (.inr t)
def selectT (m l x : Nat) := tag m ((l+x)%m) ((l+x)/m)
def col (v : Bool) (t : Tile) (j : Nat) := B.val v t.1 (j+t.2)
def sectionD (g a b : Nat) (u v : Bool) (l : Nat) (P : List Nat) :=
  layer (g*a*b) k (selectT m l) (oddCol g a b (DeckFiber.bit u)) (col B v) P

theorem dvB (g a b : Nat) : g*b ∣ g*a*b := by rw [Nat.mul_right_comm]; exact Nat.dvd_mul_right _ _

theorem signalPer (g a b : Nat) (u v : Bool) : Per (m*(g*a*b*k)) (signal B g a b u v) := by
  intro x
  unfold signal row
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
  split
  · apply extmod (B.per _ _); rw [Nat.mod_mul_left_mod]
  · split
    · apply extmod (wp _ _)
      exact Nat.mod_mod_of_dvd _ (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    · exact wred (Nat.dvd_trans (dvB ..) (Nat.dvd_mul_right _ _)) _ _ _

theorem signalBin (g a b : Nat) (u v : Bool) : Binary (signal B g a b u v) := by
  intro x
  unfold signal row
  split
  · exact B.bin _ _ _
  · unfold window
    repeat' first | exact Or.inl rfl | exact Or.inr rfl | split

theorem signalFlip (c : Core g a b) (hm : 4≤m) (ck : Nat.Coprime (g*a*b) k) (u v : Bool) (P : List Nat) :
    met (m*(g*a*b*k)) (flip (m*(g*a*b*k)) (signal B g a b u v)) P =
    met (m*(g*a*b*k)) (signal B g a b (!u) (!v)) P := by
  obtain ⟨t,th,tk⟩ := crtExists c.pos B.pos ck (g-1) B.phase
  have hk := Nat.mul_pos c.pos B.pos
  apply mirrorMove (Nat.mul_pos (by omega : 0<m) hk) (signalPer B _ _ _ _ _) (signalPer B _ _ _ _ _) (m*t)
  intro x y h
  have hg := c.hg; have ha := Nat.mul_le_mul_left g c.ha; have hb := Nat.mul_le_mul_left g c.hb
  unfold signal row
  rcases lowHigh (by omega : 0<m) hk h with ⟨p,q,e⟩|⟨p,q,l,e⟩
  · rw [p,q]; simp only [active,decide_eq_true_eq,ite_true,show ¬(2≤0 ∧ 0+1<m) by omega,ite_false]
    exact windowFlip (by omega) (by omega) (reduceEq (Nat.dvd_mul_right _ _) ((reduceEq (Nat.dvd_mul_right _ _) e).trans th))
  · have eq : active m (x%m)=active m (y%m) := by unfold active; grind
    rw [eq]
    split
    · exact B.sym _ _ _ _ _ l ((reduceEq (Nat.dvd_mul_left _ _) e).trans tk)
    have s : x/m+DeckFiber.bit u+(y/m+DeckFiber.bit (!u))=x/m+y/m+1 := by
      cases u <;> simp [DeckFiber.bit] <;> omega
    apply windowFlip (by omega) (by omega)
    rw [s]
    exact reduceEq (dvB ..) ((reduceEq (Nat.dvd_mul_right _ _) e).trans th)

theorem tagCorrect (g a b : Nat) (u v : Bool) (r i t : Nat) :
    row B g a b u v r (i+t) = look (fun _ : Nat => tag m r t)
      (oddCol g a b (DeckFiber.bit u)) (col B v) (i%(g*a*b)) (i%k) 0 := by
  unfold row tag
  split
  · exact (extmod (B.per _ _) (Nat.mod_add_mod i k t)).symm
  split
  · exact (wred (Nat.dvd_mul_right (g*a) b) g i t).symm
  · change _ = window (g*b) g (i%(g*a*b)+DeckFiber.bit u+t)
    rw [Nat.add_right_comm (i%_),Nat.add_assoc i,Nat.add_assoc (i%_),wred (dvB ..)]

theorem realize (c : Core g a b) (hm : 4≤m) (ck : Nat.Coprime (g*a*b) k)
    (u v : Bool) (P : List Nat) :
    met (m*(g*a*b*k)) (signal B g a b u v) P =
    tot m (fun l => sectionD B g a b u v l P) := by
  have pm : 0<m := by omega
  unfold met moment
  rw [divsum pm]
  apply totEq
  intro l _
  unfold sectionD layer
  rw [←crt c.pos B.pos ck]
  apply totEq
  intro i _
  induction P with
  | nil => rfl
  | cons x xs ih =>
    rw [prod,prod,ih]
    apply congrArg (· * _)
    dsimp only [signal]
    rw [Nat.add_right_comm l,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pm,Nat.add_comm ((l+x)/m)]
    exact tagCorrect B _ _ _ _ _ _ _ _

def sec (g a b : Nat) (u : Bool) (P : List Nat) (l : Nat) :=
  sectionD B g a b u false l P + sectionD B g a b (!u) true l P

theorem bridge (c : Core g a b) (hm : 4≤m) (ck : Nat.Coprime (g*a*b) k)
    (u : Bool) (P : List Nat) : D (m*(g*a*b*k)) (signal B g a b u false) P =
    tot m (sec B g a b u P) := by
  unfold D sec
  rw [signalFlip B c hm ck,realize B c hm ck,realize B c hm ck,plusTot]
  rfl

theorem short (c : Core g a b) (hm : 4≤m) (ck : Nat.Coprime (g*a*b) k)
    (P : List Nat) (h : P.length≤7) : D (m*(g*a*b*k)) (signal B g a b false false) P =
    D (m*(g*a*b*k)) (signal B g a b true false) P := by
  rw [bridge B c hm ck,bridge B c hm ck]
  apply totEq
  intro l _
  exact glue (selectT m l) (oddSame c 0 1) B.low P (by omega)

end Construction
