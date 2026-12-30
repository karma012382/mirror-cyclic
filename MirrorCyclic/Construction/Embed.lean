import MirrorCyclic.Construction.Deck
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {n k : Nat}

def stretch (k : Nat) (f : Nat → Nat) (x : Nat) := if x%k=0 then f (x/k) else 0

theorem stretchP {f : Nat → Nat} (p : Per n f) : Per (k*n) (stretch k f) := by
  intro x
  unfold stretch
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,p]
theorem stretchBin {f : Nat → Nat} (p : Binary f) : Binary (stretch k f) := by
  intro x
  unfold stretch
  split
  · exact p _
  · exact Or.inl rfl

theorem stretchFlip (hn : 0<n) (hk : 0<k) {f : Nat → Nat} (p : Per n f) (P : List Nat) :
    met (k*n) (flip (k*n) (stretch k f)) P = met (k*n) (stretch k (flip n f)) P := by
  apply mirrorMove (Nat.mul_pos hk hn) (stretchP p) (stretchP (flipP n f)) (k*(n-1))
  intro x y h
  rcases lowHigh hk hn h with ⟨hx,hy,e⟩|⟨hx,hy,_,_⟩
  · unfold stretch flip
    rw [ite_eq_left hx,ite_eq_left hy,←p (x/k)]
    apply congrArg f
    rw [←Nat.mod_eq_of_lt (revLt hn (y/k))]
    apply addCancel hn (z:=y/k)
    rw [e,Nat.mod_eq_of_lt (by omega : n-1<n),Nat.add_comm (rev _ _),revSum hn]
  · unfold stretch
    rw [ite_eq_right hx,ite_eq_right hy]

def line (k n l : Nat) (f : Nat → Nat) (P : List Nat) :=
  tot n fun i => prod (fun x => stretch k f (l+k*i+x)) P
def fits (k l : Nat) (P : List Nat) := ∀ x, x ∈ P → (l+x)%k=0

theorem lineEq (hk : 0<k) (n l : Nat) (f : Nat → Nat) (P : List Nat) (h : fits k l P) :
    line k n l f P = met n f (P.map fun x => (l+x)/k) := by
  apply totEq
  intro i _
  induction P with
  | nil => rfl
  | cons x xs ih =>
    have w := h x (by simp)
    rw [List.map_cons,prod,prod,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    dsimp only [stretch]
    rw [Nat.add_right_comm l,Nat.add_mul_mod_self_left,ite_eq_left w,Nat.add_mul_div_left _ _ hk,
      Nat.add_comm i]

theorem lineZero (k n l : Nat) (f : Nat → Nat) (P : List Nat) (h : ¬fits k l P) :
    line k n l f P = 0 := by
  apply zeroSum
  intro i _
  induction P with
  | nil => exact False.elim (h fun _ he => by cases he)
  | cons x xs ih =>
    rw [prod]
    by_cases e : (l+x)%k=0
    · rw [ih (by intro s; apply h; intro y hy
                 rcases List.mem_cons.mp hy with rfl|m
                 · exact e
                 · exact s y m),Nat.mul_zero]
    · have w : stretch k f (l+k*i+x)=0 := by
        unfold stretch
        rw [Nat.add_right_comm l,Nat.add_mul_mod_self_left,ite_eq_right e]
      rw [w,Nat.zero_mul]

theorem stretchD (hn : 0<n) (hk : 0<k) {f : Nat → Nat} (p : Per n f) (P : List Nat) :
    D (k*n) (stretch k f) P =
    tot k (fun l => line k n l f P + line k n l (flip n f) P) := by
  unfold D
  rw [stretchFlip hn hk p,plusTot]
  unfold met moment
  rw [divsum hk,divsum hk]
  rfl

theorem liftCard (hn : 0<n) (hk : 0<k) {f : Nat → Nat} (p : Per n f) (P : List Nat) (ne : P.length=8) :
    D (k*n) (stretch k f) (P.map (k*·)) = D n f P := by
  rw [stretchD hn hk p,pickTot hk]
  · have h : fits k 0 (P.map (k*·)) := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
      rw [Nat.zero_add,Nat.mul_mod_right]
    rw [lineEq hk _ _ _ _ h,lineEq hk _ _ _ _ h,List.map_map]
    simp [Function.comp_def,Nat.mul_div_cancel_left _ hk,D]
  · intro i hi nz
    have h : ¬fits k i (P.map (k*·)) := by
      intro w
      cases P with
      | nil => simp at ne
      | cons x xs =>
        have e := w (k*x) (by simp)
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi] at e
        exact nz e
    rw [lineZero _ _ _ _ _ h,lineZero _ _ _ _ _ h]

theorem readBin (hn : 0<n) (X : ZMod n → Bool) : Binary (read hn X) := by
  intro i; unfold read; split <;> simp

theorem subgroup (hn : 0<n) (d : k ∣ n) (H : Mirror7 k) : Mirror7 n := by
  obtain ⟨r,hr⟩ := d
  rw [Nat.mul_comm] at hr
  subst n
  obtain ⟨hk,X,Y,short,⟨P,hP,ne⟩,_⟩ := H
  have pos : 0<r := Nat.pos_of_mul_pos_right hn
  apply finish hn (stretchP (readPer hk X)) (stretchP (readPer hk Y))
    (stretchBin (readBin hk X)) (stretchBin (readBin hk Y))
  · intro Q hQ
    rw [stretchD hk pos (readPer hk X),stretchD hk pos (readPer hk Y)]
    apply totEq
    intro i _
    by_cases w : fits r i Q
    · rw [lineEq pos _ _ _ _ w,lineEq pos _ _ _ _ w,lineEq pos _ _ _ _ w,lineEq pos _ _ _ _ w]
      exact short _ (by rw [List.length_map]; exact hQ)
    · rw [lineZero _ _ _ _ _ w,lineZero _ _ _ _ _ w,lineZero _ _ _ _ _ w,lineZero _ _ _ _ _ w]
  · intro e
    apply ne
    unfold deck
    rw [←liftCard hk pos (readPer hk X) P hP,←liftCard hk pos (readPer hk Y) P hP]
    exact e _ (by rw [List.length_map]; exact hP)

end Construction
