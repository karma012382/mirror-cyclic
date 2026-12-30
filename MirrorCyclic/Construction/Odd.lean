import MirrorCyclic.Construction.Sum
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {n m g a b : Nat}
def window (n g i : Nat) : Nat := if i%n < g then 1 else 0
theorem wp (n g : Nat) : Per n (window n g) := by
  intro i; unfold window; rw [Nat.mod_mod]
theorem wred (d : m ∣ n) (g i t : Nat) : window m g (i%n+t) = window m g (i+t) := by
  unfold window
  rw [Nat.add_mod (i%n),Nat.mod_mod_of_dvd _ d,←Nat.add_mod]
theorem wper (m g t : Nat) : Per m (fun i => window m g (i+t)) :=
  fun _ => wred (Nat.dvd_refl _) _ _ _

theorem slice (hg : 0<g) (hb : 0<b) (hc : Nat.Coprime a b) (x v : Nat) (hv : v ≤ g) :
    tot b (fun j => window (g*b) v (x+g*a*j)) = if x%g < v then 1 else 0 := by
  have e : tot b (fun j => window (g*b) v (x+g*a*j)) =
      tot b (fun y => if x%g+g*y < v then 1 else 0) := by
    rw [←(aff hb hc.symm (x/g)).2 (fun y => if x%g+g*y < v then 1 else 0)]
    apply totEq
    intro j _
    unfold window
    rw [Nat.mul_assoc,Nat.mod_mul,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hg]
  rw [e,pickTot hb]
  · rw [Nat.mul_zero,Nat.add_zero]
  · intro i _ ne
    have := Nat.mul_le_mul_left g (show 1 ≤ i by omega)
    rw [Nat.mul_one] at this
    exact ite_eq_right (by omega)

theorem collapse (hg : 0<g) (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime a b)
    {f : Nat → Nat} (p : Per (g*a) f) (t v : Nat) (hv : v ≤ g) :
    tot (g*a*b) (fun i => f i * window (g*b) v (i+t)) =
    tot (g*a) (fun i => f i * (if (i+t)%g < v then 1 else 0)) := by
  rw [divsum (Nat.mul_pos hg ha)]
  apply totEq
  intro i hi
  rw [←slice hg hb hc _ _ hv,←totMul]
  apply totEq
  intro j _
  have e : f (i+g*a*j)=f i := extmod p (Nat.add_mul_mod_self_left ..)
  rw [e,Nat.add_right_comm i]

def bundle (n g : Nat) (xs : List Nat) (i : Nat) :=
  prod (fun t => window n g (i+t)) xs
theorem bundPer (n g : Nat) (xs : List Nat) : Per n (bundle n g xs) := by
  intro i
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold bundle at *
    rw [prod,prod,wred (Nat.dvd_refl _),ih]

def mix (g a b : Nat) (xs ys : List Nat) (s : Nat) :=
  tot (g*a*b) fun i => bundle (g*a) g xs i * bundle (g*b) g ys (i+s)

theorem bundleShift (d : m ∣ n) (g : Nat) (xs : List Nat) (s : Nat) :
    Per n (fun i => bundle m g xs (i+s)) := by
  intro i
  apply extmod (bundPer m g xs)
  rw [Nat.add_mod (i%n),Nat.mod_mod_of_dvd _ d,←Nat.add_mod]

structure Core (g a b : Nat) : Prop where
  hg : 3 ≤ g
  ha : 3 ≤ a
  hb : 3 ≤ b
  co : Nat.Coprime a b

theorem Core.pos (c : Core g a b) : 0<g*a*b :=
  Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) c.hg)
    (Nat.lt_of_lt_of_le (by decide) c.ha)) (Nat.lt_of_lt_of_le (by decide) c.hb)
theorem Core.swap (c : Core g a b) : Core g b a := ⟨c.hg,c.hb,c.ha,c.co.symm⟩

theorem single (c : Core g a b) (xs : List Nat) (y s : Nat) :
    mix g a b xs [y] s = tot (g*a) (bundle (g*a) g xs) := by
  have hg := c.hg; have ha := c.ha; have hb := c.hb
  unfold mix
  simp only [bundle,prod,Nat.mul_one,Nat.add_assoc]
  refine Eq.trans (collapse (by omega) (by omega) (by omega) c.co (bundPer (g*a) g xs) (s+y) g (Nat.le_refl _)) ?_
  apply totEq
  intro i _
  rw [ite_eq_left (Nat.mod_lt _ (by omega : 0<g)),Nat.mul_one]

theorem mixSwap (c : Core g a b) (xs ys : List Nat) (s : Nat) :
    mix g a b xs ys s = mix g b a ys xs (g*a*b-s%(g*a*b)) := by
  unfold mix
  rw [Nat.mul_right_comm g b a]
  let u := g*a*b-s%(g*a*b)
  have d : g*b ∣ g*a*b := by rw [Nat.mul_right_comm]; exact Nat.dvd_mul_right _ _
  have q : Per (g*a*b) (bundle (g*b) g ys) := by
    intro i; exact extmod (bundPer _ _ _) (Nat.mod_mod_of_dvd _ d)
  have p : Per (g*a*b) (fun i => bundle (g*b) g ys i * bundle (g*a) g xs (i+u)) :=
    by
      intro i
      have h := bundleShift (Nat.dvd_mul_right (g*a) b) g xs u i
      dsimp only at h ⊢
      rw [q,h]
  rw [←rotate c.pos p s]
  apply totEq
  intro i _
  have e : (i+s+u)%(g*a*b)=i%(g*a*b) := by
    unfold u
    rw [Nat.add_assoc,←Nat.add_mod_mod,←Nat.mod_add_mod s, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt s c.pos)), Nat.add_mod_mod, Nat.add_mod_right]
  have e' : bundle (g*a) g xs (i+s+u)=bundle (g*a) g xs i := by
    apply extmod (bundPer _ _ _)
    have v := congrArg (fun t => t%(g*a)) e
    simpa only [Nat.mod_mul_right_mod] using v
  rw [e',Nat.mul_comm]

theorem smallSide (c : Core g a b) (xs ys : List Nat) (hy : ys.length ≤ 1) (s t : Nat) :
    mix g a b xs ys s = mix g a b xs ys t := by
  match ys with
  | [] => rfl
  | [y] => rw [single c,single c]
  | _::_::_ => simp at hy

theorem smallMix (c : Core g a b) (xs ys : List Nat) (h : xs.length+ys.length < 4) (s t : Nat) :
    mix g a b xs ys s = mix g a b xs ys t := by
  by_cases h' : ys.length ≤ 1
  · exact smallSide c _ _ h' s t
  rw [mixSwap c xs ys s,mixSwap c xs ys t]
  exact smallSide c.swap _ _ (by omega) _ _

def oddCol (g a b s : Nat) (x : Sum Nat Nat) (i : Nat) : Nat :=
  look id (fun t i => window (g*a) g (i+t)) (fun t j => window (g*b) g (j+t)) i (i+s) x

theorem oddSame (c : Core g a b) (s t : Nat) :
    Same (g*a*b) 4 (oddCol g a b s) (oddCol g a b t) := by
  intro xs h
  have eq (r : Nat) : moment (g*a*b) (oddCol g a b r) xs =
      mix g a b (lhs id xs) (rhs id xs) r := by
    apply totEq
    intro i _
    exact pointSplit id (fun t i => window (g*a) g (i+t)) (fun t j => window (g*b) g (j+t)) i (i+r) xs
  rw [eq,eq]
  exact smallMix c _ _ (by rw [size]; exact h) _ _


theorem cutoff (l : m ≤ n) : tot n (fun i => if i<m then 1 else 0) = m := by
  induction n with
  | zero => have : m=0 := by omega
            exact this.symm
  | succ n ih =>
    by_cases h : n<m
    · have e : m=n+1 := by omega
      rw [e]
      refine Eq.trans (totEq (g:=fun _ => 1) (fun i hi => ite_eq_left hi)) (oneSum _)
    · rw [tot,ite_eq_right h,Nat.zero_add,ih (by omega)]

theorem adjacent (hg : 3≤g) (ha : 3≤a) (x : Nat) :
    window (g*a) g x * window (g*a) g (x+1) = window (g*a) (g-1) x := by
  have u := Nat.mul_le_mul_left g ha
  have d : 0<g*a := by omega
  unfold window
  by_cases h : x%(g*a)<g
  · rw [←Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : x%(g*a)+1 < g*a)]
    split <;> split <;> split <;> omega
  · rw [ite_eq_right h,Nat.zero_mul,ite_eq_right (by omega)]

def four (g a b s i : Nat) :=
  window (g*a) g i * window (g*a) g (i+1) *
  (window (g*b) g (i+s) * window (g*b) g (i+s+1))

theorem fourCount (c : Core g a b) (s : Nat) (hs : s≤2) :
    tot (g*a*b) (four g a b s) = if s=0 then g-1 else g-2 := by
  have hg := c.hg; have ha := c.ha; have hb := c.hb
  have big := Nat.mul_le_mul_left g ha
  unfold four
  simp only [adjacent hg ha,adjacent hg hb]
  rw [collapse (by omega) (by omega) (by omega) c.co (wp _ _) _ _ (by omega)]
  have e : tot (g*a) (fun i => window (g*a) (g-1) i * (if (i+s)%g < g-1 then 1 else 0)) +
      (if s=0 then 0 else 1) = g-1 := by
    let miss := fun i => if s=0 then 0 else if i=g-1-s then 1 else 0
    have me : tot (g*a) miss = if s=0 then 0 else 1 := by
      unfold miss
      by_cases z : s=0
      · simp only [z,ite_true,nullTot]
      · simp only [ite_eq_right z]
        rw [pickTot (by omega : g-1-s<g*a) (fun _ _ ne => ite_eq_right ne),ite_eq_left rfl]
    rw [←me,←plusTot]
    refine Eq.trans (totEq ?_) (cutoff (by omega : g-1≤g*a))
    intro i hi
    unfold window miss
    rw [Nat.mod_eq_of_lt hi]
    by_cases low : i+s<g
    · rw [Nat.mod_eq_of_lt low]
      repeat' first | omega | split
    · by_cases live : i<g-1
      · have h : i+s=g := by omega
        rw [h,Nat.mod_self,ite_eq_left live,ite_eq_left (by omega : 0<g-1),
            ite_eq_right (by omega : s≠0),ite_eq_right (by omega : i≠g-1-s)]
      · rw [ite_eq_right live,Nat.zero_mul]
        repeat' first | omega | split
  split <;> split at e <;> omega
end Construction
