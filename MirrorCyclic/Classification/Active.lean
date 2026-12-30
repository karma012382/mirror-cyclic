import MirrorCyclic.Classification.High
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {A B C : ZMod n} {a b c : ℕ}
theorem stepAxis (pp : p.Prime) (k : Live f x) (v' : b<v p x) :
    ∃ A : ZMod n, ∃ i : ℕ, 1<p^i ∧ A*(↑(p^i):ZMod n)=0 ∧ (∀ w, w*A=0 ↔ v p w ≤ b) ∧
      ∃ z, f z ≠ f (z+A) := by
  have h := v'.trans_le (vbound x p)
  let a := n.factorization p - b
  have d : p^a ∣ n := (pp.pow_dvd_iff_le_factorization (NeZero.ne n)).mpr (Nat.sub_le _ _)
  let A := (↑(n/p^a : ℕ) : ZMod n)
  have l (x : ZMod n) : x*A=0 ↔ v p x≤b := by
    unfold A
    rw [← ord_dvd,← Nat.factorization_prime_le_iff_dvd (op x).ne'
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) d) (pow_pos pp.pos _)).ne',Nat.factorization_div d,pp.factorization_pow]
    simp only [Finsupp.tsub_apply,Finsupp.single_apply]
    constructor
    · intro h'
      have t := h' p pp
      simp only [ite_true] at t
      unfold a at t;unfold v;omega
    intro u q hq
    split
    next e => subst q;unfold a;unfold v at u;omega
    simpa [v] using vbound x q
  exact ⟨A,a,one_lt_pow₀ pp.one_lt (by unfold a;omega),
    by unfold A;rw [← Nat.cast_mul,Nat.div_mul_cancel d,ZMod.natCast_self],
    l,changed k (fun eq => (l x).mp eq |>.not_gt v')⟩

def DisjointAt (f : Word n) (A B : ZMod n) := ∀ k, Live f k → k*A=0 ∨ k*B=0
theorem DisjointAt.sym (V : DisjointAt f A B) : DisjointAt f B A := fun _ l => (V _ l).symm

theorem passive (bf : Binary f) (AB : DisjointAt f A B) (AC : DisjointAt f A C)
    (nz : f x≠f (x+A)) (i j k : ℕ) : f (x+A*i+B*j+C*k)=f (x+A*i) := by
  have sq (s : ZMod n) (r : ZMod n) (v : ∀ w, Live f w → w*A=0 ∨ w*r=0)
      (l : f s≠f (s+A)) : f (s+r)=f s :=
    by_contra fun h => bitgrid (bf _) (bf _) (bf _) (bf _) (rectangle A r v s) l (Ne.symm h)
  let r := B*(j:ZMod n)+C*k
  have sep (w : ZMod n) (l : Live f w) : w*A=0 ∨ w*r=0 := by
    by_cases ne : w*A=0
    · exact .inl ne
    right
    unfold r
    rw [mul_add,← mul_assoc,← mul_assoc w C,(AB w l).resolve_left ne,(AC w l).resolve_left ne];ring
  have t := rectangle (A*i) r (f:=f) (fun w l => (sep w l).imp_left
    fun e => by rw [← mul_assoc,e,zero_mul]) x
  rw [sq _ _ sep nz] at t
  rw [Nat.add_comm] at t
  rw [add_assoc (x+_)]
  exact Nat.add_right_cancel t

def total3 (f : Word n) (a b c : ℕ) (A B C : ZMod n) := row (row (row f c C) b B) a A
theorem totSwap (f : Word n) (a b c : ℕ) (A B C : ZMod n) :
    total3 f a b c A B C=total3 f b a c B A C := by
  funext x
  unfold total3 row
  rw [sum_comm]
  simp only [add_right_comm x (B*_) (A*_)]
theorem totTurn (f : Word n) (a b c : ℕ) (A B C : ZMod n) :
    total3 f a b c A B C=total3 f a c b A C B := by
  funext x
  unfold total3 row
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [add_right_comm (x+_) (B*_) (C*_)]
theorem totFlat (bf : Binary f) (AB : DisjointAt f A B) (AC : DisjointAt f A C)
    (nz : f x≠f (x+A)) (a b c : ℕ) :
    total3 f a b c A B C x=b*(c*row f a A x) := by
  unfold total3 row
  simp_rw [passive bf AB AC nz]
  simp [sum_const,← mul_sum]

theorem totTest (bf : Binary f) (AB : DisjointAt f A B) (AC : DisjointAt f A C)
    (nz : f x≠f (x+A)) (aa : 1<a) (ab : a.Coprime b) (ac : a.Coprime c) :
    ¬a ∣ total3 f a b c A B C x := by
  rw [totFlat bf AB AC nz]
  intro d
  have t := ac.dvd_of_dvd_mul_left (ab.dvd_of_dvd_mul_left d)
  have u : row f a A x=0 ∨ row f a A x=a := by
    by_cases h : row f a A x=0
    · exact .inl h
    exact .inr (le_antisymm (rowBound bf _ _ _) (Nat.le_of_dvd (by omega) t))
  exact nz (by simpa using (extreme bf (by omega) u 1 aa).symm)

theorem rowKill (h : Live (row f a A) x) (ord : A*a=0) : Live f x ∧ x*A=0 := by
  have l : Live f x := by rw [Live,ft_row] at h;exact left_ne_zero_of_mul h
  exact ⟨l,by_contra fun ne => h (ft_kill f a ne (by rw [mul_assoc,ord,mul_zero]))⟩

theorem twoSlots (bf : Binary f) (AB : DisjointAt f A B) (AC : DisjointAt f A C) (BC : DisjointAt f B C)
    (la : f x≠f (x+A)) (lb : f y≠f (y+B)) (lc : f z≠f (z+C))
    (aa : 1<a) (bb : 1<b) (ab : a.Coprime b) (ac : a.Coprime c) (bc : b.Coprime c)
    (da : A*a=0) (db : B*b=0) (dc : C*c=0)
    (trivial : ∀ k, Live f k → k*A=0 → k*B=0 → k*C=0 → O k ∣ 2) : False := by
  let F := total3 f a b c A B C
  have per : Period F 2 := by
    apply (spectral _).mpr
    intro k hk
    obtain ⟨u,l⟩ := rowKill hk da
    obtain ⟨v,m⟩ := rowKill u db
    obtain ⟨w,r⟩ := rowKill v dc
    exact trivial k w l m r
  have two (x : ZMod n) : F x=F 0 ∨ F x=F 1 := by
    have u := periodAdd per (↑(x.val%2):ZMod n) (x.val/2)
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val] at u
    rcases (by omega : x.val%2=0 ∨ x.val%2=1) with h|h <;> rw [h] at u <;> simp at u <;> tauto
  have xy : F x≠F y := by
    intro eq
    apply totTest bf AB AC la aa ab ac
    change a ∣ F x
    rw [eq];unfold F
    rw [totSwap,totFlat bf AB.sym BC lb];exact dvd_mul_right ..
  have xz : F x≠F z := by
    intro eq
    apply totTest bf AB AC la aa ab ac
    change a ∣ F x
    rw [eq];unfold F
    rw [totTurn,totSwap,totFlat bf AC.sym BC.sym lc];exact dvd_mul_right ..
  have yz : F y≠F z := by
    intro eq
    apply totTest bf AB.sym BC lb bb ab.symm bc
    rw [totSwap];change b ∣ F y
    rw [eq];unfold F
    rw [totTurn,totSwap,totFlat bf AC.sym BC.sym lc];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  rcases two x with h|h <;> rcases two y with k|k <;> rcases two z with u|u <;> grind
end Classification
