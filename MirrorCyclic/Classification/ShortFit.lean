import MirrorCyclic.Classification.Average
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {M a : ℕ}
theorem shortMatch (bf : Binary f) (bg : Binary g) (e : Norm f g) (od : Odd M)
    (a : Period f (2*m*M)) (d : 2*m ∣ n) (miss : ∀ k, Live f k → O k≠2^j)
    (spec : ∀ k, Live f k → O k ∣ m*M ∨ O k ∣ 2*m)
    (small : m=2 ∧ j=1 ∨ m=4 ∧ (j=1 ∨ j=2)) (o : O x=2*m) :
    ∃ t, ft g x=ft f x*E (x*t) := by
  have c : Period g (2*m*M) := (spectral _).mpr fun k h => (spectral _).mp a k (e.rev.live h)
  let F := row f M (↑(2*m:ℕ) : ZMod n)
  let G := row g M (↑(2*m:ℕ) : ZMod n)
  have A : Period F (2*m) := missPer a fun _ _ h => h
  have C : Period G (2*m) := missPer c fun _ _ h => h
  have fm : evenD F m := parityHalf A (fun k h => miss k (liveRow h a).1) small
  have gm : evenD G m := parityHalf C (fun k h => miss k (e.rev.live (liveRow h c).1)) small
  have R : readD F m M := parities bf od a spec
  have S : readD G m M := parities bg od c (fun k h => spec k (e.rev.live h))
  have hm : 0<m := by omega
  have eq : ∀ r, Corr F m r=Corr G m r := twoCorr (rowNorm e M (2*m)) A C hm d
  obtain ⟨u,w,t⟩ : ∃ i j, ∀ r, seqD F m (r+i)=seqD G m (r+j) := by
    rcases small with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact short4 od A C R S fm gm eq
    exact short8 od A C R S fm gm eq
  obtain ⟨s,v⟩ := matchD x (by rw [o];exact fun h => absurd (Nat.le_of_dvd hm h) (by omega)) u w t
  have k := (ord_dvd ..).mp (dvd_of_eq o)
  unfold F G at v
  rw [ft_keep _ _ k,ft_keep _ _ k,mul_assoc] at v
  exact ⟨s,mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by have := Nat.odd_iff.mp od;omega)) v⟩

theorem levelBound (eq : n=2^a*M) (x : ZMod n) (b : ℕ) (l : v 2 x ≤ b) : O x ∣ 2^b*M := by
  obtain ⟨r,s,u,w,k⟩ := Nat.dvd_mul.mp ((on x).trans (dvd_of_eq eq))
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp u
  have t := (vd (x:=x) Nat.prime_two).mp (show 2^i ∣ O x by rw [← k];exact dvd_mul_right ..)
  rw [← k];exact Nat.mul_dvd_mul (pow_dvd_pow _ (t.trans l)) w

theorem shortFit (bf : Binary f) (bg : Binary g) (e : Norm f g)
    (top : ∀ k, Live f k → v 2 k≤b) (miss : ∀ k, Live f k → O k≠2^j)
    (high : ∀ k, Live f k → j<v 2 k → axis 2 k)
    (hj : 0<j) (jb : j<b) (cap : b≤3) (o : O x=2^b) :
    ∃ t, ft g x=ft f x*E (x*t) := by
  obtain ⟨a,M,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  have sz : 2^b=2*2^(b-1) := by conv => lhs;rw [← Nat.sub_add_cancel (by omega : 1≤b),pow_succ']
  rw [sz] at o
  apply shortMatch bf bg e od _ (dvd_trans (dvd_of_eq o.symm) (on x)) miss _ _ o
  · rw [← sz,spectral]
    exact fun k h => levelBound eq k _ (top _ h)
  · intro k hk
    by_cases l : j<v 2 k
    · rw [← sz];exact .inr ((va Nat.prime_two).mpr ⟨high k hk l,top k hk⟩)
    exact .inl (levelBound eq k _ (by omega))
  rcases (by omega : b=2 ∨ b=3) with rfl|rfl <;> norm_num <;> omega

end Classification
