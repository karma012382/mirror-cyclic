import MirrorCyclic.Classification.Squares
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n}
theorem Duo.byPQ (D : Duo n p q) (m : ℕ) (x y : ZMod n)
    (dy : v 2 (dropF (2^m) x)=0) (pv : v p x≤v p y) (qv : v q x≤v q y) :
    O (dropF (2^m) x) ∣ O (dropF (2^m) y) := by
  apply vord.mpr
  intro s pr
  by_cases dn : s ∣ n
  · rcases D.all s pr dn with h|h|h
    · subst s;rw [dy];omega
    · subst s;rw [dropPow Nat.prime_two p D.p2,dropPow Nat.prime_two p D.p2];exact pv
    subst s;rw [dropPow Nat.prime_two q D.q2,dropPow Nat.prime_two q D.q2];exact qv
  rw [lacks _ dn];omega

theorem duoFork (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h 2 j y)
    (D : Duo n p q) (sq : n.factorization q≤1) :
    ∃ k l, Live f k ∧ Live f l ∧ i≤v p k ∧ v p k<v p l ∧ v q k=1 ∧ v q l=0 ∧
      ∀ w, Live f w → i≤v p w → (v q w=0 ↔ v p k<v p w) := by
  classical
  obtain ⟨G,k,l,t,u,ik,il,F⟩ := forks e a d
  have build {k l t u : ZMod n} (F : Fork f G (2^(j-1)) x k l t u)
      (ik : i≤v p k) (il : i≤v p l) (kl : v p k≤v p l) :
      ∃ z, Live f z ∧ i≤v p z ∧ v p z<v p l ∧ v q z=1 ∧ v q l=0 ∧ ∀ w, Live f w → i≤v p w → (v q w=0 ↔ v p z<v p w) := by
    have dk := dropDiv (2^(j-1)) (axisDiv a.ax (a.level.le.trans ik))
    have dl := dropDiv (2^(j-1)) (axisDiv a.ax (a.level.le.trans il))
    have nq := lt_of_not_ge fun le => F.noMiddle F.lk dk (dvd_refl _)
      (D.byPQ _ k l F.od kl le)
    have np := lt_of_not_ge fun le => F.noMiddle F.ll dl
      (D.byPQ _ l k F.od' le nq.le) (dvd_refl _)
    have qk := (vbound k q).trans sq
    let S := univ.filter fun w => Live f w ∧ v q w=1
    obtain ⟨z,hz,top⟩ := S.exists_max_image (v p) ⟨k,mem_filter.mpr ⟨mem_univ _,F.lk,by omega⟩⟩
    obtain ⟨lz,qz⟩ := (mem_filter.mp hz).2
    have kz := top k (mem_filter.mpr ⟨mem_univ _,F.lk,by omega⟩)
    have od := cutDy e a d lz (ik.trans kz)
    have dv := D.byPQ (j-1) k z F.od kz (by omega)
    have zl := lt_of_not_ge fun le => F.noLarger dk dl lz od dv (D.byPQ _ _ _ F.od' le (by omega))
    obtain ⟨s,fit⟩ := F.pass.oddChart lz od
    have U : Fork f G (2^(j-1)) x z l s u := by
      refine ⟨F.pass,lz,F.ll,od,F.od',fit,F.fit',?_⟩
      have eq := Einj (F.fit.symm.trans (F.pass.oddMatch lz F.lk od dv fit))
      obtain ⟨v,hv⟩ := span dk
      have eq' : E (dropF (2^(j-1)) x*t)=E (dropF (2^(j-1)) x*s) :=
        congrArg E (by rw [hv,mul_right_comm,eq,mul_right_comm])
      exact fun e => F.dif (eq'.trans e)
    refine ⟨z,lz,ik.trans kz,zl,qz,by omega,?_⟩
    intro w lw iw
    have ow := cutDy e a d lw iw
    constructor
    · intro zw
      by_contra! le
      exact U.noMiddle lw (dropDiv _ (axisDiv a.ax (a.level.le.trans iw)))
        (D.byPQ _ _ _ ow le (by omega)) (D.byPQ _ _ _ ow (by omega) (by omega))
    intro gt
    have := (vbound w q).trans sq
    exact by_contra fun ne => gt.not_ge (top w (mem_filter.mpr ⟨mem_univ _,lw,by omega⟩))
  rcases le_total (v p k) (v p l) with le|le
  · obtain ⟨z,hz,iz,B⟩ := build F ik il le;exact ⟨z,l,hz,F.ll,iz,B⟩
  obtain ⟨z,hz,iz,B⟩ := build F.rev il ik le;exact ⟨z,k,hz,F.lk,iz,B⟩

end Classification
