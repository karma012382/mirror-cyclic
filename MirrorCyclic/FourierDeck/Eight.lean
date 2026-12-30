import MirrorCyclic.FourierDeck.Gate
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2200
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FourierDeck
open Finset IsCyclotomicExtension DeckFiber Witness2880
variable {n : ℕ} [NeZero n]
attribute [local instance 2000] CyclotomicField.algebra

variable {f g : Word n}

theorem fourFailure (od : Odd n) (d : Dir 3 f g) (b : ∀ t, ¬∀ x, f x=g (x+t)) :
    ∃ l : List (ZMod n), l.length≤4 ∧ l.sum=0 ∧ W f l≠W g l ∧ W f l≠0 := by
  have u : ¬Dir 4 f g := fun v => directFour od v b
  unfold Dir at u
  push Not at u
  obtain ⟨l,dl,z,ne⟩ := u
  refine ⟨l,dl,z,ne,fun h => ne (h.trans ?_)⟩
  have v : 0 ∈ l.map (ft f) := by by_contra m;exact List.prod_ne_zero m h
  obtain ⟨x,hx,hz⟩ := List.mem_map.mp v
  have a : ft g x=0 := not_ne_iff.mp (mt (liveEq d x).mpr (not_not.mpr hz))
  exact (List.prod_eq_zero (List.mem_map.mpr ⟨x,hx,a⟩)).symm

theorem Data.blocks8 (d : Data f g) (od : Odd n)
    (u : ∀ l : List (ZMod n), l.length≤8 → l.sum=0 →
      W f l + W (bar f) l = W g l + W (bar g) l) : False := by
  obtain ⟨l,hl,zl,nl,v⟩ := fourFailure od d.dir d.bad
  obtain ⟨r,hr,zr,nr,w⟩ := fourFailure od d.rev d.opp
  have a := (split d (by omega) zl).resolve_left nl
  have b := (split d (by omega) zr).resolve_right nr
  have e := roots (u (l++r) (by simp;omega) (by simp [zl,zr])) (normProd d.dir (l++r))
  have app (k : Word n) : W k (l++r)=W k l*W k r := by simp [W]
  rw [app,app,app,← a,← b] at e
  exact e.elim (fun h => nl (mul_right_cancel₀ w h)) (fun h => nr (mul_left_cancel₀ v h))

omit [NeZero n] in
theorem odd_reconstruct8 (od : Odd n) (hn : 0<n) (X Y : Fin n → Bool)
    (e : ∀ P, List.length P≤8 → Construction.deck hn X P=Construction.deck hn Y P) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_contra bad
  have d := trace_of_words hn X Y (fun p hp => e p (by omega)) bad od
  apply d.blocks8 od
  intro l hl hz
  have px := Construction.readPer hn X
  have py := Construction.readPer hn Y
  have h (P : List (ZMod n)) (hp : P.length=l.length) :=
    congrArg (Nat.cast : ℕ → K n) (e (P.map ZMod.val) (by simpa [hp]))
  simp only [Construction.deck,Construction.D,Nat.cast_add,met_card px,met_card py,
    met_card (Construction.flipP _ _),raw_bar px,raw_bar py] at h
  have t := scanExt (l:=l) h
  rw [scanBoth,scanBoth,scanEq _ hz,scanEq _ hz,scanEq _ hz,scanEq _ hz,← mul_add,← mul_add] at t
  exact mul_left_cancel₀ n0 t

omit [NeZero n] in
theorem odd_pair_card8 (od : Odd n) (hn : 0<n) (X Y : Fin n → Bool)
    (e : Construction.Same7 hn X Y) (bad : ¬Construction.Cong hn X Y) :
    ∃ P, List.length P=8 ∧ Construction.deck hn X P≠Construction.deck hn Y P := by
  by_contra! h
  apply bad
  apply odd_reconstruct8 od
  intro P hp
  by_cases l : P.length=8
  · exact h P l
  exact e P (by omega)

end FourierDeck
