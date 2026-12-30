import MirrorCyclic.Classification.Prime
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

-- Adaptation of FourierDeck.Direct, FourierDeck.Eight and FourierDeck.Gate using the binary prime test.
theorem force3 (bf : Binary f) (bg : Binary g) (h : Trace f g) (bad : ∀ t, ¬∀ x, f x=bar g (x+t)) : Dir 3 f g := by
  intro l dl zl
  by_contra ne
  have u := (h.splitList (by omega) zl).resolve_left ne
  have nz : W f l ≠ 0 := by
    intro z
    apply ne
    by_cases b : W g l=0
    · exact z.trans b.symm
    apply False.elim
    have v : 0 ∈ l.map (ft f) := by by_contra m; exact List.prod_ne_zero m z
    obtain ⟨x,hx,r⟩ := List.mem_map.mp v
    have a : Live g x := fun e => b (List.prod_eq_zero (List.mem_map.mpr ⟨x,hx,e⟩))
    have d := traceNorm h x
    rw [r,zero_mul] at d
    exact mul_ne_zero a (negLive a) d.symm
  apply (not_exists.mpr bad) (directed4 bf (barBin bg) ?_)
  intro r dr zr
  have eq := h.splitList (l:=l++r) (by simp; omega) (by simp [zl,zr])
  have app (u : Word n) : W u (l++r)=W u l*W u r := by simp [W]
  rw [app,app,app] at eq
  rcases h.splitList (by omega) zr with a|a
  · rcases eq with b|b
    · rw [← a] at b
      by_cases z : W f r=0
      · have m := h r (by omega) zr
        rw [← a] at m
        have vv : 0 ∈ r.map (ft f) := by by_contra k; exact List.prod_ne_zero k z
        obtain ⟨x,hx,v⟩ := List.mem_map.mp vv
        have t : ft f (-x)=0 := by
          by_contra k
          have q := negLive (f:=f) (x:=-x) k
          rw [neg_neg] at q
          exact q v
        have w : W (bar f) r=0 := List.prod_eq_zero (List.mem_map.mpr ⟨x,hx,by rw [reflect,t,zero_mul]⟩)
        exact z.trans (w.symm.trans (add_left_cancel m))
      exact False.elim (ne (mul_right_cancel₀ z b))
    rw [← u] at b
    exact mul_left_cancel₀ nz b
  exact a

theorem barBar (g : Word n) : bar (bar g)=g := by funext i; simp [bar]
theorem dataOf (bf : Binary f) (bg : Binary g) (h : Trace f g) (bad : ∀ t, ¬∀ x, f x=g (x+t))
    (opp : ∀ t, ¬∀ x, f x=bar g (x+t)) : Data f g := by
  have k : Trace f (bar g) := fun l len z => by rw [barBar,add_comm (W (bar g) l)]; exact h l len z
  exact ⟨force3 bf bg h opp,force3 bf (barBin bg) k (by rw [barBar];exact bad),h,bad,opp⟩


theorem fromWords (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y)
    (bad : ¬Construction.Cong hn X Y) :
    Data (raw (n:=n) (Construction.read hn X)) (raw (n:=n) (Construction.read hn Y)) := by
  have px := Construction.readPer hn X
  have py := Construction.readPer hn Y
  apply dataOf (readBin hn X) (readBin hn Y)
  · intro l hl hz
    have h (P : List (ZMod n)) (hp : P.length=l.length) :=
      congrArg (Nat.cast : ℕ → K n) (e (P.map ZMod.val) (by simpa [hp]))
    simp only [Construction.deck,Construction.D,Nat.cast_add,met_card px,met_card py,
      met_card (Construction.flipP _ _),raw_bar px,raw_bar py] at h
    have v := scanExt (l:=l) h
    rw [scanBoth,scanBoth,scanEq _ hz,scanEq _ hz,scanEq _ hz,scanEq _ hz,← mul_add,← mul_add] at v
    exact mul_left_cancel₀ n0 v
  · intro t h
    apply bad
    refine ⟨t.val,.inl fun i => ?_⟩
    rw [← raw_nat px i,← raw_nat py (i+t.val),Nat.cast_add,ZMod.natCast_zmod_val,h]
  · intro t h
    apply bad
    refine ⟨t.val,.inr fun i => ?_⟩
    rw [← raw_nat px i,← raw_nat (Construction.flipP _ _) (i+t.val),Nat.cast_add,ZMod.natCast_zmod_val,raw_bar py,h]

theorem fourFailure (bf : Binary f) (bg : Binary g) (d : Dir 3 f g) (b : ∀ t, ¬∀ x, f x=g (x+t)) :
    ∃ l : List (ZMod n), l.length≤4 ∧ l.sum=0 ∧ W f l≠W g l ∧ W f l≠0 := by
  have u : ¬Dir 4 f g := fun v => (not_exists.mpr b) (directed4 bf bg v)
  unfold Dir at u
  push Not at u
  obtain ⟨l,dl,z,ne⟩ := u
  refine ⟨l,dl,z,ne,fun h => ne (h.trans ?_)⟩
  have v : 0 ∈ l.map (ft f) := by by_contra m;exact List.prod_ne_zero m h
  obtain ⟨x,hx,hz⟩ := List.mem_map.mp v
  have a : ft g x=0 := not_ne_iff.mp (mt (liveEq d x).mpr (not_not.mpr hz))
  exact (List.prod_eq_zero (List.mem_map.mpr ⟨x,hx,a⟩)).symm

theorem blocks8 (d : Data f g) (bf : Binary f) (bg : Binary g)
    (u : ∀ l : List (ZMod n), l.length≤8 → l.sum=0 →
      W f l + W (bar f) l = W g l + W (bar g) l) : False := by
  obtain ⟨l,hl,zl,nl,v⟩ := fourFailure bf bg d.dir d.bad
  obtain ⟨r,hr,zr,nr,w⟩ := fourFailure bf (barBin bg) d.rev d.opp
  have a := (split d (by omega) zl).resolve_left nl
  have b := (split d (by omega) zr).resolve_right nr
  have e := roots (u (l++r) (by simp;omega) (by simp [zl,zr])) (normProd d.dir (l++r))
  have app (k : Word n) : W k (l++r)=W k l*W k r := by simp [W]
  rw [app,app,app,← a,← b] at e
  exact e.elim (fun h => nl (mul_right_cancel₀ w h)) (fun h => nr (mul_left_cancel₀ v h))

omit [NeZero n] in
theorem reconstruct8 (hn : 0<n) (X Y : Fin n → Bool)
    (e : ∀ P, List.length P≤8 → Construction.deck hn X P=Construction.deck hn Y P) : Construction.Cong hn X Y := by
  have : NeZero n := ⟨hn.ne'⟩
  by_contra bad
  have d := fromWords hn X Y (fun p hp => e p (by omega)) bad
  apply blocks8 d (readBin hn X) (readBin hn Y)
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
theorem pair8 (hn : 0<n) (X Y : Fin n → Bool)
    (e : Construction.Same7 hn X Y) (bad : ¬Construction.Cong hn X Y) :
    ∃ P, List.length P=8 ∧ Construction.deck hn X P≠Construction.deck hn Y P := by
  by_contra! h
  apply bad
  apply reconstruct8
  intro P hp
  by_cases l : P.length=8
  · exact h P l
  exact e P (by omega)

omit [NeZero n] in
theorem gate : Construction.Gate7to3 n := by
  intro hn X Y e bad P hp
  have : NeZero n := ⟨hn.ne'⟩
  have d := fromWords hn X Y e bad
  have l : (P.map (Nat.cast : ℕ → ZMod n)).length≤3 := by simpa
  have a := (barDir d).cards _ l
  have b := d.dir.cards _ l
  have c := d.rev.cards _ l
  have px := Construction.readPer hn X
  have py := Construction.readPer hn Y
  refine ⟨?_,?_,?_⟩ <;> apply Nat.cast_injective (R:=K n) <;>
    simp only [allMet px,allMet py,allMet (Construction.flipP _ _),raw_bar px,raw_bar py]
  · exact a
  · exact a.symm.trans b
  exact b.symm.trans c



end Classification
