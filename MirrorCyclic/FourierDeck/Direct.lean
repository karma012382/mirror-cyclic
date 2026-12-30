import MirrorCyclic.FourierDeck.Odd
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

theorem traceNorm (h : Trace f g) (x : ZMod n) :
    ft f x * ft f (-x)=ft g x * ft g (-x) := by
  have w (u : Word n) : W (bar u) [x,-x]=W u [x,-x] := by
    simp only [W,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,reflect,neg_neg]
    rw [mul_mul_mul_comm,← Eadd,neg_add_cancel,E0,mul_one,mul_comm]
  have e := h [x,-x] (by simp) (by simp)
  rw [w,w,← two_mul,← two_mul] at e
  simpa [W] using mul_left_cancel₀ (by norm_num : (2 : K n)≠0) e

theorem Trace.splitList (h : Trace f g) {l : List (ZMod n)} (hl : l.length ≤ 7) (hz : l.sum=0) :
    W f l=W g l ∨ W f l=W (bar g) l := by
  apply roots (h _ hl hz)
  clear hl hz
  induction l with
  | nil => simp [W]
  | cons k l ih =>
    rw [Wcons,Wcons,Wcons,Wcons,reflect,reflect,mul_mul_mul_comm,← mul_assoc (ft f k) (ft f (-k)),
      traceNorm h,ih,mul_assoc (ft g k) (ft g (-k)),mul_mul_mul_comm]

theorem directFour (od : Odd n) (d : Dir 4 f g) (bad : ∀ t, ¬∀ x, f x=g (x+t)) : False := by
  have e : Dir 3 f g := fun _ h => d _ (by omega)
  obtain ⟨t,ch⟩ := charts od e
  obtain ⟨p,i,_,_,a,b,v⟩ := pureGap ch e bad
  obtain ⟨z,_,_,_,⟨l,hl,dl,el,rfl⟩,⟨r,hr,dr,er,rfl⟩,ne⟩ := v.two od ch
  let neg := fun x : ZMod n => -x
  have q : ok f (l++r.map neg) := by
    intro x hx
    rcases List.mem_append.mp hx with k|k
    · exact hl _ k
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp k
    exact negLive (hr y hy)
  have z' (u : List (ZMod n)) : (u.map neg).sum = -u.sum := by
    induction u with
    | nil => simp
    | cons x l ih => simp [neg] at ih ⊢; rw [ih]; abel
  have w (u : List (ZMod n)) (hu : ok f u) : wt t (u.map neg)= -wt t u := by
    induction u with
    | nil => simp [wt]
    | cons x l ih =>
      have m := ih (fun i hi => hu i (List.mem_cons_of_mem _ hi))
      simp only [wt,List.map_cons,List.sum_cons] at m ⊢
      rw [show neg x= -x by rfl,ch.neg (hu _ (by simp)),m]; abel
  have m := ch.fix q (d _ (by simp;omega) (by rw [List.sum_append,z',el,er,add_neg_cancel]))
  rw [show wt t (l++r.map neg)=wt t l+wt t (r.map neg) by simp [wt],w r hr,← sub_eq_add_neg,sub_eq_zero] at m
  exact ne m

theorem Trace.force (od : Odd n) (h : Trace f g) (bad : ∀ t, ¬∀ x, f x=bar g (x+t)) : Dir 3 f g := by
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
  apply directFour (g:=bar g) od _ bad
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
theorem directData (od : Odd n) (h : Trace f g) (bad : ∀ t, ¬∀ x, f x=g (x+t))
    (opp : ∀ t, ¬∀ x, f x=bar g (x+t)) : Data f g := by
  have k : Trace f (bar g) := fun l len z => by rw [barBar,add_comm (W (bar g) l)]; exact h l len z
  exact ⟨h.force od opp,k.force od (by rw [barBar];exact bad),h,bad,opp⟩


theorem trace_of_words (hn : 0<n) (X Y : Fin n → Bool) (e : Construction.Same7 hn X Y)
    (bad : ¬Construction.Cong hn X Y) (od : Odd n) :
    Data (raw (n:=n) (Construction.read hn X)) (raw (n:=n) (Construction.read hn Y)) := by
  have px := Construction.readPer hn X
  have py := Construction.readPer hn Y
  apply directData od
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

omit [NeZero n] in
theorem odd_complete (od : Odd n) : PosOdd n ↔ Mirror7Collision n := by
  have : NeZero n := ⟨by have := Nat.odd_iff.mp od; omega⟩
  constructor
  · intro h
    obtain ⟨hn,X,Y,e,_,v⟩ := suff h
    exact ⟨hn,X,Y,e,v⟩
  rintro ⟨hn,X,Y,e,v⟩
  exact (trace_of_words hn X Y e v od).positive od (readBin hn X)

omit [NeZero n] in
theorem odd_complete8 (od : Odd n) : PosOdd n ↔ Construction.Mirror7 n := by
  have : NeZero n := ⟨by have := Nat.odd_iff.mp od; omega⟩
  refine ⟨suff,?_⟩
  rintro ⟨hn,X,Y,e,_,v⟩
  exact (odd_complete od).mpr ⟨hn,X,Y,e,v⟩

end FourierDeck
