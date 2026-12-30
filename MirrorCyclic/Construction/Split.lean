import MirrorCyclic.Construction.Layer
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

variable {m k g a b : Nat}
variable (B : Block m k)

def shot (m t : Nat) (W : List Tile) := 0::(m*t)::1::(1+m)::W.map (slot m)

theorem shotLen (t : Nat) : (shot m t B.test).length=8 := by
  simp only [shot,List.length_cons,List.length_map,B.size]

theorem tailTags (W : List Tile) (live : ∀ t, t ∈ W → 2≤t.1 ∧ t.1+1<m) :
    lhs (selectT m 0) (W.map (slot m)) = [] ∧ rhs (selectT m 0) (W.map (slot m)) = W := by
  induction W with
  | nil => exact ⟨rfl,rfl⟩
  | cons t W ih =>
    have h := live t (by simp)
    have step : selectT m 0 (slot m t) = .inr t := by
      unfold selectT slot tag
      rw [Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : t.1<m),
        Nat.add_mul_div_left _ _ (by omega : 0<m),Nat.div_eq_of_lt (by omega : t.1<m),Nat.zero_add,
        ite_eq_left (show active m t.1=true from decide_eq_true h)]
    have w := ih (fun x hx => live x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,lhs,rhs,step,w.1,w.2, and_self]

def beam (g a b t : Nat) (u : Bool) (i : Nat) :=
  window (g*a) g i * window (g*a) g (i+t) *
  (window (g*b) g (i+bit u) * window (g*b) g (i+bit u+1))

theorem origin (hm : 4≤m) (g a b t : Nat) (u v : Bool) :
    sectionD B g a b u v 0 (shot m t B.test) =
    tot (g*a*b) (beam g a b t u) * moment k (col B v) B.test := by
  have pm : 0<m := by omega
  have h0 (t : Nat) : selectT m 0 (m*t)=.inl (.inl t) := by
    unfold selectT
    rw [Nat.zero_add,Nat.mul_mod_right,Nat.mul_div_cancel_left _ pm]
    rfl
  have h1 (t : Nat) : selectT m 0 (1+m*t)=.inl (.inr t) := by
    unfold selectT
    rw [Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 1<m),
      Nat.add_mul_div_left _ _ pm,Nat.div_eq_of_lt (by omega : 1<m),Nat.zero_add]
    rfl
  have z := h0 0
  have y := h1 0
  have w := h1 1
  rw [Nat.mul_zero] at z y
  rw [Nat.mul_one] at w
  have p := tailTags B.test B.live
  unfold sectionD shot
  rw [factor]
  simp only [lhs,rhs,z,y,w,h0,p.1,p.2]
  apply congrArg (· * _)
  apply totEq
  intro i _
  simp only [prod,oddCol,look,id,beam,Nat.add_zero,Nat.mul_one,Nat.mul_assoc]

theorem off (hm : 4≤m) (g a b t : Nat) (tb : t%(g*b)=1%(g*b)) (tk : t%k=1%k)
    (u v : Bool) (l : Nat) (hl : l<m) (nz : l≠0) :
    sectionD B g a b u v l (shot m t B.test) = sectionD B g a b u v l (shot m 1 B.test) := by
  have tag' (t : Nat) : selectT m l (m*t)=tag m l t := by
    unfold selectT
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,Nat.add_mul_div_left _ _ (by omega : 0<m),
        Nat.div_eq_of_lt hl,Nat.zero_add]
  apply totEq
  intro i _
  apply totEq
  intro j _
  have eq : look (selectT m l) (oddCol g a b (bit u)) (col B v) i j (m*t) =
      look (selectT m l) (oddCol g a b (bit u)) (col B v) i j (m*1) := by
    unfold look
    rw [tag',tag']
    unfold tag
    by_cases ha : active m l=true
    · simp only [ite_eq_left ha]
      exact extmod (B.per v l) (plusEq tk j)
    · simp only [ite_eq_right ha,ite_eq_right nz]
      exact extmod (wp _ _) (plusEq tb (i+bit u))
  unfold shot
  simp only [prod,eq]

theorem kill (c : Core g a b) (t : Nat) (ht : t%(g*a)=(1+g)%(g*a)) (u : Bool) :
    tot (g*a*b) (beam g a b t u) = 0 := by
  have ha := Nat.mul_le_mul_left g c.ha; have hg := c.hg
  apply zeroSum
  intro i _
  unfold beam
  rw [extmod (wp (g*a) g) (plusEq ht i)]
  unfold window
  by_cases h : i%(g*a)<g
  · rw [←Nat.mod_add_mod i (g*a) (1+g),Nat.mod_eq_of_lt (by omega : i%(g*a)+(1+g)<g*a),
       ite_eq_right (by omega : ¬i%(g*a)+(1+g)<g),Nat.mul_zero,Nat.zero_mul]
  · rw [ite_eq_right h,Nat.zero_mul,Nat.zero_mul]

theorem isolate (c : Core g a b) (ck : Nat.Coprime (g*a*b) k) :
    ∃ t, t%(g*a)=(1+g)%(g*a) ∧ t%(g*b)=1%(g*b) ∧ t%k=1%k := by
  have ha := c.ha
  have ak : Nat.Coprime a k := Nat.Coprime.coprime_dvd_left
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)) ck
  obtain ⟨j,_,hj⟩ := (aff (by omega : 0<a) (c.co.mul_right ak) 0).1 1 (by omega)
  rw [Nat.zero_add] at hj
  refine ⟨1+g*(b*k*j),?_,?_,?_⟩
  · apply plusEq
    rw [Nat.mul_mod_mul_left,hj,Nat.mul_one,Nat.mod_eq_of_lt (by
      have h := Nat.mul_le_mul_left g ha; have := c.hg; omega)]
  · rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_assoc (g*b),Nat.add_mul_mod_self_left]
  · rw [Nat.mul_comm b k,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm g k,
        Nat.mul_assoc k,Nat.mul_assoc k,Nat.add_mul_mod_self_left]

theorem separate (c : Core g a b) (hm : 4≤m) (ck : Nat.Coprime (g*a*b) k)
    (e : ∀ p : List Nat, p.length=8 → D (m*(g*a*b*k)) (signal B g a b false false) p =
       D (m*(g*a*b*k)) (signal B g a b true false) p) : False := by
  obtain ⟨t,ta,tb,tk⟩ := isolate c ck
  let S := fun u s => sec B g a b u (shot m s B.test)
  have eq (s : Nat) : tot m (S false s)=tot m (S true s) := by
    have p := e _ (shotLen B s)
    rw [bridge B c hm ck,bridge B c hm ck] at p
    exact p
  have w (u : Bool) : S u t 0=0 := by
    unfold S sec
    rw [origin B hm,origin B hm,kill c t ta,kill c t ta,Nat.zero_mul,Nat.zero_mul]
  have step (u : Bool) : tot m (S u 1)=tot m (S u t)+S u 1 0 := by
    let f := fun i : Nat => if i=0 then S u 1 0 else 0
    have r : tot m f=S u 1 0 := by
      rw [pickTot (by omega : 0<m) (fun i _ ne => ite_eq_right ne)]
      exact ite_eq_left rfl
    rw [←r,←plusTot]
    apply totEq
    intro i hi
    unfold f
    by_cases z : i=0
    · subst i; rw [w,Nat.zero_add,ite_eq_left rfl]
    rw [ite_eq_right z,Nat.add_zero]
    unfold S sec
    rw [off B hm g a b t tb tk u false i hi z,off B hm g a b t tb tk (!u) true i hi z]
  have h := eq 1
  rw [step,step,eq t] at h
  have z := Nat.add_left_cancel h
  unfold S sec at z
  simp only [origin B hm,Bool.not_true,Bool.not_false] at z
  have f0 : tot (g*a*b) (beam g a b 1 false)=g-1 := fourCount c 0 (by decide)
  have f1 : tot (g*a*b) (beam g a b 1 true)=g-2 := fourCount c 1 (by decide)
  have hg := c.hg
  rw [f0,f1,show g-1=g-2+1 by omega,Nat.succ_mul,Nat.succ_mul] at z
  apply B.high
  change moment k (col B false) B.test=moment k (col B true) B.test
  omega

include B in
theorem combine (c : Core g a b) (hm : 4≤m) (ck : Nat.Coprime (g*a*b) k) :
    Mirror7 (m*(g*a*b*k)) :=
  finish (Nat.mul_pos (by omega) (Nat.mul_pos c.pos B.pos))
    (signalPer B g a b false false) (signalPer B g a b true false)
    (signalBin B _ _ _ _ _) (signalBin B _ _ _ _ _) (short B c hm ck) (separate B c hm ck)

end Construction
