import MirrorCyclic.Classification.Flat
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {k l w u : ZMod n} {r : ℕ}
theorem flatCap (H : High f j) (d : Fail f h 2 j y) (bf : Binary f) (bg : Binary g)
    (P : Flat f g (2^b)) (Q : Pass f g 1) (bad : Bad f g y) (bj : b<j)
    (cap : ∀ k, Live f k → v 2 k≤b+3) : False := by
  obtain ⟨u,w,_,_,lu,lw,_,_,eq,_⟩ := d.bad.witness
  have hi := H.pair u w lu lw (by rw [eq];exact d.ax) (by rw [eq];exact d.level)
  obtain ⟨r,⟨k,hk,kr⟩,up⟩ := peaksOf lu 2
  have jr := hi.trans_le (up _ lu)
  let m := 2^b
  have keep (x : ZMod n) : axis 2 (dropF m x) ↔ axis 2 x := by
    unfold axis m
    exact ⟨fun a q pr ne => by rw [← dropPow (i:=b) Nat.prime_two q ne];exact a _ pr ne,
      fun a q pr ne => by rw [dropPow Nat.prime_two q ne,a q pr ne]⟩
  have bk : O (dropF m k)=2^(r-b) := pureOrd Nat.prime_two ((keep k).mpr (H.ax k hk (by omega)))
    (by unfold m;rw [dropSelf Nat.prime_two,kr])
  obtain ⟨z,l⟩ := occurs m hk
  have top (t : ZMod n) (lt : Live (slice f m z) t) : v 2 t ≤ r-b := by
    obtain ⟨c,hc,rfl⟩ := preimage lt
    change v 2 (dropF (2^b) c) ≤ _
    rw [dropSelf Nat.prime_two];exact Nat.sub_le_sub_right (up c hc) _
  have miss (t : ZMod n) (lt : Live (slice f m z) t) : O t ≠ 2^(j-b) := by
    obtain ⟨c,hc,rfl⟩ := preimage lt
    intro o
    obtain ⟨ac,le⟩ := (va Nat.prime_two).mp (dvd_of_eq o)
    have ge := (vd Nat.prime_two).mp (dvd_of_eq o.symm)
    change v 2 (dropF (2^b) c) ≤ _ at le
    change _ ≤ v 2 (dropF (2^b) c) at ge
    rw [dropSelf Nat.prime_two] at le ge
    exact H.miss c hc (by omega) ((keep c).mp ac)
  have ax (t : ZMod n) (lt : Live (slice f m z) t) (jt : j-b<v 2 t) : axis 2 t := by
    obtain ⟨c,hc,rfl⟩ := preimage lt
    change j-b<v 2 (dropF (2^b) c) at jt
    rw [dropSelf Nat.prime_two] at jt
    exact (keep c).mpr (H.ax c hc (by omega))
  obtain ⟨t,vf⟩ := shortFit (fun _ => bf _) (fun _ => bg _) (P.sliceNorm z)
    top miss ax (by omega) (by omega) (by have := cap k hk;omega) bk
  have rk := P.fromSlice hk l vf
  have r0 : ratio f g k=E (dropF 1 k*((m:ZMod n)*t)) := by rw [rk,dropOne];unfold dropF;congr 1;ring
  have k0 : O (dropF 1 k)=2^r := by rw [dropOne];exact pureOrd Nat.prime_two (H.ax _ hk (by omega)) kr
  have all (c : ZMod n) (hc : Live f c) (l : j<v 2 c) :
      ratio f g c=E (dropF m c*t) := by
    rw [Q.matchTop hk hc k0 (by rw [dropOne];exact (va Nat.prime_two).mpr ⟨H.ax _ hc l,up _ hc⟩) r0,dropOne]
    unfold dropF;congr 1;ring
  have each (c r : ZMod n) (hc : Live f c) (hr : Live f r) (eq : c+r=y) :
      ratio f g c*ratio f g r=E (dropF m y*t) := by
    rw [all c hc (H.pair c r hc hr (by rw [eq];exact d.ax) (by rw [eq];exact d.level)),
      all r hr (H.pair r c hr hc (by rw [add_comm,eq];exact d.ax) (by rw [add_comm,eq];exact d.level)),
      ← Eadd,← add_mul,← dropAdd,eq]
  exact bad fun c r u w hc hr hu hw l m => (each c r hc hr l).trans (each u w hu hw m).symm


theorem slotBound (H : High f j) (d : Fail f h 2 j y) (bf : Binary f) (bh : Binary h)
    (P : Pass f h 1) (cap : n.factorization 2≤5) : j≤2 := by
  by_contra! gt
  obtain ⟨u,w,_,_,lu,lw,_,_,eq,_⟩ := d.bad.witness
  have hi := H.pair u w lu lw (by rw [eq];exact d.ax) (by rw [eq];exact d.level)
  obtain ⟨s,Q,F⟩ := flatExists d P ⟨u,lu,hi⟩
  exact flatCap H d bf (fun _ => bh _) F Q (d.bad.slideBad s) (by omega)
    fun w _ => (vbound w 2).trans (by omega)

theorem passOne (e : Exchange f g h) (a : Fail f g p 1 x) : Pass f h 1 := by
  obtain ⟨s,P⟩ := lowPass e a
  rw [Nat.sub_self,pow_zero] at P
  have u := P.shifted (-s)
  have t : slide (slide h s) ((↑(1:ℕ):ZMod n)* -s)=h := by funext x;simp [slide]
  rwa [t] at u

theorem noThree (bf : Binary f) (pp : p.Prime) (qq : q.Prime) (rr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (hitA : ∃ k, Live f k ∧ i<v p k) (hitB : ∃ k, Live f k ∧ j<v q k)
    (hitC : ∃ k, Live f k ∧ b<v r k)
    (sep : ∀ k, Live f k →
      ((i<v p k → v q k≤j ∧ v r k≤b) ∧ (j<v q k → v r k≤b) ∧
      (v p k≤ i → v q k≤j → v r k≤b → O k ∣ 2))) : False := by
  obtain ⟨u,lu,iu⟩ := hitA
  obtain ⟨w,lw,jw⟩ := hitB
  obtain ⟨k,lk,bk⟩ := hitC
  obtain ⟨A,a,aa,da,ta,x,la⟩ := stepAxis pp lu iu
  obtain ⟨B,b',bb,db,tb,y,lb⟩ := stepAxis qq lw jw
  obtain ⟨C,c,_,dc,tc,z,lc⟩ := stepAxis rr lk bk
  apply twoSlots bf (A:=A) (B:=B) (C:=C) _ _ _ la lb lc aa bb
    (Nat.coprime_pow_primes _ _ pp qq pq) (Nat.coprime_pow_primes _ _ pp rr pr)
    (Nat.coprime_pow_primes _ _ qq rr qr) da db dc
  · exact fun t l x y z => (sep _ l).2.2 ((ta _).mp x) ((tb _).mp y) ((tc _).mp z)
  · intro t l;rw [ta,tb];have := (sep t l).1;omega
  · intro t l;rw [ta,tc];have := (sep t l).1;omega
  intro t l;rw [tb,tc];have := (sep t l).2.1;omega

end Classification
