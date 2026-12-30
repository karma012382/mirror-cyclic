import MirrorCyclic.Classification.QuadPair
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {r M : ℕ} {s k l w u c : ZMod n}
theorem highGap (d : Fail f h 2 j y)
    (bf : Binary f) (bh : Binary h) (cap : n.factorization 2≤3)
    (od : Odd m) (u : Pass f (slide h s) m)
    (gap : ∀ c, Live f c → v 2 c≠j)
    (pair : ∀ {k l}, Live f k → Live f l → k+l=y → j<v 2 k)
    (le : ∀ k, Live f k → j<v 2 k → axis 2 (dropF m k)) : False := by
  obtain ⟨w,vv,_,_,lw,lv,_,_,eq,_⟩ := d.bad.witness
  have vw := pair lw lv eq
  have upper {k : ZMod n} (lk : Live f k) (hi : j<v 2 k) : axis 2 (dropF m k) := le k lk hi
  obtain ⟨r,⟨k,hk,kr⟩,up⟩ := peaksOf lw 2
  have jr := vw.trans_le (up _ lw)
  have bk : O (dropF m k)=2^r := pureOrd Nat.prime_two (upper hk (by omega)) ((dropDy od _).trans kr)
  obtain ⟨zz,l⟩ := occurs m hk
  have hi : ∀ t, Live (slice f m zz) t → v 2 t≤r := by
    intro t h
    obtain ⟨c,hc,rfl⟩ := preimage h
    exact (dropDy od c).le.trans (up c hc)
  have miss : ∀ t, Live (slice f m zz) t → O t≠2^j := by
    intro t h
    obtain ⟨c,hc,rfl⟩ := preimage h
    intro o
    change O (dropF m c)=_ at o
    have t : v 2 c=j := by rw [← dropDy od c];exact (((va Nat.prime_two).mp (dvd_of_eq o)).2).antisymm ((vd Nat.prime_two).mp (dvd_of_eq o.symm))
    exact gap c hc t
  have ax : ∀ t, Live (slice f m zz) t → j<v 2 t → axis 2 t := by
    intro t h
    obtain ⟨c,hc,rfl⟩ := preimage h
    exact fun t => upper hc (t.trans_le (dropDy od c).le)
  obtain ⟨t,vf⟩ := shortFit (fun _ => bf _) (fun _ => bh _) (u.sliceNorm zz)
    hi miss ax d.pos jr (kr.ge.trans ((vbound _ _).trans cap)) bk
  have rk := u.fromSlice hk l vf
  have all (c : ZMod n) (hc : Live f c) (l : j<v 2 c) :
      ratio f (slide h s) c=E (dropF m c*t) :=
    u.matchTop hk hc bk ((va Nat.prime_two).mpr ⟨upper hc l,(dropDy od _).le.trans (up _ hc)⟩) rk
  have each (c r : ZMod n) (hc : Live f c) (hr : Live f r) (eq : c+r=y) :
      ratio f (slide h s) c*ratio f (slide h s) r=E (dropF m y*t) := by
    rw [all c hc (pair hc hr eq),all r hr (pair hr hc ((add_comm ..).trans eq)),
      ← Eadd,← add_mul,← dropAdd,eq]
  apply d.bad.slideBad s
  exact fun c r u w hc hr hu hw l m => (each c r hc hr l).trans (each u w hu hw m).symm




def Covers (k l z : ZMod n) :=
  ∃ a b, (O a=O k ∨ O a=O l) ∧ (O b=O k ∨ O b=O l) ∧ a+b=z

theorem oddUnion (e : Exchange f g h) (a : Fail f g p 1 x)
    (lk : Live f k) (ik : v p k=1) (ll : Live f l) (k2 : v 2 k=0) (l2 : v 2 l=0)
    (cover : ∀ z : ZMod n, v 2 z=0 → Covers k l z) :
    ∃ t, Pass f (slide h t) (O k*O l) := by
  obtain ⟨v,P⟩ := oddDrop e a lk ik.ge k2
  have od := (oddV k).mpr k2
  have ol := (dropDy od l).trans l2
  obtain ⟨s,H⟩ := P.oddChart ll ol
  have active {w : ZMod n} (hw : O w=O k ∨ O w=O l) :
      Live f w ∧ ratio f (slide h v) w=E (dropF (O k) w*s) := by
    have lw := hw.elim (fun h => shell lk h.symm) (fun h => shell ll h.symm)
    refine ⟨lw,P.oddMatch ll lw ol ?_ H⟩
    rcases hw with u|u
    · rw [drop0.mpr (dvd_of_eq u)];simp [O]
    exact dropDiv _ (dvd_of_eq u)
  refine ⟨(O k:ZMod n)*s+v,?_⟩
  rw [show slide h ((O k:ZMod n)*s+v)=slide (slide h v) ((O k:ZMod n)*s) by funext u;simp [slide,add_assoc]]
  apply descendPass P.norm
  intro z u dz rep
  have odd : Classification.v 2 z=0 := by
    have hh : Odd (O k*O l) := od.mul ((oddV l).mpr l2)
    rw [Nat.odd_iff] at hh
    have n2 : ¬2 ∣ O z := fun d => by have := d.trans dz;omega
    exact Nat.factorization_eq_zero_of_not_dvd n2
  obtain ⟨c,w,hc,hw,eq⟩ := cover z odd
  have x2 := vord.mp (axisDiv a.ax (a.level.trans ik.symm).le) 2 Nat.prime_two
  have vx : Classification.v 2 (x-z)=0 := by have := vsub 2 x z;omega
  obtain ⟨r,b,hr,hb,sum⟩ := cover (x-z) vx
  have reach : Reach f 2 (x-z) := by rw [← sum];exact (oneR (active hr).1).add (oneR (active hb).1)
  apply packetUnique (e.secondShift v) a.bad reach rep
  refine ⟨[c,w],by simp [ok];exact ⟨(active hc).1,(active hw).1⟩,by simp,by simp [eq],?_⟩
  simp only [muls,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,(active hc).2,(active hw).2]
  rw [← Eadd,← add_mul,← dropAdd,eq];congr 1;unfold dropF;ring

end Classification
