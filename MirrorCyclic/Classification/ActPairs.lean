import MirrorCyclic.Classification.ActSplit
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}


variable {a M : ℕ} {A B k : ZMod n}
theorem actConflict (bf : Binary f) (da : A*a=0) (db : B*b=0) (co : a.Coprime b)
    (ap : 0<a) (d : SplitAt f p A B) (sep : ∀ k, Live f k → 0<v p k → v q k=0)
    (u : Act (row f a A) p x) (w : Act (row f a A) q x) : False := by
  let U := row f a A
  obtain ⟨S,hs,ls⟩ := u;obtain ⟨T,ht,lt⟩ := w
  have R : U x+U (x+S+T)=U (x+S)+U (x+T) := by
    apply rectangle
    intro k lk
    exact or_iff_not_imp_left.mpr fun s =>
      by_contra fun t => (ht k t).ne' (sep k (rowKill lk da).1 (hs k s))
  obtain ⟨L,V⟩ := splitFull bf da db co ap d hs ls
  have lo := rowBound bf a A (x+S+T)
  change U x=a*f x at L
  change U (x+S)=a*f (x+S) at V
  change U x ≠ U (x+S) at ls
  change U x ≠ U (x+T) at lt
  have hi := rowBound bf a A (x+T)
  change U (x+S+T)≤a at lo
  change U (x+T)≤a at hi
  rcases bf x with e|e <;> rcases bf (x+S) with g|g <;> simp [e,g] at L V <;> omega

theorem twoActs (eq : n=2^2*M) (od : Odd M) (pp : p.Prime)
    (lk : Live f k) (ip : 0<v p k)
    (cut : (∀ u, Live f u → 0<v p u → 0<v 2 u) ∨ (∀ u, Live f u → 0<v p u → v 2 u≤1)) :
    ∃ x y, Act f p x ∧ Act f p y ∧ x.val%4≠y.val%4 := by
  obtain ⟨T,_,_,_,test,x,l⟩ := stepAxis pp lk ip
  obtain ⟨y,h,e⟩ := fourStep eq od l (by simpa only [Ne,test,not_le] using cut)
  have a : Along p T := fun k ne => lt_of_not_ge (mt (test _).mpr ne)
  exact ⟨x,y,⟨T,a,l⟩,⟨T,a,h⟩,e⟩

theorem threeActs {r s : ℕ} (pp : p.Prime) (qq : q.Prime)
    (sp : n.factorization p≤1) (sq : n.factorization q≤1) (co : r.Coprime s)
    (A B : Word n)
    (ca : ∀ k, Live A k → 0<v p k → O k ∣ (4*r)*p)
    (cb : ∀ k, Live B k → 0<v p k → O k ∣ (4*s)*p)
    (qa : ∀ k, Live A k → 0<v q k → O k ∣ (4*1)*q)
    (qb : ∀ k, Live B k → 0<v q k → O k ∣ (4*1)*q)
    (pa : ∃ x y, Act A p x ∧ Act A p y ∧ x.val%4≠y.val%4)
    (pb : ∃ x y, Act B p x ∧ Act B p y ∧ x.val%4≠y.val%4)
    (joint : ∃ z, Act A q z ∧ Act B q z)
    (ab : ∀ x, Act A p x → Act B p x → False)
    (aq : ∀ x, Act A p x → Act A q x → False)
    (bq : ∀ x, Act B p x → Act B q x → False) : False := by
  obtain ⟨x,y,lx,ly,ne⟩ := pa
  obtain ⟨u,v,lu,lv,d⟩ := pb
  obtain ⟨z,la,lb⟩ := joint
  have diff {x y : ZMod n} (l : Act A p x) (w : Act B p y) : x.val%4≠y.val%4 := by
    intro e;obtain ⟨k,i,j⟩ := actMeet pp pp sp sp l w ca cb co e;exact ab k i j
  have da {x : ZMod n} (l : Act A p x) : x.val%4≠z.val%4 := by
    intro e;obtain ⟨k,i,j⟩ := actMeet pp qq sp sq l la ca qa (by simp) e;exact aq k i j
  have db {x : ZMod n} (l : Act B p x) : x.val%4≠z.val%4 := by
    intro e;obtain ⟨k,i,j⟩ := actMeet pp qq sp sq l lb cb qb (by simp) e;exact bq k i j
  have := diff lx lu;have := diff lx lv;have := diff ly lu;have := diff ly lv
  have := da lx;have := da ly;have := db lu;have := db lv
  omega

end Classification
