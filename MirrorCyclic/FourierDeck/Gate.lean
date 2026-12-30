import MirrorCyclic.FourierDeck.Result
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

theorem scanFull (f : Word n) (l : List (ZMod n)) :
    scan l (card f) = W f l * (if l.sum=0 then (n:K n) else 0) := by
  unfold card
  rw [scanSum (F:=fun i P => (P.map fun x => (f (i+x) : K n)).prod)]
  simp only [scanRow,← mul_sum]
  simp_rw [mul_neg,← neg_mul,mul_comm (-l.sum)]
  rw [orth]
  simp only [neg_eq_zero]

theorem scanInject (P : List (ZMod n)) (F G : List (ZMod n) → K n)
    (h : ∀ l, l.length=P.length → scan l F=scan l G) : F P=G P := by
  induction P generalizing F G with
  | nil => exact h [] rfl
  | cons a p ih =>
    apply ih (fun q => F (a::q)) (fun q => G (a::q))
    intro l hl
    have v (H : List (ZMod n) → K n) : (∑ k, scan (k::l) H * E (k* -a)) =
        n * scan l (fun q => H (a::q)) := by
      simp only [scanCons,sum_mul]
      rw [sum_comm]
      simp_rw [mul_right_comm (E _) (scan l _) (E _),← Eadd,← mul_add,← sum_mul,orth]
      simp [← sub_eq_add_neg,sub_eq_zero]
    apply mul_left_cancel₀ n0
    rw [← v,← v]
    exact sum_congr rfl fun k _ => by rw [h _ (by simp [hl])]

theorem Dir.cards (u : Dir 3 f g) (P : List (ZMod n)) (hp : P.length≤3) :
    card f P=card g P := by
  apply scanInject
  intro l e
  rw [scanFull,scanFull]
  split
  next h => rw [u l (by omega) h]
  simp

theorem allMet {F : ℕ → ℕ} (h : Construction.Per n F) (P : List ℕ) :
    (Construction.met n F P : K n) = card (raw F) (P.map Nat.cast) := by
  unfold Construction.met moment card
  rw [range_mod,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  induction P with
  | nil => simp [DeckFiber.prod]
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,DeckFiber.prod,Nat.cast_mul,ih]
    rw [← raw_nat h (i.val+a),Nat.cast_add,ZMod.natCast_zmod_val]

omit [NeZero n] in
theorem oddGate (od : Odd n) : Construction.Gate7to3 n := by
  intro hn X Y e bad P hp
  have : NeZero n := ⟨hn.ne'⟩
  have d := trace_of_words hn X Y e bad od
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


theorem separate_of_gate (gate : Construction.Gate7to3 n) (od : Odd n) (hn : 0<n) (X Y : Fin n → Bool)
    (e : Construction.Same7 hn X Y) (bad : ¬Construction.Cong hn X Y) (small : ¬Construction.Seven n) : Construction.Separate hn X := by
  let f : Word n := raw (Construction.read hn X)
  obtain ⟨t,s,H,_,_,⟨p,i,pp,hi,a,b,v⟩,q,j,qq,hj,c,d,w⟩ := (extract gate hn X Y e bad).both od
  have co (x y : ZMod n) (hx : Active f (p^i) x) (hy : Active f (q^j) y) : Nat.Coprime (O x) (O y) := by
    obtain ⟨_,kx⟩ := v.replace hx
    obtain ⟨_,ky⟩ := w.replace hy
    exact Classical.byContradiction fun u => small (seventh (H.orders pp qq hi hj kx ky) u)
  obtain ⟨z,A,B,cx,cy,r⟩ := meeting pp qq hi hj v.left w.left (fun _ k => H.apart v w k.1 k.2) co
  let I : Bool → Bool → ZMod n := fun u y => if u then (if y then z+A+B else z+A) else (if y then z+B else z)
  have eq (x : ZMod n) : bit (X ⟨x.val,x.val_lt⟩) = f x := by
    simp only [f,raw,Construction.read,Nat.mod_eq_of_lt x.val_lt]
    cases X ⟨x.val,x.val_lt⟩ <;> rfl
  refine ⟨Unit,Unit,Bool,Bool,fun _ u => f (if u then z+A else z),fun _ y => f (if y then z+B else z),
    fun _ _ => f z,fun _ _ u y => ⟨(I u y).val,(I u y).val_lt⟩,?_,⟨(),fun h => cx (h false true)⟩,
    ⟨(),fun h => cy (h false true)⟩⟩
  intro _ _ u y
  rw [eq]
  change f z+f (z+A+B)=f (z+A)+f (z+B) at r
  cases u <;> cases y <;> simp [I] <;> omega

theorem layers_of_gate (gate : Construction.Gate7to3 n) (od : Odd n) (hn : 0<n) (X Y : Fin n → Bool)
    (e : Construction.Same7 hn X Y) (bad : ¬Construction.Cong hn X Y) (neg : ¬PosOdd n) :
    ∃ p, (p=3 ∨ p=5) ∧ Construction.Layers p := by
  let f : Word n := raw (Construction.read hn X)
  have bin := readBin hn X
  have D := extract gate hn X Y e bad
  have core {t s : Slope n} {a b c d : ZMod n} {p q : ℕ}
      (H : Both f t s) (pp : p.Prime) (qq : q.Prime)
      (v : Gap f t (p^2) a b) (w : Gap f s q c d) (ch : Chart f (bar f) (Plus t s)) : Construction.Layers p := by
    obtain ⟨_,_,_,_,r⟩ := fourRows H neg pp qq v w
    exact r.layers bin (show Reflection f (Plus t s) p (Plus t s a) from
      ⟨od,pp,ch,barDir D,align H neg bin pp qq v w⟩)
  obtain ⟨t,s,H,ht,hs,⟨p,i,pp,hi,a,b,v⟩,q,j,qq,hj,c,d,w⟩ := D.both od
  have ch := mirrorChart D ht hs
  rcases H.height neg bin pp qq hi hj v w with ⟨rfl,rfl,lo⟩|⟨rfl,rfl,lo⟩
  · rw [pow_one] at w
    exact ⟨p,lo,core H pp qq v w ch⟩
  rw [pow_one] at v
  rw [show Plus t s=Plus s t from funext fun _ => Nat.add_comm ..] at ch
  exact ⟨q,lo,core H.rev qq pp w v ch⟩

end FourierDeck
