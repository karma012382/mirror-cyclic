import MirrorCyclic.Classification.OddAxes
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {a c d s : ZMod n}
def dropF (m : ℕ) (x : ZMod n) := (m:ZMod n)*x
@[simp] theorem dropAdd (m : ℕ) (x y : ZMod n) : dropF m (x+y)=dropF m x+dropF m y := mul_add ..
@[simp] theorem dropSub (m : ℕ) (x y : ZMod n) : dropF m (x-y)=dropF m x-dropF m y := mul_sub ..
@[simp] theorem dropNeg (m : ℕ) (x : ZMod n) : dropF m (-x)= -dropF m x := mul_neg ..
theorem dropV (p : ℕ) (hm : m≠0) (x : ZMod n) : v p (dropF m x)=v p x-m.factorization p := by
  rw [dropF,mul_comm,vnat p _ hm]
theorem drop0 : dropF m x=0 ↔ O x ∣ m := by rw [dropF,mul_comm,← ord_dvd]
theorem dropDy (od : Odd m) (x : ZMod n) : v 2 (dropF m x)=v 2 x := by
  rw [dropV _ (by have := Nat.odd_iff.mp od;omega),Nat.factorization_eq_zero_of_not_dvd
    (show ¬2 ∣ m by have := Nat.odd_iff.mp od;omega),Nat.sub_zero]

structure Pass (f g : Word n) (m : ℕ) : Prop where
  norm : Norm f g
  pair : ∀ x y, Live f x → Live f y → dropF m x=dropF m y → ratio f g x=ratio f g y
  tri : ∀ x y z, Live f x → Live f y → Live f z → dropF m x+dropF m y=dropF m z →
    ratio f g x * ratio f g y = ratio f g z

theorem slideRatio (f g : Word n) (t x : ZMod n) :
    ratio f (slide g t) x=ratio f g x * E (x * -t) := by
  rw [ratio,ratio,ft_sl,mul_div_right_comm]
theorem slideNorm (e : Norm f g) (t : ZMod n) : Norm f (slide g t) := by
  intro k
  rw [ft_sl,ft_sl,mul_mul_mul_comm (ft g k),← Eadd,← add_mul,add_neg_cancel,zero_mul,E0,mul_one,e]
theorem Bad.slideBad (u : Bad f g x) (t : ZMod n) : Bad f (slide g t) x := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,l,r,ne⟩ := u.witness
  intro fixed
  have w := fixed _ _ _ _ ha hb hc hd l r
  rw [slideRatio,slideRatio,slideRatio,slideRatio,mul_mul_mul_comm (ratio f g a),
    mul_mul_mul_comm (ratio f g c),← Eadd,← Eadd,← add_mul,← add_mul,l,r] at w
  exact ne (mul_right_cancel₀ (Enz _) w)

theorem packetUnique (e : Exchange f g h) (u : Bad f g x) (l : Reach f 2 (x-z))
    {r s : K n} (r1 : Rep f h 3 z r) (s1 : Rep f h 3 z s) : r=s := by
  by_contra ne
  have a : Flex f h 3 z := ⟨r,s,r1,s1,ne⟩
  exact e.exclude u.flex (by simpa using a.raise e.second l) (by decide) (by decide)

theorem quotient (e : Exchange f g h) (u : Bad f g x) (d : m ∣ n)
    (coset : ∀ z, O z ∣ m → Live f (a+z))
    (reach : ∀ z, O z ∣ m → Reach f 2 (x-z)) : ∃ t, Pass f (slide h t) m := by
  have c : Live f a := by simpa using coset 0 (by simp [O])
  let R (z : ZMod n) := ratio f h (a+z) * ratio f h (-a)
  have unique {z : ZMod n} {r : K n} (hz : O z ∣ m) (w : Rep f h 3 z r) : r=R z := by
    apply packetUnique e u (reach z hz) w
    exact ⟨[a+z,-a],by simp [ok]; exact ⟨coset z hz,negLive c⟩,by simp,by simp,by simp [R,muls]⟩
  have step (z y : ZMod n) (hz : O z ∣ m) (ly : Live f y) (l : Live f (y+z)) :
      ratio f h (y+z)=ratio f h y*R z := by
    have eq := unique hz (r:=ratio f h (y+z)*ratio f h (-y))
      ⟨[y+z,-y],by simp [ok];exact ⟨l,negLive ly⟩,by simp,by simp,by simp [muls]⟩
    rw [← eq,mul_left_comm,e.second.inv ly,mul_one]
  let k := (↑(n/m : ℕ) : ZMod n)
  have okk : O k=m := generator d
  have kd (j : ℕ) : O (k*(j:ZMod n)) ∣ m := by rw [ord_dvd,mul_right_comm,(ord_dvd ..).mp (dvd_of_eq okk),zero_mul]
  have power (j : ℕ) : R (k*(j:ZMod n)) = R k^j := by
    induction j with
    | zero => simp [R,e.second.inv c]
    | succ j ih =>
      have l := coset _ (kd (j+1))
      rw [Nat.cast_succ,mul_add,mul_one,← add_assoc] at l
      rw [Nat.cast_succ,mul_add,mul_one,pow_succ,← ih]
      unfold R
      rw [← add_assoc,step _ _ (dvd_of_eq okk) (coset _ (kd j)) l,mul_right_comm]
  have root : R k ^ O k=1 := by
    rw [← power,(ord_dvd ..).mp (dvd_refl _)]
    simp [R,e.second.inv c]
  obtain ⟨t,ht⟩ := extendRoot root
  have ch (z : ZMod n) (hz : O z ∣ m) : R z=E (z*t) := by
    obtain ⟨w,rfl⟩ := span (x:=k) (hz.trans (dvd_of_eq okk.symm))
    simpa [← ht,← Ep,mul_right_comm k t] using power w.val
  refine ⟨t,slideNorm e.second t,?_,?_⟩
  · intro r s lr ls eq
    have hz := (drop0 (x:=r-s) (m:=m)).mp (by rw [dropSub,eq,sub_self])
    have z := step _ _ hz ls (by simpa using lr)
    rw [add_sub_cancel,ch _ hz] at z
    rw [slideRatio,slideRatio,z,mul_assoc,← Eadd,show (r-s)*t+r* -t=s* -t by ring]
  intro r s z lr ls lz eq
  have hz := (drop0 (x:=r+s-z) (m:=m)).mp (by rw [dropSub,dropAdd,eq,sub_self])
  have v1 := unique hz (r:=ratio f h r * ratio f h s * ratio f h (-z))
    ⟨[r,s,-z],by simp [ok]; exact ⟨lr,ls,negLive lz⟩,by simp,by simp [sub_eq_add_neg,add_assoc],by simp [muls,mul_assoc]⟩
  rw [ch _ hz] at v1
  have v2 := congrArg (· * ratio f h z) v1
  rw [mul_assoc (ratio f h r * ratio f h s),mul_comm (ratio f h (-z)),e.second.inv lz,mul_one] at v2
  rw [slideRatio,slideRatio,slideRatio,mul_mul_mul_comm,v2,mul_comm (E _),mul_assoc,← Eadd,← Eadd,
    show (r+s-z)*t+(r* -t+s* -t)=z* -t by ring]

end Classification
