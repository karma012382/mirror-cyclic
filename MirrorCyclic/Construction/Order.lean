import MirrorCyclic.Construction.Table
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

open CyclePair Witness121275
variable {n a b c d : Nat}
def Sub (a : Nat) (x : Z n) := n+1 ∣ a*x.val

theorem sub_z {i : Nat} (h : n+1 ∣ a*i) : Sub a (z n i) := by
  unfold Sub
  apply Nat.dvd_of_mod_eq_zero
  change a*(i%(n+1))%(n+1)=0
  rw [Nat.mul_mod_mod,Nat.mod_eq_zero_of_dvd h]

theorem sub_neg {x : Z n} (hx : Sub b x) : Sub b (zn x) := by
  apply sub_z
  rw [Nat.mul_sub]
  exact Nat.dvd_sub (Nat.dvd_mul_left _ _) hx

theorem sub_closed (b : Nat) (x y : Z n) (hx : Sub b x) (hy : Sub b y) : Sub b (za x (zn y)) := by
  apply sub_z
  rw [Nat.mul_add]
  exact Nat.dvd_add hx (sub_neg hy)

theorem sub_mono {x : Z n} (h : a ∣ b) (hx : Sub a x) : Sub b x :=
  Nat.dvd_trans hx (Nat.mul_dvd_mul h (Nat.dvd_refl _))

-- Write an element annihilated by lcm(b,c) as a sum of b- and c-torsion.
theorem sumSub (hb : 0<b) (hc : 0<c) (x : Z n) (hx : Sub (Nat.lcm b c) x) :
    ∃ y w : Z n, Sub b y ∧ Sub c w ∧ x=za y w := by
  let u := b/b.gcd c
  let v := c/b.gcd c
  have hu : 0<u := Nat.div_gcd_pos_of_pos_left _ hb
  have hv : 0<v := Nat.div_gcd_pos_of_pos_right _ hc
  have cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hb)
  have e : b.lcm c=b*v := Nat.mul_div_assoc _ (Nat.gcd_dvd_right ..)
  have e' : b.lcm c=c*u := by
    unfold u
    rw [Nat.lcm_comm,Nat.lcm_eq_mul_div,Nat.gcd_comm b c,Nat.mul_div_assoc _ (Nat.gcd_dvd_right ..)]
  obtain ⟨j,_,hj⟩ := (aff hu cop 0).1 _ (Nat.mod_lt 1 hu)
  rw [Nat.zero_add] at hj
  let y := z n (v*j*x.val)
  have a1 : Sub b y := by
    apply sub_z
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←e,Nat.mul_right_comm]
    exact Nat.dvd_mul_right_of_dvd hx _
  have a2 : Sub c (za x (zn y)) := by
    have mul : ∀ i, u ∣ i → Sub c (z n (i*x.val)) := by
      intro i hi
      obtain ⟨t,rfl⟩ := hi
      apply sub_z
      rw [←Nat.mul_assoc,←Nat.mul_assoc,←e',Nat.mul_right_comm]
      exact Nat.dvd_mul_right_of_dvd hx _
    obtain ⟨s,t,eq⟩ := Nat.mod_eq_mod_iff.mp hj
    have same : za y (z n (s*u*x.val)) = za x (z n (t*u*x.val)) := by
      unfold y
      rw [zpair,←Nat.add_mul,eq,Nat.add_mul,Nat.one_mul]
      exact (zpair _ _).symm.trans (by rw [zval])
    have diff := sub_closed c _ _ (mul _ (Nat.dvd_mul_left u s)) (mul _ (Nat.dvd_mul_left u t))
    have r : za x (zn y) = za (z n (s*u*x.val)) (zn (z n (t*u*x.val))) := by
      apply zcancel (a:=y)
      rw [←zassoc,←zassoc,same,zcomm y x,zassoc,zopp,zzero,zassoc,zopp,zzero]
    rw [r]
    exact diff
  refine ⟨y,za x (zn y),a1,a2,?_⟩
  rw [←zassoc,zcomm y x,zassoc,zopp,zzero]

variable {A P : Type} [One P] [Mul P]
theorem private_lcm (q : A → Z n) (f g : A → P)
    (assoc : ∀ x y z : P, (x*y)*z=x*(y*z)) (comm : ∀ x y : P, x*y=y*x)
    (unit : ∀ x : P, 1*x=x) (cancel : ∀ x y z : P, x*z=y*z → x=y)
    (h : PhaseDistance.agree q f g) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (B C D : Z n → P)
    (pb : pairRealizes q f (Sub b) B) (pc : pairRealizes q g (Sub c) C)
    (pd : pairRealizes q g (Sub d) D)
    (mb : ∀ x y, Sub b x → Sub b y → B (za x y) = B y * B x)
    (mc : ∀ x y, Sub c x → Sub c y → C (za x y) = C y * C x)
    (md : ∀ x y, Sub d x → Sub d y → D (za x y) = D y * D x)
    (x x' : A) (p r : Z n) (v : P) (xa : Sub a (q x))
    (bp : Sub b p) (cr : Sub c r) (dr : Sub d r)
    (shift : q x' = za (q x) p) (phase : f x' = v * f x)
    (ab : v ≠ B p) (de : C r ≠ D r) :
    ¬a ∣ b.lcm (c.lcm d) := by
  intro dvd
  obtain ⟨y,w,hy,hw,ey⟩ := sumSub hb (Nat.lcm_pos hc hd) _ (sub_mono dvd xa)
  obtain ⟨z,t,hz,ht,ew⟩ := sumSub hc hd _ hw
  apply privateOrder q f g assoc comm unit cancel h _ _ _ B C D pb pc pd
    (sub_closed b) (sub_closed c) (sub_closed d) mb mc md x x' p r v bp cr dr shift phase
    ab de (zn y) z t (sub_neg hy) hz ht
  rw [ey,zcomm y,zassoc,zopp,zzero,ew]

end Construction
