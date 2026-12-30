import MirrorCyclic.Classification.Three
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200
set_option linter.unusedSectionVars false
noncomputable section
namespace Classification
open FourierDeck Finset IsCyclotomicExtension
attribute [local instance 2000] CyclotomicField.algebra
variable {n : ℕ} [NeZero n] {p q i j b m : ℕ} {f g : Word n} {x y z t : ZMod n}

variable {h : Word n} {R : ℕ}
theorem narrowTower (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q R) (cap : n.factorization 2≤1)
    (sq : n.factorization q≤1) (sr : n.factorization R≤1)
    : Tower f p q R i 1 := by
    refine ⟨D,cap,sq,?_,fun w _ _ => (vbound w R).trans sr⟩
    obtain ⟨z,c,m⟩ := oddFan e.first a D.p2
    have zq : v q z=0 := by have := ctxSmall e a d c;rw [d.one sq] at this;omega
    have zr : v R z=1 := by
      have := (vbound z R).trans sr
      by_contra! nz
      apply axisHalf e a d D cap sq m
      intro s pr ne
      by_cases dn : s ∣ n
      · rcases (D.all _ pr dn).resolve_left ne with t|t|t
        · rw [t,c.1]
        · rw [t,zq]
        rw [t];omega
      exact lacks _ dn
    obtain ⟨_,k,hk,ik,h⟩ := c
    exact ⟨k,hk,ik,(h R D.rr D.rp).symm.trans zr⟩
theorem squareOdd (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (D : Trio n p q R) (cap : n.factorization 2≤1) (sp : n.factorization p≤1)
    (sq : n.factorization q≤1) (sr : n.factorization R≤1) : False := by
  obtain ⟨z,c,m⟩ := oddFan e.first a D.p2
  have b := narrowTower e a d D cap sq sr
  have k : ∀ z, Context f p i z → Fan f g p i z → v R z=1 := by
    intro z c m
    have zq : v q z=0 := by have := ctxSmall e a d c;rw [d.one sq] at this;omega
    have := (vbound z R).trans sr
    by_contra! nz
    apply axisHalf e a d D cap sq m
    intro s pr ne
    by_cases dn : s ∣ n
    · rcases (D.all _ pr dn).resolve_left ne with t|t|t
      · rw [t,c.1]
      · rw [t,zq]
      rw [t];omega
    exact lacks _ dn
  obtain ⟨t,C,M⟩ := oddFan e.second d D.q2
  have tr : v R t=0 := by
    by_contra! ne
    have := (vbound t R).trans sr
    apply sameFan3 e a d D c m C M (by have := k z c m;omega)
    obtain ⟨_,K,lK,iK,eK⟩ := c
    obtain ⟨_,W,lW,jW,eW⟩ := C
    rw [eK _ Nat.prime_two D.p2.symm,eW _ Nat.prime_two D.q2.symm,
      towerTop e.rev d a (narrowTower e.rev d a D.flip cap sp sr) lK (a.pos.trans_le iK),
      towerTop e a d b lW (d.pos.trans_le jW)]
  have tp := ctxSmall e.rev d a C
  rw [a.one sp] at tp
  apply axisHalf e.rev d a D.flip cap sp M
  intro s pr ne
  by_cases dn : s ∣ n
  · rcases (D.all _ pr dn).resolve_left ne with h|h|h
    · rw [h];omega
    · rw [h,C.1]
    rw [h,tr]
  exact lacks _ dn
theorem chooseTower (a : Fail f g p i x) (d : Fail f h q j y) (D : Trio n p q R)
    (cap : n.factorization 2≤1) (sp : n.factorization p≤1) (sq : n.factorization q≤1) :
    ∃ b, Tower f p q R i b ∨ Tower f q p R j b := by
  classical
  obtain ⟨k,hk,ik⟩ := a.hit
  let S := univ.filter fun z => Live f z ∧ (i≤v p z ∨ j≤v q z)
  obtain ⟨z,hz,maxi⟩ := S.exists_max_image (v R) ⟨k,mem_filter.mpr ⟨mem_univ _,hk,.inl ik⟩⟩
  obtain ⟨lz,t⟩ := (mem_filter.mp hz).2
  refine ⟨v R z,?_⟩
  rcases t with ip|jq
  · exact .inl ⟨D,cap,sq,⟨z,lz,ip,rfl⟩,fun w l u => maxi w (mem_filter.mpr ⟨mem_univ _,l,.inr
      (by rw [d.one sq];omega)⟩)⟩
  exact .inr ⟨D.flip,cap,sp,⟨z,lz,jq,rfl⟩,fun w l u => maxi w (mem_filter.mpr ⟨mem_univ _,l,.inl
    (by rw [a.one sp];omega)⟩)⟩

theorem wideStop (e : Exchange f g h) (a : Fail f g p i x) (d : Fail f h q j y)
    (B : Tower f p q R i b) (tiny : q=3 ∨ q=5) (bf : Binary f) (bh : Binary h)
    (big : 5≤R) : False := by
  obtain ⟨k,hk,_,eq⟩ := B.anchor
  exact towerStop e a d B tiny bf bh (bigMoves a.pr B.tri.rr B.tri.rp big hk eq)

end Classification
