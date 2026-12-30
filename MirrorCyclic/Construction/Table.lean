import MirrorCyclic.Construction.Family
import MirrorCyclic.Construction.Embed
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Construction
open DeckFiber Witness2880

structure OP (p : Nat) : Prop where
  ge : 3 ≤ p
  odd : p%2=1
  prime : ∀ d, d ∣ p → d=1 ∨ d=p

theorem OP.disjoint {p q : Nat} (x : OP p) (y : OP q) (h : p≠q) : Nat.Coprime p q := by
  apply Nat.gcd_eq_one_iff.mpr
  intro z a b
  rcases x.prime z a with u|u
  · exact u
  rcases y.prime z b with v|v
  · exact v
  exact False.elim (h (u.symm.trans v))

theorem OP.two {p : Nat} (x : OP p) : Nat.Coprime p 2 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro z a b
  rcases x.prime z a with u|u
  · exact u
  have := Nat.le_of_dvd (by decide : 0<2) b
  have := x.ge
  omega

-- The divisibility basis of the seven rows. Equalities to 3 or 5 fix exceptional primes.
inductive Primitive : Nat → Nat → Prop where
  | o1111111 (a b c d e f g : Nat) : OP a → OP b → OP c → OP d → OP e → OP f → OP g → a≠b → a≠c → a≠d → a≠e → a≠f → a≠g → b≠c → b≠d → b≠e → b≠f → b≠g → c≠d → c≠e → c≠f → c≠g → d≠e → d≠f → d≠g → e≠f → e≠g → f≠g → e<f → f<g → Primitive 0 (a*b*c*d*e*f*g)
  | o211111 (a b c d e f : Nat) : OP a → OP b → OP c → OP d → OP e → OP f → a≠b → a≠c → a≠d → a≠e → a≠f → b≠c → b≠d → b≠e → b≠f → c≠d → c≠e → c≠f → d≠e → d≠f → e≠f → d<e → e<f → Primitive 0 (a*a*b*c*d*e*f)
  | o22111 (a b c d e : Nat) : OP a → OP b → OP c → OP d → OP e → a≠b → a≠c → a≠d → a≠e → b≠c → b≠d → b≠e → c≠d → c≠e → d≠e → c<d → d<e → Primitive 0 (a*a*b*b*c*d*e)
  | o2221 (a b c d : Nat) : OP a → OP b → OP c → OP d → a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → a<b → b<c → Primitive 0 (a*a*b*b*c*c*d)
  | o31111 (a b c d e : Nat) : OP a → OP b → OP c → OP d → OP e → a≠b → a≠c → a≠d → a≠e → b≠c → b≠d → b≠e → c≠d → c≠e → d≠e → 7≤a → Primitive 0 (a*a*a*b*c*d*e)
  | o3211 (a b c d : Nat) : OP a → OP b → OP c → OP d → a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → 7≤a → Primitive 0 (a*a*a*b*b*c*d)
  | o41111 (a b c d e : Nat) : OP a → OP b → OP c → OP d → OP e → a≠b → a≠c → a≠d → a≠e → b≠c → b≠d → b≠e → c≠d → c≠e → d≠e → a≤5 → Primitive 0 (a*a*a*a*b*c*d*e)
  | o4211 (a b c d : Nat) : OP a → OP b → OP c → OP d → a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → a≤5 → Primitive 0 (a*a*a*a*b*b*c*d)
  | o3311 (a b c d : Nat) : OP a → OP b → OP c → OP d → a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → a=3 → b=5 → Primitive 0 (a*a*a*b*b*b*c*d)
  | e1a (a b c d e : Nat) : OP a → OP b → OP c → OP d → OP e → a≠b → a≠c → a≠d → a≠e → b≠c → b≠d → b≠e → c≠d → c≠e → d≠e → c<d → d<e → Primitive 1 (2*a*b*c*d*e)
  | e1b (a b c d : Nat) : OP a → OP b → OP c → OP d → a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → b<c → c<d → Primitive 1 (2*a*a*b*c*d)
  | e1c (a b c : Nat) : OP a → OP b → OP c → a≠b → a≠c → b≠c → a<b → 7≤c → Primitive 1 (2*a*a*b*b*c)
  | e1d (a b c : Nat) : OP a → OP b → OP c → a≠b → a≠c → b≠c → a<b → c<7 → Primitive 1 (2*a*a*b*b*c)
  | e1e (a b c : Nat) : OP a → OP b → OP c → a≠b → a≠c → b≠c → 5≤a → b<c → 7≤c → Primitive 1 (2*a*a*a*b*c)
  | e1f (a b c : Nat) : OP a → OP b → OP c → a≠b → a≠c → b≠c → a=3 → b<c → Primitive 1 (2*a*a*a*a*b*c)
  | e2a (a b c : Nat) : OP a → OP b → OP c → a≠b → a≠c → b≠c → 7≤a → b=3 → c=5 → Primitive 2 (2*2*a*a*a*b*c)
  | e2b (a b c : Nat) : OP a → OP b → OP c → a≠b → a≠c → b≠c → a=3 → b<c → Primitive 2 (2*2*a*a*a*b*c)
  | e3a (a b c : Nat) : OP a → OP b → OP c → a≠b → a≠c → b≠c → b<c → 7≤c → Primitive 3 (2*2*2*a*a*b*c)
  | e3b (a b c d : Nat) : OP a → OP b → OP c → OP d → a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → b<c → c<d → Primitive 3 (2*2*2*a*b*c*d)
  | e4a (a b : Nat) : OP a → OP b → a≠b → 5≤a → Primitive 4 (2*2*2*2*a*a*a*b)
  | e4b (a b : Nat) : OP a → OP b → a≠b → a<b → Primitive 4 (2*2*2*2*a*a*b*b)
  | e4c (a b c : Nat) : OP a → OP b → OP c → a≠b → a≠c → b≠c → 7≤a → b=3 → c=5 → Primitive 4 (2*2*2*2*a*a*b*c)
  | e4d (a b : Nat) : OP a → OP b → a≠b → a=3 → Primitive 4 (2*2*2*2*a*a*a*a*b)
  | e5a (a b : Nat) : OP a → OP b → a≠b → a=3 → Primitive 5 (2*2*2*2*2*a*a*a*b)
  | e6a (a b : Nat) : OP a → OP b → a≠b → Primitive 6 (2*2*2*2*2*2*a*a*b)
  | e6b (a b c : Nat) : OP a → OP b → OP c → a≠b → a≠c → b≠c → Primitive 6 (2*2*2*2*2*2*a*b*c)

theorem primitive_yes {a n : Nat} (H : Primitive a n) : Mirror7 n := by
  cases H with
  | o1111111 a b c d e f g pa pb pc pd pe pf pg anb anc and ane anf ang bnc bnd bne bnf bng cnd cne cnf cng dne dnf dng enf eng fng h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    have eg := pe.ge; have eo := pe.odd
    have fg := pf.ge; have fo := pf.odd
    have gg := pg.ge; have go := pg.odd
    rw [show a*b*c*d*e*f*g=(g)*(a*b*c*(d*e*f)) by ac_rfl]
    exact oddFamily (by omega) ⟨pa.ge,pb.ge,pc.ge,(pb.disjoint pc bnc)⟩ ⟨pd.ge,pe.ge,pf.ge,(pe.disjoint pf enf)⟩
      (((((pa.disjoint pd and).mul_right (pa.disjoint pe ane)).mul_right (pa.disjoint pf anf)).mul_left (((pb.disjoint pd bnd).mul_right (pb.disjoint pe bne)).mul_right (pb.disjoint pf bnf))).mul_left (((pc.disjoint pd cnd).mul_right (pc.disjoint pe cne)).mul_right (pc.disjoint pf cnf)))
  | o211111 a b c d e f pa pb pc pd pe pf anb anc and ane anf bnc bnd bne bnf cnd cne cnf dne dnf enf h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    have eg := pe.ge; have eo := pe.odd
    have fg := pf.ge; have fo := pf.odd
    rw [show a*a*b*c*d*e*f=(f)*(a*a*b*(c*d*e)) by ac_rfl]
    exact oddFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ ⟨pc.ge,pd.ge,pe.ge,(pd.disjoint pe dne)⟩
      (((((pa.disjoint pc anc).mul_right (pa.disjoint pd and)).mul_right (pa.disjoint pe ane)).mul_left (((pa.disjoint pc anc).mul_right (pa.disjoint pd and)).mul_right (pa.disjoint pe ane))).mul_left (((pb.disjoint pc bnc).mul_right (pb.disjoint pd bnd)).mul_right (pb.disjoint pe bne)))
  | o22111 a b c d e pa pb pc pd pe anb anc and ane bnc bnd bne cnd cne dne h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    have eg := pe.ge; have eo := pe.odd
    rw [show a*a*b*b*c*d*e=(e)*(a*a*c*(b*b*d)) by ac_rfl]
    exact oddFamily (by omega) ⟨pa.ge,pa.ge,pc.ge,(pa.disjoint pc anc)⟩ ⟨pb.ge,pb.ge,pd.ge,(pb.disjoint pd bnd)⟩
      (((((pa.disjoint pb anb).mul_right (pa.disjoint pb anb)).mul_right (pa.disjoint pd and)).mul_left (((pa.disjoint pb anb).mul_right (pa.disjoint pb anb)).mul_right (pa.disjoint pd and))).mul_left (((pc.disjoint pb (Ne.symm bnc)).mul_right (pc.disjoint pb (Ne.symm bnc))).mul_right (pc.disjoint pd cnd)))
  | o2221 a b c d pa pb pc pd anb anc and bnc bnd cnd h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    rw [show a*a*b*b*c*c*d=(c)*(a*a*c*(b*b*d)) by ac_rfl]
    exact oddFamily (by omega) ⟨pa.ge,pa.ge,pc.ge,(pa.disjoint pc anc)⟩ ⟨pb.ge,pb.ge,pd.ge,(pb.disjoint pd bnd)⟩
      (((((pa.disjoint pb anb).mul_right (pa.disjoint pb anb)).mul_right (pa.disjoint pd and)).mul_left (((pa.disjoint pb anb).mul_right (pa.disjoint pb anb)).mul_right (pa.disjoint pd and))).mul_left (((pc.disjoint pb (Ne.symm bnc)).mul_right (pc.disjoint pb (Ne.symm bnc))).mul_right (pc.disjoint pd cnd)))
  | o31111 a b c d e pa pb pc pd pe anb anc and ane bnc bnd bne cnd cne dne h0 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    have eg := pe.ge; have eo := pe.odd
    rw [show a*a*a*b*c*d*e=(a)*(a*a*b*(c*d*e)) by ac_rfl]
    exact oddFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ ⟨pc.ge,pd.ge,pe.ge,(pd.disjoint pe dne)⟩
      (((((pa.disjoint pc anc).mul_right (pa.disjoint pd and)).mul_right (pa.disjoint pe ane)).mul_left (((pa.disjoint pc anc).mul_right (pa.disjoint pd and)).mul_right (pa.disjoint pe ane))).mul_left (((pb.disjoint pc bnc).mul_right (pb.disjoint pd bnd)).mul_right (pb.disjoint pe bne)))
  | o3211 a b c d pa pb pc pd anb anc and bnc bnd cnd h0 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    rw [show a*a*a*b*b*c*d=(a)*(a*a*c*(b*b*d)) by ac_rfl]
    exact oddFamily (by omega) ⟨pa.ge,pa.ge,pc.ge,(pa.disjoint pc anc)⟩ ⟨pb.ge,pb.ge,pd.ge,(pb.disjoint pd bnd)⟩
      (((((pa.disjoint pb anb).mul_right (pa.disjoint pb anb)).mul_right (pa.disjoint pd and)).mul_left (((pa.disjoint pb anb).mul_right (pa.disjoint pb anb)).mul_right (pa.disjoint pd and))).mul_left (((pc.disjoint pb (Ne.symm bnc)).mul_right (pc.disjoint pb (Ne.symm bnc))).mul_right (pc.disjoint pd cnd)))
  | o41111 a b c d e pa pb pc pd pe anb anc and ane bnc bnd bne cnd cne dne h0 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    have eg := pe.ge; have eo := pe.odd
    rw [show a*a*a*a*b*c*d*e=(a*a)*(a*a*b*(c*d*e)) by ac_rfl]
    exact oddFamily (Nat.le_trans (by decide : 7≤3*3) (Nat.mul_le_mul pa.ge pa.ge)) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ ⟨pc.ge,pd.ge,pe.ge,(pd.disjoint pe dne)⟩
      (((((pa.disjoint pc anc).mul_right (pa.disjoint pd and)).mul_right (pa.disjoint pe ane)).mul_left (((pa.disjoint pc anc).mul_right (pa.disjoint pd and)).mul_right (pa.disjoint pe ane))).mul_left (((pb.disjoint pc bnc).mul_right (pb.disjoint pd bnd)).mul_right (pb.disjoint pe bne)))
  | o4211 a b c d pa pb pc pd anb anc and bnc bnd cnd h0 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    rw [show a*a*a*a*b*b*c*d=(a*a)*(a*a*c*(b*b*d)) by ac_rfl]
    exact oddFamily (Nat.le_trans (by decide : 7≤3*3) (Nat.mul_le_mul pa.ge pa.ge)) ⟨pa.ge,pa.ge,pc.ge,(pa.disjoint pc anc)⟩ ⟨pb.ge,pb.ge,pd.ge,(pb.disjoint pd bnd)⟩
      (((((pa.disjoint pb anb).mul_right (pa.disjoint pb anb)).mul_right (pa.disjoint pd and)).mul_left (((pa.disjoint pb anb).mul_right (pa.disjoint pb anb)).mul_right (pa.disjoint pd and))).mul_left (((pc.disjoint pb (Ne.symm bnc)).mul_right (pc.disjoint pb (Ne.symm bnc))).mul_right (pc.disjoint pd cnd)))
  | o3311 a b c d pa pb pc pd anb anc and bnc bnd cnd h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    rw [show a*a*a*b*b*b*c*d=(a*b)*(a*a*c*(b*b*d)) by ac_rfl]
    exact oddFamily (Nat.le_trans (by decide : 7≤3*3) (Nat.mul_le_mul pa.ge pb.ge)) ⟨pa.ge,pa.ge,pc.ge,(pa.disjoint pc anc)⟩ ⟨pb.ge,pb.ge,pd.ge,(pb.disjoint pd bnd)⟩
      (((((pa.disjoint pb anb).mul_right (pa.disjoint pb anb)).mul_right (pa.disjoint pd and)).mul_left (((pa.disjoint pb anb).mul_right (pa.disjoint pb anb)).mul_right (pa.disjoint pd and))).mul_left (((pc.disjoint pb (Ne.symm bnc)).mul_right (pc.disjoint pb (Ne.symm bnc))).mul_right (pc.disjoint pd cnd)))
  | e1a a b c d e pa pb pc pd pe anb anc and ane bnc bnd bne cnd cne dne h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    have eg := pe.ge; have eo := pe.odd
    rw [show 2*a*b*c*d*e=(d)*(a*b*c*(2*(e))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pb.ge,pc.ge,(pb.disjoint pc bnc)⟩ (by omega)
      (((pa.two.mul_right (pa.disjoint pe ane)).mul_left (pb.two.mul_right (pb.disjoint pe bne))).mul_left (pc.two.mul_right (pc.disjoint pe cne)))
  | e1b a b c d pa pb pc pd anb anc and bnc bnd cnd h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    rw [show 2*a*a*b*c*d=(c)*(a*a*b*(2*(d))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((pa.two.mul_right (pa.disjoint pd and)).mul_left (pa.two.mul_right (pa.disjoint pd and))).mul_left (pb.two.mul_right (pb.disjoint pd bnd)))
  | e1c a b c pa pb pc anb anc bnc h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    rw [show 2*a*a*b*b*c=(b)*(a*a*b*(2*(c))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((pa.two.mul_right (pa.disjoint pc anc)).mul_left (pa.two.mul_right (pa.disjoint pc anc))).mul_left (pb.two.mul_right (pb.disjoint pc bnc)))
  | e1d a b c pa pb pc anb anc bnc h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    rw [show 2*a*a*b*b*c=(b)*(a*a*c*(2*(b))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pc.ge,(pa.disjoint pc anc)⟩ (by omega)
      (((pa.two.mul_right (pa.disjoint pb anb)).mul_left (pa.two.mul_right (pa.disjoint pb anb))).mul_left (pc.two.mul_right (pc.disjoint pb (Ne.symm bnc))))
  | e1e a b c pa pb pc anb anc bnc h0 h1 h2 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    rw [show 2*a*a*a*b*c=(a)*(a*a*b*(2*(c))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((pa.two.mul_right (pa.disjoint pc anc)).mul_left (pa.two.mul_right (pa.disjoint pc anc))).mul_left (pb.two.mul_right (pb.disjoint pc bnc)))
  | e1f a b c pa pb pc anb anc bnc h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    rw [show 2*a*a*a*a*b*c=(a*a)*(a*a*b*(2*(c))) by ac_rfl]
    exact evenFamily (Nat.le_trans (by decide : 4≤3*3) (Nat.mul_le_mul pa.ge pa.ge)) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((pa.two.mul_right (pa.disjoint pc anc)).mul_left (pa.two.mul_right (pa.disjoint pc anc))).mul_left (pb.two.mul_right (pb.disjoint pc bnc)))
  | e2a a b c pa pb pc anb anc bnc h0 h1 h2 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    rw [show 2*2*a*a*a*b*c=(a)*(a*a*b*(2*(2*c))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((pa.two.mul_right (pa.two.mul_right (pa.disjoint pc anc))).mul_left (pa.two.mul_right (pa.two.mul_right (pa.disjoint pc anc)))).mul_left (pb.two.mul_right (pb.two.mul_right (pb.disjoint pc bnc))))
  | e2b a b c pa pb pc anb anc bnc h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    rw [show 2*2*a*a*a*b*c=(2*a)*(a*a*b*(2*(c))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((pa.two.mul_right (pa.disjoint pc anc)).mul_left (pa.two.mul_right (pa.disjoint pc anc))).mul_left (pb.two.mul_right (pb.disjoint pc bnc)))
  | e3a a b c pa pb pc anb anc bnc h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    rw [show 2*2*2*a*a*b*c=(2*2)*(a*a*b*(2*(c))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((pa.two.mul_right (pa.disjoint pc anc)).mul_left (pa.two.mul_right (pa.disjoint pc anc))).mul_left (pb.two.mul_right (pb.disjoint pc bnc)))
  | e3b a b c d pa pb pc pd anb anc and bnc bnd cnd h0 h1 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    have dg := pd.ge; have dOdd := pd.odd
    rw [show 2*2*2*a*b*c*d=(2*2)*(a*b*c*(2*(d))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pb.ge,pc.ge,(pb.disjoint pc bnc)⟩ (by omega)
      (((pa.two.mul_right (pa.disjoint pd and)).mul_left (pb.two.mul_right (pb.disjoint pd bnd))).mul_left (pc.two.mul_right (pc.disjoint pd cnd)))
  | e4a a b pa pb anb h0 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    rw [show 2*2*2*2*a*a*a*b=(a)*(a*a*b*(2*(2*2*2))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two).mul_left (((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two)).mul_left (((pb.two.mul_right pb.two).mul_right pb.two).mul_right pb.two))
  | e4b a b pa pb anb h0 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    rw [show 2*2*2*2*a*a*b*b=(b)*(a*a*b*(2*(2*2*2))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two).mul_left (((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two)).mul_left (((pb.two.mul_right pb.two).mul_right pb.two).mul_right pb.two))
  | e4c a b c pa pb pc anb anc bnc h0 h1 h2 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    rw [show 2*2*2*2*a*a*b*c=(2*2)*(a*a*b*(2*(2*c))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((pa.two.mul_right (pa.two.mul_right (pa.disjoint pc anc))).mul_left (pa.two.mul_right (pa.two.mul_right (pa.disjoint pc anc)))).mul_left (pb.two.mul_right (pb.two.mul_right (pb.disjoint pc bnc))))
  | e4d a b pa pb anb h0 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    rw [show 2*2*2*2*a*a*a*a*b=(a*a)*(a*a*b*(2*(2*2*2))) by ac_rfl]
    exact evenFamily (Nat.le_trans (by decide : 4≤3*3) (Nat.mul_le_mul pa.ge pa.ge)) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two).mul_left (((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two)).mul_left (((pb.two.mul_right pb.two).mul_right pb.two).mul_right pb.two))
  | e5a a b pa pb anb h0 =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    rw [show 2*2*2*2*2*a*a*a*b=(2*a)*(a*a*b*(2*(2*2*2))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two).mul_left (((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two)).mul_left (((pb.two.mul_right pb.two).mul_right pb.two).mul_right pb.two))
  | e6a a b pa pb anb =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    rw [show 2*2*2*2*2*2*a*a*b=(2*2)*(a*a*b*(2*(2*2*2))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pa.ge,pb.ge,(pa.disjoint pb anb)⟩ (by omega)
      (((((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two).mul_left (((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two)).mul_left (((pb.two.mul_right pb.two).mul_right pb.two).mul_right pb.two))
  | e6b a b c pa pb pc anb anc bnc =>
    have ag := pa.ge; have ao := pa.odd
    have bg := pb.ge; have bo := pb.odd
    have cg := pc.ge; have co := pc.odd
    rw [show 2*2*2*2*2*2*a*b*c=(2*2)*(a*b*c*(2*(2*2*2))) by ac_rfl]
    exact evenFamily (by omega) ⟨pa.ge,pb.ge,pc.ge,(pb.disjoint pc bnc)⟩ (by omega)
      (((((pa.two.mul_right pa.two).mul_right pa.two).mul_right pa.two).mul_left (((pb.two.mul_right pb.two).mul_right pb.two).mul_right pb.two)).mul_left (((pc.two.mul_right pc.two).mul_right pc.two).mul_right pc.two))

def HasPrimitive (n : Nat) := ∃ a d, Primitive a d ∧ d ∣ n

theorem basis_implies_mirror7_collision {n : Nat} (hn : 1≤n) (h : HasPrimitive n) :
    Mirror7 n := by
  obtain ⟨_,_,hp,hd⟩ := h
  exact subgroup hn hd (primitive_yes hp)

def Reconstructs (n j : Nat) := ∀ (hn : 0<n) (X Y : ZMod n → Bool),
    (∀ P : List Nat, P.length≤j → deck hn X P=deck hn Y P) → Cong hn X Y

theorem basis_R_ge_eight {n j : Nat} (hn : 1≤n) (h : HasPrimitive n)
    (ok : Reconstructs n j) : 8≤j := by
  obtain ⟨p,X,Y,hs,_,bad⟩ := basis_implies_mirror7_collision hn h
  by_cases t : 8≤j
  · exact t
  exact False.elim (bad (ok p X Y fun P hP => hs P (by omega)))

end Construction
