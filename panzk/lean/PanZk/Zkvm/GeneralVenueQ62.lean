-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueSound
import Dsig.Tactics.KernelDecide

/-! Rounding in the matrix dealer's price calculation. The same root
table and the same multiply/divide order as ScoringDealer are used. -/

namespace PanZk.Zkvm.GeneralVenueBook
open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book
open ProofFission.Book (low high wp_mulW minM_bwp sub_word restM_bwp)
open Margin (join readWide product wideAdd_bwp wideLt_bwp)

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem shr62_exact (x y : Word) (small : y.toNat < 2^62) :
    ((x >>> (62 : Nat)) ||| (y <<< (2 : Nat))).toNat = join x y / 2^62 := by
  have hx : x.toNat >>> 62 < 2^2 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hy : (y <<< (2 : Nat)).toNat = y.toNat <<< 2 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_or,hy,BitVec.toNat_ushiftRight,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt hx,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold join
  omega

theorem shr62_bwp {p : Wide} (ha : p.1.id < n) (hb : p.2.id < n) :
    SemBWP mem sponge CallOk V g true n es (shr62 p) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (V r.id).toNat = readWide V p / 2^62) := by
  unfold shr62 lit
  bstep lim hl
  bstep check small
  bstep lo hlo
  bstep hi hhi
  refine (SemBWP.of_semWP (wp_orW (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_,hr,_,e⟩
  refine ⟨by omega,hr,?_⟩
  rw [hl] at small
  rw [e,hlo,hhi]
  exact shr62_exact _ _ small

namespace Dealer

theorem table_range (k : Nat) (hk : k ≤ 62) : ScoringDealer.table k < 2^64 := by
  have h : (List.range 63).all (fun j => decide (ScoringDealer.table j < 2^64)) = true := by kernel_decide
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))

theorem bitRead (x : Word) (i : Nat) (hi : i < 64) :
    (x >>> (UInt8.ofNat i).toNat).getLsbD 0 = x.toNat.testBit i := by
  rw [BitVec.getLsbD_ushiftRight, UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.getLsbD]

theorem fracM_bwp {unit fq : U} (hu : V unit.id = w64 (2^62))
    (k : Nat) (hk : k ≤ 62) (h1 : unit.id < n) (h2 : fq.id < n) :
    SemBWP mem sponge CallOk V g true n es (fracM unit fq k) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (V r.id).toNat = ScoringDealer.fracProductPrefix (V fq.id).toNat k) := by
  induction k generalizing n es with
  | zero =>
    rw [fracM]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _,h1,by rw [hu]; rfl⟩
  | succ k ih =>
    rw [fracM]
    bfrag ih (by omega) h1 h2 with x hx
    bstep shifted hs
    bstep bit hb
    unfold lit
    bstep table ht
    refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
    intro p _ _ _ ⟨_,⟨_,_⟩,l,h⟩
    bfrag shr62_bwp (by wlt) (by wlt) with y hy
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
    intro r _ _ _ ⟨_,hr,_,e⟩
    refine ⟨by omega,hr,?_⟩
    rw [hb,maskOf_getLsbD_zero,hs,bitRead _ _ (by omega)] at e
    unfold readWide at hy
    rw [l,h,product,hx,ht,w64,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (table_range _ hk)] at hy
    rw [e,ScoringDealer.fracProductPrefix]
    split
    · exact hy
    · exact hx

#assert_std_axioms shr62_bwp fracM_bwp
/-- Strengthen ProofFission.restM_bwp to identify the actual output wire. -/
theorem remainder_bwp {a b c d bound : W .u64} (ha : a.id < n) (hb : b.id < n) (hc : c.id < n) (hd : d.id < n) (hk : bound.id < n) :
    SemBWP mem sponge CallOk V g true n es (ProofFission.Book.restM a b c d bound) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (V a.id).toNat * (V b.id).toNat + (V o.id).toNat = (V c.id).toNat * (V d.id).toNat ∧ (V o.id).toNat < (V bound.id).toNat) := by
  unfold ProofFission.Book.restM
  refine (SemBWP.of_semWP (wp_mulW ha hb)).step ?_
  intro x _ _ _ ⟨_, ⟨_, _⟩, x₁, x₂⟩
  refine (SemBWP.of_semWP (wp_mulW (by omega) (by omega))).step ?_
  intro y _ _ _ ⟨_, ⟨_, _⟩, y₁, y₂⟩
  bstep r e
  bstep u lt
  bstep carry hcarry
  bstep zero h0
  bstep one h1
  bstep k hk'
  bstep hi hhi
  bstep u₂ same
  refine .pure fun _ _ _ => ⟨by omega, by omega, ?_, lt⟩
  rw [e, x₁, y₁]
  apply ProofFission.Book.rest_exact
  rw [hcarry, maskOf_getLsbD_zero, h0, h1, x₁, y₁] at hk'
  rw [hhi, hk', x₂, y₂] at same
  simpa only [decide_eq_true_eq] using same


theorem down_succ (x m i : Nat) :
    (if m.testBit i then (x / 2^(m % 2^i)) / 2^(2^i) else x / 2^(m % 2^i)) =
      x / 2^(m % 2^(i+1)) := by
  have e := Nat.div_add_mod (m % 2^(i+1)) (2^i)
  rw [Nat.pow_succ,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at e
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_succ,← e]
  rcases Nat.mod_two_eq_zero_or_one (m / 2^i) with h | h
  · simp [h]
  · simp [h,Nat.div_div_eq_div_mul,Nat.pow_add,Nat.mul_comm]

theorem downM_bwp {start d : U} (k : Nat) (hk : k ≤ 6) (h1 : start.id < n) (h2 : d.id < n) :
    SemBWP mem sponge CallOk V g true n es (downM start d k) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (V r.id).toNat = (V start.id).toNat / 2^((V d.id).toNat % 2^k)) := by
  induction k generalizing n es with
  | zero =>
    rw [downM]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _,h1,by simp [Nat.mod_one]⟩
  | succ k ih =>
    rw [downM]
    bfrag ih (by omega) h1 h2 with x hx
    bstep shifted hs
    bstep bit hb
    bstep y hy
    refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
    intro r _ _ _ ⟨_,hr,_,e⟩
    refine ⟨by omega,hr,?_⟩
    rw [hb,maskOf_getLsbD_zero,hs,bitRead _ _ (by omega)] at e
    have small : 2^k < 256 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show k ≤ 5 by omega)) (by decide)
    rw [e,← down_succ]
    split
    · rw [hy,BitVec.toNat_ushiftRight,UInt8.toNat_ofNat',Nat.mod_eq_of_lt small,Nat.shiftRight_eq_div_pow,hx]
    · exact hx

theorem expM_bwp {b d chunks fq : U} (hb : b.id < n) (hd : d.id < n) (hc : chunks.id < n) (hf : fq.id < n) :
    SemBWP mem sponge CallOk V g true n es (exp b d chunks fq) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (V r.id).toNat = ScoringDealer.exp2Neg (V b.id).toNat (V d.id).toNat) := by
  unfold exp lit
  bstep scale hscale
  bstep unit hunit
  bstep z hz
  bfrag remainder_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) with r hr
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro p _ _ _ ⟨_,⟨_,_⟩,plo,phi⟩
  bstep less hless
  refine (Gauge.widen_bwp (by wlt)).step ?_
  intro w _ _ _ ⟨_,⟨_,_⟩,hw⟩
  refine (wideAdd_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro num _ _ _ ⟨_,⟨_,_⟩,hnum⟩
  refine (checkDiv_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_,pos,div⟩
  bfrag fracM_bwp hscale 62 (by decide) (by wlt) (by wlt) with frac hfrac
  bfrag downM_bwp 6 (by decide) (by wlt) (by wlt) with x hx
  bstep none_ he
  bstep limit hlim
  refine (SemBWP.of_semWP (wp_leW (by wlt) (by wlt))).step ?_
  intro gone _ _ _ ⟨_,_,_,hg⟩
  bstep clamp hcl
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_,ho,_,eo⟩
  refine ⟨by omega,ho,?_⟩
  obtain ⟨eq,bound⟩ := hr
  rw [hunit,show (w64 1).toNat = 1 from rfl,Nat.mul_one] at eq
  have quotient : (V d.id).toNat / (V b.id).toNat = (V chunks.id).toNat := by
    rw [← eq,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt bound,Nat.zero_add]
  have remEq : (V d.id).toNat % (V b.id).toNat = (V r.id).toNat := by
    rw [← eq,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt bound]
  have pr : readWide V p = (V r.id).toNat * 2^62 := by
    unfold readWide
    rw [plo,phi,product,hscale]; rfl
  rw [hnum,pr,hw,hless,hunit,sub_word (by exact pos)] at div
  rw [show (w64 1).toNat = 1 from rfl,← Nat.add_sub_assoc pos] at div
  rw [eo,hcl,he,hg,hlim,BitVec.getLsbD_or,maskOf_getLsbD_zero,maskOf_getLsbD_zero,hz,hunit]
  simp only [Bool.or_eq_true,decide_eq_true_eq,ScoringDealer.exp2Neg,quotient,remEq,
    show (w64 62).toNat = 62 from rfl]
  by_cases big : 62 ≤ (V chunks.id).toNat
  · simp only [big,or_true,↓reduceIte]; rfl
  · rw [ite_eq_right big]
    rw [hfrac,Nat.mod_eq_of_lt (show (V chunks.id).toNat < 2^6 by omega)] at hx
    unfold ScoringDealer.fracProduct ScoringDealer.one
    rw [div,← hx]
    by_cases iszero : w64 0 = V x.id
    · rw [ite_eq_left (Or.inl iszero),← iszero]
      rfl
    · rw [ite_eq_right (not_or.mpr ⟨iszero,big⟩),Nat.max_eq_right]
      apply Nat.one_le_iff_ne_zero.mpr
      intro zero
      exact iszero (BitVec.eq_of_toNat_eq zero.symm)

#assert_std_axioms downM_bwp expM_bwp

end Dealer
end PanZk.Zkvm.GeneralVenueBook
