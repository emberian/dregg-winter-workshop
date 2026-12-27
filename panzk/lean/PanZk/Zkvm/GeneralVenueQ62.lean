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

theorem msb (x : Word) :
    (x >>> (63 : UInt8).toNat).getLsbD 0 = true ↔ 2 * ScoringDealer.one ≤ x.toNat := by
  change (x >>> (UInt8.ofNat 63).toNat).getLsbD 0 = true ↔ _
  rw [bitRead _ _ (by decide), Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  unfold ScoringDealer.one
  omega

theorem freshBit (x : Nat) (i : Nat) (h : 2^(i+1) ∣ x) :
    x ||| 2^i = x + 2^i := by
  obtain ⟨q,rfl⟩ := h
  rw [Nat.mul_comm,← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (by
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self i))]

theorem zeros (x j : Nat) (hj : j ≤ 62) :
    2^(62-j) ∣ (ScoringDealer.logPrefix x j).1 := by
  induction j with
  | zero => simp [ScoringDealer.logPrefix]
  | succ j ih =>
    have old := ih (by omega)
    rw [show 62 - j = 61 - j + 1 by omega, Nat.pow_succ] at old
    have tail : 2^(61-j) ∣ (ScoringDealer.logPrefix x j).1 := Nat.dvd_trans (Nat.dvd_mul_right _ 2) old
    rw [ScoringDealer.logPrefix,ScoringDealer.logStep,show 62 - (j+1) = 61 - j by omega]
    dsimp only
    split
    · exact Nat.dvd_add tail (Nat.dvd_refl _)
    · exact tail

theorem log_iteration (f x y : Word) (j : Nat) (hj : j < 62)
    (fresh : 2^(61-j+1) ∣ f.toNat)
    (hy : y.toNat = x.toNat * x.toNat / ScoringDealer.one) :
    ((f ||| (if 2 * ScoringDealer.one ≤ y.toNat then w64 (2^(61-j)) else w64 0)).toNat,
     (if 2 * ScoringDealer.one ≤ y.toNat then (y >>> (1 : Nat)) else y).toNat) =
      ScoringDealer.logStep (f.toNat,x.toNat) j := by
  unfold ScoringDealer.logStep
  dsimp only
  rw [← hy]
  by_cases large : 2 * ScoringDealer.one ≤ y.toNat
  · simp only [large,↓reduceIte,BitVec.toNat_or,w64,BitVec.toNat_ofNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (show 61-j < 64 by omega)), freshBit _ _ fresh]
  · simp only [large,↓reduceIte,BitVec.toNat_or,show (w64 0).toNat = 0 by rfl,Nat.or_zero]

theorem logM_bwp {z start : U} (hz : V z.id = w64 0)
    (k : Nat) (hk : k ≤ 62) (h1 : z.id < n) (h2 : start.id < n) :
    SemBWP mem sponge CallOk V g true n es (logM z start k) (fun r n' _ =>
      n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧ ((V r.1.id).toNat,(V r.2.id).toNat) =
        ScoringDealer.logPrefix (V start.id).toNat k) := by
  induction k generalizing n es with
  | zero =>
    rw [logM]
    refine .pure fun _ _ _ => ⟨Nat.le_refl _,⟨h1,h2⟩,?_⟩
    dsimp only
    rw [hz]; rfl
  | succ j ih =>
    rw [logM]
    refine (ih (by omega) h1 h2).step ?_
    intro pair _ _ _ ⟨_,⟨_,_⟩,hp⟩
    dsimp only
    refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
    intro prod _ _ _ ⟨_,⟨_,_⟩,lo,hi⟩
    bfrag shr62_bwp (by wlt) (by wlt) with y hy
    bstep s hs
    bstep bit hb
    bstep half hh
    bstep x hx
    unfold lit
    bstep delta hd
    bstep add ha
    bstep frac hf
    refine .pure fun _ _ _ => ⟨by omega,⟨by dsimp only; omega,by dsimp only; omega⟩,?_⟩
    unfold readWide at hy
    rw [lo,hi,product] at hy
    have fresh := zeros (V start.id).toNat j (by omega)
    rw [← hp,show 62-j = 61-j+1 by omega] at fresh
    dsimp only at fresh
    rw [hb,maskOf_getLsbD_zero,hs] at ha hx
    simp only [msb] at ha hx
    rw [ScoringDealer.logPrefix,← hp]
    dsimp only
    rw [hf,hx,ha,hd,hz,hh]
    exact log_iteration _ _ _ j (by omega) fresh hy

#assert_std_axioms logM_bwp

theorem normalized_shift (lo hi : Word) (j : Nat) (hj : j ≤ 9) :
    ((lo >>> (UInt8.ofNat j).toNat) ||| (hi <<< (UInt8.ofNat (64-j)).toNat)).toNat =
      join lo hi / 2^j % 2^64 := by
  rw [UInt8.toNat_ofNat',UInt8.toNat_ofNat',Nat.mod_eq_of_lt (show j < 256 by omega),
    Nat.mod_eq_of_lt (show 64-j < 256 by omega),BitVec.toNat_or,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft]
  have power : (2:Nat)^j * 2^(64-j) = 2^64 := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have upper : (hi.toNat <<< (64 - j)) % 2^64 = (hi.toNat % 2^j) <<< (64-j) := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,← power,Nat.mul_mod_mul_right]
  have low : lo.toNat >>> j < 2^(64-j) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm,power]
    exact lo.isLt
  rw [upper,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt low,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold join
  have vals : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

def exponent (s k : Nat) := min k (Nat.log2 s - 62)

theorem exponent_test (s j : Nat) : 2^62 * 2^(j+1) ≤ s ↔ j+1 ≤ Nat.log2 s - 62 := by
  by_cases zero : s = 0
  · rw [zero,← Nat.pow_add]
    simp [Nat.log2_zero]
  · rw [← Nat.pow_add,← Nat.le_log2 zero]
    omega

theorem normM_bwp {s : Wide} {one z : U} (hu : V one.id = w64 (2^62)) (hz : V z.id = w64 0)
    (k : Nat) (hk : k ≤ 9) (hs : s.1.id < n) (hs' : s.2.id < n) (h1 : one.id < n) (h2 : z.id < n) :
    SemBWP mem sponge CallOk V g true n es (normM s one z k) (fun r n' _ =>
      n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧ (V r.1.id).toNat = exponent (readWide V s) k ∧
      (V r.2.id).toNat = readWide V s / 2^(exponent (readWide V s) k) % 2^64) := by
  induction k generalizing n es with
  | zero =>
    rw [normM]
    refine .pure fun _ _ _ => ⟨Nat.le_refl _,⟨h2,hs⟩,?_,?_⟩
    · simp [hz,exponent,w64]
    · simp only [exponent,Nat.zero_min,Nat.pow_zero,Nat.div_one,readWide,join]
      rw [show (18446744073709551616:Nat) = 2^64 by decide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (V s.1.id).isLt]
  | succ j ih =>
    rw [normM]
    refine (ih (by omega) hs hs' h1 h2).step ?_
    intro pair _ _ _ ⟨_,⟨_,_⟩,hm,hx⟩
    dsimp only
    unfold lit
    bstep weight hw
    refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
    intro prod _ _ _ ⟨_,⟨_,_⟩,lo,hi⟩
    bfrag wideLt_bwp (by wlt) (by wlt) (by wlt) (by wlt) with less hl
    bstep ok ho
    bstep lower hlow
    bstep upper hupp
    bstep v hv
    bstep next hnew
    bstep idx hidx
    bstep exp_ hexp
    refine .pure fun _ _ _ => ⟨by omega,⟨by dsimp only; omega,by dsimp only; omega⟩,?_⟩
    have pr : readWide V prod = 2^62 * 2^(j+1) := by
      unfold readWide
      rw [lo,hi,product,hu,hw,w64,w64,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 2^62 < 2^64 by decide),
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    have test : (V ok.id).getLsbD 0 = true ↔ j+1 ≤ Nat.log2 (readWide V s) - 62 := by
      rw [ho,BitVec.getLsbD_not]
      rw [pr] at hl
      change (! (V less.id).getLsbD 0) = true ↔ _
      rw [← exponent_test,← Nat.not_lt,← hl]
      cases (V less.id).getLsbD 0 <;> decide
    have value : (V v.id).toNat = readWide V s / 2^(j+1) % 2^64 := by
      rw [hv,hlow,hupp]; exact normalized_shift _ _ _ hk
    have idx_ : (V idx.id).toNat = j+1 := by rw [hidx,w64,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    dsimp only
    simp only [hexp,hnew,test]
    split
    · rename_i good
      simp only [exponent,Nat.min_eq_left good,idx_,value,and_self]
    · have same : exponent (readWide V s) (j+1) = exponent (readWide V s) j := by unfold exponent; omega
      rw [same]
      exact ⟨hm,hx⟩

/-- A sum of at most 512 word-sized exponentials fits in 73 bits.
Even a wrong, very small normalization cannot use the truncated high
word: the normalizer takes every applicable power through nine. -/
theorem norm_value {s x : Nat} (bounded : s < 2^73)
    (val : x = s / 2^(exponent s 9) % 2^64) (ok : x < 2^63) :
    exponent s 9 = Nat.log2 s - 62 ∧ x = s / 2^(Nat.log2 s - 62) := by
  have e : exponent s 9 = Nat.log2 s - 62 := by
    unfold exponent
    apply Nat.min_eq_right
    by_cases high : Nat.log2 s - 62 ≤ 9
    · exact high
    have big : 2^72 ≤ s := by
      rw [show 72 = 62 + (9+1) by decide, Nat.pow_add,exponent_test]
      omega
    have top : exponent s 9 = 9 := Nat.min_eq_left (by omega)
    rw [top, Nat.mod_eq_of_lt (by omega)] at val
    omega
  refine ⟨e,?_⟩
  rw [e] at val
  rw [val, Nat.mod_eq_of_lt]
  apply Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _) |>.mpr
  rw [← Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))

def charge (b s : Nat) := (b * ScoringDealer.log2Ceil s + (2^62-1)) / 2^62

theorem charge_eq (b s : Nat) :
    charge b s = b * (s.log2-62) +
      (b * ((ScoringDealer.logPrefix (s / 2^(s.log2-62)) 62).1 + ScoringDealer.logSlack) + (2^62-1)) / 2^62 := by
  unfold charge ScoringDealer.log2Ceil ScoringDealer.one
  rw [Nat.add_assoc _ _ ScoringDealer.logSlack,Nat.mul_add,← Nat.mul_assoc b (s.log2-62) (2^62),
    Nat.add_assoc,Nat.add_comm (_ * 2^62),Nat.add_mul_div_right _ _ (by decide : 0 < 2^62),Nat.add_comm]

theorem cost_bwp {b : U} {s : Wide} (hb : b.id < n) (ha : s.1.id < n) (ha' : s.2.id < n) :
    SemBWP mem sponge CallOk V g true n es (cost b s) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (readWide V s < 2^73 → (V r.id).toNat = charge (V b.id).toNat (readWide V s))) := by
  unfold cost lit
  bstep z hz
  bstep unit hu
  refine (normM_bwp hu hz 9 (by decide) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro norm _ _ _ ⟨_,⟨_,_⟩,hn,hx⟩
  try dsimp only
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,lowX⟩
  bstep lim hl
  bstep check top
  refine (logM_bwp hz 62 (by decide) (by wlt) (by wlt)).step ?_
  intro log _ _ _ ⟨_,⟨_,_⟩,logEq⟩
  try dsimp only
  bstep slack hs
  bfrag Ladder.plus_bwp (by wlt) (by wlt) with q hq
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro prod _ _ _ ⟨_,⟨_,_⟩,pl,ph⟩
  bstep up hUp
  refine (Gauge.widen_bwp (by wlt)).step ?_
  intro w _ _ _ ⟨_,⟨_,_⟩,hw⟩
  refine (wideAdd_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro rounded _ _ _ ⟨_,⟨_,_⟩,hr⟩
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro integer _ _ _ ⟨_,⟨_,_⟩,il,ih⟩
  bstep _fits fits
  bfrag shr62_bwp (by wlt) (by wlt) with frac hf
  refine (Ladder.plus_bwp (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ ⟨_,lr,he⟩
  refine ⟨by omega,lr,fun bounded => ?_⟩
  rw [hl] at top
  obtain ⟨e1,e2⟩ := norm_value bounded hx top
  rw [e1] at hn
  have integral := product (V b.id) (V norm.1.id)
  rw [← il,← ih, fits,hz,hn] at integral
  have i : (V integer.1.id).toNat = (V b.id).toNat * (Nat.log2 (readWide V s)-62) := by
    simpa [join,w64] using integral
  have l := congrArg Prod.fst logEq
  dsimp only at l
  rw [e2] at l
  rw [l,hs] at hq
  have pr : readWide V prod = (V b.id).toNat * (V q.id).toNat := by
    unfold readWide
    rw [pl,ph,product]
  rw [he,i,hf,hr,pr,hw,hUp,hq,charge_eq]
  rfl

#assert_std_axioms normM_bwp cost_bwp

end Dealer
end PanZk.Zkvm.GeneralVenueBook
