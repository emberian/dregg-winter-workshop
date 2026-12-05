module
/-
# Qsag.Protocol.Aggregation.RateHalfWhirCertCore — Generic Multi-Stage Sliced-CWYZ26 `WhirScheduleCert` Builder

Parametric constructive certification engine for multi-stage, multi-fold (`foldK ≥ 1`) quintic WHIR
schedules over `QuinticGoldilocks` at full packed round challenge width `rateHalfChallengeBits = 20240`:

1. **Symbolic Antipodal Coset Chains (`bitRev`, `antipodalDom`):**
   Constructs `IsAntipodalDomainPair (antipodalDom (s + 1)) (antipodalDom s)` symbolically for every
   `s + 1 ≤ 32` without materializing large domain lists in the kernel, together with the exact
   strided-to-adjacent bijection `adjToStrided` / `stridedToAdj` matching `ClosedWhir.stageQueries`.
2. **Full-Width 4-Challenge Quad Sampler (`rhField_quad_mass`) & General Kernel Combiner (`combineKernel`):**
   Lifts `[CWYZ26]` `sliced_singleStep_bridge_four_challenge_bound` over `quadPool quinticPool`
   into the 4 disjoint 400-bit field slices of a full-width round challenge.
3. **Distinct-Fiber Lehmer Sampler (`lehmerTuple`, `whirDistinctPosition`):**
   Samples distinct fiber positions without replacement from bits `≥ 2000` of each round challenge,
   achieving the exact `affineFallingFactorial` query bound (`whirDistinctPosition_all_good_mass`),
   and pairing with a negative control showing 400-bit seeds collapse positions deterministically.
-/

public import Qsag.Coding.Cwyz26
public import Qsag.Math.Counting
public import Qsag.Protocol.Aggregation.ClosedWhirSchedule
public import Qsag.Protocol.Aggregation.QuinticMultiStageWhir
public import Qsag.Protocol.Aggregation.ZkHemV2PackedFiberCerts
import Qsag.Coding.GuruswamiSudan
import Qsag.Coding.ReedSolomon
import Qsag.Math.CoeffPoly
import Qsag.Math.Tactic.CommRing
import Qsag.Protocol.Aggregation.HemRbrSoundness
import Qsag.Protocol.Aggregation.MultiRoundFsQrom
import Qsag.Tactic.AssuranceKit

public section
attribute [-instance] Fin.instLinearOrderPackage

namespace Qsag.RateHalfCertCore

open Qsag Qsag.ClosedFs Qsag.ClosedWhir Qsag.ZkHemV2Cert Qsag.ZkHemV2Packed Qsag.SuccinctWhirAgg

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 100000
set_option maxRecDepth 16384

local notation "K" => QuinticGoldilocks
local infixl:65 " +ᵍ " => CommRingOps.add
local infixl:65 " -ᵍ " => CommRingOps.sub
local infixl:70 " *ᵍ " => CommRingOps.mul

private theorem qsum_congr_len {m n : Nat} (h : m = n) (f : Fin m → Nat) (g : Fin n → Nat)
    (hfg : ∀ (i : Fin m) (j : Fin n), i.1 = j.1 → f i = g j) :
    qsum m f = qsum n g := by
  subst h
  exact qsum_congr (fun i => hfg i i rfl)

/-! ## §1. Bit-Reversal, Symbolic Antipodal Cosets & Strided/Adjacent Bijection -/

/-- `s`-bit reversal of `j`. -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, j => (j % 2) * 2 ^ s + bitRev s (j / 2)

theorem bitRev_lt : ∀ (s j : Nat), bitRev s j < 2 ^ s
  | 0, _ => Nat.zero_lt_one
  | s + 1, j => by
    change (j % 2) * 2 ^ s + bitRev s (j / 2) < 2 ^ (s + 1)
    have ih := bitRev_lt s (j / 2)
    rw [Nat.pow_succ']
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · rw [h0, Nat.zero_mul, Nat.zero_add]; omega
    · rw [h1, Nat.one_mul]; omega

theorem bitRev_inj : ∀ (s : Nat) {a b : Nat},
    a < 2 ^ s → b < 2 ^ s → bitRev s a = bitRev s b → a = b
  | 0, a, b, ha, hb, _ => by omega
  | s + 1, a, b, ha, hb, he => by
    change (a % 2) * 2 ^ s + bitRev s (a / 2) = (b % 2) * 2 ^ s + bitRev s (b / 2) at he
    have hra := bitRev_lt s (a / 2)
    have hrb := bitRev_lt s (b / 2)
    have hmod : a % 2 = b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · rw [ha0, hb0]
      · rw [ha0, hb1, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at he; omega
      · rw [ha1, hb0, Nat.one_mul, Nat.zero_mul, Nat.zero_add] at he; omega
      · rw [ha1, hb1]
    have hrec : bitRev s (a / 2) = bitRev s (b / 2) := by
      rw [hmod] at he; exact Nat.add_left_cancel he
    have ha' : a / 2 < 2 ^ s := by rw [Nat.pow_succ'] at ha; omega
    have hb' : b / 2 < 2 ^ s := by rw [Nat.pow_succ'] at hb; omega
    have hdiv := bitRev_inj s ha' hb' hrec
    omega

theorem bitRev_shift (s j : Nat) :
    bitRev (s + 1) (2 * j) = bitRev s j ∧
    bitRev (s + 1) (2 * j + 1) = 2 ^ s + bitRev s j := by
  constructor
  · change (2 * j) % 2 * 2 ^ s + bitRev s ((2 * j) / 2) = bitRev s j
    have hm : (2 * j) % 2 = 0 := by omega
    have hd : (2 * j) / 2 = j := by omega
    rw [hm, hd, Nat.zero_mul, Nat.zero_add]
  · change (2 * j + 1) % 2 * 2 ^ s + bitRev s ((2 * j + 1) / 2) = 2 ^ s + bitRev s j
    have hm : (2 * j + 1) % 2 = 1 := by omega
    have hd : (2 * j + 1) / 2 = j := by omega
    rw [hm, hd, Nat.one_mul]

private theorem bitRev_add_high : ∀ (s j b : Nat), j < 2 ^ s → b < 2 →
    bitRev (s + 1) (j + b * 2 ^ s) = bitRev s j * 2 + b
  | 0, j, b, hj, hb => by
    have hj0 : j = 0 := by omega
    subst hj0
    change (0 + b * 2 ^ 0) % 2 * 2 ^ 0 + bitRev 0 ((0 + b * 2 ^ 0) / 2) = 0 * 2 + b
    have hm : (0 + b * 2 ^ 0) % 2 = b := by rw [Nat.pow_zero, Nat.mul_one, Nat.zero_add]; omega
    have hz : bitRev 0 ((0 + b * 2 ^ 0) / 2) = 0 := rfl
    rw [hm, hz, Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
  | s + 1, j, b, hj, hb => by
    change (j + b * 2 ^ (s + 1)) % 2 * 2 ^ (s + 1) + bitRev (s + 1) ((j + b * 2 ^ (s + 1)) / 2) =
      ((j % 2) * 2 ^ s + bitRev s (j / 2)) * 2 + b
    have hj2 : j / 2 < 2 ^ s := by rw [Nat.pow_succ'] at hj; omega
    have hmod : (j + b * 2 ^ (s + 1)) % 2 = j % 2 := by
      rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hdiv : (j + b * 2 ^ (s + 1)) / 2 = j / 2 + b * 2 ^ s := by
      rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [hmod, hdiv, bitRev_add_high s (j / 2) b hj2 hb, Nat.pow_succ, Nat.add_mul,
        ← Nat.mul_assoc, Nat.add_assoc]

theorem bitRev_invol : ∀ (s j : Nat), j < 2 ^ s → bitRev s (bitRev s j) = j
  | 0, j, hj => by change 0 = j; omega
  | s + 1, j, hj => by
    have hj2 : j / 2 < 2 ^ s := by rw [Nat.pow_succ'] at hj; omega
    have hm : j % 2 < 2 := Nat.mod_lt j (by decide)
    have hstep : bitRev (s + 1) j = bitRev s (j / 2) + (j % 2) * 2 ^ s := by
      change (j % 2) * 2 ^ s + bitRev s (j / 2) = _
      exact Nat.add_comm _ _
    rw [hstep, bitRev_add_high s (bitRev s (j / 2)) (j % 2) (bitRev_lt s (j / 2)) hm,
        bitRev_invol s (j / 2) hj2]
    omega

/-- Two-adic coset point `ω_s^j` embedded in `QuinticGoldilocks`. -/
def rhCosetPt (s j : Nat) : K :=
  QuinticGoldilocks.ofBase (ZkHemV2.fpow (ZkHemV2.twoAdicElem s) j)

theorem rhCosetPt_ne_zero (s j : Nat) (hs : s ≤ 32) : rhCosetPt s j ≠ CommRingOps.zero := by
  unfold rhCosetPt
  rw [← QuinticGoldilocks.ofBase_zero]
  exact fun h => ZkHemV2.fpow_ne_zero (ZkHemV2.twoAdicElem_ne_zero s hs) j
    (QuinticGoldilocks.ofBase_injective h)

theorem rhCosetPt_antipode (s j : Nat) (hs : s + 1 ≤ 32) :
    rhCosetPt (s + 1) (2 ^ s + j) = CommRingOps.neg (rhCosetPt (s + 1) j) := by
  unfold rhCosetPt
  rw [ZkHemV2.fpow_add, ZkHemV2.twoAdicElem_half_pow s hs,
      QuinticGoldilocks.ofBase_mul, QuinticGoldilocks.ofBase_neg, QuinticGoldilocks.ofBase_one]
  constructive_ring

theorem rhCosetPt_sq (s j : Nat) (hs : s + 1 ≤ 32) :
    rhCosetPt (s + 1) j *ᵍ rhCosetPt (s + 1) j = rhCosetPt s j := by
  unfold rhCosetPt
  rw [← QuinticGoldilocks.ofBase_mul, ← ZkHemV2.fpow_mul_base, ZkHemV2.twoAdicElem_sq s hs]

/-- Symbolic bit-reversed coset of size `2^s` forming a squaring-compatible antipodal tower. -/
def antipodalDom (s : Nat) : List K :=
  (List.range (2 ^ s)).map (fun j => rhCosetPt s (bitRev s j))

theorem antipodalDom_length (s : Nat) : (antipodalDom s).length = 2 ^ s := by
  unfold antipodalDom; rw [List.length_map, List.length_range]

theorem antipodalDom_getD (s j : Nat) (dflt : K) (hj : j < 2 ^ s) :
    (antipodalDom s).getD j dflt = rhCosetPt s (bitRev s j) := by
  unfold antipodalDom
  have hlt : j < (List.range (2 ^ s)).length := by rw [List.length_range]; exact hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
      List.getElem_range]
  rfl

private theorem rhCosetPt_inj_lt (s : Nat) (hs : s ≤ 32) {a b : Nat}
    (ha : a < 2 ^ s) (hb : b < 2 ^ s) (he : rhCosetPt s a = rhCosetPt s b) : a = b := by
  have hnd := ZkHemV2.twoAdicCoset_nodup s hs
  rw [ZkHemV2.twoAdicCoset_eq_map] at hnd
  have hlen : ((List.range (2 ^ s)).map (ZkHemV2.fpow (ZkHemV2.twoAdicElem s))).length = 2 ^ s := by
    rw [List.length_map, List.length_range]
  let ia : Fin ((List.range (2 ^ s)).map (ZkHemV2.fpow (ZkHemV2.twoAdicElem s))).length := ⟨a, hlen.symm ▸ ha⟩
  let ib : Fin ((List.range (2 ^ s)).map (ZkHemV2.fpow (ZkHemV2.twoAdicElem s))).length := ⟨b, hlen.symm ▸ hb⟩
  have hget : ((List.range (2 ^ s)).map (ZkHemV2.fpow (ZkHemV2.twoAdicElem s))).get ia =
      ((List.range (2 ^ s)).map (ZkHemV2.fpow (ZkHemV2.twoAdicElem s))).get ib := by
    change ((List.range (2 ^ s)).map _)[a] = ((List.range (2 ^ s)).map _)[b]
    simp only [List.getElem_map, List.getElem_range]
    exact QuinticGoldilocks.ofBase_injective he
  exact congrArg Fin.val (nodup_get_inj hnd hget)

private theorem nodup_map_inj_range {α : Type} (n : Nat) (f : Nat → α)
    (hinj : ∀ a b, a < n → b < n → f a = f b → a = b) : ((List.range n).map f).Nodup := by
  have haux : ∀ k, k ≤ n → ((List.range k).map f).Nodup := by
    intro k
    induction k with
    | zero => intro _; exact .nil
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨ih (by omega), List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy hEq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have haLt := List.mem_range.mp ha
      rcases List.mem_cons.mp hy with rfl | hnil
      · have := hinj a k (by omega) (by omega) hEq; omega
      · exact nomatch hnil
  exact haux n (Nat.le_refl n)

theorem antipodalDom_nodup (s : Nat) (hs : s ≤ 32) : (antipodalDom s).Nodup := by
  unfold antipodalDom
  refine nodup_map_inj_range (2 ^ s) _ (fun a b ha hb hEq => ?_)
  exact bitRev_inj s ha hb (rhCosetPt_inj_lt s hs (bitRev_lt s a) (bitRev_lt s b) hEq)

/-- Symbolic antipodal domain pair `antipodalDom (s + 1) → antipodalDom s` for all `s + 1 ≤ 32`. -/
theorem antipodalDom_pair (s : Nat) (hs : s + 1 ≤ 32) :
    IsAntipodalDomainPair (antipodalDom (s + 1)) (antipodalDom s) where
  nodup_in := antipodalDom_nodup (s + 1) hs
  nodup_out := antipodalDom_nodup s (by omega)
  len_eq := by rw [antipodalDom_length, antipodalDom_length, Nat.pow_succ']
  two_ne_zero := by decide +kernel
  even_nz := fun idx hidx => by
    rw [antipodalDom_length] at hidx
    have h2 : 2 * idx < 2 ^ (s + 1) := by rw [Nat.pow_succ']; omega
    rw [antipodalDom_getD (s + 1) (2 * idx) CommRingOps.one h2]
    exact rhCosetPt_ne_zero (s + 1) _ hs
  odd_neg := fun idx hidx => by
    rw [antipodalDom_length] at hidx
    have h2 : 2 * idx < 2 ^ (s + 1) := by rw [Nat.pow_succ']; omega
    have h21 : 2 * idx + 1 < 2 ^ (s + 1) := by rw [Nat.pow_succ']; omega
    rw [antipodalDom_getD (s + 1) (2 * idx + 1) CommRingOps.zero h21,
        antipodalDom_getD (s + 1) (2 * idx) CommRingOps.one h2,
        (bitRev_shift s idx).1, (bitRev_shift s idx).2]
    exact rhCosetPt_antipode s (bitRev s idx) hs
  sq_eq := fun idx hidx => by
    rw [antipodalDom_length] at hidx
    have h2 : 2 * idx < 2 ^ (s + 1) := by rw [Nat.pow_succ']; omega
    rw [antipodalDom_getD s idx CommRingOps.zero hidx,
        antipodalDom_getD (s + 1) (2 * idx) CommRingOps.one h2,
        (bitRev_shift s idx).1]
    exact (rhCosetPt_sq s (bitRev s idx) hs).symm

/-- Map an adjacent index `idx < 2^(s + k)` to its strided table position `pos + b * 2^s`. -/
def adjToStrided (k s idx : Nat) : Nat :=
  (idx / 2 ^ k) + bitRev k (idx % 2 ^ k) * 2 ^ s

/-- Inverse map from strided table position `p < 2^(s + k)` to adjacent index `pos * 2^k + bitRev k b`. -/
def stridedToAdj (k s p : Nat) : Nat :=
  (p % 2 ^ s) * 2 ^ k + bitRev k (p / 2 ^ s)

/-- Stage oracle in adjacent-antipode indexing, backed by a strided table. -/
def stageAdjOracle (k s : Nat) (tbl : Nat → K) (idx : Nat) : K :=
  tbl (adjToStrided k s idx)

theorem adjToStrided_lt (k s idx : Nat) (h : idx < 2 ^ (s + k)) :
    adjToStrided k s idx < 2 ^ (s + k) := by
  unfold adjToStrided
  rw [Nat.pow_add] at h ⊢
  have hq : idx / 2 ^ k < 2 ^ s := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr h
  have hb : bitRev k (idx % 2 ^ k) < 2 ^ k := bitRev_lt k _
  have h1 : bitRev k (idx % 2 ^ k) + 1 ≤ 2 ^ k := hb
  calc idx / 2 ^ k + bitRev k (idx % 2 ^ k) * 2 ^ s
      < 2 ^ s + bitRev k (idx % 2 ^ k) * 2 ^ s := Nat.add_lt_add_right hq _
    _ = (bitRev k (idx % 2 ^ k) + 1) * 2 ^ s := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ 2 ^ k * 2 ^ s := Nat.mul_le_mul_right _ h1
    _ = 2 ^ s * 2 ^ k := Nat.mul_comm _ _

theorem stridedToAdj_lt (k s p : Nat) : stridedToAdj k s p < 2 ^ (s + k) := by
  unfold stridedToAdj
  rw [Nat.pow_add]
  have hp : p % 2 ^ s < 2 ^ s := Nat.mod_lt p (Nat.two_pow_pos s)
  have hb : bitRev k (p / 2 ^ s) < 2 ^ k := bitRev_lt k _
  have h1 : p % 2 ^ s + 1 ≤ 2 ^ s := hp
  calc p % 2 ^ s * 2 ^ k + bitRev k (p / 2 ^ s)
      < p % 2 ^ s * 2 ^ k + 2 ^ k := Nat.add_lt_add_left hb _
    _ = (p % 2 ^ s + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ s * 2 ^ k := Nat.mul_le_mul_right _ h1

theorem stridedToAdj_adjToStrided (k s idx : Nat) (h : idx < 2 ^ (s + k)) :
    stridedToAdj k s (adjToStrided k s idx) = idx := by
  unfold stridedToAdj adjToStrided
  rw [Nat.pow_add] at h
  have hq : idx / 2 ^ k < 2 ^ s := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr h
  have hmod : (idx / 2 ^ k + bitRev k (idx % 2 ^ k) * 2 ^ s) % 2 ^ s = idx / 2 ^ k := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have hdiv : (idx / 2 ^ k + bitRev k (idx % 2 ^ k) * 2 ^ s) / 2 ^ s = bitRev k (idx % 2 ^ k) := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hq, Nat.zero_add]
  rw [hmod, hdiv, bitRev_invol k (idx % 2 ^ k) (Nat.mod_lt idx (Nat.two_pow_pos k)),
      Nat.mul_comm (idx / 2 ^ k) (2 ^ k)]
  exact Nat.div_add_mod idx (2 ^ k)

theorem adjToStrided_stridedToAdj (k s p : Nat) (h : p < 2 ^ (s + k)) :
    adjToStrided k s (stridedToAdj k s p) = p := by
  unfold adjToStrided stridedToAdj
  rw [Nat.pow_add] at h
  have hq : p / 2 ^ s < 2 ^ k := by
    rw [Nat.mul_comm] at h
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr h
  have hbr : bitRev k (p / 2 ^ s) < 2 ^ k := bitRev_lt k _
  have hdiv : (p % 2 ^ s * 2 ^ k + bitRev k (p / 2 ^ s)) / 2 ^ k = p % 2 ^ s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hbr, Nat.zero_add]
  have hmod : (p % 2 ^ s * 2 ^ k + bitRev k (p / 2 ^ s)) % 2 ^ k = bitRev k (p / 2 ^ s) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbr]
  rw [hdiv, hmod, bitRev_invol k (p / 2 ^ s) hq, Nat.add_comm, Nat.mul_comm (p / 2 ^ s) (2 ^ s)]
  exact Nat.div_add_mod p (2 ^ s)

/-- Bijection of Boolean filter counts on `List.range N`. -/
theorem filter_range_bijection (N : Nat) (f g : Nat → Nat) (p q : Nat → Bool)
    (hf : ∀ i < N, f i < N) (hg : ∀ j < N, g j < N)
    (hfg : ∀ i < N, g (f i) = i) (hgf : ∀ j < N, f (g j) = j)
    (hpq : ∀ i < N, p i = q (f i)) :
    ((List.range N).filter p).length = ((List.range N).filter q).length := by
  have hle : ∀ (a b : Nat → Bool) (φ : Nat → Nat),
      (∀ i < N, φ i < N) →
      (∀ i j, i < N → j < N → φ i = φ j → i = j) →
      (∀ i < N, a i = true → b (φ i) = true) →
      ((List.range N).filter a).length ≤ ((List.range N).filter b).length := by
    intro a b φ hφ hInj hab
    have hnd : (((List.range N).filter a).map φ).Nodup := by
      refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy hne hEq => ?_)
        (List.Pairwise.filter a (Constructive.nodup_range N)))
      exact hne (hInj x y (List.mem_range.mp (List.mem_filter.mp hx).1)
        (List.mem_range.mp (List.mem_filter.mp hy).1) hEq)
    have hsub := nodup_length_le_of_subset (M := (List.range N).filter b) hnd (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hxR, hxa⟩ := List.mem_filter.mp hx
      have hxLt := List.mem_range.mp hxR
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hφ x hxLt), hab x hxLt hxa⟩)
    rwa [List.length_map] at hsub
  refine Nat.le_antisymm
    (hle p q f hf (fun i j hi hj h => by rw [← hfg i hi, ← hfg j hj, h])
      (fun i hi hp => by rw [← hpq i hi]; exact hp))
    (hle q p g hg (fun i j hi hj h => by rw [← hgf i hi, ← hgf j hj, h])
      (fun j hj hq => by rw [hpq (g j) (hg j hj), hgf j hj]; exact hq))

/-- Exact agreement-count bridge between `hemCosetAgreeCount` on `antipodalDom (s + k)` and
    `agreeCount` in strided table order. -/
theorem stageAdj_agreeCount_eq (k s : Nat) (env : WhirEnv K) (table P : List K)
    (hdom : ∀ p < 2 ^ (s + k),
      env.domPt 0 p = rhCosetPt (s + k) (bitRev (s + k) (stridedToAdj k s p))) :
    hemCosetAgreeCount (antipodalDom (s + k))
      (stageAdjOracle k s (fun p => table.getD p CommRingOps.zero)) P =
    agreeCount env (2 ^ k * 2 ^ s) table P := by
  have hPow : 2 ^ k * 2 ^ s = 2 ^ (s + k) := by rw [Nat.pow_add, Nat.mul_comm]
  unfold agreeCount
  rw [hPow, hemCosetAgreeCount_def]
  rw [qsum_congr_len (antipodalDom_length (s + k)) _
      (fun i => if decide (RoundPoly.evalCoeffs P (rhCosetPt (s + k) (bitRev (s + k) i.1)) =
        table.getD (adjToStrided k s i.1) CommRingOps.zero) = true then 1 else 0)
      (fun i j hij => by
        rw [← list_getD_eq_get (antipodalDom (s + k)) CommRingOps.zero i, hij,
            antipodalDom_getD (s + k) j.1 CommRingOps.zero j.2]
        unfold stageAdjOracle
        by_cases he : table.getD (adjToStrided k s j.1) CommRingOps.zero =
            RoundPoly.evalCoeffs P (rhCosetPt (s + k) (bitRev (s + k) j.1))
        · rw [ite_eq_left he, ite_eq_left (decide_eq_true he.symm)]
        · have he' : RoundPoly.evalCoeffs P (rhCosetPt (s + k) (bitRev (s + k) j.1)) ≠
              table.getD (adjToStrided k s j.1) CommRingOps.zero := fun h => he h.symm
          rw [ite_eq_right he, ite_eq_right (by rw [decide_eq_false he']; exact Bool.false_ne_true)])]
  rw [← filter_range_length_qsum (fun p => decide (RoundPoly.evalCoeffs P (rhCosetPt (s + k) (bitRev (s + k) p)) =
      table.getD (adjToStrided k s p) CommRingOps.zero)) (2 ^ (s + k))]
  exact filter_range_bijection (2 ^ (s + k)) (adjToStrided k s) (stridedToAdj k s) _ _
    (adjToStrided_lt k s) (fun j _ => stridedToAdj_lt k s j)
    (stridedToAdj_adjToStrided k s) (adjToStrided_stridedToAdj k s)
    (fun i hi => by
      rw [hdom (adjToStrided k s i) (adjToStrided_lt k s i hi),
          stridedToAdj_adjToStrided k s i hi])

/-! ## §2. General Polynomial Evaluation Kernel & Combiner -/

def evalVecLenGo : Nat → K → K → List K
  | 0, _, _ => []
  | n + 1, x, cur => cur :: evalVecLenGo n x (cur *ᵍ x)

/-- Length-`len` evaluation vector `[1, x, x^2, ..., x^(len - 1)]`. -/
def evalVecLen (len : Nat) (x : K) : List K :=
  evalVecLenGo len x CommRingOps.one

theorem evalVecLenGo_length : ∀ (len : Nat) (x cur : K), (evalVecLenGo len x cur).length = len
  | 0, _, _ => rfl
  | n + 1, x, cur => by
    simp only [evalVecLenGo, List.length_cons, evalVecLenGo_length n x (cur *ᵍ x)]

theorem evalVecLen_length (len : Nat) (x : K) : (evalVecLen len x).length = len :=
  evalVecLenGo_length len x CommRingOps.one

private theorem ringDot_evalVecLenGo :
    ∀ (P : List K) (len : Nat) (x cur : K), P.length ≤ len →
      ringDot P (evalVecLenGo len x cur) = cur *ᵍ RoundPoly.evalCoeffs P x
  | [], _, x, cur, _ => by
    rw [ringDot_nil_left, RoundPoly.evalCoeffs_nil, LawfulCommRing.mul_zero]
  | _ :: _, 0, _, _, h => nomatch h
  | c :: cs, n + 1, x, cur, h => by
    unfold evalVecLenGo
    rw [ringDot_cons_cons, ringDot_evalVecLenGo cs n x (cur *ᵍ x) (Nat.le_of_succ_le_succ h),
        RoundPoly.evalCoeffs_cons]
    constructive_ring

theorem ringDot_evalVecLen (P : List K) (len : Nat) (hP : P.length ≤ len) (x : K) :
    ringDot P (evalVecLen len x) = RoundPoly.evalCoeffs P x := by
  unfold evalVecLen
  rw [ringDot_evalVecLenGo P len x CommRingOps.one hP, LawfulCommRing.one_mul]

/-- Fold evaluation points `pts` into a kernel `Kvec` with powers of `γ`, preserving `Kvec.length`. -/
def combineKernel (Kvec : List K) (γ : K) (pts : List K) : List K :=
  (pts.foldl (fun (acc : List K × K) pt =>
    (List.zipWith CommRingOps.add acc.1 ((evalVecLen Kvec.length pt).map (CommRingOps.mul acc.2)),
     acc.2 *ᵍ γ)) (Kvec, γ)).1

private theorem length_zipWith_add (u v : List K) (h : u.length = v.length) :
    (List.zipWith CommRingOps.add u v).length = u.length := by
  rw [List.length_zipWith, h, Nat.min_self]

private theorem ringDot_zipWith_add :
    ∀ (P u v : List K), u.length = v.length →
      ringDot P (List.zipWith CommRingOps.add u v) = ringDot P u +ᵍ ringDot P v
  | [], _, _, _ => by rw [ringDot_nil_left, ringDot_nil_left, ringDot_nil_left, LawfulCommRing.add_zero]
  | _ :: _, [], [], _ => by
    simp only [List.zipWith_nil_left, ringDot_nil_right, LawfulCommRing.add_zero]
  | _ :: _, _ :: _, [], h => nomatch h
  | _ :: _, [], _ :: _, h => nomatch h
  | c :: cs, a :: as, b :: bs, h => by
    simp only [List.zipWith_cons_cons, ringDot_cons_cons]
    rw [ringDot_zipWith_add cs as bs (Nat.succ.inj h)]
    constructive_ring

private theorem ringDot_map_mul_right (s : K) :
    ∀ (P u : List K), ringDot P (u.map (CommRingOps.mul s)) = s *ᵍ ringDot P u
  | [], _ => by rw [ringDot_nil_left, ringDot_nil_left, LawfulCommRing.mul_zero]
  | _ :: _, [] => by simp only [List.map_nil, ringDot_nil_right, LawfulCommRing.mul_zero]
  | c :: cs, a :: as => by
    simp only [List.map_cons, ringDot_cons_cons, ringDot_map_mul_right s cs as]
    constructive_ring

private theorem combineKernel_foldl_spec (len : Nat) (γ : K) :
    ∀ (pts : List K) (accK : List K) (wt : K),
      accK.length = len →
      let res := pts.foldl (fun (acc : List K × K) pt =>
        (List.zipWith CommRingOps.add acc.1 ((evalVecLen len pt).map (CommRingOps.mul acc.2)),
         acc.2 *ᵍ γ)) (accK, wt)
      res.1.length = len ∧
      ∀ P : List K, P.length ≤ len →
        ringDot P res.1 =
          ((pts.map (RoundPoly.evalCoeffs P)).foldl
            (fun (a : K × K) v => (a.1 +ᵍ a.2 *ᵍ v, a.2 *ᵍ γ)) (ringDot P accK, wt)).1
  | [], accK, wt, hLen => ⟨hLen, fun _ _ => rfl⟩
  | pt :: rest, accK, wt, hLen => by
    have hVLen : ((evalVecLen len pt).map (CommRingOps.mul wt)).length = len := by
      rw [List.length_map, evalVecLen_length]
    have hNextLen : (List.zipWith CommRingOps.add accK
        ((evalVecLen len pt).map (CommRingOps.mul wt))).length = len := by
      rw [length_zipWith_add _ _ (hLen.trans hVLen.symm), hLen]
    have ih := combineKernel_foldl_spec len γ rest
      (List.zipWith CommRingOps.add accK ((evalVecLen len pt).map (CommRingOps.mul wt)))
      (wt *ᵍ γ) hNextLen
    refine ⟨ih.1, fun P hP => ?_⟩
    show ringDot P _ =
      ((RoundPoly.evalCoeffs P pt :: rest.map (RoundPoly.evalCoeffs P)).foldl
        (fun (a : K × K) v => (a.1 +ᵍ a.2 *ᵍ v, a.2 *ᵍ γ)) (ringDot P accK, wt)).1
    rw [List.foldl_cons, List.foldl_cons, ih.2 P hP, ringDot_zipWith_add P _ _ (hLen.trans hVLen.symm),
        ringDot_map_mul_right wt P _, ringDot_evalVecLen P len hP pt]

theorem combineKernel_length (Kvec : List K) (γ : K) (pts : List K) :
    (combineKernel Kvec γ pts).length = Kvec.length :=
  (combineKernel_foldl_spec Kvec.length γ pts Kvec γ rfl).1

theorem ringDot_combineKernel (P Kvec : List K) (hP : P.length ≤ Kvec.length) (γ : K)
    (pts : List K) :
    ringDot P (combineKernel Kvec γ pts) =
      combineClaim (ringDot P Kvec) γ (pts.map (RoundPoly.evalCoeffs P)) := by
  have h := (combineKernel_foldl_spec Kvec.length γ pts Kvec γ rfl).2 P hP
  unfold combineKernel
  rw [h, combineClaim.public_eq_1]

private theorem evalCoeffs_sub_zipWith (γ : K) :
    ∀ (xs ys : List K), xs.length = ys.length →
      RoundPoly.evalCoeffs xs γ -ᵍ RoundPoly.evalCoeffs ys γ =
        RoundPoly.evalCoeffs (List.zipWith CommRingOps.sub xs ys) γ
  | [], [], _ => by simp only [List.zipWith_nil_left, RoundPoly.evalCoeffs_nil]; constructive_ring
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | x :: xs, y :: ys, h => by
    simp only [List.zipWith_cons_cons, RoundPoly.evalCoeffs_cons]
    have ih := evalCoeffs_sub_zipWith γ xs ys (Nat.succ.inj h)
    calc (x +ᵍ γ *ᵍ RoundPoly.evalCoeffs xs γ) -ᵍ (y +ᵍ γ *ᵍ RoundPoly.evalCoeffs ys γ)
        = (x -ᵍ y) +ᵍ γ *ᵍ (RoundPoly.evalCoeffs xs γ -ᵍ RoundPoly.evalCoeffs ys γ) := by
          constructive_ring
      _ = (x -ᵍ y) +ᵍ γ *ᵍ RoundPoly.evalCoeffs (List.zipWith CommRingOps.sub xs ys) γ := by rw [ih]

private theorem zipWith_sub_map_left (f : K → K) :
    ∀ (pts vs : List K),
      List.zipWith CommRingOps.sub (pts.map f) vs =
      List.zipWith (fun pt v => f pt -ᵍ v) pts vs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, v :: vs => by
    simp only [List.map_cons, List.zipWith_cons_cons, zipWith_sub_map_left f ps vs]

theorem combineKernel_diff_eval (P Kvec : List K) (hP : P.length ≤ Kvec.length)
    (cl γ : K) (pts vs : List K) (hLen : pts.length = vs.length) :
    ringDot P (combineKernel Kvec γ pts) -ᵍ combineClaim cl γ vs =
      RoundPoly.evalCoeffs
        ((ringDot P Kvec -ᵍ cl) ::
          List.zipWith (fun pt v => RoundPoly.evalCoeffs P pt -ᵍ v) pts vs) γ := by
  rw [ringDot_combineKernel P Kvec hP γ pts, combineClaim_eq_eval, combineClaim_eq_eval]
  have hZip := evalCoeffs_sub_zipWith γ
    (ringDot P Kvec :: pts.map (RoundPoly.evalCoeffs P)) (cl :: vs)
    (by simp [hLen])
  rw [hZip]
  simp only [List.zipWith_cons_cons, zipWith_sub_map_left]

/-- Initial evaluation-at-0 kernel `[1, 0, ..., 0]` of length `2^logCells + 2`. -/
def initKernel (logCells : Nat) : List K :=
  CommRingOps.one :: List.replicate (2 ^ logCells + 1) CommRingOps.zero

theorem initKernel_length (logCells : Nat) :
    (initKernel logCells).length = 2 ^ logCells + 2 := by
  unfold initKernel; simp

private theorem ringDot_replicate_zero :
    ∀ (P : List K) (n : Nat), ringDot P (List.replicate n CommRingOps.zero) = CommRingOps.zero
  | [], _ => ringDot_nil_left _
  | _ :: _, 0 => ringDot_nil_right _
  | c :: cs, n + 1 => by
    rw [List.replicate_succ, ringDot_cons_cons, ringDot_replicate_zero cs n]
    constructive_ring

theorem ringDot_initKernel (logCells : Nat) (P : List K) :
    ringDot P (initKernel logCells) = RoundPoly.evalCoeffs P CommRingOps.zero := by
  cases P with
  | nil => rw [ringDot_nil_left, RoundPoly.evalCoeffs_nil]
  | cons c cs =>
    unfold initKernel
    rw [ringDot_cons_cons, ringDot_replicate_zero cs _, RoundPoly.evalCoeffs_cons]
    constructive_ring

/-! ## §3. Full-Width 4-Challenge Quad & Single-Slot Field Mass Bounds -/

/-- Five disjoint 400-bit field squeezes matching `SuccinctWhirAgg.whirField`. -/
def rhField (c j : Nat) : K :=
  decodeQuintic400 ((c >>> (400 * (j % 5))) % 2 ^ 400)

/-- Canonical enumeration of `QuinticGoldilocks` in `decodeQuinticNat` order. -/
def quinticPool : List K :=
  (List.range quinticGoldilocksCard).map decodeQuinticNat

theorem quinticPool_length : quinticPool.length = quinticGoldilocksCard := by
  unfold quinticPool; rw [List.length_map, List.length_range]

theorem quinticPool_nodup : quinticPool.Nodup := by
  unfold quinticPool
  refine nodup_map_inj_range quinticGoldilocksCard decodeQuinticNat (fun a b ha hb hEq => ?_)
  have h := congrArg encodeQuinticNat hEq
  rwa [encodeQuinticNat_decodeQuinticNat ha, encodeQuinticNat_decodeQuinticNat hb] at h

theorem quinticPool_getD (i : Nat) (hi : i < quinticGoldilocksCard) :
    quinticPool.getD i CommRingOps.zero = decodeQuinticNat i := by
  unfold quinticPool
  have hlt : i < (List.range quinticGoldilocksCard).length := by rw [List.length_range]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
      List.getElem_range]
  rfl

private theorem qsum_le_extend_local {a b : Nat} (h : a ≤ b) (f : Nat → Nat) :
    qsum a (fun i => f i.1) ≤ qsum b (fun i => f i.1) := by
  have hb : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  rw [hb, qsum_split_add_p a f (b - a)]
  exact Nat.le_add_right _ _

private theorem qsum_mod_blocks_fn (M : Nat) (f : Nat → Nat) :
    ∀ Kblk : Nat, qsum (Kblk * M) (fun c => f (c.1 % M)) = Kblk * qsum M (fun i => f i.1)
  | 0 => by rw [Nat.zero_mul, Nat.zero_mul, qsum_zero]
  | Kblk + 1 => by
    rw [Nat.succ_mul, qsum_split_add_p (Kblk * M) (fun u => f (u % M)) M,
        qsum_mod_blocks_fn M f Kblk, Nat.succ_mul]
    have hTail : qsum M (fun j => f ((Kblk * M + j.1) % M)) = qsum M (fun i => f i.1) :=
      qsum_congr (fun j => by
        rw [Nat.add_comm (Kblk * M) j.1, Nat.mul_comm Kblk M, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt j.2])
    rw [hTail]

/-- General expectation transfer from `Fin N` through `decodeQuintic400` to `Fin (p^5)`. -/
theorem qsum_decodeQuintic400_le (N : Nat) (f : K → Nat) :
    qsum N (fun c => f (decodeQuintic400 c.1)) ≤
      (N / quinticGoldilocksCard + 1) * qsum quinticGoldilocksCard (fun i => f (decodeQuinticNat i.1)) := by
  let M := quinticGoldilocksCard
  have hM : 0 < M := quinticGoldilocksCard_pos
  have hNLe : N ≤ (N / M + 1) * M := by
    have hDiv := Nat.div_add_mod N M
    have hMod := Nat.mod_lt N hM
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / M) M]
    omega
  have hRew : qsum N (fun c => f (decodeQuintic400 c.1)) =
      qsum N (fun c => f (decodeQuinticNat (c.1 % M))) :=
    qsum_congr (fun c => by rw [decodeQuintic400.public_eq_1])
  rw [hRew]
  exact Nat.le_trans
    (qsum_le_extend_local hNLe (fun u => f (decodeQuinticNat (u % M))))
    (Nat.le_of_eq (qsum_mod_blocks_fn M (fun r => f (decodeQuinticNat r)) (N / M + 1)))

private theorem qsum_mul_left_local (m c : Nat) (f : Fin m → Nat) :
    qsum m (fun i => c * f i) = c * qsum m f := by
  induction m with
  | zero => rw [qsum_zero, qsum_zero, Nat.mul_zero]
  | succ m ih => rw [qsum_succ, qsum_succ, ih, Nat.mul_add]

private theorem qsum_mul_right_local (m c : Nat) (f : Fin m → Nat) :
    qsum m (fun i => f i * c) = qsum m f * c := by
  induction m with
  | zero => rw [qsum_zero, qsum_zero, Nat.zero_mul]
  | succ m ih => rw [qsum_succ, qsum_succ, ih, Nat.add_mul]

private theorem qsum_swap_local (m n : Nat) (g : Fin m → Fin n → Nat) :
    qsum m (fun i => qsum n (fun j => g i j)) = qsum n (fun j => qsum m (fun i => g i j)) := by
  induction m with
  | zero =>
    rw [qsum_zero]
    symm
    have hz : ∀ j : Fin n, qsum 0 (fun i => g i j) = 0 := fun _ => qsum_zero _
    rw [qsum_congr hz, qsum_const, Nat.mul_zero]
  | succ m ih =>
    rw [qsum_succ, ih]
    have hadd : ∀ j : Fin n, qsum (m + 1) (fun i => g i j) =
        g ⟨0, Nat.zero_lt_succ m⟩ j + qsum m (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ j) :=
      fun j => qsum_succ _ _
    rw [qsum_congr hadd, qsum_add]

private theorem rhField_slot_extract (c slot : Nat) (hslot : slot < 5) :
    rhField c slot = decodeQuintic400 ((c / 2 ^ (400 * slot)) % 2 ^ 400) := by
  unfold rhField
  rw [Nat.mod_eq_of_lt hslot, Nat.shiftRight_eq_div_pow]

/-- Exact coordinate indexing of `quadPool quinticPool`. -/
private theorem quadPool_quintic_get (i0 i1 i2 i3 : Nat)
    (h0 : i0 < quinticGoldilocksCard) (h1 : i1 < quinticGoldilocksCard)
    (h2 : i2 < quinticGoldilocksCard) (h3 : i3 < quinticGoldilocksCard) :
    let q := quinticGoldilocksCard
    let idx := ((i0 * q + i1) * q + i2) * q + i3
    ∃ hlt : idx < (quadPool quinticPool).length,
      (quadPool quinticPool).get ⟨idx, hlt⟩ =
        (decodeQuinticNat i0, decodeQuinticNat i1, decodeQuinticNat i2, decodeQuinticNat i3) := by
  intro q idx
  have hLen3 : (threePool quinticPool quinticPool).length = q * (q * q) := by
    rw [threePool_length, quinticPool_length]
  have hLen4 : (quadPool quinticPool).length = q ^ 4 := by
    rw [quadPool_length, quinticPool_length]
  have hlt2 : i2 * q + i3 < q * q := by
    have : i2 + 1 ≤ q := h2
    calc i2 * q + i3 < i2 * q + q := Nat.add_lt_add_left h3 _
      _ = (i2 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ q * q := Nat.mul_le_mul_right q this
  have hlt3 : i1 * (q * q) + (i2 * q + i3) < q * (q * q) := by
    have : i1 + 1 ≤ q := h1
    calc i1 * (q * q) + (i2 * q + i3) < i1 * (q * q) + q * q := Nat.add_lt_add_left hlt2 _
      _ = (i1 + 1) * (q * q) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ q * (q * q) := Nat.mul_le_mul_right (q * q) this
  have hIdxEq : idx = i0 * (q * (q * q)) + (i1 * (q * q) + (i2 * q + i3)) := by
    dsimp only [idx]
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hlt4 : idx < (quadPool quinticPool).length := by
    rw [hLen4, hIdxEq]
    have hq4 : q ^ 4 = q * (q * (q * q)) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      simp only [Nat.mul_assoc]
    rw [hq4]
    have : i0 + 1 ≤ q := h0
    calc i0 * (q * (q * q)) + (i1 * (q * q) + (i2 * q + i3))
        < i0 * (q * (q * q)) + q * (q * q) := Nat.add_lt_add_left hlt3 _
      _ = (i0 + 1) * (q * (q * q)) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ q * (q * (q * q)) := Nat.mul_le_mul_right _ this
  refine ⟨hlt4, ?_⟩
  let d0 : K := CommRingOps.zero
  let d4 : K × K × K × K := (d0, d0, d0, d0)
  let d3 : K × K × K := (d0, d0, d0)
  rw [← list_getD_eq_get (quadPool quinticPool) d4 ⟨idx, hlt4⟩]
  have hIdx1 : idx = i0 * (threePool quinticPool quinticPool).length + (i1 * (q * q) + (i2 * q + i3)) := by
    rw [hLen3]; exact hIdxEq
  conv => lhs; arg 1; rw [quadPool.public_eqs]
  rw [show (⟨idx, hlt4⟩ : Fin (quadPool quinticPool).length).1 =
        i0 * (threePool quinticPool quinticPool).length + (i1 * (q * q) + (i2 * q + i3)) from hIdx1,
      poolGrid_getD (fun φ (t : K × K × K) => (φ, t.1, t.2.1, t.2.2))
        (threePool quinticPool quinticPool) d0 d3 d4
        (i1 * (q * q) + (i2 * q + i3)) (by rw [hLen3]; exact hlt3)
        quinticPool i0 (by rw [quinticPool_length]; exact h0),
      quinticPool_getD i0 h0]
  have hLen2 : (prodPool quinticPool).length = q * q := by rw [prodPool_length, quinticPool_length]
  have hThree : (threePool quinticPool quinticPool).getD (i1 * (q * q) + (i2 * q + i3)) d3 =
      (decodeQuinticNat i1, decodeQuinticNat i2, decodeQuinticNat i3) := by
    conv => lhs; arg 1; rw [threePool.public_eqs]
    rw [show i1 * (q * q) + (i2 * q + i3) = i1 * (prodPool quinticPool).length + (i2 * q + i3) by rw [hLen2],
        poolGrid_getD (fun θ (p : K × K) => (θ, p.1, p.2))
          (prodPool quinticPool) d0 (d0, d0) d3
          (i2 * q + i3) (by rw [hLen2]; exact hlt2)
          quinticPool i1 (by rw [quinticPool_length]; exact h1),
        quinticPool_getD i1 h1,
        show i2 * q + i3 = i2 * quinticPool.length + i3 by rw [quinticPool_length],
        prodPool_getD_mul quinticPool d0 i2 i3
          (by rw [quinticPool_length]; exact h2) (by rw [quinticPool_length]; exact h3),
        quinticPool_getD i2 h2, quinticPool_getD i3 h3]
  rw [hThree]

/-- Lift any `quadPool quinticPool` cardinality bound `B` into the 4 disjoint 400-bit field slices
    `(rhField c 0, rhField c 1, rhField c 2, rhField c 3)` of a `(hi + 1600)`-bit challenge. -/
theorem rhField_quad_mass (hi B : Nat)
    (P : K → K → K → K → Bool)
    (hBound : ∀ L : List (Fin (quadPool quinticPool).length), L.Nodup →
      (∀ ch ∈ L, let q := (quadPool quinticPool).get ch; P q.1 q.2.1 q.2.2.1 q.2.2.2 = true) →
      L.length ≤ B) :
    qsum (2 ^ (hi + 1600)) (fun c =>
      if P (rhField c.1 0) (rhField c.1 1) (rhField c.1 2) (rhField c.1 3) = true
      then 1 else 0) ≤
      2 ^ hi * (B * (2 ^ 400 / quinticGoldilocksCard + 1) ^ 4) := by
  let W := 2 ^ 400
  have hWPos : 0 < W := Nat.two_pow_pos 400
  let R := W / quinticGoldilocksCard + 1
  let indP (a b c d : K) : Nat := if P a b c d = true then 1 else 0
  have hMod : ∀ c : Nat,
      indP (rhField c 0) (rhField c 1) (rhField c 2) (rhField c 3) =
      indP (decodeQuintic400 ((c % 2 ^ 1600) % W))
           (decodeQuintic400 (((c % 2 ^ 1600) / W) % W))
           (decodeQuintic400 ((((c % 2 ^ 1600) / W) / W) % W))
           (decodeQuintic400 (((((c % 2 ^ 1600) / W) / W) / W) % W)) := by
    intro c
    have hd1 : 2 ^ 400 ∣ 2 ^ 1600 := Nat.pow_dvd_pow 2 (by decide)
    have h0 : rhField c 0 = decodeQuintic400 ((c % 2 ^ 1600) % W) := by
      rw [rhField_slot_extract c 0 (by decide), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
          Nat.mod_mod_of_dvd c hd1]
    have hdivmod : ∀ (k : Nat), k < 4 →
        (c / 2 ^ (400 * k)) % W = ((c % 2 ^ 1600) / W ^ k) % W := by
      intro k hk
      have h1600 : 2 ^ 1600 = W ^ k * (W * 2 ^ (400 * (3 - k))) := by
        dsimp only [W]
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have hWpow : 2 ^ (400 * k) = W ^ k := by dsimp only [W]; rw [← Nat.pow_mul]
      rw [hWpow]
      have hd := Nat.div_add_mod c (2 ^ 1600)
      generalize c / 2 ^ 1600 = q0, c % 2 ^ 1600 = r0 at hd ⊢
      rw [← hd, h1600, Nat.mul_assoc (W ^ k),
          Nat.mul_add_div (Nat.pow_pos hWPos),
          Nat.mul_assoc W, Nat.mul_add_mod]
    have h1 : rhField c 1 = decodeQuintic400 (((c % 2 ^ 1600) / W) % W) := by
      rw [rhField_slot_extract c 1 (by decide), hdivmod 1 (by decide), Nat.pow_one]
    have h2 : rhField c 2 = decodeQuintic400 ((((c % 2 ^ 1600) / W) / W) % W) := by
      rw [rhField_slot_extract c 2 (by decide), hdivmod 2 (by decide),
          Nat.div_div_eq_div_mul, ← Nat.pow_two]
    have h3 : rhField c 3 = decodeQuintic400 (((((c % 2 ^ 1600) / W) / W) / W) % W) := by
      rw [rhField_slot_extract c 3 (by decide), hdivmod 3 (by decide),
          Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      have e3 : W ^ 3 = W * (W * W) := by
        rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm (W * W) W]
      rw [e3]
    rw [h0, h1, h2, h3]
  change qsum (2 ^ (hi + 1600)) (fun c => indP (rhField c.1 0) (rhField c.1 1) (rhField c.1 2) (rhField c.1 3)) ≤ _
  rw [qsum_mul_mod_eq (Nat.pow_add 2 hi 1600) (Nat.two_pow_pos 1600) _
    (fun u => indP (decodeQuintic400 (u % W)) (decodeQuintic400 ((u / W) % W))
      (decodeQuintic400 (((u / W) / W) % W)) (decodeQuintic400 ((((u / W) / W) / W) % W)))
    (fun c => hMod c.1)]
  apply Nat.mul_le_mul_left (2 ^ hi)
  have h1600 : 2 ^ 1600 = ((W * W) * W) * W := by
    have hExp : (1600 : Nat) = ((400 + 400) + 400) + 400 := rfl
    rw [hExp, Nat.pow_add, Nat.pow_add, Nat.pow_add]
  have hCongr : qsum (2 ^ 1600)
      (fun u => indP (decodeQuintic400 (u.1 % W)) (decodeQuintic400 ((u.1 / W) % W))
        (decodeQuintic400 (((u.1 / W) / W) % W)) (decodeQuintic400 ((((u.1 / W) / W) / W) % W))) =
      qsum W (fun u3 => qsum W (fun u2 => qsum W (fun u1 => qsum W (fun u0 =>
        indP (decodeQuintic400 u0.1) (decodeQuintic400 u1.1)
             (decodeQuintic400 u2.1) (decodeQuintic400 u3.1))))) := by
    rw [qsum_congr_len h1600 _ (fun u =>
        indP (decodeQuintic400 (u.1 % W)) (decodeQuintic400 ((u.1 / W) % W))
          (decodeQuintic400 (((u.1 / W) / W) % W)) (decodeQuintic400 ((((u.1 / W) / W) / W) % W)))
        (fun _ _ h => by rw [h])]
    rw [qsum_mul_div_mod_eq ((W * W) * W) W hWPos
        (fun q1 u0 => indP (decodeQuintic400 u0) (decodeQuintic400 (q1 % W))
          (decodeQuintic400 ((q1 / W) % W)) (decodeQuintic400 (((q1 / W) / W) % W)))]
    rw [qsum_mul_div_mod_eq (W * W) W hWPos
        (fun q2 u1 => qsum W (fun u0 => indP (decodeQuintic400 u0.1) (decodeQuintic400 u1)
          (decodeQuintic400 (q2 % W)) (decodeQuintic400 ((q2 / W) % W))))]
    rw [qsum_mul_div_mod_eq W W hWPos
        (fun u3 u2 => qsum W (fun u1 => qsum W (fun u0 =>
          indP (decodeQuintic400 u0.1) (decodeQuintic400 u1.1)
               (decodeQuintic400 u2) (decodeQuintic400 (u3 % W)))))]
    refine qsum_congr (fun u3 => qsum_congr (fun u2 => qsum_congr (fun u1 => qsum_congr (fun u0 => ?_))))
    rw [Nat.mod_eq_of_lt u3.2]
  rw [hCongr]
  let q := quinticGoldilocksCard
  have hQPos : 0 < q := quinticGoldilocksCard_pos
  have hStep0 : ∀ u3 u2 u1 : Fin W,
      qsum W (fun u0 => indP (decodeQuintic400 u0.1) (decodeQuintic400 u1.1)
        (decodeQuintic400 u2.1) (decodeQuintic400 u3.1)) ≤
      R * qsum q (fun i0 => indP (decodeQuinticNat i0.1) (decodeQuintic400 u1.1)
        (decodeQuintic400 u2.1) (decodeQuintic400 u3.1)) :=
    fun u3 u2 u1 => qsum_decodeQuintic400_le W (fun a =>
      indP a (decodeQuintic400 u1.1) (decodeQuintic400 u2.1) (decodeQuintic400 u3.1))
  have hStep1 : ∀ u3 u2 : Fin W,
      qsum W (fun u1 => qsum W (fun u0 => indP (decodeQuintic400 u0.1) (decodeQuintic400 u1.1)
        (decodeQuintic400 u2.1) (decodeQuintic400 u3.1))) ≤
      (R * R) * qsum q (fun i1 => qsum q (fun i0 =>
        indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
             (decodeQuintic400 u2.1) (decodeQuintic400 u3.1))) := by
    intro u3 u2
    have h1 := qsum_le_qsum (fun u1 => hStep0 u3 u2 u1)
    rw [qsum_mul_left_local] at h1
    have h2 := qsum_decodeQuintic400_le W (fun b => qsum q (fun i0 =>
      indP (decodeQuinticNat i0.1) b (decodeQuintic400 u2.1) (decodeQuintic400 u3.1)))
    rw [Nat.mul_assoc]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left R h2)
  have hStep2 : ∀ u3 : Fin W,
      qsum W (fun u2 => qsum W (fun u1 => qsum W (fun u0 =>
        indP (decodeQuintic400 u0.1) (decodeQuintic400 u1.1)
             (decodeQuintic400 u2.1) (decodeQuintic400 u3.1)))) ≤
      (R * R * R) * qsum q (fun i2 => qsum q (fun i1 => qsum q (fun i0 =>
        indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
             (decodeQuinticNat i2.1) (decodeQuintic400 u3.1)))) := by
    intro u3
    have h1 := qsum_le_qsum (fun u2 => hStep1 u3 u2)
    rw [qsum_mul_left_local] at h1
    have h2 := qsum_decodeQuintic400_le W (fun c => qsum q (fun i1 => qsum q (fun i0 =>
      indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1) c (decodeQuintic400 u3.1))))
    rw [Nat.mul_assoc]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left (R * R) h2)
  have hStep3 :
      qsum W (fun u3 => qsum W (fun u2 => qsum W (fun u1 => qsum W (fun u0 =>
        indP (decodeQuintic400 u0.1) (decodeQuintic400 u1.1)
             (decodeQuintic400 u2.1) (decodeQuintic400 u3.1))))) ≤
      (R ^ 4) * qsum q (fun i3 => qsum q (fun i2 => qsum q (fun i1 => qsum q (fun i0 =>
        indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
             (decodeQuinticNat i2.1) (decodeQuinticNat i3.1))))) := by
    have h1 := qsum_le_qsum hStep2
    rw [qsum_mul_left_local] at h1
    have h2 := qsum_decodeQuintic400_le W (fun d => qsum q (fun i2 => qsum q (fun i1 => qsum q (fun i0 =>
      indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1) (decodeQuinticNat i2.1) d))))
    have hR4 : R ^ 4 = (R * R * R) * R := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_two]
    rw [hR4, Nat.mul_assoc]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left (R * R * R) h2)
  have hOrd :
      qsum q (fun i3 => qsum q (fun i2 => qsum q (fun i1 => qsum q (fun i0 =>
        indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
             (decodeQuinticNat i2.1) (decodeQuinticNat i3.1))))) =
      qsum q (fun i0 => qsum q (fun i1 => qsum q (fun i2 => qsum q (fun i3 =>
        indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
             (decodeQuinticNat i2.1) (decodeQuinticNat i3.1))))) := by
    rw [qsum_swap_local q q (fun i3 i2 => qsum q (fun i1 => qsum q (fun i0 =>
          indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
               (decodeQuinticNat i2.1) (decodeQuinticNat i3.1))))]
    have s1 : ∀ i2 : Fin q,
        qsum q (fun i3 => qsum q (fun i1 => qsum q (fun i0 =>
          indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
               (decodeQuinticNat i2.1) (decodeQuinticNat i3.1)))) =
        qsum q (fun i1 => qsum q (fun i0 => qsum q (fun i3 =>
          indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
               (decodeQuinticNat i2.1) (decodeQuinticNat i3.1)))) := by
      intro i2
      rw [qsum_swap_local q q (fun i3 i1 => qsum q (fun i0 =>
            indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
                 (decodeQuinticNat i2.1) (decodeQuinticNat i3.1)))]
      exact qsum_congr (fun i1 => qsum_swap_local q q (fun i3 i0 =>
        indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
             (decodeQuinticNat i2.1) (decodeQuinticNat i3.1)))
    rw [qsum_congr s1]
    rw [qsum_swap_local q q (fun i2 i1 => qsum q (fun i0 => qsum q (fun i3 =>
          indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
               (decodeQuinticNat i2.1) (decodeQuinticNat i3.1))))]
    have s2 : ∀ i1 : Fin q,
        qsum q (fun i2 => qsum q (fun i0 => qsum q (fun i3 =>
          indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
               (decodeQuinticNat i2.1) (decodeQuinticNat i3.1)))) =
        qsum q (fun i0 => qsum q (fun i2 => qsum q (fun i3 =>
          indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
               (decodeQuinticNat i2.1) (decodeQuinticNat i3.1)))) :=
      fun i1 => qsum_swap_local q q _
    rw [qsum_congr s2]
    exact qsum_swap_local q q _
  let scoreAt (idx : Nat) : Nat :=
    if h : idx < (quadPool quinticPool).length then
      let p := (quadPool quinticPool).get ⟨idx, h⟩
      indP p.1 p.2.1 p.2.2.1 p.2.2.2
    else 0
  have hFoldPool :
      qsum q (fun i0 => qsum q (fun i1 => qsum q (fun i2 => qsum q (fun i3 =>
        indP (decodeQuinticNat i0.1) (decodeQuinticNat i1.1)
             (decodeQuinticNat i2.1) (decodeQuinticNat i3.1))))) =
      (finFilterList (quadPool quinticPool).length
        (fun ch => let p := (quadPool quinticPool).get ch; P p.1 p.2.1 p.2.2.1 p.2.2.2)).length := by
    rw [finFilterList_length]
    have hLen : (quadPool quinticPool).length = ((q * q) * q) * q := by
      rw [quadPool_length, quinticPool_length, Nat.pow_succ, Nat.pow_succ, Nat.pow_two]
    symm
    rw [qsum_congr_len hLen _ (fun idx => scoreAt idx.1) (fun i j hij => by
          dsimp only [scoreAt]
          rw [dite_eq_left (hij ▸ i.2)]
          exact congrArg (fun x => let p := (quadPool quinticPool).get x; indP p.1 p.2.1 p.2.2.1 p.2.2.2)
            (Fin.ext hij))]
    have hStepA : qsum (((q * q) * q) * q) (fun idx => scoreAt idx.1) =
        qsum ((q * q) * q) (fun r3 => qsum q (fun i3 => scoreAt (r3.1 * q + i3.1))) := by
      have hCong : qsum (((q * q) * q) * q) (fun idx => scoreAt idx.1) =
          qsum (((q * q) * q) * q) (fun idx => scoreAt ((idx.1 / q) * q + idx.1 % q)) :=
        qsum_congr (fun idx => congrArg scoreAt
          (by rw [Nat.mul_comm (idx.1 / q) q]; exact (Nat.div_add_mod idx.1 q).symm))
      rw [hCong]
      exact qsum_mul_div_mod_eq ((q * q) * q) q hQPos (fun r3 i3 => scoreAt (r3 * q + i3))
    have hStepB : qsum ((q * q) * q) (fun r3 => qsum q (fun i3 => scoreAt (r3.1 * q + i3.1))) =
        qsum (q * q) (fun r2 => qsum q (fun i2 => qsum q (fun i3 => scoreAt ((r2.1 * q + i2.1) * q + i3.1)))) := by
      have hCong : qsum ((q * q) * q) (fun r3 => qsum q (fun i3 => scoreAt (r3.1 * q + i3.1))) =
          qsum ((q * q) * q) (fun r3 => qsum q (fun i3 => scoreAt (((r3.1 / q) * q + r3.1 % q) * q + i3.1))) :=
        qsum_congr (fun r3 => qsum_congr (fun i3 => congrArg (fun x => scoreAt (x * q + i3.1))
          (by rw [Nat.mul_comm (r3.1 / q) q]; exact (Nat.div_add_mod r3.1 q).symm)))
      rw [hCong]
      exact qsum_mul_div_mod_eq (q * q) q hQPos
        (fun r2 i2 => qsum q (fun i3 => scoreAt ((r2 * q + i2) * q + i3.1)))
    have hStepC : qsum (q * q) (fun r2 => qsum q (fun i2 => qsum q (fun i3 =>
          scoreAt ((r2.1 * q + i2.1) * q + i3.1)))) =
        qsum q (fun i0 => qsum q (fun i1 => qsum q (fun i2 => qsum q (fun i3 =>
          scoreAt (((i0.1 * q + i1.1) * q + i2.1) * q + i3.1))))) := by
      have hCong : qsum (q * q) (fun r2 => qsum q (fun i2 => qsum q (fun i3 =>
            scoreAt ((r2.1 * q + i2.1) * q + i3.1)))) =
          qsum (q * q) (fun r2 => qsum q (fun i2 => qsum q (fun i3 =>
            scoreAt ((((r2.1 / q) * q + r2.1 % q) * q + i2.1) * q + i3.1)))) :=
        qsum_congr (fun r2 => qsum_congr (fun i2 => qsum_congr (fun i3 =>
          congrArg (fun x => scoreAt ((x * q + i2.1) * q + i3.1))
            (by rw [Nat.mul_comm (r2.1 / q) q]; exact (Nat.div_add_mod r2.1 q).symm))))
      rw [hCong]
      exact qsum_mul_div_mod_eq q q hQPos
        (fun i0 i1 => qsum q (fun i2 => qsum q (fun i3 =>
          scoreAt (((i0 * q + i1) * q + i2.1) * q + i3.1))))
    rw [hStepA, hStepB, hStepC]
    refine qsum_congr (fun i0 => qsum_congr (fun i1 => qsum_congr (fun i2 => qsum_congr (fun i3 => ?_))))
    dsimp only [scoreAt]
    obtain ⟨hlt, hget⟩ := quadPool_quintic_get i0.1 i1.1 i2.1 i3.1 i0.2 i1.2 i2.2 i3.2
    rw [dite_eq_left hlt, hget]
  have hFinLe :
      (finFilterList (quadPool quinticPool).length
        (fun ch => let p := (quadPool quinticPool).get ch; P p.1 p.2.1 p.2.2.1 p.2.2.2)).length ≤ B :=
    hBound _ (finFilterList_nodup _ _) (fun ch hch => finFilterList_sound _ _ ch hch)
  rw [Nat.mul_comm B (R ^ 4)]
  exact Nat.le_trans hStep3 (by rw [hOrd, hFoldPool]; exact Nat.mul_le_mul_left (R ^ 4) hFinLe)

/-- Single-slot field mass bound for ANY slot `slot` (`slot % 5 < 5`) inside `Fin (2 ^ 2000)`. -/
theorem rhField_slot_mass_2000 (slot B : Nat) (bad : K → Bool)
    (hCard : ∀ S : List K, S.Nodup → (∀ t ∈ S, bad t = true) → S.length ≤ B) :
    qsum (2 ^ 2000) (fun c => if bad (rhField c.1 slot) = true then 1 else 0) ≤
      2 ^ 1600 * (B * (2 ^ 400 / quinticGoldilocksCard + 1)) := by
  let s := slot % 5
  have hs : s < 5 := Nat.mod_lt slot (by decide)
  let W := 2 ^ 400
  have hWPos : 0 < W := Nat.two_pow_pos 400
  have h2000 : 2 ^ 2000 = 2 ^ (400 * (4 - s)) * (W * 2 ^ (400 * s)) := by
    dsimp only [W]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hSlotEq : ∀ c : Nat,
      rhField c slot = decodeQuintic400 (((c % (W * 2 ^ (400 * s))) / 2 ^ (400 * s)) % W) := by
    intro c
    unfold rhField
    change decodeQuintic400 ((c >>> (400 * s)) % 2 ^ 400) = _
    rw [Nat.shiftRight_eq_div_pow]
    have hd := Nat.div_add_mod c (W * 2 ^ (400 * s))
    generalize c / (W * 2 ^ (400 * s)) = q0, c % (W * 2 ^ (400 * s)) = r0 at hd ⊢
    rw [← hd, Nat.mul_comm W (2 ^ (400 * s)), Nat.mul_assoc,
        Nat.mul_add_div (Nat.two_pow_pos (400 * s)), Nat.mul_add_mod]
  rw [qsum_mul_mod_eq h2000 (Nat.mul_pos hWPos (Nat.two_pow_pos (400 * s))) _
      (fun u => if bad (decodeQuintic400 ((u / 2 ^ (400 * s)) % W)) = true then 1 else 0)
      (fun c => by rw [hSlotEq c.1])]
  rw [qsum_mul_div_mod_eq W (2 ^ (400 * s)) (Nat.two_pow_pos (400 * s))
      (fun hi _ => if bad (decodeQuintic400 (hi % W)) = true then 1 else 0)]
  have hInner : ∀ i : Fin W,
      qsum (2 ^ (400 * s)) (fun _ => if bad (decodeQuintic400 (i.1 % W)) = true then 1 else 0) =
      2 ^ (400 * s) * (if bad (decodeQuintic400 i.1) = true then 1 else 0) := by
    intro i; rw [qsum_const, Nat.mod_eq_of_lt i.2]
  rw [qsum_congr hInner, qsum_mul_left_local, ← Nat.mul_assoc, ← Nat.pow_add,
      show 400 * (4 - s) + 400 * s = 1600 by omega]
  apply Nat.mul_le_mul_left (2 ^ 1600)
  have h1 := whirField_predicate_mass 0 B bad hCard
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, whirField_first] at h1
  have h2 : qsum W (fun i => if bad (decodeQuintic400 i.1) = true then 1 else 0) =
      qsum W (fun i => if bad (decodeQuintic400 (i.1 % W)) = true then 1 else 0) :=
    qsum_congr (fun i => by rw [Nat.mod_eq_of_lt i.2])
  rw [h2]; exact h1

/-! ## §4. Distinct-Fiber Lehmer Sampler (`lehmerTuple`, `whirDistinctPosition`) -/

/-- Delete the `k`-th element of a list. -/
def removeAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, k + 1 => x :: removeAt xs k

theorem removeAt_length {α : Type} :
    ∀ (l : List α) (k : Nat), k < l.length → (removeAt l k).length = l.length - 1
  | [], _, hk => nomatch hk
  | _ :: xs, 0, _ => by simp [removeAt]
  | _ :: xs, k + 1, hk => by
    simp only [removeAt, List.length_cons] at hk ⊢
    rw [removeAt_length xs k (by omega)]
    have : 0 < xs.length := by omega
    omega

private theorem mem_of_mem_removeAt {α : Type} :
    ∀ {l : List α} {k : Nat} {a : α}, a ∈ removeAt l k → a ∈ l
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => List.mem_cons_of_mem _ h
  | _ :: xs, k + 1, _, h => by
    rcases List.mem_cons.mp h with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_removeAt ht)

theorem removeAt_nodup {α : Type} :
    ∀ {l : List α} (k : Nat), l.Nodup → (removeAt l k).Nodup
  | [], _, _ => .nil
  | _ :: xs, 0, h => (List.nodup_cons.mp h).2
  | x :: xs, k + 1, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hx (mem_of_mem_removeAt hm), removeAt_nodup k hxs⟩

theorem removeAt_filter_length {α : Type} (good : α → Bool) (dflt : α) :
    ∀ (l : List α) (k : Nat), k < l.length →
      ((removeAt l k).filter good).length + (if good (l.getD k dflt) = true then 1 else 0) =
        (l.filter good).length
  | [], _, hk => nomatch hk
  | x :: xs, 0, _ => by
    simp only [removeAt, List.getD_cons_zero, List.filter_cons]
    cases good x <;> simp <;> omega
  | x :: xs, k + 1, hk => by
    have ih := removeAt_filter_length good dflt xs k (by simp only [List.length_cons] at hk; omega)
    show ((x :: removeAt xs k).filter good).length + (if good (xs.getD k dflt) = true then 1 else 0) =
      ((x :: xs).filter good).length
    rw [List.filter_cons, List.filter_cons]
    cases good x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem affineFallingFactorial_succ_left :
    ∀ (k a : Nat), 1 ≤ a → affineFallingFactorial a (k + 1) = a * affineFallingFactorial (a - 1) k
  | 0, a, _ => by simp [affineFallingFactorial]
  | k + 1, a, ha => by
    have ih := affineFallingFactorial_succ_left k a ha
    have h1 : affineFallingFactorial a (k + 2) = (a - (k + 1)) * affineFallingFactorial a (k + 1) := rfl
    have h2 : affineFallingFactorial (a - 1) (k + 1) =
        ((a - 1) - k) * affineFallingFactorial (a - 1) k := rfl
    have hsub : a - (k + 1) = (a - 1) - k := by omega
    rw [h1, ih, h2, hsub, Nat.mul_left_comm]

/-- Lehmer / Fisher–Yates mixed-radix decoder: selects `t` distinct elements from `pool`
    determined solely by `u % affineFallingFactorial pool.length t`. -/
def lehmerTuple : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | t + 1, pool, u =>
    if pool.length = 0 then []
    else
      let idx := u % pool.length
      pool.getD idx 0 :: lehmerTuple t (removeAt pool idx) (u / pool.length)

private theorem lehmerTuple_succ_ne_zero (t : Nat) (pool : List Nat) (u : Nat)
    (hne : pool.length ≠ 0) :
    lehmerTuple (t + 1) pool u =
      pool.getD (u % pool.length) 0 :: lehmerTuple t (removeAt pool (u % pool.length)) (u / pool.length) := by
  change (if pool.length = 0 then []
    else pool.getD (u % pool.length) 0 :: lehmerTuple t (removeAt pool (u % pool.length)) (u / pool.length)) = _
  rw [ite_false_eq _ _ hne]

theorem lehmerTuple_length : ∀ (t : Nat) (pool : List Nat) (u : Nat),
    t ≤ pool.length → (lehmerTuple t pool u).length = t
  | 0, _, _, _ => rfl
  | t + 1, pool, u, ht => by
    have hne : pool.length ≠ 0 := by omega
    rw [lehmerTuple_succ_ne_zero t pool u hne, List.length_cons,
        lehmerTuple_length t (removeAt pool (u % pool.length)) (u / pool.length)]
    rw [removeAt_length pool _ (Nat.mod_lt u (by omega))]
    omega

theorem lehmerTuple_getD_take :
    ∀ (t j : Nat) (pool : List Nat) (u : Nat),
      j < t → t ≤ pool.length →
      (lehmerTuple t pool u).getD j 0 = (lehmerTuple (j + 1) pool u).getD j 0
  | 0, _, _, _, hj, _ => nomatch hj
  | t + 1, 0, pool, u, _, ht => by
    have hne : pool.length ≠ 0 := by omega
    rw [lehmerTuple_succ_ne_zero t pool u hne, lehmerTuple_succ_ne_zero 0 pool u hne]
    rfl
  | t + 1, j + 1, pool, u, hj, ht => by
    have hne : pool.length ≠ 0 := by omega
    have hrem : (removeAt pool (u % pool.length)).length = pool.length - 1 :=
      removeAt_length pool _ (Nat.mod_lt u (by omega))
    rw [lehmerTuple_succ_ne_zero t pool u hne, lehmerTuple_succ_ne_zero (j + 1) pool u hne,
        List.getD_cons_succ, List.getD_cons_succ]
    exact lehmerTuple_getD_take t j (removeAt pool (u % pool.length)) (u / pool.length)
      (by omega) (by rw [hrem]; omega)

theorem lehmerTuple_mod :
    ∀ (t : Nat) (pool : List Nat) (u : Nat),
      t ≤ pool.length →
      lehmerTuple t pool (u % affineFallingFactorial pool.length t) = lehmerTuple t pool u
  | 0, _, _, _ => rfl
  | t + 1, pool, u, ht => by
    have hmPos : 0 < pool.length := by omega
    have hne : pool.length ≠ 0 := by omega
    have hFact := affineFallingFactorial_succ_left t pool.length hmPos
    have hSubPos : 0 < affineFallingFactorial (pool.length - 1) t :=
      affineFallingFactorial_pos (pool.length - 1) t (by omega)
    have hMod1 : (u % affineFallingFactorial pool.length (t + 1)) % pool.length = u % pool.length := by
      rw [hFact]; exact Nat.mod_mod_of_dvd u (Nat.dvd_mul_right pool.length _)
    have hDiv1 : (u % affineFallingFactorial pool.length (t + 1)) / pool.length =
        (u / pool.length) % affineFallingFactorial (pool.length - 1) t := by
      rw [hFact]
      let m := pool.length
      let f := affineFallingFactorial (pool.length - 1) t
      have hlt : (u % (m * f)) / m < f :=
        (Nat.div_lt_iff_lt_mul hmPos).mpr
          (by rw [Nat.mul_comm]; exact Nat.mod_lt u (Nat.mul_pos hSubPos hmPos))
      have hd : m * f * (u / (m * f)) + u % (m * f) = u := Nat.div_add_mod u (m * f)
      have hdivU : u / m = f * (u / (m * f)) + (u % (m * f)) / m := by
        calc u / m = (m * (f * (u / (m * f))) + u % (m * f)) / m := by rw [← Nat.mul_assoc, hd]
          _ = f * (u / (m * f)) + (u % (m * f)) / m := Nat.mul_add_div hmPos _ _
      rw [hdivU, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hRemLen : (removeAt pool (u % pool.length)).length = pool.length - 1 :=
      removeAt_length pool _ (Nat.mod_lt u hmPos)
    rw [lehmerTuple_succ_ne_zero t pool _ hne, lehmerTuple_succ_ne_zero t pool u hne,
        hMod1, hDiv1]
    congr 1
    rw [← hRemLen]
    exact lehmerTuple_mod t (removeAt pool (u % pool.length)) (u / pool.length) (by rw [hRemLen]; omega)

theorem qsum_lehmerTuple_all_good_le :
    ∀ (t B : Nat) (pool : List Nat), pool.Nodup → t ≤ pool.length →
      ∀ (good : Nat → Bool), (pool.filter good).length ≤ B →
      qsum (affineFallingFactorial pool.length t)
        (fun u => if (lehmerTuple t pool u.1).all good = true then 1 else 0) ≤
        affineFallingFactorial B t
  | 0, B, _, _, _, _, _ => by
    show qsum 1 (fun _ => 1) ≤ 1
    rw [qsum_const, Nat.mul_one]; exact Nat.le_refl 1
  | t + 1, B, pool, hNd, ht, good, hGood => by
    have hmPos : 0 < pool.length := by omega
    have hne : pool.length ≠ 0 := by omega
    have hFact : affineFallingFactorial pool.length (t + 1) =
        affineFallingFactorial (pool.length - 1) t * pool.length := by
      rw [affineFallingFactorial_succ_left t pool.length hmPos, Nat.mul_comm]
    rw [qsum_congr_len hFact _ (fun u =>
        if (good (pool.getD (u.1 % pool.length) 0) &&
          (lehmerTuple t (removeAt pool (u.1 % pool.length)) (u.1 / pool.length)).all good) = true
        then 1 else 0)
        (fun i j hij => by
          rw [hij, lehmerTuple_succ_ne_zero t pool j.1 hne, List.all_cons])]
    rw [qsum_mul_div_mod_eq (affineFallingFactorial (pool.length - 1) t) pool.length hmPos
        (fun qv idx => if (good (pool.getD idx 0) &&
          (lehmerTuple t (removeAt pool idx) qv).all good) = true then 1 else 0)]
    rw [qsum_swap_local]
    have hRow : ∀ idx : Fin pool.length,
        qsum (affineFallingFactorial (pool.length - 1) t)
          (fun qv => if (good (pool.getD idx.1 0) &&
            (lehmerTuple t (removeAt pool idx.1) qv.1).all good) = true then 1 else 0) ≤
        (if good (pool.getD idx.1 0) = true then 1 else 0) * affineFallingFactorial (B - 1) t := by
      intro idx
      cases hg : good (pool.getD idx.1 0) with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, qsum_const, Nat.mul_zero,
          Nat.zero_mul, Nat.le_refl]
      | true =>
        simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
        have hRemLen : (removeAt pool idx.1).length = pool.length - 1 :=
          removeAt_length pool idx.1 idx.2
        have hFilt := removeAt_filter_length good 0 pool idx.1 idx.2
        rw [hg] at hFilt
        simp only [↓reduceIte] at hFilt
        have hRemGood : ((removeAt pool idx.1).filter good).length ≤ B - 1 := by omega
        have ih := qsum_lehmerTuple_all_good_le t (B - 1) (removeAt pool idx.1)
          (removeAt_nodup idx.1 hNd) (by rw [hRemLen]; omega) good hRemGood
        rw [hRemLen] at ih
        exact ih
    have hSum := qsum_le_qsum hRow
    rw [qsum_mul_right_local] at hSum
    have hGoodCnt : qsum pool.length (fun idx => if good (pool.getD idx.1 0) = true then 1 else 0) =
        (pool.filter good).length := by
      have hGen : ∀ l : List Nat,
          qsum l.length (fun idx => if good (l.getD idx.1 0) = true then 1 else 0) =
            (l.filter good).length := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.length_cons, qsum_succ]
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.filter_cons]
          rw [ih]
          cases good x <;> simp <;> omega
      exact hGen pool
    rw [hGoodCnt] at hSum
    cases B with
    | zero =>
      have h0 : (pool.filter good).length = 0 := by omega
      rw [h0, Nat.zero_mul] at hSum
      exact Nat.le_trans hSum (Nat.zero_le _)
    | succ B' =>
      have hBPos : 1 ≤ B' + 1 := by omega
      rw [affineFallingFactorial_succ_left t (B' + 1) hBPos]
      exact Nat.le_trans hSum (Nat.mul_le_mul_right _ hGood)

/-- Distinct-fiber query position `j` on an `n`-fiber domain decoded from bits `≥ 2000` of `c`. -/
def whirDistinctPosition (c j n : Nat) : Nat :=
  (lehmerTuple (j + 1) (List.range n) (c >>> 2000)).getD j 0

theorem whirDistinctPosition_lt (c j n : Nat) (hj : j < n) :
    whirDistinctPosition c j n < n := by
  unfold whirDistinctPosition
  have hmem : ∀ (t : Nat) (pool : List Nat) (u : Nat),
      t ≤ pool.length → (∀ x ∈ pool, x < n) →
      ∀ x ∈ lehmerTuple t pool u, x < n := by
    intro t
    induction t with
    | zero => intro _ _ _ _ _ hx; cases hx
    | succ t ih =>
      intro pool u ht hpool x hx
      have hne : pool.length ≠ 0 := by omega
      rw [lehmerTuple_succ_ne_zero t pool u hne] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hidx := Nat.mod_lt u (by omega : 0 < pool.length)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        exact hpool _ (List.getElem_mem hidx)
      · have hRemLen := removeAt_length pool (u % pool.length) (Nat.mod_lt u (by omega))
        exact ih _ _ (by rw [hRemLen]; omega)
          (fun y hy => hpool y (mem_of_mem_removeAt hy)) x hx'
  have hLen : (lehmerTuple (j + 1) (List.range n) (c >>> 2000)).length = j + 1 :=
    lehmerTuple_length (j + 1) (List.range n) (c >>> 2000) (by rw [List.length_range]; omega)
  have hjLt : j < (lehmerTuple (j + 1) (List.range n) (c >>> 2000)).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
  exact hmem (j + 1) (List.range n) (c >>> 2000) (by rw [List.length_range]; omega)
    (fun x hx => List.mem_range.mp hx) _ (List.getElem_mem hjLt)

theorem whirDistinctPosition_high (c j n : Nat) :
    whirDistinctPosition c j n = whirDistinctPosition ((c / 2 ^ 2000) * 2 ^ 2000) j n := by
  unfold whirDistinctPosition
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel _ (Nat.two_pow_pos 2000)]

theorem map_whirDistinctPosition_eq_lehmerTuple (t n u : Nat) (ht : t ≤ n) :
    (List.range t).map (fun j => whirDistinctPosition (u * 2 ^ 2000) j n) =
      lehmerTuple t (List.range n) u := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, lehmerTuple_length t (List.range n) u (by rw [List.length_range]; exact ht)]
  · intro j hj1 hj2
    rw [List.getElem_map, List.getElem_range]
    unfold whirDistinctPosition
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos 2000),
        ← lehmerTuple_getD_take t j (List.range n) u (by rw [List.length_map, List.length_range] at hj1; exact hj1)
          (by rw [List.length_range]; exact ht),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]

/-- Exact distinct-fiber query mass bound over the `hiBits` high challenge bits (`≥ 2000`). -/
theorem whirDistinctPosition_all_good_mass (hiBits t n B : Nat) (ht : t ≤ n)
    (good : Nat → Bool) (hGood : ((List.range n).filter good).length ≤ B) :
    qsum (2 ^ hiBits) (fun u =>
      if (List.range t).all (fun j => good (whirDistinctPosition (u.1 * 2 ^ 2000) j n)) = true
      then 1 else 0) ≤
      (2 ^ hiBits / affineFallingFactorial n t + 1) * affineFallingFactorial B t := by
  let M := affineFallingFactorial n t
  have hMPos : 0 < M := affineFallingFactorial_pos n t ht
  have hLe : 2 ^ hiBits ≤ (2 ^ hiBits / M + 1) * M := by
    have hd := Nat.div_add_mod (2 ^ hiBits) M
    have hm := Nat.mod_lt (2 ^ hiBits) hMPos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ hiBits / M) M]
    omega
  have hRew : ∀ u : Fin (2 ^ hiBits),
      (if (List.range t).all (fun j => good (whirDistinctPosition (u.1 * 2 ^ 2000) j n)) = true
       then 1 else 0) =
      (if (lehmerTuple t (List.range n) (u.1 % M)).all good = true then 1 else 0) := by
    intro u
    have hMap := map_whirDistinctPosition_eq_lehmerTuple t n u.1 ht
    have hAll : (List.range t).all (fun j => good (whirDistinctPosition (u.1 * 2 ^ 2000) j n)) =
        ((List.range t).map (fun j => whirDistinctPosition (u.1 * 2 ^ 2000) j n)).all good := by
      rw [List.all_map]; rfl
    rw [hAll, hMap, ← lehmerTuple_mod t (List.range n) u.1 (by rw [List.length_range]; exact ht),
        List.length_range]
  rw [qsum_congr hRew]
  refine Nat.le_trans
    (qsum_le_extend_local hLe (fun u => if (lehmerTuple t (List.range n) (u % M)).all good = true then 1 else 0)) ?_
  rw [qsum_mod_blocks_fn M (fun r => if (lehmerTuple t (List.range n) r).all good = true then 1 else 0)
      (2 ^ hiBits / M + 1)]
  apply Nat.mul_le_mul_left
  have hCore := qsum_lehmerTuple_all_good_le t B (List.range n)
    (Constructive.nodup_range n) (by rw [List.length_range]; exact ht) good hGood
  rwa [List.length_range] at hCore

/-- Full-width challenge word can select leaf `1` as its first distinct fiber query. -/
theorem whirDistinctPosition_reaches_second_leaf :
    whirDistinctPosition (2 ^ 2000) 0 2 = 1 := by
  decide +kernel

/-- `#tooth` No 400-bit scalar seed can reach leaf `1` at slot `0` of `whirDistinctPosition`. -/
theorem tooth_400bit_seed_collapses_whirDistinctPosition :
    ¬ ∃ seed : BitVec 400, whirDistinctPosition seed.toNat 0 2 = 1 := by
  rintro ⟨seed, hit⟩
  have h : 2 ^ 400 ≤ 2 ^ 2000 := Nat.pow_le_pow_right (by decide) (by decide)
  have h0 : seed.toNat >>> 2000 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le seed.isLt h)
  unfold whirDistinctPosition at hit
  rw [h0] at hit
  have hZero : (lehmerTuple 1 (List.range 2) 0).getD 0 0 = 0 := by decide +kernel
  rw [hZero] at hit
  exact Nat.zero_ne_one hit

#tooth_pair whirDistinctPosition_reaches_second_leaf vs tooth_400bit_seed_collapses_whirDistinctPosition

/-! ## §5a. Parametric Multi-Stage Rate-Half Witness Structures & Validation -/

/-- Per-fold-level `[CWYZ26]` sliced-MCA witness parameters (`j = 0 .. foldK - 1`, bottom-to-top). -/
structure RateHalfLevelWitness where
  B : Nat
  m : Nat
  Dy : Nat
  foldCap : Nat
  deriving DecidableEq, Repr

/-- Per-stage schedule & soundness budget witness parameters. -/
structure RateHalfStageWitness where
  foldK : Nat
  logDomain : Nat
  logInvRate : Nat
  oodCount : Nat
  queryCount : Nat
  rem : Nat
  agreeBase : Nat
  qCap : Nat
  oodCap : Nat
  combCap : Nat
  levels : List RateHalfLevelWitness
  deriving DecidableEq, Repr

/-- Complete multi-stage rate-half WHIR schedule witness. -/
structure RateHalfSchedWitness where
  logCells : Nat
  stages : List RateHalfStageWitness
  deriving DecidableEq, Repr

/-- Common denominator `2^270` for per-round QROM soundness bounds. -/
abbrev rhDen : Nat := 2 ^ 270

theorem rhDen_pos : 0 < rhDen := Nat.two_pow_pos 270

/-- Rational round bound `cap / 2^270`. -/
@[expose] def rhBound (cap : Nat) : RatBound := ⟨cap, rhDen, rhDen_pos⟩

/-- Convert a stage witness to a `ClosedWhir.WhirStage`. -/
@[expose] def RateHalfStageWitness.toWhirStage (st : RateHalfStageWitness) : WhirStage where
  foldK := st.foldK
  logDomain := st.logDomain
  logInvRate := st.logInvRate
  oodCount := st.oodCount
  queryCount := st.queryCount
  degBound := 2 ^ st.rem + 1
  agree := st.agreeBase
  etaNum := 1
  etaDen := 1000
  listSize := JohnsonBound.johnsonBound (2 ^ st.logDomain) st.agreeBase (2 ^ st.rem + 1)
  sumcheckDeg := 4
  mcaNum := 0

/-- Convert a schedule witness to a `ClosedWhir.WhirVerifierSchedule`. -/
@[expose] def RateHalfSchedWitness.toSched (w : RateHalfSchedWitness) : WhirVerifierSchedule where
  nv := w.logCells
  fieldCard := quinticGoldilocksCard
  fieldPos := quinticGoldilocksCard_pos
  stages := w.stages.map (·.toWhirStage)

/-- Per-round integer caps (in units of `2^-270`) in execution order across all stages. -/
@[expose] def roundCapsAux : List RateHalfStageWitness → List Nat
  | [] => []
  | [st] => (st.levels.reverse).map (·.foldCap) ++ [0, st.qCap + 1]
  | st :: st' :: rest =>
    (st.levels.reverse).map (·.foldCap) ++
      [st.oodCap, (st.qCap + 1) + st.combCap] ++ roundCapsAux (st' :: rest)

/-- Total per-round cap sum in units of `2^-270`. -/
@[expose] def RateHalfSchedWitness.totalCap (w : RateHalfSchedWitness) : Nat :=
  (roundCapsAux w.stages).foldl (· + ·) 0

/-- Per-round `RatBound` list for `WhirScheduleCert`. -/
def RateHalfSchedWitness.roundBounds (w : RateHalfSchedWitness) : List RatBound :=
  (roundCapsAux w.stages).map rhBound

/-- Total rounds across a list of stage witnesses. -/
def rhRoundsOf : List RateHalfStageWitness → Nat
  | [] => 0
  | st :: rest => (st.foldK + 2) + rhRoundsOf rest

theorem rhRoundsOf_eq_roundsOf :
    ∀ stages : List RateHalfStageWitness,
      rhRoundsOf stages = roundsOf (stages.map (·.toWhirStage))
  | [] => rfl
  | st :: rest => by
    show (st.foldK + 2) + rhRoundsOf rest = stageRounds st.toWhirStage + roundsOf (rest.map (·.toWhirStage))
    rw [rhRoundsOf_eq_roundsOf rest]
    rfl

theorem roundCapsAux_length :
    ∀ stages : List RateHalfStageWitness,
      (∀ st ∈ stages, st.levels.length = st.foldK) →
      (roundCapsAux stages).length = rhRoundsOf stages
  | [], _ => rfl
  | [st], h => by
    have hL := h st List.mem_cons_self
    unfold roundCapsAux rhRoundsOf
    rw [List.length_append, List.length_map, List.length_reverse, hL]
    rfl
  | st :: st' :: rest, h => by
    have hL := h st List.mem_cons_self
    have ih := roundCapsAux_length (st' :: rest) (fun s hs => h s (List.mem_cons_of_mem st hs))
    unfold roundCapsAux rhRoundsOf
    rw [List.length_append, List.length_append, List.length_map, List.length_reverse, hL, ih]
    rfl

/-- Per-level `[CWYZ26]` sliced-MCA + fold-cap check at fold level `j` (`0 ≤ j < foldK`). -/
@[expose] def checkLevelOk (logD rem agreeBase j : Nat) (lv : RateHalfLevelWitness) : Bool :=
  let n := 2 ^ (logD + j)
  let d := 2 ^ (rem + j)
  let A := 2 ^ j * agreeBase + 1
  let q := quinticGoldilocksCard
  let R := 2 ^ 400 / q + 1
  let badMca := lv.Dy + slicedRestTight n (d + 1) (A + 1) lv.B (lv.m * (A + 1) - lv.Dy) lv.Dy q
  let jbLo := n * (A - d) / (A * A - n * d)
  let jbHi := n * (A - (d + 1)) / (A * A - n * (d + 1))
  let fourCnt := (q * q) * badMca + (3 * (jbLo * jbLo) + jbHi * jbHi) * (q ^ 3)
  decide (d + 2 ≤ A ∧
    R ^ 4 * fourCnt * rhDen ≤ lv.foldCap * 2 ^ 1600) &&
  slicedParamsOk n (d + 1) (A + 1) lv.B lv.m lv.Dy

/-- Per-stage structural, query-bound, and all-fold-levels check for `hiBits` query-slice bits. -/
@[expose] def checkStageBaseOk (hiBits : Nat) (st : RateHalfStageWitness) : Bool :=
  let nOut := 2 ^ st.logDomain
  let Aq := st.agreeBase + 1
  decide (1 ≤ st.foldK ∧ 1 ≤ st.rem ∧ st.logDomain + st.foldK ≤ 32 ∧
    1 ≤ st.oodCount ∧ st.oodCount ≤ 5 ∧ 5 ≤ st.queryCount ∧
    st.queryCount ≤ nOut ∧ Aq ≤ nOut ∧
    st.logDomain * st.queryCount + 270 ≤ hiBits ∧
    st.levels.length = st.foldK ∧
    affineFallingFactorial Aq st.queryCount * rhDen ≤
      st.qCap * affineFallingFactorial nOut st.queryCount) &&
  (List.range st.foldK).all (fun j =>
    checkLevelOk st.logDomain st.rem st.agreeBase j (st.levels.getD j ⟨0, 0, 0, 0⟩))

/-- Inter-stage degree match, Johnson list-decoding, OOD-collision, and combiner check. -/
@[expose] def checkTransitionOk (st stNext : RateHalfStageWitness) : Bool :=
  let nNext := 2 ^ (stNext.logDomain + stNext.foldK)
  let dOut := 2 ^ st.rem + 1
  let ANext := 2 ^ stNext.foldK * stNext.agreeBase + 2
  let LNext := nNext * (ANext - dOut) / (ANext * ANext - nNext * dOut)
  let R := 2 ^ 400 / quinticGoldilocksCard + 1
  decide (stNext.rem + stNext.foldK = st.rem ∧
    dOut + 1 ≤ ANext ∧
    nNext * dOut < ANext * ANext ∧
    (LNext * (LNext - 1) / 2) * (dOut * R) ^ st.oodCount * rhDen ≤
      st.oodCap * 2 ^ (400 * st.oodCount) ∧
    LNext * (st.oodCount + st.queryCount) * R * rhDen ≤ st.combCap * 2 ^ 400)

/-- Full multi-stage check over a nonempty list of stage witnesses. -/
@[expose] def checkStagesOk (hiBits : Nat) : List RateHalfStageWitness → Bool
  | [] => false
  | [st] => checkStageBaseOk hiBits st
  | st :: stNext :: rest =>
    checkStageBaseOk hiBits st && checkTransitionOk st stNext && checkStagesOk hiBits (stNext :: rest)

/-- Top-level witness check for `buildPackedWhirCert` / `buildRateHalfCert`. -/
@[expose] def RateHalfSchedWitness.checkOk (w : RateHalfSchedWitness) (hiBits : Nat := 18240) : Bool :=
  checkStagesOk hiBits w.stages

theorem checkStagesOk_head_base {hiBits : Nat} {st : RateHalfStageWitness}
    {rest : List RateHalfStageWitness}
    (h : checkStagesOk hiBits (st :: rest) = true) : checkStageBaseOk hiBits st = true := by
  cases rest with
  | nil => exact h
  | cons st' rest' =>
    unfold checkStagesOk at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.1.1

theorem checkStagesOk_transition {hiBits : Nat} {st stNext : RateHalfStageWitness}
    {rest : List RateHalfStageWitness}
    (h : checkStagesOk hiBits (st :: stNext :: rest) = true) :
    checkTransitionOk st stNext = true ∧ checkStagesOk hiBits (stNext :: rest) = true := by
  unfold checkStagesOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

theorem checkStagesOk_levels_length (hiBits : Nat) :
    ∀ (stages : List RateHalfStageWitness),
      checkStagesOk hiBits stages = true →
      ∀ st ∈ stages, st.levels.length = st.foldK
  | [], h => absurd h Bool.false_ne_true
  | [st], h => by
    intro s hs
    cases List.mem_singleton.mp hs
    unfold checkStagesOk checkStageBaseOk at h
    rw [Bool.and_eq_true] at h
    exact (of_decide_eq_true h.1).2.2.2.2.2.2.2.2.2.1
  | st :: st' :: rest, h => by
    intro s hs
    have hBase := checkStagesOk_head_base h
    have ⟨_, hTail⟩ := checkStagesOk_transition h
    rcases List.mem_cons.mp hs with rfl | hMem
    · unfold checkStageBaseOk at hBase
      rw [Bool.and_eq_true] at hBase
      exact (of_decide_eq_true hBase.1).2.2.2.2.2.2.2.2.2.1
    · exact checkStagesOk_levels_length hiBits (st' :: rest) hTail s hMem

theorem RateHalfSchedWitness.roundBounds_length (hiBits : Nat) (w : RateHalfSchedWitness)
    (hOk : w.checkOk hiBits = true) :
    w.roundBounds.length = w.toSched.numRounds := by
  unfold RateHalfSchedWitness.roundBounds WhirVerifierSchedule.numRounds RateHalfSchedWitness.toSched
  rw [List.length_map, roundCapsAux_length w.stages (checkStagesOk_levels_length hiBits w.stages hOk),
      rhRoundsOf_eq_roundsOf]

/-! ## §5b. Multi-Stage Verifier Environment `rateHalfEnvOf` -/

/-- `O(log n)` single-pair `[CWYZ26]` coset fold using `rhCosetPt` directly without allocating
    `antipodalDom` lists. -/
def rhFoldPoint (s : Nat) (θ α β : K) (idx : Nat) (v0 v1 : K) : K :=
  let two := CommRingOps.one +ᵍ CommRingOps.one
  let x := rhCosetPt (s + 1) (bitRev (s + 1) (2 * idx))
  let y := rhCosetPt s (bitRev s idx)
  let fE := LawfulField.inv two *ᵍ (v0 +ᵍ v1)
  let fO := LawfulField.inv (two *ᵍ x) *ᵍ (v0 -ᵍ v1)
  let hComb := fE +ᵍ θ *ᵍ fO
  fO +ᵍ (α +ᵍ β *ᵍ y) *ᵍ hComb

theorem rhFoldPoint_eq_virtual (s : Nat) (θ α β : K) (O : Nat → K) (idx : Nat)
    (hIdx : idx < 2 ^ s) :
    rhFoldPoint s θ α β idx (O (2 * idx)) (O (2 * idx + 1)) =
      hemVirtualFoldOracle θ α β (antipodalDom (s + 1)) (antipodalDom s) O idx := by
  have h2 : 2 * idx < 2 ^ (s + 1) := by rw [Nat.pow_succ']; omega
  rw [hemVirtualFoldOracle_def]
  unfold rhFoldPoint
  rw [antipodalDom_getD (s + 1) (2 * idx) CommRingOps.one h2,
      antipodalDom_getD s idx CommRingOps.zero hIdx]

/-- Iterated `k`-fold reduction of a bit-reversed adjacent block of length `2^k`. -/
def rhFoldAdjBlock (s : Nat) : List (WhirPub K × Nat) → Nat → List K → K
  | [], _, adjBlock => adjBlock.getD 0 CommRingOps.zero
  | (_, c) :: rest, pos, adjBlock =>
    let k' := rest.length
    let θ := rhField c 1
    let α := rhField c 2
    let β := rhField c 3
    let nextBlock := (List.range (2 ^ k')).map (fun u =>
      rhFoldPoint (s + k') θ α β (pos * 2 ^ k' + u)
        (adjBlock.getD (2 * u) CommRingOps.zero)
        (adjBlock.getD (2 * u + 1) CommRingOps.zero))
    rhFoldAdjBlock s rest pos nextBlock

/-- Iterated `hemVirtualFoldOracle` chain matching `rhFoldAdjBlock`. -/
def rhVirtualFoldChain (s : Nat) : List (WhirPub K × Nat) → (Nat → K) → (Nat → K)
  | [], O => O
  | (_, c) :: rest, O =>
    let k' := rest.length
    let O' := hemVirtualFoldOracle (rhField c 1) (rhField c 2) (rhField c 3)
      (antipodalDom (s + k' + 1)) (antipodalDom (s + k')) O
    rhVirtualFoldChain s rest O'

theorem rhFoldAdjBlock_eq_chain (s : Nat) :
    ∀ (folds : List (WhirPub K × Nat)) (pos : Nat) (_hPos : pos < 2 ^ s)
      (O : Nat → K) (adjBlock : List K),
      (∀ u < 2 ^ folds.length, adjBlock.getD u CommRingOps.zero = O (pos * 2 ^ folds.length + u)) →
      rhFoldAdjBlock s folds pos adjBlock = rhVirtualFoldChain s folds O pos
  | [], pos, _, O, adjBlock, hAdj => by
    unfold rhFoldAdjBlock rhVirtualFoldChain
    have h0 := hAdj 0 (Nat.zero_lt_one)
    rw [List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at h0
    exact h0
  | (pub, c) :: rest, pos, hPos, O, adjBlock, hAdj => by
    unfold rhFoldAdjBlock rhVirtualFoldChain
    dsimp only
    let k' := rest.length
    let O' := hemVirtualFoldOracle (rhField c 1) (rhField c 2) (rhField c 3)
      (antipodalDom (s + k' + 1)) (antipodalDom (s + k')) O
    let nextBlock := (List.range (2 ^ k')).map (fun u =>
      rhFoldPoint (s + k') (rhField c 1) (rhField c 2) (rhField c 3) (pos * 2 ^ k' + u)
        (adjBlock.getD (2 * u) CommRingOps.zero)
        (adjBlock.getD (2 * u + 1) CommRingOps.zero))
    refine rhFoldAdjBlock_eq_chain s rest pos hPos O' nextBlock (fun u hu => ?_)
    have huLt : u < nextBlock.length := by
      dsimp only [nextBlock]; rw [List.length_map, List.length_range]; exact hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huLt, Option.getD_some]
    dsimp only [nextBlock]
    rw [List.getElem_map, List.getElem_range]
    have hPow : 2 ^ ((pub, c) :: rest).length = 2 * 2 ^ k' := by
      rw [List.length_cons, Nat.pow_succ']
    have h2u : 2 * u < 2 ^ ((pub, c) :: rest).length := by rw [hPow]; dsimp only [k']; omega
    have h2u1 : 2 * u + 1 < 2 ^ ((pub, c) :: rest).length := by rw [hPow]; dsimp only [k']; omega
    have hA0 := hAdj (2 * u) h2u
    have hA1 := hAdj (2 * u + 1) h2u1
    have hIdxEq0 : pos * 2 ^ ((pub, c) :: rest).length + 2 * u = 2 * (pos * 2 ^ k' + u) := by
      rw [hPow, Nat.mul_left_comm, ← Nat.mul_add]
    have hIdxEq1 : pos * 2 ^ ((pub, c) :: rest).length + (2 * u + 1) = 2 * (pos * 2 ^ k' + u) + 1 := by
      rw [hPow, Nat.mul_left_comm, ← Nat.add_assoc, ← Nat.mul_add]
    rw [hA0, hA1, hIdxEq0, hIdxEq1]
    have hIdxLt : pos * 2 ^ k' + u < 2 ^ (s + k') := by
      rw [Nat.pow_add]
      have h1 : pos + 1 ≤ 2 ^ s := hPos
      calc pos * 2 ^ k' + u < pos * 2 ^ k' + 2 ^ k' := Nat.add_lt_add_left hu _
        _ = (pos + 1) * 2 ^ k' := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ s * 2 ^ k' := Nat.mul_le_mul_right _ h1
    exact rhFoldPoint_eq_virtual (s + k') (rhField c 1) (rhField c 2) (rhField c 3) O
      (pos * 2 ^ k' + u) hIdxLt

/-- Multi-fold strided-block raw fold callback for `WhirEnv.foldBlockRaw`. -/
def rateHalfRawFold (stages : List RateHalfStageWitness) (stageIdx : Nat)
    (folds : List (WhirPub K × Nat)) (_j pos : Nat) (block : List K) : K :=
  match stages[stageIdx]? with
  | none => CommRingOps.zero
  | some st =>
    let adjBlock := (List.range (2 ^ st.foldK)).map (fun u =>
      block.getD (bitRev st.foldK u) CommRingOps.zero)
    rhFoldAdjBlock st.logDomain folds pos adjBlock

/-- Five-wire `[CWYZ26]` bridge step claim callback for `WhirEnv.foldClaimStep`. -/
def rateHalfStepClaim (_stageIdx : Nat) (curClaim : K) (wires : List K) (c : Nat) : Option K :=
  if wires.length ≤ 5 then
    some (flatHemBridgeClaim curClaim
      (wires.getD 0 CommRingOps.zero) (wires.getD 1 CommRingOps.zero)
      (wires.getD 2 CommRingOps.zero) (wires.getD 3 CommRingOps.zero)
      (wires.getD 4 CommRingOps.zero)
      (rhField c 0) (rhField c 1) (rhField c 2) (rhField c 3))
  else none

/-- Kernel replay helper for `rateHalfFinalClaimViews`. -/
def replayRateHalfKernel : List RateHalfStageWitness → List (StageView K) → List K → K
  | [_], [v], K_cur =>
    let K_end := v.folds.foldl (fun acc (_, c) => flatHemKernelFold (rhField c 0) acc) K_cur
    ringDot v.commit.1.poly K_end
  | st :: st' :: rest, v :: vs, K_cur =>
    let K_folded := v.folds.foldl (fun acc (_, c) => flatHemKernelFold (rhField c 0) acc) K_cur
    let zs := (List.range st.oodCount).map (fun j => rhField v.commit.2 j)
    let γ := rhField v.answer.2 0
    let qPts := (List.range st.queryCount).map (fun j =>
      rhCosetPt st.logDomain (bitRev st.logDomain
        (whirDistinctPosition v.answer.2 j (2 ^ st.logDomain))))
    let K_next := combineKernel K_folded γ (zs ++ qPts)
    replayRateHalfKernel (st' :: rest) vs K_next
  | _, _, _ => CommRingOps.zero

/-- Multi-stage terminal kernel evaluation callback for `WhirEnv.finalClaimViews`. -/
def rateHalfFinalClaimViews (stages : List RateHalfStageWitness)
    (views : List (StageView K)) (_αs : List K) : K :=
  match stages with
  | [] => CommRingOps.zero
  | st0 :: _ => replayRateHalfKernel stages views (initKernel (st0.rem + st0.foldK))

/-- Domain point callback for `WhirEnv.domPt`: strided order at stage `0`, folded order at
    terminal stage `i + 1 = stages.length`. -/
def rateHalfDomPt (stages : List RateHalfStageWitness) (i p : Nat) : K :=
  if i = 0 then
    match stages with
    | st :: _ =>
      rhCosetPt (st.logDomain + st.foldK)
        (bitRev (st.logDomain + st.foldK) (stridedToAdj st.foldK st.logDomain p))
    | [] => CommRingOps.zero
  else
    match stages[i - 1]? with
    | some st => rhCosetPt st.logDomain (bitRev st.logDomain p)
    | none => CommRingOps.zero

/-- Initial kernel log-cells `rem + foldK` for a schedule witness. -/
def rateHalfInitKernelLen (stages : List RateHalfStageWitness) : Nat :=
  match stages with
  | [] => 0
  | st0 :: _ => st0.rem + st0.foldK

/-- Terminal polynomial degree bound `2 ^ st_last.rem + 1`. -/
def rateHalfFinalDeg : List RateHalfStageWitness → Nat
  | [] => 0
  | [st] => 2 ^ st.rem + 1
  | _ :: rest => rateHalfFinalDeg rest

/-- Executable `WhirEnv` for any `RateHalfSchedWitness` at full packed challenge width
    `rateHalfChallengeBits = 20240`. -/
def rateHalfEnvOf (w : RateHalfSchedWitness) : WhirEnv K where
  chalField c slot := if slot < 5 then rhField c slot else rhField c 0
  chalPos := whirDistinctPosition
  domPt := rateHalfDomPt w.stages
  fold2 _ _ a _ := a
  finalClaim P _ := RoundPoly.evalCoeffs P CommRingOps.zero
  initClaim P := ringDot P (initKernel (rateHalfInitKernelLen w.stages))
  finalDeg := rateHalfFinalDeg w.stages
  foldClaimStep := some rateHalfStepClaim
  foldBlockRaw := some (rateHalfRawFold w.stages)
  finalClaimViews := some (rateHalfFinalClaimViews w.stages)

theorem rateHalfEnvOf_chalPos (w : RateHalfSchedWitness) :
    (rateHalfEnvOf w).chalPos = whirDistinctPosition := by rfl

/-! ## §5c. Multi-Point OOD Collisions, Quintic Root Bounds & Computable Witness Test -/

/-- Computable Boolean witness test via `gsDecodeList`. -/
def rhHasValidWitness (d A : Nat) (D : List K) (O : Nat → K) (kernel : List K) (claim : K) : Bool :=
  (gsDecodeList d A D (lookupDomOracle D O)).any (fun P =>
    decide (ringDot P.coeffs kernel = claim))

theorem rhHasValidWitness_true_iff (d A : Nat) (D : List K) (hD : D.Nodup) (hdA : d + 1 ≤ A)
    (O : Nat → K) (kernel : List K) (claim : K) :
    rhHasValidWitness d A D O kernel claim = true ↔
      ∃ Q : List K, polyWitnessValid D A d O kernel claim Q = true := by
  unfold rhHasValidWitness
  constructor
  · intro h
    obtain ⟨P, hPMem, hPDot⟩ := List.any_eq_true.mp h
    obtain ⟨hPLen, hPAg⟩ := (mem_gsDecodeList_iff (lookupDomOracle D O) hD hdA P).mp hPMem
    refine ⟨P.coeffs, ?_⟩
    rw [polyWitnessValid_def, hemCosetAgreeCount_eq_filter_lookup D O P.coeffs hD,
        decide_eq_true hPLen, decide_eq_true hPAg,
        decide_eq_true (of_decide_eq_true hPDot)]
    rfl
  · rintro ⟨Q, hQ⟩
    rw [polyWitnessValid_def] at hQ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
    rw [hemCosetAgreeCount_eq_filter_lookup D O Q hD] at hQ
    let P : GsUniPoly K := GsUniPoly.ofCoeffs Q
    have hPVal : P.coeffs = trimPoly Q := rfl
    have hPLen : P.coeffs.length ≤ d + 1 := by
      rw [hPVal]; exact Nat.le_trans (trimPoly_length_le Q) hQ.1.1
    have hFiltEq : D.filter (fun z => decide (RoundPoly.evalCoeffs P.coeffs z = lookupDomOracle D O z)) =
        D.filter (fun z => decide (RoundPoly.evalCoeffs Q z = lookupDomOracle D O z)) :=
      congrArg (fun p => List.filter p D) (funext fun z => by rw [hPVal, evalCoeffs_trimPoly])
    have hPMem : P ∈ gsDecodeList d A D (lookupDomOracle D O) :=
      (mem_gsDecodeList_iff (lookupDomOracle D O) hD hdA P).mpr ⟨hPLen, by rw [hFiltEq]; exact hQ.1.2⟩
    have hPDot : ringDot P.coeffs kernel = claim := by
      rw [hPVal, ringDot_trimPoly_eq]; exact hQ.2
    exact List.any_eq_true.mpr ⟨P, hPMem, decide_eq_true hPDot⟩

theorem rhHasValidWitness_false_imp (d A : Nat) (D : List K) (hD : D.Nodup) (hdA : d + 1 ≤ A)
    (O : Nat → K) (kernel : List K) (claim : K)
    (hFalse : rhHasValidWitness d A D O kernel claim = false) :
    ∀ Q : List K, polyWitnessValid D A d O kernel claim Q = false := by
  intro Q
  cases hQ : polyWitnessValid D A d O kernel claim Q with
  | false => rfl
  | true =>
    have hT := (rhHasValidWitness_true_iff d A D hD hdA O kernel claim).mpr ⟨Q, hQ⟩
    rw [hFalse] at hT
    exact absurd hT Bool.false_ne_true

/-- General `s`-point OOD collision check across a candidate list `cands`. -/
def oodCollidesN : List (GsUniPoly K) → List K → Bool
  | [], _ => false
  | P :: rest, zs =>
    rest.any (fun Q => zs.all (fun z =>
      decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z))) ||
    oodCollidesN rest zs

theorem oodCollidesN_false_unique :
    ∀ (cands : List (GsUniPoly K)) (zs : List K),
      oodCollidesN cands zs = false →
      ∀ P₁ ∈ cands, ∀ P₂ ∈ cands,
        (∀ z ∈ zs, RoundPoly.evalCoeffs P₁.coeffs z = RoundPoly.evalCoeffs P₂.coeffs z) →
        P₁ = P₂
  | [], _, _, _, h, _, _, _ => nomatch h
  | P :: rest, zs, hFalse, P₁, h1, P₂, h2, hEq => by
    unfold oodCollidesN at hFalse
    have hAnyF : rest.any (fun Q => zs.all (fun z =>
        decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z))) = false := by
      cases ha : rest.any _ with
      | false => rfl
      | true => rw [ha] at hFalse; exact nomatch hFalse
    have hRestF : oodCollidesN rest zs = false := by
      rw [hAnyF, Bool.false_or] at hFalse; exact hFalse
    rcases List.mem_cons.mp h1 with rfl | h1r
    · rcases List.mem_cons.mp h2 with rfl | h2r
      · rfl
      · exfalso
        have hHit : rest.any (fun Q => zs.all (fun z =>
            decide (RoundPoly.evalCoeffs P₁.coeffs z = RoundPoly.evalCoeffs Q.coeffs z))) = true :=
          List.any_eq_true.mpr ⟨P₂, h2r, List.all_eq_true.mpr (fun z hz => decide_eq_true (hEq z hz))⟩
        rw [hAnyF] at hHit; exact Bool.false_ne_true hHit
    · rcases List.mem_cons.mp h2 with rfl | h2r
      · exfalso
        have hHit : rest.any (fun Q => zs.all (fun z =>
            decide (RoundPoly.evalCoeffs P₂.coeffs z = RoundPoly.evalCoeffs Q.coeffs z))) = true :=
          List.any_eq_true.mpr ⟨P₁, h1r, List.all_eq_true.mpr (fun z hz => decide_eq_true (hEq z hz).symm)⟩
        rw [hAnyF] at hHit; exact Bool.false_ne_true hHit
      · exact oodCollidesN_false_unique rest zs hRestF P₁ h1r P₂ h2r hEq

private theorem binom2_succ_local (m : Nat) : binom2 (m + 1) = m + binom2 m := by
  rw [binom2_eq, binom2_eq]
  have hEq : (m + 1) * m = 2 * m + m * (m - 1) := by
    cases m with
    | zero => rfl
    | succ k =>
      show (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k
      rw [Nat.add_comm k 2, Nat.add_mul, Nat.mul_comm (k + 1) k]
  show ((m + 1) * m) / 2 = m + (m * (m - 1)) / 2
  rw [hEq, Nat.add_comm (2 * m), Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.add_comm]

private theorem binom2_mono_local {a b : Nat} (h : a ≤ b) : binom2 a ≤ binom2 b := by
  rw [binom2_eq, binom2_eq]
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

/-- Two distinct trimmed polynomials of length `≤ d + 1` agree on at most `d` elements of
    `quinticPool`. -/
theorem gsUniPoly_agree_quinticPool_le {d : Nat} {P Q : GsUniPoly K}
    (hNe : P ≠ Q) (hP : P.coeffs.length ≤ d + 1) (hQ : Q.coeffs.length ≤ d + 1) :
    qsum quinticGoldilocksCard (fun u =>
      if RoundPoly.evalCoeffs P.coeffs (decodeQuinticNat u.1) =
          RoundPoly.evalCoeffs Q.coeffs (decodeQuinticNat u.1) then 1 else 0) ≤ d := by
  let pred : K → Bool :=
    fun z => decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z)
  have hQsumEq :
      qsum quinticGoldilocksCard (fun u =>
        if RoundPoly.evalCoeffs P.coeffs (decodeQuinticNat u.1) =
            RoundPoly.evalCoeffs Q.coeffs (decodeQuinticNat u.1) then 1 else 0) =
      (quinticPool.filter pred).length := by
    rw [← qsum_get_filter_length pred quinticPool]
    exact qsum_congr_len quinticPool_length.symm _ _ (fun u j huj => by
      dsimp only [pred]
      rw [← list_getD_eq_get quinticPool CommRingOps.zero j, ← huj, quinticPool_getD u.1 u.2]
      by_cases he : RoundPoly.evalCoeffs P.coeffs (decodeQuinticNat u.1) =
          RoundPoly.evalCoeffs Q.coeffs (decodeQuinticNat u.1)
      · simp only [he, decide_true, ↓reduceIte]
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte])
  rw [hQsumEq]
  apply Decidable.byContradiction
  intro hGt
  have hGe : d + 1 ≤ (quinticPool.filter pred).length := by omega
  have hNd : (quinticPool.filter pred).Nodup := List.Pairwise.filter _ quinticPool_nodup
  have hTrim := trimPoly_eq_of_agree_on_nodup hP hQ hNd hGe
    (fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2)
  rw [P.trimmed, Q.trimmed] at hTrim
  exact hNe (UPoly.ext hTrim)

/-- A nonzero polynomial `Δ` of length `≤ k + 1` has at most `k` roots in `quinticPool`. -/
theorem poly_roots_in_quinticPool_le {k : Nat} (Δ : List K)
    (hLen : Δ.length ≤ k + 1) (hNz : ∃ c ∈ Δ, c ≠ CommRingOps.zero) :
    qsum quinticGoldilocksCard (fun u =>
      if RoundPoly.evalCoeffs Δ (decodeQuinticNat u.1) = CommRingOps.zero then 1 else 0) ≤ k := by
  letI : NoZeroDivisors K := LawfulField.toNoZeroDivisors K
  let pred : K → Bool := fun z => decide (RoundPoly.evalCoeffs Δ z = CommRingOps.zero)
  have hQsumEq :
      qsum quinticGoldilocksCard (fun u =>
        if RoundPoly.evalCoeffs Δ (decodeQuinticNat u.1) = CommRingOps.zero then 1 else 0) =
      (quinticPool.filter pred).length := by
    rw [← qsum_get_filter_length pred quinticPool]
    exact qsum_congr_len quinticPool_length.symm _ _ (fun u j huj => by
      dsimp only [pred]
      rw [← list_getD_eq_get quinticPool CommRingOps.zero j, ← huj, quinticPool_getD u.1 u.2]
      by_cases he : RoundPoly.evalCoeffs Δ (decodeQuinticNat u.1) = CommRingOps.zero
      · simp only [he, decide_true, ↓reduceIte]
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte])
  rw [hQsumEq]
  exact gs_formal_root_bound k Δ (quinticPool.filter pred) hLen hNz
    (List.Pairwise.filter _ quinticPool_nodup)
    (fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2)

/-- Single 400-bit slice pair-agreement count for distinct trimmed polynomials. -/
private theorem ood_pair_slice_le {d : Nat} {P Q : GsUniPoly K}
    (hNe : P ≠ Q) (hP : P.coeffs.length ≤ d + 1) (hQ : Q.coeffs.length ≤ d + 1) :
    qsum (2 ^ 400) (fun u =>
      if decide (RoundPoly.evalCoeffs P.coeffs (decodeQuintic400 u.1) =
          RoundPoly.evalCoeffs Q.coeffs (decodeQuintic400 u.1)) = true then 1 else 0) ≤
      d * (2 ^ 400 / quinticGoldilocksCard + 1) := by
  have h1 := qsum_decodeQuintic400_le (2 ^ 400) (fun z =>
    if decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z) = true then 1 else 0)
  have h2 : qsum quinticGoldilocksCard (fun u =>
      if decide (RoundPoly.evalCoeffs P.coeffs (decodeQuinticNat u.1) =
          RoundPoly.evalCoeffs Q.coeffs (decodeQuinticNat u.1)) = true then 1 else 0) ≤ d := by
    have hc : qsum quinticGoldilocksCard (fun u =>
        if decide (RoundPoly.evalCoeffs P.coeffs (decodeQuinticNat u.1) =
            RoundPoly.evalCoeffs Q.coeffs (decodeQuinticNat u.1)) = true then 1 else 0) =
        qsum quinticGoldilocksCard (fun u =>
          if RoundPoly.evalCoeffs P.coeffs (decodeQuinticNat u.1) =
              RoundPoly.evalCoeffs Q.coeffs (decodeQuinticNat u.1) then 1 else 0) :=
      qsum_congr (fun u => by
        by_cases he : RoundPoly.evalCoeffs P.coeffs (decodeQuinticNat u.1) =
            RoundPoly.evalCoeffs Q.coeffs (decodeQuinticNat u.1)
        · simp only [he, decide_true, ↓reduceIte]
        · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte])
    rw [hc]
    exact gsUniPoly_agree_quinticPool_le hNe hP hQ
  rw [Nat.mul_comm]
  exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)

/-- Product bound across `s ≤ 5` independent 400-bit slices for a single pair `(P, Q)`. -/
private theorem ood_pair_multi_slice_le {d : Nat} {P Q : GsUniPoly K}
    (hNe : P ≠ Q) (hP : P.coeffs.length ≤ d + 1) (hQ : Q.coeffs.length ≤ d + 1) :
    ∀ (s : Nat), s ≤ 5 →
      qsum (2 ^ (400 * s)) (fun c =>
        if ((List.range s).map (rhField c.1)).all (fun z =>
          decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z)) = true
        then 1 else 0) ≤
      (d * (2 ^ 400 / quinticGoldilocksCard + 1)) ^ s
  | 0, _ => by
    rw [Nat.mul_zero, Nat.pow_zero, Nat.pow_zero]
    rw [qsum_succ, qsum_zero, Nat.add_zero]
    exact Nat.le_refl 1
  | s + 1, hs => by
    have hPow : 2 ^ (400 * (s + 1)) = 2 ^ 400 * 2 ^ (400 * s) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    have hSplit : ∀ c : Nat,
        ((List.range (s + 1)).map (rhField c)).all (fun z =>
          decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z)) =
        (((List.range s).map (rhField (c % 2 ^ (400 * s)))).all (fun z =>
          decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z)) &&
         decide (RoundPoly.evalCoeffs P.coeffs (decodeQuintic400 ((c / 2 ^ (400 * s)) % 2 ^ 400)) =
           RoundPoly.evalCoeffs Q.coeffs (decodeQuintic400 ((c / 2 ^ (400 * s)) % 2 ^ 400)))) := by
      intro c
      rw [List.range_succ, List.map_append, List.map_singleton, List.all_append, List.all_cons,
          List.all_nil, Bool.and_true]
      have hLeft : (List.range s).map (rhField c) = (List.range s).map (rhField (c % 2 ^ (400 * s))) := by
        apply List.map_congr_left
        intro j hj
        have hjLt : j < s := List.mem_range.mp hj
        rw [rhField_slot_extract c j (by omega), rhField_slot_extract _ j (by omega)]
        have hEq : 2 ^ (400 * s) = 2 ^ (400 * j) * (2 ^ 400 * 2 ^ (400 * (s - 1 - j))) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        have hd := Nat.div_add_mod c (2 ^ (400 * s))
        generalize c / 2 ^ (400 * s) = q0, c % 2 ^ (400 * s) = r0 at hd ⊢
        rw [← hd, hEq, Nat.mul_assoc (2 ^ (400 * j)),
            Nat.mul_add_div (Nat.two_pow_pos (400 * j)),
            Nat.mul_assoc (2 ^ 400), Nat.mul_add_mod]
      have hRight : rhField c s = decodeQuintic400 ((c / 2 ^ (400 * s)) % 2 ^ 400) :=
        rhField_slot_extract c s (by omega)
      rw [hLeft, hRight]
    rw [qsum_congr_len hPow _ (fun c =>
        if (((List.range s).map (rhField (c.1 % 2 ^ (400 * s)))).all (fun z =>
            decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z)) &&
           decide (RoundPoly.evalCoeffs P.coeffs (decodeQuintic400 ((c.1 / 2 ^ (400 * s)) % 2 ^ 400)) =
             RoundPoly.evalCoeffs Q.coeffs (decodeQuintic400 ((c.1 / 2 ^ (400 * s)) % 2 ^ 400)))) = true
        then 1 else 0) (fun i j hij => by rw [hij, hSplit j.1])]
    rw [qsum_mul_div_mod_eq (2 ^ 400) (2 ^ (400 * s)) (Nat.two_pow_pos (400 * s))
      (fun hi lo =>
        if (((List.range s).map (rhField lo)).all (fun z =>
            decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z)) &&
           decide (RoundPoly.evalCoeffs P.coeffs (decodeQuintic400 (hi % 2 ^ 400)) =
             RoundPoly.evalCoeffs Q.coeffs (decodeQuintic400 (hi % 2 ^ 400)))) = true
        then 1 else 0)]
    have hRow : ∀ hi : Fin (2 ^ 400),
        qsum (2 ^ (400 * s)) (fun lo =>
          if (((List.range s).map (rhField lo.1)).all (fun z =>
              decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z)) &&
             decide (RoundPoly.evalCoeffs P.coeffs (decodeQuintic400 (hi.1 % 2 ^ 400)) =
               RoundPoly.evalCoeffs Q.coeffs (decodeQuintic400 (hi.1 % 2 ^ 400)))) = true
          then 1 else 0) ≤
        (if decide (RoundPoly.evalCoeffs P.coeffs (decodeQuintic400 hi.1) =
            RoundPoly.evalCoeffs Q.coeffs (decodeQuintic400 hi.1)) = true then 1 else 0) *
          (d * (2 ^ 400 / quinticGoldilocksCard + 1)) ^ s := by
      intro hi
      rw [Nat.mod_eq_of_lt hi.2]
      cases hHi : decide (RoundPoly.evalCoeffs P.coeffs (decodeQuintic400 hi.1) =
          RoundPoly.evalCoeffs Q.coeffs (decodeQuintic400 hi.1)) with
      | false =>
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, qsum_const, Nat.mul_zero,
          Nat.zero_mul, Nat.le_refl]
      | true =>
        simp only [Bool.and_true, ↓reduceIte, Nat.one_mul]
        exact ood_pair_multi_slice_le hNe hP hQ s (by omega)
    have hSum := qsum_le_qsum hRow
    rw [qsum_mul_right_local] at hSum
    rw [Nat.pow_succ (d * (2 ^ 400 / quinticGoldilocksCard + 1)) s,
        Nat.mul_comm _ (d * (2 ^ 400 / quinticGoldilocksCard + 1))]
    exact Nat.le_trans hSum (Nat.mul_le_mul_right _ (ood_pair_slice_le hNe hP hQ))

/-- Full-width `s`-point (`s ≤ 5`) OOD collision mass bound over `2 ^ (hi + 400 * s)` challenge
    words. -/
theorem oodCollidesN_mass (hi s d : Nat) (hs : s ≤ 5)
    (cands : List (GsUniPoly K)) (hNd : cands.Nodup)
    (hDeg : ∀ P ∈ cands, P.coeffs.length ≤ d + 1) :
    qsum (2 ^ (hi + 400 * s)) (fun c =>
      if oodCollidesN cands ((List.range s).map (rhField c.1)) = true then 1 else 0) ≤
      2 ^ hi * (binom2 cands.length * (d * (2 ^ 400 / quinticGoldilocksCard + 1)) ^ s) := by
  have hMod : ∀ c : Nat,
      ((List.range s).map (rhField c)) =
      ((List.range s).map (rhField (c % 2 ^ (400 * s)))) := by
    intro c
    apply List.map_congr_left
    intro j hj
    have hjLt : j < s := List.mem_range.mp hj
    rw [rhField_slot_extract c j (by omega), rhField_slot_extract _ j (by omega)]
    have hEq : 2 ^ (400 * s) = 2 ^ (400 * j) * (2 ^ 400 * 2 ^ (400 * (s - 1 - j))) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hd := Nat.div_add_mod c (2 ^ (400 * s))
    generalize c / 2 ^ (400 * s) = q0, c % 2 ^ (400 * s) = r0 at hd ⊢
    rw [← hd, hEq, Nat.mul_assoc (2 ^ (400 * j)),
        Nat.mul_add_div (Nat.two_pow_pos (400 * j)),
        Nat.mul_assoc (2 ^ 400), Nat.mul_add_mod]
  rw [qsum_mul_mod_eq (Nat.pow_add 2 hi (400 * s)) (Nat.two_pow_pos (400 * s)) _
    (fun u => if oodCollidesN cands ((List.range s).map (rhField u)) = true then 1 else 0)
    (fun c => by rw [hMod c.1])]
  apply Nat.mul_le_mul_left (2 ^ hi)
  clear hMod
  induction cands with
  | nil =>
    have h0 : ∀ u : Fin (2 ^ (400 * s)),
        (if oodCollidesN [] ((List.range s).map (rhField u.1)) = true then 1 else 0) = 0 :=
      fun _ => rfl
    rw [qsum_congr h0, qsum_const, Nat.mul_zero]
    exact Nat.zero_le _
  | cons P rest ih =>
    obtain ⟨hNotMem, hRestNd⟩ := List.pairwise_cons.mp hNd
    have hSplit : ∀ u : Fin (2 ^ (400 * s)),
        (if oodCollidesN (P :: rest) ((List.range s).map (rhField u.1)) = true then 1 else 0) ≤
        (if rest.any (fun Q => ((List.range s).map (rhField u.1)).all (fun z =>
            decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z))) = true
          then 1 else 0) +
        (if oodCollidesN rest ((List.range s).map (rhField u.1)) = true then 1 else 0) := by
      intro u
      change (if (rest.any _ || oodCollidesN rest _) = true then 1 else 0) ≤ _
      cases rest.any _ <;> cases oodCollidesN rest _ <;> decide
    have hSum := qsum_le_qsum hSplit
    rw [qsum_add] at hSum
    have hHead :
        qsum (2 ^ (400 * s)) (fun u =>
          if rest.any (fun Q => ((List.range s).map (rhField u.1)).all (fun z =>
              decide (RoundPoly.evalCoeffs P.coeffs z = RoundPoly.evalCoeffs Q.coeffs z))) = true
          then 1 else 0) ≤
        rest.length * (d * (2 ^ 400 / quinticGoldilocksCard + 1)) ^ s := by
      refine qsum_any_le_mul _ (2 ^ (400 * s)) _ rest (fun Q hQ => ?_)
      exact ood_pair_multi_slice_le (fun hEq => hNotMem Q hQ hEq)
        (hDeg P List.mem_cons_self) (hDeg Q (List.mem_cons_of_mem P hQ)) s hs
    have hTail := ih hRestNd (fun Q hQ => hDeg Q (List.mem_cons_of_mem P hQ))
    rw [List.length_cons, binom2_succ_local, Nat.add_mul]
    exact Nat.le_trans hSum (Nat.add_le_add hHead hTail)

/-! ## §5d. Parametric RBR State Machine & `buildRateHalfCert` -/

/-- Default dummy level witness. -/
private def dfltLevel : RateHalfLevelWitness := ⟨0, 0, 0, 0⟩

/-- Per-round exact integer bad-challenge budget for a single fold level `j` at width `hiBits + 2000`. -/
def rhFoldBad (hiBits : Nat) (st : RateHalfStageWitness) (j : Nat) : Nat :=
  let lv := st.levels.getD j dfltLevel
  2 ^ (hiBits + 400) * ((2 ^ 400 / quinticGoldilocksCard + 1) ^ 4 *
    slicedFourChallengeCountTight (2 ^ (st.logDomain + j)) (2 ^ (st.rem + j))
      (2 ^ j * st.agreeBase + 1) lv.B lv.m lv.Dy quinticGoldilocksCard)

/-- Per-round exact integer bad-challenge budget for a non-terminal commit/OOD round. -/
def rhOodBad (hiBits : Nat) (st stNext : RateHalfStageWitness) : Nat :=
  let LNext := JohnsonBound.johnsonBound (2 ^ (stNext.logDomain + stNext.foldK))
    (2 ^ stNext.foldK * stNext.agreeBase + 2) (2 ^ st.rem + 1)
  2 ^ ((hiBits + 2000) - 400 * st.oodCount) *
    (binom2 LNext * ((2 ^ st.rem + 1) * (2 ^ 400 / quinticGoldilocksCard + 1)) ^ st.oodCount)

/-- Per-round exact integer bad-challenge budget for the distinct-fiber Lehmer query check. -/
def rhQueryBad (hiBits : Nat) (st : RateHalfStageWitness) : Nat :=
  2 ^ 2000 * ((2 ^ hiBits / affineFallingFactorial (2 ^ st.logDomain) st.queryCount + 1) *
    affineFallingFactorial (st.agreeBase + 1) st.queryCount)

/-- Per-round exact integer bad-challenge budget for the non-terminal combiner check. -/
def rhCombBad (hiBits : Nat) (st stNext : RateHalfStageWitness) : Nat :=
  let LNext := JohnsonBound.johnsonBound (2 ^ (stNext.logDomain + stNext.foldK))
    (2 ^ stNext.foldK * stNext.agreeBase + 2) (2 ^ st.rem + 1)
  2 ^ (hiBits + 1600) * (LNext * (st.oodCount + st.queryCount) * (2 ^ 400 / quinticGoldilocksCard + 1))

/-- List of exact per-round bad-challenge counts matching `roundCapsAux` round-for-round. -/
def rhBadListAux (hiBits : Nat) : List RateHalfStageWitness → List Nat
  | [] => []
  | [st] =>
    ((List.range st.foldK).reverse.map (rhFoldBad hiBits st)) ++ [0, rhQueryBad hiBits st]
  | st :: stNext :: rest =>
    ((List.range st.foldK).reverse.map (rhFoldBad hiBits st)) ++
      [rhOodBad hiBits st stNext, rhQueryBad hiBits st + rhCombBad hiBits st stNext] ++
      rhBadListAux hiBits (stNext :: rest)

private theorem rhBadListAux_length (hiBits : Nat) :
    ∀ stages : List RateHalfStageWitness,
      (rhBadListAux hiBits stages).length = rhRoundsOf stages
  | [] => rfl
  | [st] => by
    unfold rhBadListAux rhRoundsOf
    rw [List.length_append, List.length_map, List.length_reverse, List.length_range]
    rfl
  | st :: stNext :: rest => by
    unfold rhBadListAux rhRoundsOf
    rw [List.length_append, List.length_append, List.length_map, List.length_reverse,
        List.length_range, rhBadListAux_length hiBits (stNext :: rest)]
    rfl

private theorem list_getD_append_left {α : Type} (xs ys : List α) (d : α) (i : Nat)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]

private theorem list_getD_append_right {α : Type} (xs ys : List α) (d : α) (i : Nat)
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right hi]

private theorem list_getD_reverse_map {α β : Type} (f : α → β) (xs : List α) (d : β) (d0 : α)
    (i : Nat) (hi : i < xs.length) :
    (xs.reverse.map f).getD i d = f (xs.getD (xs.length - 1 - i) d0) := by
  have hiRev : i < xs.reverse.length := by rw [List.length_reverse]; exact hi
  have hiMap : i < (xs.reverse.map f).length := by rw [List.length_map]; exact hiRev
  have hSub : xs.length - 1 - i < xs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiMap, Option.getD_some,
      List.getElem_map, List.getElem_reverse,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSub, Option.getD_some]

private def rhStageLive_def_aux (st : RateHalfStageWitness) (remFolds : Nat)
    (O : Nat → K) (K_cur : List K) (cl : K) : Bool :=
  rhHasValidWitness (2 ^ (st.rem + remFolds) + 1) (2 ^ remFolds * st.agreeBase + 2)
    (antipodalDom (st.logDomain + remFolds)) O K_cur cl

private def rhNextCands (stNext : RateHalfStageWitness) (tbl : List K) : List (GsUniPoly K) :=
  gsDecodeList (2 ^ (stNext.rem + stNext.foldK) + 1) (2 ^ stNext.foldK * stNext.agreeBase + 2)
    (antipodalDom (stNext.logDomain + stNext.foldK))
    (lookupDomOracle (antipodalDom (stNext.logDomain + stNext.foldK))
      (stageAdjOracle stNext.foldK stNext.logDomain (fun p => tbl.getD p CommRingOps.zero)))

/-- Inductive RBR state machine for any multi-stage, multi-fold rate-half WHIR schedule. -/
private inductive RhPhase where
  | stage (st : RateHalfStageWitness) (rest : List RateHalfStageWitness) (remFolds : Nat)
      (oracle : Nat → K) (kernel : List K) (claim : K)
  | committed (st : RateHalfStageWitness) (rest : List RateHalfStageWitness)
      (oracle : Nat → K) (kernel : List K) (claim : K)
      (cmMsg : WhirMsg K) (cmChal : Nat)
  | done (ok : Bool)
  | dead

private def RhPhase.live : RhPhase → Bool
  | .stage st _ remFolds O K_cur cl => rhStageLive_def_aux st remFolds O K_cur cl
  | .committed st rest O K_cur cl cmMsg cmChal =>
    match rest with
    | [] => rhStageLive_def_aux st 0 O K_cur cl
    | stNext :: _ =>
      rhStageLive_def_aux st 0 O K_cur cl ||
      oodCollidesN (rhNextCands stNext cmMsg.table)
        ((List.range st.oodCount).map (rhField cmChal))
  | .done ok => ok
  | .dead => false

private def rhStart (w : RateHalfSchedWitness) (x : WhirStmt K) : RhPhase :=
  match w.stages with
  | [] => .dead
  | st0 :: rest0 =>
    .stage st0 rest0 st0.foldK
      (stageAdjOracle st0.foldK st0.logDomain (fun p => x.table.getD p CommRingOps.zero))
      (initKernel (st0.rem + st0.foldK))
      x.claim

private def rhStep : RhPhase → WhirMsg K × Nat → RhPhase
  | .stage st rest (k' + 1) O K_cur cl, (m, c) =>
    if m.poly.length ≤ 5 then
      let φ := rhField c 0
      let θ := rhField c 1
      let α := rhField c 2
      let β := rhField c 3
      let O' := hemVirtualFoldOracle θ α β
        (antipodalDom (st.logDomain + k' + 1)) (antipodalDom (st.logDomain + k')) O
      let K' := hemKernelFold φ K_cur
      let cl' := hemBridgeFoldClaim cl
        (m.poly.getD 0 CommRingOps.zero) (m.poly.getD 1 CommRingOps.zero)
        (m.poly.getD 2 CommRingOps.zero) (m.poly.getD 3 CommRingOps.zero)
        (m.poly.getD 4 CommRingOps.zero) φ θ α β
      .stage st rest k' O' K' cl'
    else .dead
  | .stage st rest 0 O K_cur cl, (m, c) =>
    .committed st rest O K_cur cl m c
  | .committed st rest O K_cur cl cmMsg cmChal, (m, c) =>
    if m.answers.length = st.oodCount then
      match rest with
      | [] =>
        .done (decide (cmMsg.poly.length ≤ 2 ^ st.rem + 2) &&
          decide (ringDot cmMsg.poly K_cur = cl) &&
          (List.range st.queryCount).all (fun j =>
            let pos := whirDistinctPosition c j (2 ^ st.logDomain)
            decide (RoundPoly.evalCoeffs cmMsg.poly
              (rhCosetPt st.logDomain (bitRev st.logDomain pos)) = O pos)))
      | stNext :: rest' =>
        let zs := (List.range st.oodCount).map (rhField cmChal)
        let γ := rhField c 0
        let qPts := (List.range st.queryCount).map (fun j =>
          rhCosetPt st.logDomain (bitRev st.logDomain
            (whirDistinctPosition c j (2 ^ st.logDomain))))
        let folded := (List.range st.queryCount).map (fun j =>
          O (whirDistinctPosition c j (2 ^ st.logDomain)))
        let K_next := combineKernel K_cur γ (zs ++ qPts)
        let cl_next := combineClaim cl γ (m.answers ++ folded)
        let O_next := stageAdjOracle stNext.foldK stNext.logDomain
          (fun p => cmMsg.table.getD p CommRingOps.zero)
        .stage stNext rest' stNext.foldK O_next K_next cl_next
    else .dead
  | .done _, _ => .dead
  | .dead, _ => .dead

private def rhRun (w : RateHalfSchedWitness) (x : WhirStmt K) (tr : List (WhirMsg K × Nat)) : RhPhase :=
  tr.foldl rhStep (rhStart w x)

/-- Structural invariant linking `phase`, remaining stages suffix, kernel length, and round index. -/
private def RhInv (w : RateHalfSchedWitness) (r : Nat) : RhPhase → Prop
  | .stage st rest remFolds _ K_cur _ =>
    ∃ pre : List RateHalfStageWitness,
      w.stages = pre ++ (st :: rest) ∧
      remFolds ≤ st.foldK ∧
      K_cur.length = 2 ^ (st.rem + remFolds) + 2 ∧
      r = rhRoundsOf pre + (st.foldK - remFolds)
  | .committed st rest _ K_cur _ _ _ =>
    ∃ pre : List RateHalfStageWitness,
      w.stages = pre ++ (st :: rest) ∧
      K_cur.length = 2 ^ st.rem + 2 ∧
      r = rhRoundsOf pre + st.foldK + 1
  | .done _ => True
  | .dead => True

private theorem checkStagesOk_suffix {hiBits : Nat} {pre suf : List RateHalfStageWitness}
    (h : checkStagesOk hiBits (pre ++ suf) = true) (hNe : suf ≠ []) :
    checkStagesOk hiBits suf = true := by
  induction pre with
  | nil => exact h
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases suf with
      | nil => exact absurd rfl hNe
      | cons s ss => exact ih (checkStagesOk_transition h).2
    | cons p2 ps' =>
      exact ih (checkStagesOk_transition h).2

private theorem rhRoundsOf_append (xs ys : List RateHalfStageWitness) :
    rhRoundsOf (xs ++ ys) = rhRoundsOf xs + rhRoundsOf ys := by
  induction xs with
  | nil => rw [List.nil_append, rhRoundsOf, Nat.zero_add]
  | cons x xs ih =>
    rw [List.cons_append, rhRoundsOf, rhRoundsOf, ih]; omega

private theorem rhBadListAux_append (hiBits : Nat) (xs ys : List RateHalfStageWitness)
    (hNe : ys ≠ []) :
    rhBadListAux hiBits (xs ++ ys) =
      (rhBadListAux hiBits (xs ++ ys)).take (rhRoundsOf xs) ++ rhBadListAux hiBits ys := by
  induction xs with
  | nil =>
    rw [List.nil_append, rhRoundsOf, List.take_zero, List.nil_append]
  | cons x xs ih =>
    cases hxs : xs ++ ys with
    | nil =>
      have : xs = [] ∧ ys = [] := List.append_eq_nil_iff.mp hxs
      exact absurd this.2 hNe
    | cons y ys' =>
      let headBlock : List Nat :=
        ((List.range x.foldK).reverse.map (rhFoldBad hiBits x)) ++
          [rhOodBad hiBits x y, rhQueryBad hiBits x + rhCombBad hiBits x y]
      have hStep : rhBadListAux hiBits (x :: y :: ys') =
          headBlock ++ rhBadListAux hiBits (y :: ys') := rfl
      have hLenPrefix : headBlock.length = x.foldK + 2 := by
        dsimp only [headBlock]
        rw [List.length_append, List.length_map, List.length_reverse, List.length_range]
        rfl
      have hTakeAll : headBlock.take (x.foldK + 2 + rhRoundsOf xs) = headBlock :=
        List.take_of_length_le (by omega)
      have hRoundsCons : rhRoundsOf (x :: xs) = (x.foldK + 2) + rhRoundsOf xs := rfl
      rw [List.cons_append, hxs, hStep, hRoundsCons, List.take_append, hLenPrefix, hTakeAll,
          Nat.add_sub_cancel_left, ← hxs]
      rw [List.append_assoc headBlock]
      exact congrArg (headBlock ++ ·) ih

private theorem rhBadListAux_getD_suffix (hiBits : Nat) (pre suf : List RateHalfStageWitness)
    (hNe : suf ≠ []) (k : Nat) :
    (rhBadListAux hiBits (pre ++ suf)).getD (rhRoundsOf pre + k) 0 =
      (rhBadListAux hiBits suf).getD k 0 := by
  have hApp := rhBadListAux_append hiBits pre suf hNe
  have hLenTot : rhRoundsOf pre ≤ (rhBadListAux hiBits (pre ++ suf)).length := by
    rw [rhBadListAux_length, rhRoundsOf_append]; omega
  have hTakeLen : ((rhBadListAux hiBits (pre ++ suf)).take (rhRoundsOf pre)).length = rhRoundsOf pre := by
    rw [List.length_take]; exact Nat.min_eq_left hLenTot
  conv => lhs; rw [hApp]
  rw [list_getD_append_right _ _ 0 (rhRoundsOf pre + k) (by omega), hTakeLen, Nat.add_sub_cancel_left]

private theorem rhInv_start (w : RateHalfSchedWitness) (x : WhirStmt K) :
    RhInv w 0 (rhStart w x) := by
  unfold rhStart
  cases h : w.stages with
  | nil => trivial
  | cons st0 rest0 =>
    refine ⟨[], ?_, Nat.le_refl _, initKernel_length _, ?_⟩
    · rw [List.nil_append]; exact h
    · unfold rhRoundsOf; omega

private theorem rhInv_step (hiBits : Nat) (w : RateHalfSchedWitness) (hOk : w.checkOk hiBits = true)
    (r : Nat) (p : RhPhase) (mc : WhirMsg K × Nat) (hInv : RhInv w r p) :
    RhInv w (r + 1) (rhStep p mc) := by
  rcases mc with ⟨m, c⟩
  cases p with
  | dead | done _ => trivial
  | stage st rest remFolds O K_cur cl =>
    rcases hInv with ⟨pre, hSplit, hRemLe, hKLen, hrEq⟩
    have hSufOk := checkStagesOk_suffix (by rw [← hSplit]; exact hOk) (List.cons_ne_nil _ _)
    have hBase := checkStagesOk_head_base hSufOk
    unfold checkStageBaseOk at hBase
    rw [Bool.and_eq_true] at hBase
    have hRemPos : 1 ≤ st.rem := (of_decide_eq_true hBase.1).2.1
    cases remFolds with
    | zero =>
      unfold rhStep
      refine ⟨pre, hSplit, ?_, ?_⟩
      · simpa only [Nat.add_zero] using hKLen
      · omega
    | succ k' =>
      if hm : m.poly.length ≤ 5 then
        have hStepEq : rhStep (.stage st rest (k' + 1) O K_cur cl) (m, c) =
            .stage st rest k'
              (hemVirtualFoldOracle (rhField c 1) (rhField c 2) (rhField c 3)
                (antipodalDom (st.logDomain + k' + 1)) (antipodalDom (st.logDomain + k')) O)
              (hemKernelFold (rhField c 0) K_cur)
              (hemBridgeFoldClaim cl
                (m.poly.getD 0 CommRingOps.zero) (m.poly.getD 1 CommRingOps.zero)
                (m.poly.getD 2 CommRingOps.zero) (m.poly.getD 3 CommRingOps.zero)
                (m.poly.getD 4 CommRingOps.zero) (rhField c 0) (rhField c 1) (rhField c 2) (rhField c 3)) := by
          unfold rhStep; simp only [hm, ↓reduceIte]
        rw [hStepEq]
        refine ⟨pre, hSplit, by omega, ?_, by omega⟩
        have hEven : K_cur.length = 2 * (2 ^ (st.rem + k') + 1) := by
          rw [hKLen, ← Nat.add_assoc, Nat.pow_succ', Nat.mul_add, Nat.mul_one]
        have hFoldLen := (splitEvenOdd_spec (2 ^ (st.rem + k') + 1) K_cur (rhField c 0) hEven).2.2.2.2
        omega
      else
        have hStepEq : rhStep (.stage st rest (k' + 1) O K_cur cl) (m, c) = .dead := by
          unfold rhStep; simp only [hm, ↓reduceIte]
        rw [hStepEq]; trivial
  | committed st rest O K_cur cl cmMsg cmChal =>
    rcases hInv with ⟨pre, hSplit, hKLen, hrEq⟩
    have hSufOk := checkStagesOk_suffix (by rw [← hSplit]; exact hOk) (List.cons_ne_nil _ _)
    if hAns : m.answers.length = st.oodCount then
      cases rest with
      | nil =>
        have hStepEq : rhStep (.committed st [] O K_cur cl cmMsg cmChal) (m, c) =
            .done (decide (cmMsg.poly.length ≤ 2 ^ st.rem + 2) &&
              decide (ringDot cmMsg.poly K_cur = cl) &&
              (List.range st.queryCount).all (fun j =>
                let pos := whirDistinctPosition c j (2 ^ st.logDomain)
                decide (RoundPoly.evalCoeffs cmMsg.poly
                  (rhCosetPt st.logDomain (bitRev st.logDomain pos)) = O pos))) := by
          unfold rhStep; simp only [hAns, ↓reduceIte]
        rw [hStepEq]; trivial
      | cons stNext rest' =>
        have hStepEq : rhStep (.committed st (stNext :: rest') O K_cur cl cmMsg cmChal) (m, c) =
            .stage stNext rest' stNext.foldK
              (stageAdjOracle stNext.foldK stNext.logDomain (fun p => cmMsg.table.getD p CommRingOps.zero))
              (combineKernel K_cur (rhField c 0)
                ((List.range st.oodCount).map (rhField cmChal) ++
                  (List.range st.queryCount).map (fun j =>
                    rhCosetPt st.logDomain (bitRev st.logDomain
                      (whirDistinctPosition c j (2 ^ st.logDomain))))))
              (combineClaim cl (rhField c 0)
                (m.answers ++ (List.range st.queryCount).map (fun j =>
                  O (whirDistinctPosition c j (2 ^ st.logDomain))))) := by
          unfold rhStep; simp only [hAns, ↓reduceIte]
        rw [hStepEq]
        have ⟨hTrans, _⟩ := checkStagesOk_transition hSufOk
        unfold checkTransitionOk at hTrans
        have hDegMatch : stNext.rem + stNext.foldK = st.rem := (of_decide_eq_true hTrans).1
        refine ⟨pre ++ [st], ?_, Nat.le_refl _, ?_, ?_⟩
        · rw [List.append_assoc, List.singleton_append]; exact hSplit
        · rw [combineKernel_length, hKLen, hDegMatch]
        · rw [rhRoundsOf_append, rhRoundsOf, rhRoundsOf, Nat.add_zero, Nat.sub_self, Nat.add_zero]
          omega
    else
      have hStepEq : rhStep (.committed st rest O K_cur cl cmMsg cmChal) (m, c) = .dead := by
        unfold rhStep; simp only [hAns, ↓reduceIte]
      rw [hStepEq]; trivial

private theorem rhInv_run (hiBits : Nat) (w : RateHalfSchedWitness) (hOk : w.checkOk hiBits = true)
    (x : WhirStmt K) (tr : List (WhirMsg K × Nat)) :
    RhInv w tr.length (rhRun w x tr) := by
  have hGen : ∀ (ts : List (WhirMsg K × Nat)) (r : Nat) (p : RhPhase),
      RhInv w r p → RhInv w (r + ts.length) (ts.foldl rhStep p) := by
    intro ts
    induction ts with
    | nil => intro r p h; simpa only [List.foldl_nil, List.length_nil, Nat.add_zero] using h
    | cons mc rest ih =>
      intro r p h
      have h1 := ih (r + 1) (rhStep p mc) (rhInv_step hiBits w hOk r p mc h)
      simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h1
  unfold rhRun
  simpa only [Nat.zero_add] using hGen tr 0 (rhStart w x) (rhInv_start w x)

/-- `init_false`: a statement outside `whirInLang` starts in a false RBR state. -/
private theorem rhStart_false (hiBits : Nat) (w : RateHalfSchedWitness)
    (hOk : w.checkOk hiBits = true)
    (x : WhirStmt K) (hx : ¬ whirInLang (rateHalfEnvOf w) w.toSched x) :
    (rhStart w x).live = false := by
  cases hSt : w.stages with
  | nil =>
    unfold RateHalfSchedWitness.checkOk at hOk
    rw [hSt] at hOk
    exact absurd hOk Bool.false_ne_true
  | cons st0 rest0 =>
    have hBase := checkStagesOk_head_base (by rw [← hSt]; exact hOk)
    unfold checkStageBaseOk at hBase
    rw [Bool.and_eq_true] at hBase
    obtain ⟨hK1, _, hLogLe, _, _, _, _, _, _, _, _⟩ := of_decide_eq_true hBase.1
    have hLvl0 : checkLevelOk st0.logDomain st0.rem st0.agreeBase (st0.foldK - 1)
        (st0.levels.getD (st0.foldK - 1) dfltLevel) = true :=
      List.all_eq_true.mp hBase.2 (st0.foldK - 1) (List.mem_range.mpr (by omega))
    unfold checkLevelOk at hLvl0
    rw [Bool.and_eq_true] at hLvl0
    have hdA : 2 ^ (st0.rem + (st0.foldK - 1)) + 2 ≤ 2 ^ (st0.foldK - 1) * st0.agreeBase + 1 :=
      (of_decide_eq_true hLvl0.1).1
    have hPowEq : 2 ^ st0.foldK = 2 * 2 ^ (st0.foldK - 1) := by
      have hSub : st0.foldK = (st0.foldK - 1) + 1 := by omega
      conv => lhs; rw [hSub, Nat.pow_succ']
    have hPowRem : 2 ^ (st0.rem + st0.foldK) = 2 * 2 ^ (st0.rem + (st0.foldK - 1)) := by
      have hSub : st0.rem + st0.foldK = (st0.rem + (st0.foldK - 1)) + 1 := by omega
      conv => lhs; rw [hSub, Nat.pow_succ']
    have hdATop : (2 ^ (st0.rem + st0.foldK) + 1) + 1 ≤ 2 ^ st0.foldK * st0.agreeBase + 2 := by
      rw [hPowRem, hPowEq, Nat.mul_assoc]; omega
    cases hLive : (rhStart w x).live with
    | false => rfl
    | true =>
      exfalso
      unfold rhStart at hLive
      rw [hSt] at hLive
      change rhStageLive_def_aux st0 st0.foldK _ _ _ = true at hLive
      unfold rhStageLive_def_aux at hLive
      obtain ⟨Q, hQ⟩ := (rhHasValidWitness_true_iff _ _ _
        (antipodalDom_nodup (st0.logDomain + st0.foldK) hLogLe) hdATop _ _ _).mp hLive
      rw [polyWitnessValid_def] at hQ
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
      apply hx
      unfold whirInLang RateHalfSchedWitness.toSched
      rw [hSt, List.map_cons]
      refine ⟨Q, ?_, ?_, ?_⟩
      · have hDegGe : 2 ^ (st0.rem + st0.foldK) + 2 ≤ 2 ^ st0.foldK * (2 ^ st0.rem + 1) + 1 := by
          have h2k : 2 ≤ 2 ^ st0.foldK := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hK1
            simpa only [Nat.pow_one] using this
          rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add, Nat.add_comm st0.foldK st0.rem]
          omega
        exact Nat.le_trans hQ.1.1 hDegGe
      · have hAgEq := stageAdj_agreeCount_eq st0.foldK st0.logDomain (rateHalfEnvOf w) x.table Q
          (fun p _ => by
            unfold rateHalfEnvOf rateHalfDomPt
            dsimp only
            rw [ite_true_eq _ _ rfl, hSt])
        dsimp only [RateHalfStageWitness.toWhirStage, WhirStage.domainSize]
        rw [← hAgEq]
        exact Nat.le_trans (by omega : 2 ^ st0.foldK * st0.agreeBase ≤ 2 ^ st0.foldK * st0.agreeBase + 2) hQ.1.2
      · unfold rateHalfEnvOf rateHalfInitKernelLen
        dsimp only
        rw [hSt]
        exact hQ.2

/-- Fold-round flip count bound via `rhField_quad_mass` + `sliced_singleStep_bridge_four_challenge_bound`. -/
private theorem rhStep_fold_flips (hiBits : Nat) (st : RateHalfStageWitness)
    (rest : List RateHalfStageWitness)
    (k' : Nat) (O : Nat → K) (K_cur : List K) (cl : K) (m : WhirMsg K)
    (hBase : checkStageBaseOk hiBits st = true) (hk' : k' < st.foldK)
    (hKLen : K_cur.length = 2 ^ (st.rem + (k' + 1)) + 2)
    (hDoomed : (RhPhase.stage st rest (k' + 1) O K_cur cl).live = false) :
    qsum (2 ^ (hiBits + 2000)) (fun c =>
      if (rhStep (.stage st rest (k' + 1) O K_cur cl) (m, c.1)).live = true then 1 else 0) ≤
      rhFoldBad hiBits st k' := by
  unfold checkStageBaseOk at hBase
  rw [Bool.and_eq_true] at hBase
  obtain ⟨_, _, hLogLe, _, _, _, _, _, _, _, _⟩ := of_decide_eq_true hBase.1
  have hLvl := List.all_eq_true.mp hBase.2 k' (List.mem_range.mpr hk')
  unfold checkLevelOk at hLvl
  rw [Bool.and_eq_true] at hLvl
  have hdA : 2 ^ (st.rem + k') + 2 ≤ 2 ^ k' * st.agreeBase + 1 := (of_decide_eq_true hLvl.1).1
  have hParams : slicedParamsOk (2 ^ (st.logDomain + k')) (2 ^ (st.rem + k') + 1)
      ((2 ^ k' * st.agreeBase + 1) + 1) (st.levels.getD k' dfltLevel).B
      (st.levels.getD k' dfltLevel).m (st.levels.getD k' dfltLevel).Dy = true := hLvl.2
  if hm : m.poly.length ≤ 5 then
    have hPair : IsAntipodalDomainPair (antipodalDom (st.logDomain + k' + 1))
        (antipodalDom (st.logDomain + k')) :=
      antipodalDom_pair (st.logDomain + k') (by omega)
    have hPowD : 2 * 2 ^ (st.rem + k') + 1 = 2 ^ (st.rem + (k' + 1)) + 1 := by
      rw [← Nat.add_assoc, Nat.pow_succ']
    have hPowA : 2 * (2 ^ k' * st.agreeBase + 1) = 2 ^ (k' + 1) * st.agreeBase + 2 := by
      rw [Nat.pow_succ', Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have hInvIn : ∀ Q : List K,
        polyWitnessValid (antipodalDom (st.logDomain + k' + 1))
          (2 * (2 ^ k' * st.agreeBase + 1)) (2 * 2 ^ (st.rem + k') + 1) O K_cur cl Q = false := by
      rw [hPowD, hPowA]
      exact rhHasValidWitness_false_imp _ _ _
        (antipodalDom_nodup (st.logDomain + (k' + 1)) (by omega))
        (by
          have h1 : (2 ^ (st.rem + (k' + 1)) + 1) + 1 = 2 * (2 ^ (st.rem + k') + 1) := by
            rw [← hPowD]; omega
          rw [h1, ← hPowA]; omega)
        O K_cur cl hDoomed
    have hKernEven : K_cur.length = 2 * (2 ^ (st.rem + k') + 1) := by
      rw [hKLen, ← Nat.add_assoc, Nat.pow_succ']; omega
    have hStepPred : ∀ c : Fin (2 ^ (hiBits + 2000)),
        (rhStep (.stage st rest (k' + 1) O K_cur cl) (m, c.1)).live =
        rhStageLive_def_aux st k'
          (hemVirtualFoldOracle (rhField c.1 1) (rhField c.1 2) (rhField c.1 3)
            (antipodalDom (st.logDomain + k' + 1)) (antipodalDom (st.logDomain + k')) O)
          (hemKernelFold (rhField c.1 0) K_cur)
          (hemBridgeFoldClaim cl (m.poly.getD 0 CommRingOps.zero) (m.poly.getD 1 CommRingOps.zero)
            (m.poly.getD 2 CommRingOps.zero) (m.poly.getD 3 CommRingOps.zero)
            (m.poly.getD 4 CommRingOps.zero)
            (rhField c.1 0) (rhField c.1 1) (rhField c.1 2) (rhField c.1 3)) := by
      intro c
      unfold rhStep
      simp only [hm, ↓reduceIte]
      rfl
    have hWidth : 2 ^ (hiBits + 2000) = 2 ^ ((hiBits + 400) + 1600) := by
      apply congrArg (2 ^ ·); omega
    have hCon := qsum_congr (fun c : Fin (2 ^ (hiBits + 2000)) =>
      congrArg (fun b => if b = true then 1 else 0) (hStepPred c))
    rw [hCon]
    rw [qsum_congr_len hWidth _ (fun c =>
        if rhStageLive_def_aux st k'
            (hemVirtualFoldOracle (rhField c.1 1) (rhField c.1 2) (rhField c.1 3)
              (antipodalDom (st.logDomain + k' + 1)) (antipodalDom (st.logDomain + k')) O)
            (hemKernelFold (rhField c.1 0) K_cur)
            (hemBridgeFoldClaim cl (m.poly.getD 0 CommRingOps.zero) (m.poly.getD 1 CommRingOps.zero)
              (m.poly.getD 2 CommRingOps.zero) (m.poly.getD 3 CommRingOps.zero)
              (m.poly.getD 4 CommRingOps.zero)
              (rhField c.1 0) (rhField c.1 1) (rhField c.1 2) (rhField c.1 3)) = true
        then 1 else 0) (fun _ _ hij => by rw [hij])]
    have hQuad := rhField_quad_mass (hiBits + 400)
      (slicedFourChallengeCountTight (2 ^ (st.logDomain + k')) (2 ^ (st.rem + k'))
        (2 ^ k' * st.agreeBase + 1) (st.levels.getD k' dfltLevel).B
        (st.levels.getD k' dfltLevel).m (st.levels.getD k' dfltLevel).Dy quinticGoldilocksCard)
      (fun φ θ α β =>
        rhStageLive_def_aux st k'
          (hemVirtualFoldOracle θ α β (antipodalDom (st.logDomain + k' + 1))
            (antipodalDom (st.logDomain + k')) O)
          (hemKernelFold φ K_cur)
          (hemBridgeFoldClaim cl (m.poly.getD 0 CommRingOps.zero) (m.poly.getD 1 CommRingOps.zero)
            (m.poly.getD 2 CommRingOps.zero) (m.poly.getD 3 CommRingOps.zero)
            (m.poly.getD 4 CommRingOps.zero) φ θ α β))
      (fun L hNd hAll => by
        have hBnd := sliced_singleStep_bridge_four_challenge_bound_tight
          (antipodalDom (st.logDomain + k' + 1)) (antipodalDom (st.logDomain + k'))
          quinticPool K_cur (2 ^ (st.rem + k')) (2 ^ k' * st.agreeBase + 1)
          (st.levels.getD k' dfltLevel).B (st.levels.getD k' dfltLevel).m
          (st.levels.getD k' dfltLevel).Dy (2 ^ (st.rem + k') + 1)
          O cl (m.poly.getD 0 CommRingOps.zero) (m.poly.getD 1 CommRingOps.zero)
          (m.poly.getD 2 CommRingOps.zero) (m.poly.getD 3 CommRingOps.zero)
          (m.poly.getD 4 CommRingOps.zero)
          hPair quinticPool_nodup hdA hKernEven
          (by rw [antipodalDom_length]; exact hParams)
          hInvIn L hNd (fun ch hch hNo => by
            have hT := hAll ch hch
            unfold rhStageLive_def_aux at hT
            have hA1 : 2 ^ k' * st.agreeBase + 2 = (2 ^ k' * st.agreeBase + 1) + 1 := rfl
            rw [hA1] at hT
            obtain ⟨P, hP⟩ := (rhHasValidWitness_true_iff _ _ _ hPair.nodup_out
              (by omega) _ _ _).mp hT
            exact hNo ⟨P, hP⟩)
        rwa [antipodalDom_length, quinticPool_length] at hBnd)
    unfold rhFoldBad
    dsimp only
    rw [Nat.mul_comm ((2 ^ 400 / quinticGoldilocksCard + 1) ^ 4)]
    exact hQuad
  else
    have h0 : ∀ c : Fin (2 ^ (hiBits + 2000)),
        (if (rhStep (.stage st rest (k' + 1) O K_cur cl) (m, c.1)).live = true then 1 else 0) = 0 := by
      intro c
      unfold rhStep
      simp only [hm, ↓reduceIte]
      rfl
    rw [qsum_congr h0, qsum_const, Nat.mul_zero]
    exact Nat.zero_le _

/-- Commit/OOD round flip count bound (0 at terminal stage, `rhOodBad` at non-terminal stage). -/
private theorem rhStep_commit_flips (hiBits : Nat) (st : RateHalfStageWitness)
    (rest : List RateHalfStageWitness)
    (O : Nat → K) (K_cur : List K) (cl : K) (m : WhirMsg K)
    (hSufOk : checkStagesOk hiBits (st :: rest) = true)
    (hDoomed : (RhPhase.stage st rest 0 O K_cur cl).live = false) :
    qsum (2 ^ (hiBits + 2000)) (fun c =>
      if (rhStep (.stage st rest 0 O K_cur cl) (m, c.1)).live = true then 1 else 0) ≤
      match rest with | [] => 0 | stNext :: _ => rhOodBad hiBits st stNext := by
  have hBase := checkStagesOk_head_base hSufOk
  unfold checkStageBaseOk at hBase
  rw [Bool.and_eq_true] at hBase
  obtain ⟨_, _, _, _, hOodLe5, _, _, _, _, _, _⟩ := of_decide_eq_true hBase.1
  cases rest with
  | nil =>
    have h0 : ∀ c : Fin (2 ^ (hiBits + 2000)),
        (if (rhStep (.stage st [] 0 O K_cur cl) (m, c.1)).live = true then 1 else 0) = 0 := by
      intro c
      change (if rhStageLive_def_aux st 0 O K_cur cl = true then 1 else 0) = 0
      change rhStageLive_def_aux st 0 O K_cur cl = false at hDoomed
      rw [hDoomed]; rfl
    rw [qsum_congr h0, qsum_const, Nat.mul_zero]
    exact Nat.le_refl 0
  | cons stNext rest' =>
    have ⟨hTrans, hNextOk⟩ := checkStagesOk_transition hSufOk
    have hNextBase := checkStagesOk_head_base hNextOk
    unfold checkStageBaseOk at hNextBase
    rw [Bool.and_eq_true] at hNextBase
    have hNextLogLe : stNext.logDomain + stNext.foldK ≤ 32 := (of_decide_eq_true hNextBase.1).2.2.1
    unfold checkTransitionOk at hTrans
    obtain ⟨hDegMatch, hdANext, hJohnDen, _, _⟩ := of_decide_eq_true hTrans
    let cands := rhNextCands stNext m.table
    have hDomNd : (antipodalDom (stNext.logDomain + stNext.foldK)).Nodup :=
      antipodalDom_nodup _ hNextLogLe
    have hDomLen : (antipodalDom (stNext.logDomain + stNext.foldK)).length =
        2 ^ (stNext.logDomain + stNext.foldK) := antipodalDom_length _
    have hCandsNd : cands.Nodup := gsDecodeList_nodup _ _ _ _
    have hCandsDeg : ∀ P ∈ cands, P.coeffs.length ≤ (2 ^ st.rem + 1) + 1 := by
      intro P hP
      have hSpec := (mem_gsDecodeList_iff _ hDomNd (by rw [hDegMatch]; exact hdANext) P).mp hP
      rw [hDegMatch] at hSpec
      exact hSpec.1
    have hCandsLen : cands.length ≤
        JohnsonBound.johnsonBound (2 ^ (stNext.logDomain + stNext.foldK))
          (2 ^ stNext.foldK * stNext.agreeBase + 2) (2 ^ st.rem + 1) := by
      have hJL := gsDecodeList_length_le_johnson (antipodalDom (stNext.logDomain + stNext.foldK))
        (lookupDomOracle (antipodalDom (stNext.logDomain + stNext.foldK))
          (stageAdjOracle stNext.foldK stNext.logDomain (fun p => m.table.getD p CommRingOps.zero)))
        (2 ^ (stNext.rem + stNext.foldK) + 1) (2 ^ stNext.foldK * stNext.agreeBase + 2)
        hDomNd (by rw [hDegMatch]; exact hdANext) (by rw [hDomLen, hDegMatch]; exact hJohnDen)
      rw [hDomLen] at hJL
      conv at hJL => rhs; rw [hDegMatch]
      exact hJL
    have hEqLive : ∀ c : Fin (2 ^ (hiBits + 2000)),
        (rhStep (.stage st (stNext :: rest') 0 O K_cur cl) (m, c.1)).live =
        oodCollidesN cands ((List.range st.oodCount).map (rhField c.1)) := by
      intro c
      change (rhStageLive_def_aux st 0 O K_cur cl ||
        oodCollidesN cands ((List.range st.oodCount).map (rhField c.1))) = _
      change rhStageLive_def_aux st 0 O K_cur cl = false at hDoomed
      rw [hDoomed, Bool.false_or]
    have hW : 2 ^ (hiBits + 2000) =
        2 ^ (((hiBits + 2000) - 400 * st.oodCount) + 400 * st.oodCount) := by
      apply congrArg (2 ^ ·); omega
    have hMass := oodCollidesN_mass ((hiBits + 2000) - 400 * st.oodCount) st.oodCount
      (2 ^ st.rem + 1) hOodLe5 cands hCandsNd hCandsDeg
    rw [qsum_congr (fun c => congrArg (fun b => if b = true then 1 else 0) (hEqLive c))]
    rw [qsum_congr_len hW _ (fun c =>
        if oodCollidesN cands ((List.range st.oodCount).map (rhField c.1)) = true then 1 else 0)
        (fun _ _ hij => by rw [hij])]
    refine Nat.le_trans hMass ?_
    unfold rhOodBad
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (binom2_mono_local hCandsLen))

/-- Helper: a polynomial of length `≤ 2^rem + 2` carrying claim `cl` against a doomed folded
    oracle agrees with `O` on at most `agreeBase + 1` points of `antipodalDom logDomain`. -/
private theorem doomed_folded_agree_le (hiBits : Nat) (st : RateHalfStageWitness) (O : Nat → K)
    (K_cur : List K) (cl : K) (P : List K)
    (hBase : checkStageBaseOk hiBits st = true)
    (hDoomed : rhStageLive_def_aux st 0 O K_cur cl = false)
    (hPLen : P.length ≤ (2 ^ st.rem + 1) + 1)
    (hPCl : ringDot P K_cur = cl) :
    ((List.range (2 ^ st.logDomain)).filter (fun pos =>
      decide (RoundPoly.evalCoeffs P (rhCosetPt st.logDomain (bitRev st.logDomain pos)) = O pos))).length ≤
      st.agreeBase + 1 := by
  unfold checkStageBaseOk at hBase
  rw [Bool.and_eq_true] at hBase
  obtain ⟨hK1, _, hLogLe, _, _, _, _, _, _, _, _⟩ := of_decide_eq_true hBase.1
  have hLvl0 := List.all_eq_true.mp hBase.2 0 (List.mem_range.mpr (by omega))
  unfold checkLevelOk at hLvl0
  rw [Bool.and_eq_true] at hLvl0
  have hdA0 : 2 ^ st.rem + 2 ≤ st.agreeBase + 1 := by
    have := (of_decide_eq_true hLvl0.1).1
    simpa only [Nat.add_zero, Nat.pow_zero, Nat.one_mul] using this
  apply Decidable.byContradiction
  intro hGt
  have hGe : st.agreeBase + 2 ≤
      ((List.range (2 ^ st.logDomain)).filter (fun pos =>
        decide (RoundPoly.evalCoeffs P (rhCosetPt st.logDomain (bitRev st.logDomain pos)) = O pos))).length := by
    omega
  have hAgEq :
      ((List.range (2 ^ st.logDomain)).filter (fun pos =>
        decide (RoundPoly.evalCoeffs P (rhCosetPt st.logDomain (bitRev st.logDomain pos)) = O pos))).length =
      hemCosetAgreeCount (antipodalDom st.logDomain) O P := by
    rw [filter_range_length_qsum, hemCosetAgreeCount_def]
    exact qsum_congr_len (antipodalDom_length st.logDomain).symm _ _ (fun i j hij => by
      rw [← list_getD_eq_get (antipodalDom st.logDomain) CommRingOps.zero j, ← hij,
          antipodalDom_getD st.logDomain i.1 CommRingOps.zero i.2]
      by_cases he : RoundPoly.evalCoeffs P (rhCosetPt st.logDomain (bitRev st.logDomain i.1)) = O i.1
      · simp only [he, decide_true, ↓reduceIte]
      · have he' : O i.1 ≠ RoundPoly.evalCoeffs P (rhCosetPt st.logDomain (bitRev st.logDomain i.1)) :=
          fun e => he e.symm
        simp only [he, he', decide_false, Bool.false_eq_true, ↓reduceIte])
  have hPW : polyWitnessValid (antipodalDom st.logDomain) (st.agreeBase + 2)
      (2 ^ st.rem + 1) O K_cur cl P = true := by
    rw [polyWitnessValid_def, ← hAgEq, decide_eq_true hPLen, decide_eq_true hGe, decide_eq_true hPCl]
    rfl
  have hWit := (rhHasValidWitness_true_iff (2 ^ st.rem + 1) (st.agreeBase + 2)
    (antipodalDom st.logDomain) (antipodalDom_nodup st.logDomain (by omega))
    (by omega) O K_cur cl).mpr ⟨P, hPW⟩
  unfold rhStageLive_def_aux at hDoomed
  simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul] at hDoomed
  rw [hDoomed] at hWit
  exact Bool.false_ne_true hWit

private theorem list_all_congr_local {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Answer/shift round flip count bound (`rhQueryBad` at terminal stage,
    `rhQueryBad + rhCombBad` at non-terminal stage). -/
private theorem rhStep_answer_flips (hiBits : Nat) (st : RateHalfStageWitness)
    (rest : List RateHalfStageWitness)
    (O : Nat → K) (K_cur : List K) (cl : K) (cmMsg : WhirMsg K) (cmChal : Nat) (m : WhirMsg K)
    (hSufOk : checkStagesOk hiBits (st :: rest) = true)
    (hKLen : K_cur.length = 2 ^ st.rem + 2)
    (hDoomed : (RhPhase.committed st rest O K_cur cl cmMsg cmChal).live = false) :
    qsum (2 ^ (hiBits + 2000)) (fun c =>
      if (rhStep (.committed st rest O K_cur cl cmMsg cmChal) (m, c.1)).live = true then 1 else 0) ≤
      match rest with | [] => rhQueryBad hiBits st | stNext :: _ => rhQueryBad hiBits st + rhCombBad hiBits st stNext := by
  have hBase := checkStagesOk_head_base hSufOk
  have hBase0 := hBase
  unfold checkStageBaseOk at hBase0
  rw [Bool.and_eq_true] at hBase0
  obtain ⟨_, _, _, _, _, _, hQLeN, _, _, _, _⟩ := of_decide_eq_true hBase0.1
  if hAns : m.answers.length = st.oodCount then
    cases rest with
    | nil =>
      change rhStageLive_def_aux st 0 O K_cur cl = false at hDoomed
      if hPoly : cmMsg.poly.length ≤ 2 ^ st.rem + 2 ∧ ringDot cmMsg.poly K_cur = cl then
        let goodPos : Nat → Bool := fun pos =>
          decide (RoundPoly.evalCoeffs cmMsg.poly
            (rhCosetPt st.logDomain (bitRev st.logDomain pos)) = O pos)
        have hGoodLe : ((List.range (2 ^ st.logDomain)).filter goodPos).length ≤ st.agreeBase + 1 :=
          doomed_folded_agree_le hiBits st O K_cur cl cmMsg.poly hBase hDoomed hPoly.1 hPoly.2
        have hW : 2 ^ (hiBits + 2000) = 2 ^ hiBits * 2 ^ 2000 := Nat.pow_add 2 hiBits 2000
        have hPred : ∀ c : Nat,
            (rhStep (.committed st [] O K_cur cl cmMsg cmChal) (m, c)).live =
            (List.range st.queryCount).all (fun j =>
              goodPos (whirDistinctPosition ((c / 2 ^ 2000) * 2 ^ 2000) j (2 ^ st.logDomain))) := by
          intro c
          unfold rhStep
          simp only [hAns, ↓reduceIte]
          change (decide (cmMsg.poly.length ≤ 2 ^ st.rem + 2) &&
            decide (ringDot cmMsg.poly K_cur = cl) &&
            (List.range st.queryCount).all (fun j =>
              goodPos (whirDistinctPosition c j (2 ^ st.logDomain)))) = _
          rw [decide_eq_true hPoly.1, decide_eq_true hPoly.2, Bool.true_and, Bool.true_and]
          exact list_all_congr_local (List.range st.queryCount) _ _
            (fun j _ => by rw [whirDistinctPosition_high c j (2 ^ st.logDomain)])
        rw [qsum_congr_len hW _ (fun c =>
            if (List.range st.queryCount).all (fun j =>
              goodPos (whirDistinctPosition ((c.1 / 2 ^ 2000) * 2 ^ 2000) j (2 ^ st.logDomain))) = true
            then 1 else 0) (fun i j hij => by rw [hij, hPred j.1])]
        rw [qsum_mul_div_mod_eq (2 ^ hiBits) (2 ^ 2000) (Nat.two_pow_pos 2000)
          (fun u _ => if (List.range st.queryCount).all (fun j =>
            goodPos (whirDistinctPosition (u * 2 ^ 2000) j (2 ^ st.logDomain))) = true then 1 else 0)]
        have hConstInner : ∀ u : Fin (2 ^ hiBits),
            qsum (2 ^ 2000) (fun _ =>
              if (List.range st.queryCount).all (fun j =>
                goodPos (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain))) = true
              then 1 else 0) =
            2 ^ 2000 * (if (List.range st.queryCount).all (fun j =>
              goodPos (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain))) = true
            then 1 else 0) :=
          fun _ => qsum_const _ _
        rw [qsum_congr hConstInner, qsum_mul_left_local]
        unfold rhQueryBad
        exact Nat.mul_le_mul_left (2 ^ 2000)
          (whirDistinctPosition_all_good_mass hiBits st.queryCount (2 ^ st.logDomain)
            (st.agreeBase + 1) hQLeN goodPos hGoodLe)
      else
        have h0 : ∀ c : Fin (2 ^ (hiBits + 2000)),
            (if (rhStep (.committed st [] O K_cur cl cmMsg cmChal) (m, c.1)).live = true
             then 1 else 0) = 0 := by
          intro c
          unfold rhStep
          simp only [hAns, ↓reduceIte]
          change (if (decide (cmMsg.poly.length ≤ 2 ^ st.rem + 2) &&
              decide (ringDot cmMsg.poly K_cur = cl) && _) = true then 1 else 0) = 0
          by_cases h1 : cmMsg.poly.length ≤ 2 ^ st.rem + 2
          · have h2 : ringDot cmMsg.poly K_cur ≠ cl := fun e => hPoly ⟨h1, e⟩
            rw [decide_eq_true h1, decide_eq_false h2, Bool.true_and, Bool.false_and]; rfl
          · rw [decide_eq_false h1, Bool.false_and, Bool.false_and]; rfl
        rw [qsum_congr h0, qsum_const, Nat.mul_zero]
        exact Nat.zero_le _
    | cons stNext rest' =>
      have ⟨hTrans, hNextOk⟩ := checkStagesOk_transition hSufOk
      have hNextBase := checkStagesOk_head_base hNextOk
      unfold checkStageBaseOk at hNextBase
      rw [Bool.and_eq_true] at hNextBase
      have hNextLogLe : stNext.logDomain + stNext.foldK ≤ 32 := (of_decide_eq_true hNextBase.1).2.2.1
      unfold checkTransitionOk at hTrans
      obtain ⟨hDegMatch, hdANext, hJohnDen, _, _⟩ := of_decide_eq_true hTrans
      let zs := (List.range st.oodCount).map (rhField cmChal)
      let cands := rhNextCands stNext cmMsg.table
      have hD0 : rhStageLive_def_aux st 0 O K_cur cl = false := by
        change (rhStageLive_def_aux st 0 O K_cur cl || oodCollidesN cands zs) = false at hDoomed
        cases h : rhStageLive_def_aux st 0 O K_cur cl with
        | false => rfl
        | true => rw [h, Bool.true_or] at hDoomed; exact absurd hDoomed Bool.false_ne_true.symm
      have hNoOod : oodCollidesN cands zs = false := by
        change (rhStageLive_def_aux st 0 O K_cur cl || oodCollidesN cands zs) = false at hDoomed
        rw [hD0, Bool.false_or] at hDoomed; exact hDoomed
      have hDomNd : (antipodalDom (stNext.logDomain + stNext.foldK)).Nodup :=
        antipodalDom_nodup _ hNextLogLe
      have hDomLen : (antipodalDom (stNext.logDomain + stNext.foldK)).length =
          2 ^ (stNext.logDomain + stNext.foldK) := antipodalDom_length _
      have hCandsNd : cands.Nodup := gsDecodeList_nodup _ _ _ _
      have hCandsDeg : ∀ P ∈ cands, P.coeffs.length ≤ 2 ^ st.rem + 2 := by
        intro P hP
        have hSpec := (mem_gsDecodeList_iff _ hDomNd (by rw [hDegMatch]; exact hdANext) P).mp hP
        rw [hDegMatch] at hSpec
        exact hSpec.1
      have hCandsLen : cands.length ≤
          JohnsonBound.johnsonBound (2 ^ (stNext.logDomain + stNext.foldK))
            (2 ^ stNext.foldK * stNext.agreeBase + 2) (2 ^ st.rem + 1) := by
        have hJL := gsDecodeList_length_le_johnson (antipodalDom (stNext.logDomain + stNext.foldK))
          (lookupDomOracle (antipodalDom (stNext.logDomain + stNext.foldK))
            (stageAdjOracle stNext.foldK stNext.logDomain (fun p => cmMsg.table.getD p CommRingOps.zero)))
          (2 ^ (stNext.rem + stNext.foldK) + 1) (2 ^ stNext.foldK * stNext.agreeBase + 2)
          hDomNd (by rw [hDegMatch]; exact hdANext) (by rw [hDomLen, hDegMatch]; exact hJohnDen)
        rw [hDomLen] at hJL
        conv at hJL => rhs; rw [hDegMatch]
        exact hJL
      let ptsOf (u : Nat) : List K :=
        zs ++ (List.range st.queryCount).map (fun j =>
          rhCosetPt st.logDomain (bitRev st.logDomain
            (whirDistinctPosition (u * 2 ^ 2000) j (2 ^ st.logDomain))))
      let vsOf (u : Nat) : List K :=
        m.answers ++ (List.range st.queryCount).map (fun j =>
          O (whirDistinctPosition (u * 2 ^ 2000) j (2 ^ st.logDomain)))
      have hPtsLen : ∀ u : Nat, (ptsOf u).length = st.oodCount + st.queryCount := by
        intro u
        dsimp only [ptsOf, zs]
        rw [List.length_append, List.length_map, List.length_range, List.length_map, List.length_range]
      have hPtsVsLen : ∀ u : Nat, (ptsOf u).length = (vsOf u).length := by
        intro u
        dsimp only [ptsOf, vsOf, zs]
        rw [List.length_append, List.length_append, List.length_map, List.length_range, hAns,
            List.length_map, List.length_map]
      have hStepEq : ∀ u lo : Nat, lo < 2 ^ 2000 →
          (rhStep (.committed st (stNext :: rest') O K_cur cl cmMsg cmChal)
            (m, u * 2 ^ 2000 + lo)).live =
          cands.any (fun P => decide (ringDot P.coeffs
            (combineKernel K_cur (rhField lo 0) (ptsOf u)) =
            combineClaim cl (rhField lo 0) (vsOf u))) := by
        intro u lo hlo
        unfold rhStep
        simp only [hAns, ↓reduceIte]
        have hPosEq : ∀ j, whirDistinctPosition (u * 2 ^ 2000 + lo) j (2 ^ st.logDomain) =
            whirDistinctPosition (u * 2 ^ 2000) j (2 ^ st.logDomain) := by
          intro j
          rw [whirDistinctPosition_high (u * 2 ^ 2000 + lo),
              Nat.add_comm (u * 2 ^ 2000) lo,
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos 2000),
              Nat.div_eq_of_lt hlo, Nat.zero_add]
        have hGamEq : rhField (u * 2 ^ 2000 + lo) 0 = rhField lo 0 := by
          rw [rhField_slot_extract _ 0 (by decide), rhField_slot_extract _ 0 (by decide),
              Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.div_one]
          have h2000 : 2 ^ 2000 = 2 ^ 1600 * 2 ^ 400 := by
            rw [← Nat.pow_add]
          rw [h2000, ← Nat.mul_assoc, Nat.add_comm _ lo, Nat.add_mul_mod_self_right]
        change rhHasValidWitness _ _ _ _ _ _ = _
        unfold rhHasValidWitness
        have hPtsCong : ((List.range st.oodCount).map (rhField cmChal) ++
            (List.range st.queryCount).map (fun j =>
              rhCosetPt st.logDomain (bitRev st.logDomain
                (whirDistinctPosition (u * 2 ^ 2000 + lo) j (2 ^ st.logDomain))))) = ptsOf u :=
          congrArg (zs ++ ·) (List.map_congr_left (fun j _ => by rw [hPosEq j]))
        have hVsCong : (m.answers ++ (List.range st.queryCount).map (fun j =>
            O (whirDistinctPosition (u * 2 ^ 2000 + lo) j (2 ^ st.logDomain)))) = vsOf u :=
          congrArg (m.answers ++ ·) (List.map_congr_left (fun j _ => by rw [hPosEq j]))
        rw [hGamEq, hPtsCong, hVsCong]
        rfl
      have hW : 2 ^ (hiBits + 2000) = 2 ^ hiBits * 2 ^ 2000 := Nat.pow_add 2 hiBits 2000
      rw [qsum_congr_len hW _ (fun c =>
          if cands.any (fun P => decide (ringDot P.coeffs
            (combineKernel K_cur (rhField (c.1 % 2 ^ 2000) 0) (ptsOf (c.1 / 2 ^ 2000))) =
            combineClaim cl (rhField (c.1 % 2 ^ 2000) 0) (vsOf (c.1 / 2 ^ 2000)))) = true
          then 1 else 0) (fun i j hij => by
          have hd : j.1 / 2 ^ 2000 * 2 ^ 2000 + j.1 % 2 ^ 2000 = j.1 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod j.1 (2 ^ 2000)
          have hS := hStepEq (j.1 / 2 ^ 2000) (j.1 % 2 ^ 2000) (Nat.mod_lt _ (Nat.two_pow_pos 2000))
          rw [hd] at hS
          rw [hij, hS])]
      rw [qsum_mul_div_mod_eq (2 ^ hiBits) (2 ^ 2000) (Nat.two_pow_pos 2000)
        (fun u lo => if cands.any (fun P => decide (ringDot P.coeffs
          (combineKernel K_cur (rhField lo 0) (ptsOf u)) =
          combineClaim cl (rhField lo 0) (vsOf u))) = true then 1 else 0)]
      let deltaOf (P : GsUniPoly K) (u : Nat) : List K :=
        (ringDot P.coeffs K_cur -ᵍ cl) ::
          List.zipWith (fun x y => RoundPoly.evalCoeffs P.coeffs x -ᵍ y) (ptsOf u) (vsOf u)
      let allZero (xs : List K) : Bool := xs.all (fun z => decide (z = CommRingOps.zero))
      let matchOod (P : GsUniPoly K) : Bool :=
        (zs.zip m.answers).all (fun zy => decide (RoundPoly.evalCoeffs P.coeffs zy.1 = zy.2))
      let evA (u : Nat) : Bool := (cands.filter matchOod).any (fun P => allZero (deltaOf P u))
      let evB (u lo : Nat) : Bool :=
        cands.any (fun P => !allZero (deltaOf P u) &&
          decide (RoundPoly.evalCoeffs (deltaOf P u) (rhField lo 0) = CommRingOps.zero))
      have hCover : ∀ (u : Fin (2 ^ hiBits)) (lo : Fin (2 ^ 2000)),
          (if cands.any (fun P => decide (ringDot P.coeffs
              (combineKernel K_cur (rhField lo.1 0) (ptsOf u.1)) =
              combineClaim cl (rhField lo.1 0) (vsOf u.1))) = true then 1 else 0) ≤
          (if evA u.1 = true then 1 else 0) + (if evB u.1 lo.1 = true then 1 else 0) := by
        intro u lo
        cases hAny : cands.any _ with
        | false => rw [ite_false_eq _ _ Bool.false_ne_true]; exact Nat.zero_le _
        | true =>
          rw [ite_true_eq _ _ rfl]
          obtain ⟨P, hPMem, hEqD⟩ := List.any_eq_true.mp hAny
          have hSub0 : ringDot P.coeffs (combineKernel K_cur (rhField lo.1 0) (ptsOf u.1)) -ᵍ
              combineClaim cl (rhField lo.1 0) (vsOf u.1) = CommRingOps.zero :=
            LawfulCommRing.sub_eq_zero_iff.mpr (of_decide_eq_true hEqD)
          rw [combineKernel_diff_eval P.coeffs K_cur (by rw [hKLen]; exact hCandsDeg P hPMem)
              cl (rhField lo.1 0) (ptsOf u.1) (vsOf u.1) (hPtsVsLen u.1)] at hSub0
          cases hZ : allZero (deltaOf P u.1) with
          | false =>
            have hB : evB u.1 lo.1 = true :=
              List.any_eq_true.mpr ⟨P, hPMem, Bool.and_eq_true_iff.mpr
                ⟨by rw [hZ]; rfl, decide_eq_true hSub0⟩⟩
            rw [ite_true_eq _ _ hB]; omega
          | true =>
            have hAll := List.all_eq_true.mp hZ
            have hZsLen : zs.length = m.answers.length := by
              dsimp only [zs]; rw [List.length_map, List.length_range, hAns]
            have hMO : matchOod P = true := by
              dsimp only [matchOod]
              refine List.all_eq_true.mpr (fun zy hzy => ?_)
              have hZipApp : List.zipWith (fun x y => RoundPoly.evalCoeffs P.coeffs x -ᵍ y)
                  (ptsOf u.1) (vsOf u.1) =
                List.zipWith (fun x y => RoundPoly.evalCoeffs P.coeffs x -ᵍ y) zs m.answers ++
                List.zipWith (fun x y => RoundPoly.evalCoeffs P.coeffs x -ᵍ y)
                  ((List.range st.queryCount).map (fun j =>
                    rhCosetPt st.logDomain (bitRev st.logDomain
                      (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain)))))
                  ((List.range st.queryCount).map (fun j =>
                    O (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain)))) :=
                List.zipWith_append (h := hZsLen)
              have hMemSub : RoundPoly.evalCoeffs P.coeffs zy.1 -ᵍ zy.2 ∈
                  List.zipWith (fun x y => RoundPoly.evalCoeffs P.coeffs x -ᵍ y) zs m.answers := by
                have hZipEq : List.zipWith (fun x y => RoundPoly.evalCoeffs P.coeffs x -ᵍ y) zs m.answers =
                    (zs.zip m.answers).map (fun p => RoundPoly.evalCoeffs P.coeffs p.1 -ᵍ p.2) := by
                  generalize zs = xs, m.answers = ys
                  induction xs generalizing ys with
                  | nil => cases ys <;> rfl
                  | cons a as iha =>
                    cases ys with
                    | nil => rfl
                    | cons b bs => simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, iha]
                rw [hZipEq]
                exact List.mem_map.mpr ⟨zy, hzy, rfl⟩
              have hMemD : RoundPoly.evalCoeffs P.coeffs zy.1 -ᵍ zy.2 ∈ deltaOf P u.1 :=
                List.mem_cons_of_mem _ (by rw [hZipApp]; exact List.mem_append_left _ hMemSub)
              exact decide_eq_true (LawfulCommRing.sub_eq_zero_iff.mp (of_decide_eq_true (hAll _ hMemD)))
            have hA : evA u.1 = true :=
              List.any_eq_true.mpr ⟨P, List.mem_filter.mpr ⟨hPMem, hMO⟩, hZ⟩
            rw [ite_true_eq _ _ hA]; omega
      have hStepSplit :
          qsum (2 ^ hiBits) (fun u => qsum (2 ^ 2000) (fun lo =>
            if cands.any (fun P => decide (ringDot P.coeffs
              (combineKernel K_cur (rhField lo.1 0) (ptsOf u.1)) =
              combineClaim cl (rhField lo.1 0) (vsOf u.1))) = true then 1 else 0)) ≤
          qsum (2 ^ hiBits) (fun u => 2 ^ 2000 * (if evA u.1 = true then 1 else 0)) +
          qsum (2 ^ hiBits) (fun u => qsum (2 ^ 2000) (fun lo =>
            if evB u.1 lo.1 = true then 1 else 0)) := by
        rw [← qsum_add]
        apply qsum_le_qsum; intro u
        have hInner := qsum_le_qsum (hCover u)
        rw [qsum_add, qsum_const] at hInner
        exact hInner
      have hBoundA :
          qsum (2 ^ hiBits) (fun u => 2 ^ 2000 * (if evA u.1 = true then 1 else 0)) ≤
            rhQueryBad hiBits st := by
        rw [qsum_mul_left_local]
        unfold rhQueryBad
        apply Nat.mul_le_mul_left (2 ^ 2000)
        rcases hFilt : cands.filter matchOod with _ | ⟨Pstar, restStar⟩
        · have h0 : ∀ u : Fin (2 ^ hiBits), (if evA u.1 = true then 1 else 0) = 0 := by
            intro u; have hF : evA u.1 = false := by dsimp only [evA]; rw [hFilt]; rfl
            rw [hF]; rfl
          rw [qsum_congr h0, qsum_const, Nat.mul_zero]; exact Nat.zero_le _
        · have hZsLen : zs.length = m.answers.length := by
            dsimp only [zs]; rw [List.length_map, List.length_range, hAns]
          have hRestNil : restStar = [] := by
            cases restStar with
            | nil => rfl
            | cons P2 _ =>
              exfalso
              have hNdF : (Pstar :: P2 :: _).Nodup := hFilt ▸ List.Pairwise.filter _ hCandsNd
              have hNeP : Pstar ≠ P2 := fun e => (List.pairwise_cons.mp hNdF).1 P2 List.mem_cons_self e
              have h1Mem : Pstar ∈ cands.filter matchOod := by rw [hFilt]; exact List.mem_cons_self
              have h2Mem : P2 ∈ cands.filter matchOod := by
                rw [hFilt]; exact List.mem_cons_of_mem _ List.mem_cons_self
              obtain ⟨h1C, h1M⟩ := List.mem_filter.mp h1Mem
              obtain ⟨h2C, h2M⟩ := List.mem_filter.mp h2Mem
              exact hNeP (oodCollidesN_false_unique cands zs hNoOod Pstar h1C P2 h2C (fun z hz => by
                have hPairMem : ∃ y, (z, y) ∈ zs.zip m.answers := by
                  clear h1M h2M hFilt hNdF hNeP h1C h2C hNoOod
                  generalize zs = xs, m.answers = ys at hZsLen hz
                  induction xs generalizing ys with
                  | nil => cases hz
                  | cons a as iha =>
                    cases ys with
                    | nil => nomatch hZsLen
                    | cons b bs =>
                      rcases List.mem_cons.mp hz with rfl | hzr
                      · exact ⟨b, List.mem_cons_self⟩
                      · obtain ⟨y, hy⟩ := iha bs (Nat.succ.inj hZsLen) hzr
                        exact ⟨y, List.mem_cons_of_mem _ hy⟩
                obtain ⟨y, hzy⟩ := hPairMem
                have e1 := of_decide_eq_true (List.all_eq_true.mp h1M _ hzy)
                have e2 := of_decide_eq_true (List.all_eq_true.mp h2M _ hzy)
                exact e1.trans e2.symm))
          let goodPos : Nat → Bool := fun pos =>
            decide (RoundPoly.evalCoeffs Pstar.coeffs
              (rhCosetPt st.logDomain (bitRev st.logDomain pos)) = O pos)
          if hClEq : ringDot Pstar.coeffs K_cur = cl then
            have hPstarC : Pstar ∈ cands :=
              (List.mem_filter.mp (by rw [hFilt]; exact List.mem_cons_self)).1
            have hGoodLe : ((List.range (2 ^ st.logDomain)).filter goodPos).length ≤ st.agreeBase + 1 :=
              doomed_folded_agree_le hiBits st O K_cur cl Pstar.coeffs hBase hD0 (hCandsDeg Pstar hPstarC) hClEq
            have hEvALe : ∀ u : Fin (2 ^ hiBits),
                (if evA u.1 = true then 1 else 0) ≤
                (if (List.range st.queryCount).all (fun j =>
                  goodPos (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain))) = true
                then 1 else 0) := by
              intro u
              cases hEv : evA u.1 with
              | false => rw [ite_false_eq _ _ Bool.false_ne_true]; exact Nat.zero_le _
              | true =>
                rw [ite_true_eq _ _ rfl]
                have hEv' : ([Pstar] : List _).any (fun P => allZero (deltaOf P u.1)) = true := by
                  dsimp only [evA] at hEv; rwa [hFilt, hRestNil] at hEv
                rw [List.any_cons, List.any_nil, Bool.or_false] at hEv'
                have hAllZ := List.all_eq_true.mp hEv'
                have hRangeAll : (List.range st.queryCount).all (fun j =>
                    goodPos (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain))) = true := by
                  refine List.all_eq_true.mpr (fun j hj => ?_)
                  have hZipApp : List.zipWith (fun x y => RoundPoly.evalCoeffs Pstar.coeffs x -ᵍ y)
                      (ptsOf u.1) (vsOf u.1) =
                    List.zipWith (fun x y => RoundPoly.evalCoeffs Pstar.coeffs x -ᵍ y) zs m.answers ++
                    List.zipWith (fun x y => RoundPoly.evalCoeffs Pstar.coeffs x -ᵍ y)
                      ((List.range st.queryCount).map (fun j =>
                        rhCosetPt st.logDomain (bitRev st.logDomain
                          (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain)))))
                      ((List.range st.queryCount).map (fun j =>
                        O (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain)))) :=
                    List.zipWith_append (h := hZsLen)
                  have hZipMap : List.zipWith (fun x y => RoundPoly.evalCoeffs Pstar.coeffs x -ᵍ y)
                      ((List.range st.queryCount).map (fun j =>
                        rhCosetPt st.logDomain (bitRev st.logDomain
                          (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain)))))
                      ((List.range st.queryCount).map (fun j =>
                        O (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain)))) =
                    (List.range st.queryCount).map (fun j =>
                      RoundPoly.evalCoeffs Pstar.coeffs (rhCosetPt st.logDomain (bitRev st.logDomain
                        (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain)))) -ᵍ
                      O (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain))) := by
                    generalize List.range st.queryCount = idxs
                    induction idxs with
                    | nil => rfl
                    | cons a as iha => simp only [List.map_cons, List.zipWith_cons_cons, iha]
                  have hMemD : RoundPoly.evalCoeffs Pstar.coeffs
                      (rhCosetPt st.logDomain (bitRev st.logDomain
                        (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain)))) -ᵍ
                      O (whirDistinctPosition (u.1 * 2 ^ 2000) j (2 ^ st.logDomain)) ∈ deltaOf Pstar u.1 :=
                    List.mem_cons_of_mem _ (by
                      rw [hZipApp, hZipMap]
                      exact List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
                  exact decide_eq_true
                    (LawfulCommRing.sub_eq_zero_iff.mp (of_decide_eq_true (hAllZ _ hMemD)))
                rw [ite_true_eq _ _ hRangeAll]; exact Nat.le_refl 1
            exact Nat.le_trans (qsum_le_qsum hEvALe)
              (whirDistinctPosition_all_good_mass hiBits st.queryCount (2 ^ st.logDomain)
                (st.agreeBase + 1) hQLeN goodPos hGoodLe)
          else
            have h0 : ∀ u : Fin (2 ^ hiBits), (if evA u.1 = true then 1 else 0) = 0 := by
              intro u
              cases hEv : evA u.1 with
              | false => exact ite_false_eq _ _ Bool.false_ne_true
              | true =>
                exfalso
                have hEv' : ([Pstar] : List _).any (fun P => allZero (deltaOf P u.1)) = true := by
                  dsimp only [evA] at hEv; rwa [hFilt, hRestNil] at hEv
                rw [List.any_cons, List.any_nil, Bool.or_false] at hEv'
                have hHead0 := of_decide_eq_true (List.all_eq_true.mp hEv' _ List.mem_cons_self)
                exact hClEq (LawfulCommRing.sub_eq_zero_iff.mp hHead0)
            rw [qsum_congr h0, qsum_const, Nat.mul_zero]; exact Nat.zero_le _
      have hBoundB :
          qsum (2 ^ hiBits) (fun u => qsum (2 ^ 2000) (fun lo =>
            if evB u.1 lo.1 = true then 1 else 0)) ≤
          rhCombBad hiBits st stNext := by
        have hPerU : ∀ u : Fin (2 ^ hiBits),
            qsum (2 ^ 2000) (fun lo => if evB u.1 lo.1 = true then 1 else 0) ≤
              cands.length * (2 ^ 1600 * ((st.oodCount + st.queryCount) *
                (2 ^ 400 / quinticGoldilocksCard + 1))) := by
          intro u
          refine qsum_any_le_mul _ (2 ^ 2000) _ cands (fun P _ => ?_)
          cases hAZ : allZero (deltaOf P u.1) with
          | true =>
            simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [qsum_const, Nat.mul_zero]; exact Nat.zero_le _
          | false =>
            have hNz : ∃ c ∈ deltaOf P u.1, c ≠ CommRingOps.zero := by
              apply Decidable.byContradiction
              intro hNoNz
              have hAllT : allZero (deltaOf P u.1) = true :=
                List.all_eq_true.mpr (fun c hc =>
                  decide_eq_true (Decidable.byContradiction (fun hNe => hNoNz ⟨c, hc, hNe⟩)))
              rw [hAZ] at hAllT; exact Bool.false_ne_true hAllT
            have hDeltaLen : (deltaOf P u.1).length ≤ (st.oodCount + st.queryCount) + 1 := by
              dsimp only [deltaOf]
              rw [List.length_cons, List.length_zipWith, ← hPtsVsLen u.1, hPtsLen u.1, Nat.min_self]
              exact Nat.le_refl _
            simp only [Bool.not_false, Bool.true_and]
            have hSlot := rhField_slot_mass_2000 0 (st.oodCount + st.queryCount)
              (fun z => decide (RoundPoly.evalCoeffs (deltaOf P u.1) z = CommRingOps.zero))
              (fun S hSNd hSAll => by
                letI : NoZeroDivisors K := LawfulField.toNoZeroDivisors K
                exact gs_formal_root_bound (st.oodCount + st.queryCount) (deltaOf P u.1) S
                  hDeltaLen hNz hSNd (fun z hz => of_decide_eq_true (hSAll z hz)))
            exact hSlot
        have hSumU := qsum_le_qsum hPerU
        rw [qsum_const] at hSumU
        have hPowComb : 2 ^ hiBits * 2 ^ 1600 = 2 ^ (hiBits + 1600) := by rw [← Nat.pow_add]
        unfold rhCombBad
        have hRew : 2 ^ hiBits * (cands.length * (2 ^ 1600 * ((st.oodCount + st.queryCount) *
            (2 ^ 400 / quinticGoldilocksCard + 1)))) =
            2 ^ (hiBits + 1600) * (cands.length * (st.oodCount + st.queryCount) *
              (2 ^ 400 / quinticGoldilocksCard + 1)) := by
          rw [← hPowComb]; ac_mul
        rw [hRew] at hSumU
        exact Nat.le_trans hSumU
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCandsLen)))
      exact Nat.le_trans hStepSplit (Nat.add_le_add hBoundA hBoundB)
  else
    have h0 : ∀ c : Fin (2 ^ (hiBits + 2000)),
        (if (rhStep (.committed st rest O K_cur cl cmMsg cmChal) (m, c.1)).live = true
         then 1 else 0) = 0 := by
      intro c; unfold rhStep; simp only [hAns, ↓reduceIte]; rfl
    rw [qsum_congr h0, qsum_const, Nat.mul_zero]
    exact Nat.zero_le _

private theorem list_getD_cons_zero {α : Type} (a : α) (xs : List α) (d : α) :
    (a :: xs).getD 0 d = a := rfl

private theorem list_getD_cons_succ {α : Type} (a : α) (xs : List α) (n : Nat) (d : α) :
    (a :: xs).getD (n + 1) d = xs.getD n d := rfl

private theorem rhBadListAux_singleton (hiBits : Nat) (st : RateHalfStageWitness) :
    rhBadListAux hiBits [st] =
      ((List.range st.foldK).reverse.map (rhFoldBad hiBits st)) ++ [0, rhQueryBad hiBits st] := rfl

private theorem rhBadListAux_cons_cons (hiBits : Nat) (st stNext : RateHalfStageWitness)
    (rest : List RateHalfStageWitness) :
    rhBadListAux hiBits (st :: stNext :: rest) =
      ((List.range st.foldK).reverse.map (rhFoldBad hiBits st)) ++
        [rhOodBad hiBits st stNext, rhQueryBad hiBits st + rhCombBad hiBits st stNext] ++
        rhBadListAux hiBits (stNext :: rest) := rfl

private theorem roundCapsAux_singleton (st : RateHalfStageWitness) :
    roundCapsAux [st] = (st.levels.reverse.map (·.foldCap)) ++ [0, st.qCap + 1] := rfl

private theorem roundCapsAux_cons_cons (st stNext : RateHalfStageWitness)
    (rest : List RateHalfStageWitness) :
    roundCapsAux (st :: stNext :: rest) =
      (st.levels.reverse.map (·.foldCap)) ++
        [st.oodCap, (st.qCap + 1) + st.combCap] ++
        roundCapsAux (stNext :: rest) := rfl

private theorem rhBadListAux_getD_fold (hiBits : Nat) (st : RateHalfStageWitness)
    (rest : List RateHalfStageWitness) (r : Nat) (hrk : r < st.foldK) :
    (rhBadListAux hiBits (st :: rest)).getD r 0 = rhFoldBad hiBits st (st.foldK - 1 - r) := by
  have hLen : ((List.range st.foldK).reverse.map (rhFoldBad hiBits st)).length = st.foldK := by
    rw [List.length_map, List.length_reverse, List.length_range]
  have hRev : ((List.range st.foldK).reverse.map (rhFoldBad hiBits st)).getD r 0 =
      rhFoldBad hiBits st (st.foldK - 1 - r) := by
    rw [list_getD_reverse_map (rhFoldBad hiBits st) (List.range st.foldK) 0 0 r
          (by rw [List.length_range]; exact hrk),
        List.length_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_range]; omega),
        Option.getD_some, List.getElem_range]
  cases rest with
  | nil =>
    rw [rhBadListAux_singleton, list_getD_append_left _ _ 0 r (by rw [hLen]; exact hrk)]
    exact hRev
  | cons stNext rest' =>
    rw [rhBadListAux_cons_cons, List.append_assoc,
        list_getD_append_left _ _ 0 r (by rw [hLen]; exact hrk)]
    exact hRev

private theorem rhBadListAux_getD_commit (hiBits : Nat) (st : RateHalfStageWitness)
    (rest : List RateHalfStageWitness) :
    (rhBadListAux hiBits (st :: rest)).getD st.foldK 0 =
      match rest with | [] => 0 | stNext :: _ => rhOodBad hiBits st stNext := by
  have hLen : ((List.range st.foldK).reverse.map (rhFoldBad hiBits st)).length = st.foldK := by
    rw [List.length_map, List.length_reverse, List.length_range]
  cases rest with
  | nil =>
    rw [rhBadListAux_singleton, list_getD_append_right _ _ 0 st.foldK (by rw [hLen]; exact Nat.le_refl _),
        hLen, Nat.sub_self, list_getD_cons_zero]
  | cons stNext rest' =>
    rw [rhBadListAux_cons_cons, List.append_assoc,
        list_getD_append_right _ _ 0 st.foldK (by rw [hLen]; exact Nat.le_refl _),
        hLen, Nat.sub_self, List.cons_append, list_getD_cons_zero]

private theorem rhBadListAux_getD_answer (hiBits : Nat) (st : RateHalfStageWitness)
    (rest : List RateHalfStageWitness) :
    (rhBadListAux hiBits (st :: rest)).getD (st.foldK + 1) 0 =
      match rest with | [] => rhQueryBad hiBits st | stNext :: _ => rhQueryBad hiBits st + rhCombBad hiBits st stNext := by
  have hLen : ((List.range st.foldK).reverse.map (rhFoldBad hiBits st)).length = st.foldK := by
    rw [List.length_map, List.length_reverse, List.length_range]
  cases rest with
  | nil =>
    rw [rhBadListAux_singleton, list_getD_append_right _ _ 0 (st.foldK + 1) (by rw [hLen]; exact Nat.le_succ _),
        hLen, Nat.add_sub_cancel_left, list_getD_cons_succ, list_getD_cons_zero]
  | cons stNext rest' =>
    rw [rhBadListAux_cons_cons, List.append_assoc,
        list_getD_append_right _ _ 0 (st.foldK + 1) (by rw [hLen]; exact Nat.le_succ _),
        hLen, Nat.add_sub_cancel_left, List.cons_append, list_getD_cons_succ,
        List.cons_append, list_getD_cons_zero]

/-- Combined `round_flips` theorem for `BoolRbrCert`. -/
private theorem rh_round_flips (hiBits : Nat) (w : RateHalfSchedWitness)
    (hOk : w.checkOk hiBits = true)
    (x : WhirStmt K) (tr : List (WhirMsg K × Nat)) (_hr : tr.length < w.toSched.numRounds)
    (m : WhirMsg K) (hDoomed : (rhRun w x tr).live = false) :
    qsum (2 ^ (hiBits + 2000)) (fun c =>
      if (rhRun w x (tr ++ [(m, c.1)])).live = true then 1 else 0) ≤
      (rhBadListAux hiBits w.stages).getD tr.length 0 := by
  have hStepApp : ∀ c : Nat, rhRun w x (tr ++ [(m, c)]) = rhStep (rhRun w x tr) (m, c) := by
    intro c; unfold rhRun; rw [List.foldl_append]; rfl
  rw [qsum_congr (fun c => congrArg (fun p => if p.live = true then 1 else 0) (hStepApp c.1))]
  have hInv := rhInv_run hiBits w hOk x tr
  cases hP : rhRun w x tr with
  | dead =>
    have h0 : ∀ c : Fin (2 ^ (hiBits + 2000)),
        (if (rhStep RhPhase.dead (m, c.1)).live = true then 1 else 0) = 0 := fun _ => rfl
    rw [qsum_congr h0, qsum_const, Nat.mul_zero]; exact Nat.zero_le _
  | done ok =>
    have h0 : ∀ c : Fin (2 ^ (hiBits + 2000)),
        (if (rhStep (RhPhase.done ok) (m, c.1)).live = true then 1 else 0) = 0 := fun _ => rfl
    rw [qsum_congr h0, qsum_const, Nat.mul_zero]; exact Nat.zero_le _
  | stage st rest remFolds O K_cur cl =>
    rw [hP] at hInv hDoomed
    rcases hInv with ⟨pre, hSplit, hRemLe, hKLen, hrEq⟩
    have hSufOk := checkStagesOk_suffix (by rw [← hSplit]; exact hOk) (List.cons_ne_nil _ _)
    have hBase := checkStagesOk_head_base hSufOk
    rw [hSplit, hrEq, rhBadListAux_getD_suffix hiBits pre (st :: rest) (List.cons_ne_nil _ _)]
    cases remFolds with
    | zero =>
      rw [Nat.sub_zero, rhBadListAux_getD_commit]
      cases rest with
      | nil => exact rhStep_commit_flips hiBits st [] O K_cur cl m hSufOk hDoomed
      | cons stNext rest' => exact rhStep_commit_flips hiBits st (stNext :: rest') O K_cur cl m hSufOk hDoomed
    | succ k' =>
      have hk'Lt : k' < st.foldK := by omega
      have hIdxLt : st.foldK - (k' + 1) < st.foldK := by omega
      have hSub : st.foldK - 1 - (st.foldK - (k' + 1)) = k' := by omega
      rw [rhBadListAux_getD_fold hiBits st rest (st.foldK - (k' + 1)) hIdxLt, hSub]
      exact rhStep_fold_flips hiBits st rest k' O K_cur cl m hBase hk'Lt hKLen hDoomed
  | committed st rest O K_cur cl cmMsg cmChal =>
    rw [hP] at hInv hDoomed
    rcases hInv with ⟨pre, hSplit, hKLen, hrEq⟩
    have hSufOk := checkStagesOk_suffix (by rw [← hSplit]; exact hOk) (List.cons_ne_nil _ _)
    rw [hSplit, hrEq, Nat.add_assoc, rhBadListAux_getD_suffix hiBits pre (st :: rest) (List.cons_ne_nil _ _),
        rhBadListAux_getD_answer]
    cases rest with
    | nil => exact rhStep_answer_flips hiBits st [] O K_cur cl cmMsg cmChal m hSufOk hKLen hDoomed
    | cons stNext rest' => exact rhStep_answer_flips hiBits st (stNext :: rest') O K_cur cl cmMsg cmChal m hSufOk hKLen hDoomed

/-- Zero-division covering lemma for the Lehmer distinct-fiber query bound. -/
private theorem rhQueryBad_covers (hiBits : Nat) (st : RateHalfStageWitness)
    (hBase : checkStageBaseOk hiBits st = true) :
    rhQueryBad hiBits st * rhDen ≤ (st.qCap + 1) * 2 ^ (hiBits + 2000) := by
  unfold checkStageBaseOk at hBase
  rw [Bool.and_eq_true] at hBase
  obtain ⟨_, _, _, _, _, _, hQLeN, hAqLeN, hLogQ, _, hQCap⟩ := of_decide_eq_true hBase.1
  let M := affineFallingFactorial (2 ^ st.logDomain) st.queryCount
  let G := affineFallingFactorial (st.agreeBase + 1) st.queryCount
  have hGLeM : G ≤ M := by
    have hMono : ∀ (k a b : Nat), a ≤ b →
        affineFallingFactorial a k ≤ affineFallingFactorial b k := by
      intro k
      induction k with
      | zero => intro _ _ _; exact Nat.le_refl 1
      | succ k ih =>
        intro a b hab
        rw [affineFallingFactorial, affineFallingFactorial]
        exact Nat.mul_le_mul (Nat.sub_le_sub_right hab k) (ih a b hab)
    exact hMono st.queryCount _ _ hAqLeN
  have hMLePow : M ≤ (2 ^ st.logDomain) ^ st.queryCount := by
    have hLe : ∀ (k n : Nat), affineFallingFactorial n k ≤ n ^ k := by
      intro k n
      induction k with
      | zero => exact Nat.le_refl 1
      | succ k ih =>
        rw [affineFallingFactorial, Nat.pow_succ']
        exact Nat.mul_le_mul (Nat.sub_le n k) ih
    exact hLe st.queryCount (2 ^ st.logDomain)
  have hM270 : M * rhDen ≤ 2 ^ hiBits := by
    calc M * rhDen
        ≤ (2 ^ st.logDomain) ^ st.queryCount * 2 ^ 270 := Nat.mul_le_mul_right _ hMLePow
      _ = 2 ^ (st.logDomain * st.queryCount + 270) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ hiBits := Nat.pow_le_pow_right (by decide) hLogQ
  have hDivMul : (2 ^ hiBits / M) * M ≤ 2 ^ hiBits := Nat.div_mul_le_self (2 ^ hiBits) M
  have hTerm1 : (2 ^ hiBits / M) * G * rhDen ≤ st.qCap * 2 ^ hiBits := by
    calc (2 ^ hiBits / M) * G * rhDen
        = (2 ^ hiBits / M) * (G * rhDen) := Nat.mul_assoc _ _ _
      _ ≤ (2 ^ hiBits / M) * (st.qCap * M) := Nat.mul_le_mul_left _ hQCap
      _ = st.qCap * ((2 ^ hiBits / M) * M) := by ac_mul
      _ ≤ st.qCap * 2 ^ hiBits := Nat.mul_le_mul_left _ hDivMul
  have hTerm2 : G * rhDen ≤ 2 ^ hiBits :=
    Nat.le_trans (Nat.mul_le_mul_right rhDen hGLeM) hM270
  have hInner : (2 ^ hiBits / M + 1) * G * rhDen ≤ (st.qCap + 1) * 2 ^ hiBits := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hTerm1 hTerm2
  have hW : 2 ^ (hiBits + 2000) = 2 ^ 2000 * 2 ^ hiBits := by
    rw [Nat.add_comm, Nat.pow_add]
  unfold rhQueryBad
  rw [hW, Nat.mul_assoc, Nat.mul_left_comm (st.qCap + 1)]
  exact Nat.mul_le_mul_left (2 ^ 2000) hInner

private theorem rhFoldBad_covers (hiBits : Nat) (st : RateHalfStageWitness)
    (hBase : checkStageBaseOk hiBits st = true) (j : Nat) (hj : j < st.foldK) :
    RatBound.le ⟨rhFoldBad hiBits st j, 2 ^ (hiBits + 2000), Nat.two_pow_pos _⟩
      (rhBound (st.levels.getD j dfltLevel).foldCap) := by
  unfold checkStageBaseOk at hBase
  rw [Bool.and_eq_true] at hBase
  have hLvl := List.all_eq_true.mp hBase.2 j (List.mem_range.mpr hj)
  unfold checkLevelOk at hLvl
  rw [Bool.and_eq_true] at hLvl
  have hCap := (of_decide_eq_true hLvl.1).2
  show rhFoldBad hiBits st j * rhDen ≤
    (st.levels.getD j dfltLevel).foldCap * 2 ^ (hiBits + 2000)
  have hW : 2 ^ (hiBits + 2000) = 2 ^ (hiBits + 400) * 2 ^ 1600 := by
    rw [← Nat.pow_add, Nat.add_assoc]
  unfold rhFoldBad
  dsimp only
  rw [slicedFourChallengeCountTight.public_eq_1, JohnsonBound.johnsonBound_eq, JohnsonBound.johnsonBound_eq]
  rw [hW, Nat.mul_assoc, Nat.mul_left_comm _ (2 ^ (hiBits + 400))]
  exact Nat.mul_le_mul_left (2 ^ (hiBits + 400)) hCap

private theorem rhOodBad_covers (hiBits : Nat) (st stNext : RateHalfStageWitness)
    (hOodLe5 : st.oodCount ≤ 5) (hTrans : checkTransitionOk st stNext = true) :
    RatBound.le ⟨rhOodBad hiBits st stNext, 2 ^ (hiBits + 2000), Nat.two_pow_pos _⟩
      (rhBound st.oodCap) := by
  unfold checkTransitionOk at hTrans
  obtain ⟨_, _, _, hOodCap, _⟩ := of_decide_eq_true hTrans
  show rhOodBad hiBits st stNext * rhDen ≤ st.oodCap * 2 ^ (hiBits + 2000)
  have hW : 2 ^ (hiBits + 2000) =
      2 ^ ((hiBits + 2000) - 400 * st.oodCount) * 2 ^ (400 * st.oodCount) := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  unfold rhOodBad
  dsimp only
  rw [binom2_eq, JohnsonBound.johnsonBound_eq]
  rw [hW, Nat.mul_assoc, Nat.mul_left_comm st.oodCap]
  exact Nat.mul_le_mul_left _ hOodCap

private theorem rhQueryCombBad_covers (hiBits : Nat) (st stNext : RateHalfStageWitness)
    (hBase : checkStageBaseOk hiBits st = true) (hTrans : checkTransitionOk st stNext = true) :
    RatBound.le ⟨rhQueryBad hiBits st + rhCombBad hiBits st stNext, 2 ^ (hiBits + 2000), Nat.two_pow_pos _⟩
      (rhBound ((st.qCap + 1) + st.combCap)) := by
  unfold checkTransitionOk at hTrans
  obtain ⟨_, _, _, _, hCombCap⟩ := of_decide_eq_true hTrans
  show (rhQueryBad hiBits st + rhCombBad hiBits st stNext) * rhDen ≤
    ((st.qCap + 1) + st.combCap) * 2 ^ (hiBits + 2000)
  rw [Nat.add_mul, Nat.add_mul]
  refine Nat.add_le_add (rhQueryBad_covers hiBits st hBase) ?_
  have hW : 2 ^ (hiBits + 2000) = 2 ^ (hiBits + 1600) * 2 ^ 400 := by
    rw [← Nat.pow_add, Nat.add_assoc]
  unfold rhCombBad
  dsimp only
  rw [JohnsonBound.johnsonBound_eq]
  rw [hW, Nat.mul_assoc, Nat.mul_left_comm st.combCap]
  exact Nat.mul_le_mul_left (2 ^ (hiBits + 1600)) hCombCap

/-- Pointwise covering theorem across all rounds of `w` at width `hiBits + 2000`. -/
private theorem rh_covers_aux (hiBits : Nat) :
    ∀ (stages : List RateHalfStageWitness),
      checkStagesOk hiBits stages = true →
      ∀ r < rhRoundsOf stages,
        RatBound.le
          ⟨(rhBadListAux hiBits stages).getD r 0, 2 ^ (hiBits + 2000),
            Nat.two_pow_pos (hiBits + 2000)⟩
          (((roundCapsAux stages).map rhBound).getD r RatBound.one)
  | [], h, _, _ => absurd h Bool.false_ne_true
  | st :: rest, hOk, r, hr => by
    have hBase := checkStagesOk_head_base hOk
    have hBase0 := hBase
    unfold checkStageBaseOk at hBase0
    rw [Bool.and_eq_true] at hBase0
    obtain ⟨_, _, _, _, hOodLe5, _, _, _, _, hLvLen, _⟩ := of_decide_eq_true hBase0.1
    have hBadLen : ((List.range st.foldK).reverse.map (rhFoldBad hiBits st)).length = st.foldK := by
      rw [List.length_map, List.length_reverse, List.length_range]
    have hCapLen : (((st.levels.reverse).map (·.foldCap)).map rhBound).length = st.foldK := by
      rw [List.length_map, List.length_map, List.length_reverse, hLvLen]
    cases rest with
    | nil =>
      if hrk : r < st.foldK then
        rw [rhBadListAux_getD_fold hiBits st [] r hrk]
        rw [roundCapsAux_singleton, List.map_append,
            list_getD_append_left _ _ RatBound.one r (by rw [hCapLen]; exact hrk)]
        have hCapGet : (((st.levels.reverse).map (·.foldCap)).map rhBound).getD r RatBound.one =
            rhBound (st.levels.getD (st.foldK - 1 - r) dfltLevel).foldCap := by
          rw [List.map_map, list_getD_reverse_map (rhBound ∘ (·.foldCap)) st.levels RatBound.one
                dfltLevel r (by omega), hLvLen]
          rfl
        rw [hCapGet]
        exact rhFoldBad_covers hiBits st hBase (st.foldK - 1 - r) (by omega)
      else if hreq : r = st.foldK then
        subst hreq
        rw [rhBadListAux_getD_commit hiBits st [], roundCapsAux_singleton, List.map_append,
            list_getD_append_right _ _ RatBound.one st.foldK (by rw [hCapLen]; exact Nat.le_refl _),
            hCapLen, Nat.sub_self, List.map_cons, list_getD_cons_zero]
        show 0 * rhDen ≤ 0 * 2 ^ (hiBits + 2000)
        rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
      else
        have hr1 : r = st.foldK + 1 := by simp only [rhRoundsOf] at hr; omega
        subst hr1
        rw [rhBadListAux_getD_answer hiBits st [], roundCapsAux_singleton, List.map_append,
            list_getD_append_right _ _ RatBound.one (st.foldK + 1) (by rw [hCapLen]; exact Nat.le_succ _),
            hCapLen, Nat.add_sub_cancel_left, List.map_cons, List.map_cons,
            list_getD_cons_succ, list_getD_cons_zero]
        exact rhQueryBad_covers hiBits st hBase
    | cons stNext rest' =>
      have ⟨hTrans, hNextOk⟩ := checkStagesOk_transition hOk
      if hrk : r < st.foldK then
        rw [rhBadListAux_getD_fold hiBits st (stNext :: rest') r hrk]
        rw [roundCapsAux_cons_cons, List.append_assoc, List.map_append,
            list_getD_append_left _ _ RatBound.one r (by rw [hCapLen]; exact hrk)]
        have hCapGet : (((st.levels.reverse).map (·.foldCap)).map rhBound).getD r RatBound.one =
            rhBound (st.levels.getD (st.foldK - 1 - r) dfltLevel).foldCap := by
          rw [List.map_map, list_getD_reverse_map (rhBound ∘ (·.foldCap)) st.levels RatBound.one
                dfltLevel r (by omega), hLvLen]
          rfl
        rw [hCapGet]
        exact rhFoldBad_covers hiBits st hBase (st.foldK - 1 - r) (by omega)
      else if hreq : r = st.foldK then
        subst hreq
        rw [rhBadListAux_getD_commit hiBits st (stNext :: rest'), roundCapsAux_cons_cons,
            List.append_assoc, List.map_append,
            list_getD_append_right _ _ RatBound.one st.foldK (by rw [hCapLen]; exact Nat.le_refl _),
            hCapLen, Nat.sub_self, List.cons_append, List.map_cons, list_getD_cons_zero]
        exact rhOodBad_covers hiBits st stNext hOodLe5 hTrans
      else if hr1 : r = st.foldK + 1 then
        subst hr1
        rw [rhBadListAux_getD_answer hiBits st (stNext :: rest'), roundCapsAux_cons_cons,
            List.append_assoc, List.map_append,
            list_getD_append_right _ _ RatBound.one (st.foldK + 1) (by rw [hCapLen]; exact Nat.le_succ _),
            hCapLen, Nat.add_sub_cancel_left, List.cons_append, List.map_cons,
            list_getD_cons_succ, List.cons_append, List.map_cons, list_getD_cons_zero]
        exact rhQueryCombBad_covers hiBits st stNext hBase hTrans
      else
        have hrGe : st.foldK + 2 ≤ r := by omega
        have hrSub : r - (st.foldK + 2) < rhRoundsOf (stNext :: rest') := by
          unfold rhRoundsOf at hr; omega
        rw [rhBadListAux_cons_cons, List.append_assoc,
            list_getD_append_right _ _ 0 r (by rw [hBadLen]; omega), hBadLen,
            roundCapsAux_cons_cons, List.append_assoc, List.map_append,
            list_getD_append_right _ _ RatBound.one r (by rw [hCapLen]; omega), hCapLen]
        have hDrop2 : ∀ {α : Type} (a b : α) (xs : List α) (d : α) (k : Nat),
            2 ≤ k → ([a, b] ++ xs).getD k d = xs.getD (k - 2) d := by
          intro α a b xs d k hk
          rcases k with _ | _ | k'
          · exact absurd hk (by decide)
          · exact absurd hk (by decide)
          · rfl
        rw [hDrop2 _ _ _ 0 (r - st.foldK) (by omega),
            List.map_append, List.map_cons, List.map_cons, List.map_nil,
            hDrop2 _ _ _ RatBound.one (r - st.foldK) (by omega),
            Nat.sub_sub]
        exact rh_covers_aux hiBits (stNext :: rest') hNextOk (r - (st.foldK + 2)) hrSub

/-! ### `verdict_imp` — connecting `whirOracleIop.verify` to `rhRun` -/

private theorem rhStep_folds_run (st : RateHalfStageWitness) (rest : List RateHalfStageWitness) :
    ∀ (folds : List (WhirMsg K × Nat)) (O : Nat → K) (K_cur : List K) (cl cl1 : K)
      (αs : List K) (stageIdx : Nat),
      stageFoldRunAux rateHalfStepClaim stageIdx cl
        (folds.map (fun mc => (⟨mc.1.poly, mc.1.answers⟩, mc.2))) = some (cl1, αs) →
      folds.foldl rhStep (.stage st rest folds.length O K_cur cl) =
        .stage st rest 0
          (rhVirtualFoldChain st.logDomain
            (folds.map (fun mc => (⟨mc.1.poly, mc.1.answers⟩, mc.2))) O)
          (folds.foldl (fun acc mc => flatHemKernelFold (rhField mc.2 0) acc) K_cur)
          cl1
  | [], O, K_cur, cl, cl1, _, _, hRun => by
    rw [List.map_nil, stageFoldRunAux.public_eq_1] at hRun
    have hEq : cl = cl1 := (Prod.mk.inj (Option.some.inj hRun)).1
    subst hEq; rfl
  | (m, c) :: tl, O, K_cur, cl, cl1, αs, stageIdx, hRun => by
    rw [List.map_cons, stageFoldRunAux.public_eq_2] at hRun
    dsimp only [rateHalfStepClaim] at hRun
    if hm : m.poly.length ≤ 5 then
      simp only [hm, ↓reduceIte] at hRun
      cases hRest : stageFoldRunAux rateHalfStepClaim stageIdx
          (flatHemBridgeClaim cl (m.poly.getD 0 CommRingOps.zero) (m.poly.getD 1 CommRingOps.zero)
            (m.poly.getD 2 CommRingOps.zero) (m.poly.getD 3 CommRingOps.zero)
            (m.poly.getD 4 CommRingOps.zero)
            (rhField c 0) (rhField c 1) (rhField c 2) (rhField c 3))
          (tl.map (fun mc => (⟨mc.1.poly, mc.1.answers⟩, mc.2))) with
      | none => rw [hRest] at hRun; exact nomatch hRun
      | some res =>
        rw [hRest, Option.map_some] at hRun
        have hCl1 : res.1 = cl1 := (Prod.mk.inj (Option.some.inj hRun)).1
        subst hCl1
        rw [List.length_cons, List.foldl_cons, List.foldl_cons, List.map_cons]
        have hStep1 : rhStep (.stage st rest (tl.length + 1) O K_cur cl) (m, c) =
            .stage st rest tl.length
              (hemVirtualFoldOracle (rhField c 1) (rhField c 2) (rhField c 3)
                (antipodalDom (st.logDomain + tl.length + 1)) (antipodalDom (st.logDomain + tl.length)) O)
              (hemKernelFold (rhField c 0) K_cur)
              (hemBridgeFoldClaim cl
                (m.poly.getD 0 CommRingOps.zero) (m.poly.getD 1 CommRingOps.zero)
                (m.poly.getD 2 CommRingOps.zero) (m.poly.getD 3 CommRingOps.zero)
                (m.poly.getD 4 CommRingOps.zero) (rhField c 0) (rhField c 1) (rhField c 2) (rhField c 3)) := by
          unfold rhStep; simp only [hm, ↓reduceIte]
        have hVirt1 : rhVirtualFoldChain st.logDomain ((⟨m.poly, m.answers⟩, c) ::
            tl.map (fun mc => (⟨mc.1.poly, mc.1.answers⟩, mc.2))) O =
            rhVirtualFoldChain st.logDomain (tl.map (fun mc => (⟨mc.1.poly, mc.1.answers⟩, mc.2)))
              (hemVirtualFoldOracle (rhField c 1) (rhField c 2) (rhField c 3)
                (antipodalDom (st.logDomain + tl.length + 1)) (antipodalDom (st.logDomain + tl.length)) O) := by
          conv => lhs; unfold rhVirtualFoldChain
          dsimp only
          rw [List.length_map]
        rw [hStep1, hVirt1, ← flatHemBridgeClaim_eq, ← flatHemKernelFold_eq]
        exact rhStep_folds_run st rest tl _ _ _ res.1 res.2 stageIdx hRest
    else
      simp only [hm, ↓reduceIte] at hRun
      exact nomatch hRun

private theorem rateHalf_stage_folded_eq (w : RateHalfSchedWitness) (stageIdx : Nat)
    (st : RateHalfStageWitness) (hSt : w.stages[stageIdx]? = some st)
    (folds : List (WhirPub K × Nat)) (hFoldsLen : folds.length = st.foldK)
    (cAns : Nat) (raw : Nat → K) (tailVals : List K)
    (hQLeN : st.queryCount ≤ 2 ^ st.logDomain) :
    let qs := (List.range st.queryCount).flatMap (fun j =>
      (List.range (2 ^ st.foldK)).map (fun b =>
        whirDistinctPosition cAns j (2 ^ st.logDomain) + b * 2 ^ st.logDomain))
    let vals := qs.map raw ++ tailVals
    (List.range st.queryCount).map (fun j =>
      rateHalfRawFold w.stages stageIdx folds j
        (whirDistinctPosition cAns j (2 ^ st.logDomain))
        ((vals.drop (j * 2 ^ st.foldK)).take (2 ^ st.foldK))) =
    (List.range st.queryCount).map (fun j =>
      rhVirtualFoldChain st.logDomain folds
        (stageAdjOracle st.foldK st.logDomain raw)
        (whirDistinctPosition cAns j (2 ^ st.logDomain))) := by
  dsimp only
  apply List.map_congr_left
  intro j hj
  have hjLt : j < st.queryCount := List.mem_range.mp hj
  have hPosLt : whirDistinctPosition cAns j (2 ^ st.logDomain) < 2 ^ st.logDomain :=
    whirDistinctPosition_lt cAns j (2 ^ st.logDomain) (Nat.lt_of_lt_of_le hjLt hQLeN)
  have hSplitRange : List.range st.queryCount =
      List.range j ++ (j :: (List.range (st.queryCount - j - 1)).map (fun u => j + 1 + u)) := by
    have h1 : st.queryCount = j + (1 + (st.queryCount - j - 1)) := by omega
    have hGen : ∀ (a b : Nat), List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
      intro a b
      induction b with
      | zero => rw [Nat.add_zero, List.range_zero, List.map_nil, List.append_nil]
      | succ b ihb =>
        rw [← Nat.add_assoc, List.range_succ, ihb, List.range_succ, List.map_append,
            List.map_cons, List.map_nil, List.append_assoc]
    conv => lhs; rw [h1, hGen j (1 + (st.queryCount - j - 1)), hGen 1 (st.queryCount - j - 1)]
    simp only [List.range_one, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      Nat.add_zero, List.map_map]
    congr 1; congr 1
    apply List.map_congr_left; intro u _; dsimp only [Function.comp]; omega
  let pre := (List.range j).flatMap (fun u =>
    (List.range (2 ^ st.foldK)).map (fun b =>
      whirDistinctPosition cAns u (2 ^ st.logDomain) + b * 2 ^ st.logDomain))
  have hPreLen : (pre.map raw).length = j * 2 ^ st.foldK := by
    rw [List.length_map]
    dsimp only [pre]
    clear hj hjLt hSplitRange hPosLt
    induction j with
    | zero => simp
    | succ k ihk =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ihk,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
          List.length_range, Nat.succ_mul]
  let curBlock := ((List.range (2 ^ st.foldK)).map (fun b =>
    whirDistinctPosition cAns j (2 ^ st.logDomain) + b * 2 ^ st.logDomain)).map raw
  have hCurLen : curBlock.length = 2 ^ st.foldK := by
    dsimp only [curBlock]; rw [List.length_map, List.length_map, List.length_range]
  have hBlock :
      ((((List.range st.queryCount).flatMap (fun u =>
          (List.range (2 ^ st.foldK)).map (fun b =>
            whirDistinctPosition cAns u (2 ^ st.logDomain) + b * 2 ^ st.logDomain))).map raw ++
        tailVals).drop (j * 2 ^ st.foldK)).take (2 ^ st.foldK) = curBlock := by
    rw [hSplitRange, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append,
        List.append_assoc, List.append_assoc, ← hPreLen]
    have hDropApp : ∀ {α : Type} (xs ys : List α), (xs ++ ys).drop xs.length = ys := by
      intro α xs ys; induction xs with | nil => rfl | cons _ tl iht => exact iht
    have hTakeApp : ∀ {α : Type} (xs ys : List α), (xs ++ ys).take xs.length = xs := by
      intro α xs ys; induction xs with | nil => rfl | cons _ tl iht => exact congrArg _ iht
    change ((pre.map raw ++ (curBlock ++ _)).drop (pre.map raw).length).take (2 ^ st.foldK) = curBlock
    rw [hDropApp (pre.map raw), ← hCurLen, hTakeApp curBlock]
  rw [hBlock]
  unfold rateHalfRawFold
  rw [hSt]
  dsimp only
  refine rhFoldAdjBlock_eq_chain st.logDomain folds
    (whirDistinctPosition cAns j (2 ^ st.logDomain)) hPosLt
    (stageAdjOracle st.foldK st.logDomain raw) _ (fun u hu => ?_)
  rw [hFoldsLen] at hu
  have huLt : u < ((List.range (2 ^ st.foldK)).map (fun u =>
      curBlock.getD (bitRev st.foldK u) CommRingOps.zero)).length := by
    rw [List.length_map, List.length_range]; exact hu
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huLt, Option.getD_some,
      List.getElem_map, List.getElem_range]
  have hBrLt : bitRev st.foldK u < curBlock.length := by rw [hCurLen]; exact bitRev_lt st.foldK u
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hBrLt, Option.getD_some]
  dsimp only [curBlock]
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  unfold stageAdjOracle adjToStrided
  rw [hFoldsLen]
  have hDiv : (whirDistinctPosition cAns j (2 ^ st.logDomain) * 2 ^ st.foldK + u) / 2 ^ st.foldK =
      whirDistinctPosition cAns j (2 ^ st.logDomain) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos st.foldK),
        Nat.div_eq_of_lt hu, Nat.zero_add]
  have hMod : (whirDistinctPosition cAns j (2 ^ st.logDomain) * 2 ^ st.foldK + u) % 2 ^ st.foldK = u := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  rw [hDiv, hMod]

private theorem list_drop_append_eq {α : Type} (xs ys : List α) : (xs ++ ys).drop xs.length = ys := by
  induction xs with | nil => rfl | cons _ tl ih => exact ih

private theorem splitStages_cons_extract {F : Type} [CommRingOps F] [DecidableEq F]
    (st : WhirStage) (rest : List WhirStage) (rounds : List (WhirPub F × Nat))
    (vs : List (StageView F))
    (h : splitStages (st :: rest) rounds = some vs) :
    ∃ (cm an : WhirPub F × Nat) (tail : List (WhirPub F × Nat)) (vs' : List (StageView F)),
      rounds.drop st.foldK = cm :: an :: tail ∧
      st.foldK + 2 ≤ rounds.length ∧
      splitStages rest tail = some vs' ∧
      vs = ⟨rounds.take st.foldK, cm, an⟩ :: vs' := by
  unfold splitStages at h
  cases hd : rounds.drop st.foldK with
  | nil => rw [hd] at h; exact nomatch h
  | cons cm r1 =>
    cases r1 with
    | nil => rw [hd] at h; exact nomatch h
    | cons an tail =>
      rw [hd] at h
      dsimp only at h
      cases hs : splitStages rest tail with
      | none => rw [hs] at h; exact nomatch h
      | some vs' =>
        rw [hs, Option.map_some] at h
        have hLen : st.foldK + 2 ≤ rounds.length := by
          have := congrArg List.length hd
          rw [List.length_drop, List.length_cons, List.length_cons] at this
          omega
        exact ⟨cm, an, tail, vs', rfl, hLen, hs, (Option.some.inj h).symm⟩

private theorem commitRoundIdx_prefix (pre : List RateHalfStageWitness)
    (st : RateHalfStageWitness) (rest : List RateHalfStageWitness) :
    commitRoundIdx ((pre ++ st :: rest).map (·.toWhirStage)) pre.length =
      rhRoundsOf pre + st.foldK := by
  induction pre with
  | nil =>
    rw [List.nil_append, List.map_cons, List.length_nil, commitRoundIdx.public_eq_2]
    dsimp only [rhRoundsOf, RateHalfStageWitness.toWhirStage]
    omega
  | cons p ps ih =>
    rw [List.cons_append, List.map_cons, List.length_cons, commitRoundIdx.public_eq_3, ih]
    dsimp only [stageRounds, rhRoundsOf, RateHalfStageWitness.toWhirStage]
    omega

private theorem rateHalfFinalDeg_append_singleton (pre : List RateHalfStageWitness)
    (st : RateHalfStageWitness) : rateHalfFinalDeg (pre ++ [st]) = 2 ^ st.rem + 1 := by
  induction pre with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append]
    cases hEq : ps ++ [st] with
    | nil => exact absurd (List.append_eq_nil_iff.mp hEq).2 (List.cons_ne_nil _ _)
    | cons a as =>
      change rateHalfFinalDeg (a :: as) = 2 ^ st.rem + 1
      rw [← hEq]; exact ih

private theorem rh_verdict_imp_aux (hiBits : Nat) (w : RateHalfSchedWitness) (x : WhirStmt K)
    (allMsgs : List (WhirMsg K)) (allVs : List (StageView K)) :
    ∀ (pre remStages : List RateHalfStageWitness) (subTr : List (WhirMsg K × Nat))
      (subVs : List (StageView K)) (K_cur : List K) (cl : K),
      w.stages = pre ++ remStages →
      checkStagesOk hiBits remStages = true →
      (∀ j, subTr.getD j (⟨[], [], []⟩, 0) =
        (allMsgs.getD (rhRoundsOf pre + j) ⟨[], [], []⟩, (subTr.getD j (⟨[], [], []⟩, 0)).2)) →
      splitStages (remStages.map (·.toWhirStage))
        (subTr.map (fun mc => (⟨mc.1.poly, mc.1.answers⟩, mc.2))) = some subVs →
      rateHalfFinalClaimViews w.stages allVs [] = replayRateHalfKernel remStages subVs K_cur →
      whirCheckStagesAux (rateHalfEnvOf w) allVs pre.length
        (remStages.map (·.toWhirStage)) subVs cl
        ((allStageQueries (rateHalfEnvOf w) pre.length
          (remStages.map (·.toWhirStage)) subVs).map
          (fun q => whirTable w.toSched x allMsgs q.1 q.2)) = true →
      match remStages with
      | [] => False
      | st :: rest =>
        subTr.foldl rhStep (.stage st rest st.foldK
          (stageAdjOracle st.foldK st.logDomain (whirTable w.toSched x allMsgs pre.length))
          K_cur cl) = .done true
  | _, [], _, _, _, _, _, hOk, _, _, _, _ => absurd hOk Bool.false_ne_true
  | pre, st :: rest, subTr, subVs, K_cur, cl, hSplit, hOk, hMsgAlign, hSplitVs, hFinal, hCheck => by
    have hBase := checkStagesOk_head_base hOk
    unfold checkStageBaseOk at hBase
    rw [Bool.and_eq_true] at hBase
    obtain ⟨_, _, _, _, _, hQ5, hQLeN, _, _, _, _⟩ := of_decide_eq_true hBase.1
    have hStAt : w.stages[pre.length]? = some st := by
      rw [hSplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [List.map_cons] at hSplitVs
    obtain ⟨cmPub, anPub, tailPub, vs', hDropPub, hLenSub, hSplitTail, rfl⟩ :=
      splitStages_cons_extract st.toWhirStage (rest.map (·.toWhirStage)) _ subVs hSplitVs
    dsimp only [RateHalfStageWitness.toWhirStage] at hDropPub hLenSub hCheck hFinal
    have hSubLen : st.foldK + 2 ≤ subTr.length := by
      rw [List.length_map] at hLenSub; exact hLenSub
    let foldsTr := subTr.take st.foldK
    let cmTr := subTr[st.foldK]'(by omega)
    let anTr := subTr[st.foldK + 1]'(by omega)
    let tailTr := subTr.drop (st.foldK + 2)
    have hFoldsLen : foldsTr.length = st.foldK := by
      dsimp only [foldsTr]; rw [List.length_take]; exact Nat.min_eq_left (by omega)
    have hSubDecomp : subTr = foldsTr ++ (cmTr :: anTr :: tailTr) := by
      have h1 := (List.take_append_drop st.foldK subTr).symm
      have hDrop1 : subTr.drop st.foldK = cmTr :: subTr.drop (st.foldK + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      have hDrop2 : subTr.drop (st.foldK + 1) = anTr :: tailTr := by
        rw [List.drop_eq_getElem_cons (by omega)]
      rw [hDrop1, hDrop2] at h1
      exact h1
    have hPubAlign :
        (subTr.map (fun mc => ((⟨mc.1.poly, mc.1.answers⟩ : WhirPub K), mc.2))).take st.foldK =
          foldsTr.map (fun mc => ((⟨mc.1.poly, mc.1.answers⟩ : WhirPub K), mc.2)) ∧
        cmPub = ((⟨cmTr.1.poly, cmTr.1.answers⟩ : WhirPub K), cmTr.2) ∧
        anPub = ((⟨anTr.1.poly, anTr.1.answers⟩ : WhirPub K), anTr.2) ∧
        tailPub = tailTr.map (fun mc => ((⟨mc.1.poly, mc.1.answers⟩ : WhirPub K), mc.2)) := by
      have hDropMap : (subTr.map (fun mc => ((⟨mc.1.poly, mc.1.answers⟩ : WhirPub K), mc.2))).drop st.foldK =
          ((⟨cmTr.1.poly, cmTr.1.answers⟩ : WhirPub K), cmTr.2) ::
          ((⟨anTr.1.poly, anTr.1.answers⟩ : WhirPub K), anTr.2) ::
          tailTr.map (fun mc => ((⟨mc.1.poly, mc.1.answers⟩ : WhirPub K), mc.2)) := by
        conv => lhs; rw [hSubDecomp]
        have hDropLen : st.foldK ≤ (foldsTr.map (fun mc => ((⟨mc.1.poly, mc.1.answers⟩ : WhirPub K), mc.2))).length := by
          rw [List.length_map, hFoldsLen]; exact Nat.le_refl _
        rw [List.map_append, List.drop_append_of_le_length hDropLen]
        have hDropFolds : (foldsTr.map (fun mc => ((⟨mc.1.poly, mc.1.answers⟩ : WhirPub K), mc.2))).drop st.foldK = [] :=
          List.drop_eq_nil_of_le (by rw [List.length_map, hFoldsLen]; exact Nat.le_refl _)
        rw [hDropFolds, List.nil_append, List.map_cons, List.map_cons]
      rw [hDropMap] at hDropPub
      have h1 := List.cons.inj hDropPub
      have h2 := List.cons.inj h1.2
      refine ⟨?_, h1.1.symm, h2.1.symm, h2.2.symm⟩
      rw [← List.map_take]
    rcases hPubAlign with ⟨hTakePub, rfl, rfl, rfl⟩
    let v0 : StageView K :=
      ⟨foldsTr.map (fun mc => (⟨mc.1.poly, mc.1.answers⟩, mc.2)),
       (⟨cmTr.1.poly, cmTr.1.answers⟩, cmTr.2),
       (⟨anTr.1.poly, anTr.1.answers⟩, anTr.2)⟩
    rw [hTakePub] at hCheck hFinal
    rw [List.map_cons, allStageQueries.public_eq_1] at hCheck
    have hHeadVals :
        (stageQueries (rateHalfEnvOf w) pre.length st.toWhirStage v0).map
          (fun q => whirTable w.toSched x allMsgs q.1 q.2) =
        ((List.range st.queryCount).flatMap (fun j =>
          (List.range (2 ^ st.foldK)).map (fun b =>
            whirDistinctPosition anTr.2 j (2 ^ st.logDomain) + b * 2 ^ st.logDomain))).map
          (whirTable w.toSched x allMsgs pre.length) := by
      rw [stageQueries.public_eq_1]
      change ((List.range st.queryCount).flatMap (fun j =>
        (List.range (2 ^ st.foldK)).map (fun b =>
          (pre.length, whirDistinctPosition anTr.2 j (2 ^ st.logDomain) + b * 2 ^ st.logDomain)))).map
        (fun q => whirTable w.toSched x allMsgs q.1 q.2) = _
      generalize List.range st.queryCount = js
      induction js with
      | nil => rfl
      | cons j restJ ihJ =>
        rw [List.flatMap_cons, List.map_append, ihJ, List.flatMap_cons, List.map_append]
        congr 1
        rw [List.map_map, List.map_map]; rfl
    have hHeadValsLen :
        (((List.range st.queryCount).flatMap (fun j =>
          (List.range (2 ^ st.foldK)).map (fun b =>
            whirDistinctPosition anTr.2 j (2 ^ st.logDomain) + b * 2 ^ st.logDomain))).map
          (whirTable w.toSched x allMsgs pre.length)).length = st.queryCount * 2 ^ st.foldK := by
      rw [List.length_map]
      generalize st.queryCount = qcnt
      induction qcnt with
      | zero => simp only [List.range_zero, List.flatMap_nil, List.length_nil, Nat.zero_mul]
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
            List.length_range, Nat.succ_mul]
    rw [List.map_append] at hCheck
    change whirCheckStagesAux (rateHalfEnvOf w) allVs pre.length
        (st.toWhirStage :: rest.map (·.toWhirStage)) (v0 :: vs') cl
        ((stageQueries (rateHalfEnvOf w) pre.length st.toWhirStage v0).map
          (fun q => whirTable w.toSched x allMsgs q.1 q.2) ++
         (allStageQueries (rateHalfEnvOf w) (pre.length + 1)
          (rest.map (·.toWhirStage)) vs').map
          (fun q => whirTable w.toSched x allMsgs q.1 q.2)) = true at hCheck
    rw [hHeadVals] at hCheck
    rw [whirCheckStagesAux.eq_1] at hCheck
    cases hFoldRun : stageFoldRun (rateHalfEnvOf w) pre.length st.toWhirStage.sumcheckDeg cl v0.folds with
    | none => rw [hFoldRun] at hCheck; exact absurd hCheck Bool.false_ne_true
    | some foldRes =>
      rcases foldRes with ⟨cl1, αs⟩
      rw [hFoldRun] at hCheck
      rw [stageFoldRun.public_eq_1] at hFoldRun
      dsimp only [rateHalfEnvOf] at hFoldRun
      have hRhFolds := rhStep_folds_run st rest foldsTr
        (stageAdjOracle st.foldK st.logDomain (whirTable w.toSched x allMsgs pre.length))
        K_cur cl cl1 αs pre.length hFoldRun
      rw [hFoldsLen] at hRhFolds
      let O_end := rhVirtualFoldChain st.logDomain v0.folds
        (stageAdjOracle st.foldK st.logDomain (whirTable w.toSched x allMsgs pre.length))
      let K_end := foldsTr.foldl (fun acc mc => flatHemKernelFold (rhField mc.2 0) acc) K_cur
      have hFoldsFoldl :
          v0.folds.foldl (fun acc (_, c) => flatHemKernelFold (rhField c 0) acc) K_cur = K_end := by
        dsimp only [v0, K_end]
        clear hCheck hFinal hFoldRun hRhFolds
        generalize K_cur = acc
        induction foldsTr generalizing acc with
        | nil => rfl
        | cons mc tl ih => exact ih _
      let headVals := ((List.range st.queryCount).flatMap (fun j =>
        (List.range (2 ^ st.foldK)).map (fun b =>
          whirDistinctPosition anTr.2 j (2 ^ st.logDomain) + b * 2 ^ st.logDomain))).map
        (whirTable w.toSched x allMsgs pre.length)
      have hRawEq : (rateHalfEnvOf w).foldBlockRaw = some (rateHalfRawFold w.stages) := rfl
      have hFoldedEq : ∀ (tv : List K),
          (List.range st.toWhirStage.queryCount).map (fun j =>
            rateHalfRawFold w.stages pre.length v0.folds j
              ((rateHalfEnvOf w).chalPos v0.answer.2 j st.toWhirStage.domainSize)
              (((headVals ++ tv).drop (j * 2 ^ st.toWhirStage.foldK)).take (2 ^ st.toWhirStage.foldK))) =
          (List.range st.queryCount).map (fun j =>
            O_end (whirDistinctPosition anTr.2 j (2 ^ st.logDomain))) := fun tv => by
        dsimp only [headVals, rateHalfEnvOf, RateHalfStageWitness.toWhirStage, WhirStage.domainSize, O_end]
        exact rateHalf_stage_folded_eq w pre.length st hStAt v0.folds
          (by dsimp only [v0]; rw [List.length_map, hFoldsLen]) anTr.2
          (whirTable w.toSched x allMsgs pre.length) tv hQLeN
      have hDropEq : ∀ (tv : List K),
          List.drop (st.toWhirStage.queryCount * 2 ^ st.toWhirStage.foldK) (headVals ++ tv) = tv := fun tv => by
        change List.drop (st.queryCount * 2 ^ st.foldK) (headVals ++ tv) = tv
        rw [← hHeadValsLen, list_drop_append_eq]
      dsimp only [headVals] at hFoldedEq hDropEq
      dsimp only at hCheck
      rw [Bool.and_eq_true, Bool.and_eq_true] at hCheck
      obtain ⟨⟨hAnsD, _⟩, hBranch⟩ := hCheck
      have hAnsEq : anTr.1.answers.length = st.oodCount := of_decide_eq_true hAnsD
      change (if (rest.map (·.toWhirStage)).isEmpty = true then _ else _) = true at hBranch
      dsimp only
      rw [hSubDecomp, List.foldl_append, hRhFolds, List.foldl_cons, List.foldl_cons]
      change tailTr.foldl rhStep (rhStep (.committed st rest O_end K_end cl1 cmTr.1 cmTr.2) anTr) = .done true
      cases rest with
      | nil =>
        cases vs' with
        | cons _ _ =>
          rw [List.map_nil] at hSplitTail
          unfold splitStages at hSplitTail
          cases hT : tailTr with
          | nil => rw [hT, List.map_nil] at hSplitTail; exact nomatch hSplitTail
          | cons _ _ => rw [hT, List.map_cons] at hSplitTail; exact nomatch hSplitTail
        | nil =>
          have hTailNil : tailTr = [] := by
            rw [List.map_nil] at hSplitTail
            unfold splitStages at hSplitTail
            cases hT : tailTr with
            | nil => rfl
            | cons _ _ => rw [hT, List.map_cons] at hSplitTail; exact nomatch hSplitTail
          rw [hTailNil, List.foldl_nil]
          change rhStep (.committed st [] O_end K_end cl1 cmTr.1 cmTr.2) (anTr.1, anTr.2) = .done true
          unfold rhStep
          dsimp only
          rw [ite_true_eq _ _ hAnsEq]
          rw [List.map_nil, List.isEmpty_nil, ite_true_eq _ _ rfl, hRawEq] at hBranch
          dsimp only at hBranch
          rw [hFoldedEq ((allStageQueries (rateHalfEnvOf w) (pre.length + 1) [] []).map
            (fun q => whirTable w.toSched x allMsgs q.1 q.2))] at hBranch
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hBranch
          obtain ⟨⟨⟨⟨hDeg, _⟩, hShifts⟩, hClEq⟩, _⟩ := hBranch
          have hFinDeg : (rateHalfEnvOf w).finalDeg = 2 ^ st.rem + 1 := by
            change rateHalfFinalDeg w.stages = 2 ^ st.rem + 1
            rw [hSplit, rateHalfFinalDeg_append_singleton]
          have hViewsEq : (rateHalfEnvOf w).finalClaimViews = some (rateHalfFinalClaimViews w.stages) := rfl
          rw [hViewsEq] at hClEq
          dsimp only at hClEq
          have hFinalEval : rateHalfFinalClaimViews w.stages allVs αs = ringDot cmTr.1.poly K_end := by
            change rateHalfFinalClaimViews w.stages allVs [] = ringDot cmTr.1.poly K_end
            rw [hFinal]
            unfold replayRateHalfKernel
            dsimp only
            rw [hFoldsFoldl]
          rw [hFinDeg] at hDeg
          change cmTr.1.poly.length ≤ 2 ^ st.rem + 2 at hDeg
          rw [hFinalEval] at hClEq
          have hAllQ : (List.range st.queryCount).all (fun j =>
              let pos := whirDistinctPosition anTr.2 j (2 ^ st.logDomain)
              decide (RoundPoly.evalCoeffs cmTr.1.poly
                (rhCosetPt st.logDomain (bitRev st.logDomain pos)) = O_end pos)) = true := by
            refine List.all_eq_true.mpr (fun j hj => ?_)
            have hZipSelf : ∀ {α β : Type} (l : List α) (f : α → β),
                l.zip (l.map f) = l.map (fun a => (a, f a)) := by
              intro α β l f; induction l with
              | nil => rfl
              | cons a as iha => simp only [List.map_cons, List.zip_cons_cons, iha]
            have hMem : (j, O_end (whirDistinctPosition anTr.2 j (2 ^ st.logDomain))) ∈
                (List.range st.queryCount).zip ((List.range st.queryCount).map
                  (fun u => O_end (whirDistinctPosition anTr.2 u (2 ^ st.logDomain)))) := by
              rw [hZipSelf]
              exact List.mem_map.mpr ⟨j, hj, rfl⟩
            have hPtEq := of_decide_eq_true (List.all_eq_true.mp hShifts _ hMem)
            have hDomLast : (rateHalfEnvOf w).domPt (pre.length + 1)
                ((rateHalfEnvOf w).chalPos v0.answer.2 j st.toWhirStage.domainSize) =
                rhCosetPt st.logDomain (bitRev st.logDomain
                  (whirDistinctPosition anTr.2 j (2 ^ st.logDomain))) := by
              change rateHalfDomPt w.stages (pre.length + 1)
                (whirDistinctPosition anTr.2 j (2 ^ st.logDomain)) = _
              unfold rateHalfDomPt
              rw [ite_false_eq _ _ (Nat.succ_ne_zero _), Nat.add_sub_cancel, hStAt]
            rw [hDomLast] at hPtEq
            exact decide_eq_true hPtEq
          rw [decide_eq_true hDeg, decide_eq_true hClEq.symm, hAllQ]
          rfl
      | cons stNext rest' =>
        rw [List.map_cons, List.isEmpty_cons, ite_false_eq _ _ Bool.false_ne_true, hRawEq] at hBranch
        dsimp only at hBranch
        rw [hFoldedEq ((allStageQueries (rateHalfEnvOf w) (pre.length + 1)
              (stNext.toWhirStage :: rest'.map (·.toWhirStage)) vs').map
              (fun q => whirTable w.toSched x allMsgs q.1 q.2)),
            hDropEq] at hBranch
        have hStepAn :
            rhStep (.committed st (stNext :: rest') O_end K_end cl1 cmTr.1 cmTr.2) (anTr.1, anTr.2) =
            .stage stNext rest' stNext.foldK
              (stageAdjOracle stNext.foldK stNext.logDomain (fun p => cmTr.1.table.getD p CommRingOps.zero))
              (combineKernel K_end (rhField anTr.2 0)
                ((List.range st.oodCount).map (rhField cmTr.2) ++
                  (List.range st.queryCount).map (fun j =>
                    rhCosetPt st.logDomain (bitRev st.logDomain
                      (whirDistinctPosition anTr.2 j (2 ^ st.logDomain))))))
              (combineClaim cl1 (rhField anTr.2 0)
                (anTr.1.answers ++ (List.range st.queryCount).map (fun j =>
                  O_end (whirDistinctPosition anTr.2 j (2 ^ st.logDomain))))) := by
          unfold rhStep; dsimp only; rw [ite_true_eq _ _ hAnsEq]
        change tailTr.foldl rhStep
          (rhStep (.committed st (stNext :: rest') O_end K_end cl1 cmTr.1 cmTr.2) (anTr.1, anTr.2)) =
          .done true
        rw [hStepAn]
        have hGamEq : (rateHalfEnvOf w).chalField v0.answer.2 st.toWhirStage.queryCount =
            rhField anTr.2 0 := by
          change (if st.queryCount < 5 then rhField anTr.2 st.queryCount else rhField anTr.2 0) = _
          exact ite_false_eq _ _ (by omega)
        rw [hGamEq] at hBranch
        have hCmAlign : whirTable w.toSched x allMsgs (pre.length + 1) =
            fun p => cmTr.1.table.getD p CommRingOps.zero := by
          funext p
          rw [whirTable.public_eq_2]
          dsimp only [RateHalfSchedWitness.toSched]
          rw [hSplit, commitRoundIdx_prefix pre st (stNext :: rest')]
          have hSubGet : subTr.getD st.foldK (⟨[], [], []⟩, 0) = cmTr := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hA := hMsgAlign st.foldK
          rw [hSubGet] at hA
          have hMsgEq : cmTr.1 = allMsgs.getD (rhRoundsOf pre + st.foldK) ⟨[], [], []⟩ :=
            (Prod.mk.inj hA).1
          rw [← hMsgEq]
        rw [← hCmAlign]
        have hFinalNext :
            rateHalfFinalClaimViews w.stages allVs [] =
            replayRateHalfKernel (stNext :: rest') vs'
              (combineKernel K_end (rhField anTr.2 0)
                ((List.range st.oodCount).map (rhField cmTr.2) ++
                  (List.range st.queryCount).map (fun j =>
                    rhCosetPt st.logDomain (bitRev st.logDomain
                      (whirDistinctPosition anTr.2 j (2 ^ st.logDomain)))))) := by
          rw [hFinal]
          conv => lhs; unfold replayRateHalfKernel
          dsimp only
          rw [hFoldsFoldl]
        have hTailAlign : ∀ j, tailTr.getD j (⟨[], [], []⟩, 0) =
            (allMsgs.getD (rhRoundsOf (pre ++ [st]) + j) ⟨[], [], []⟩,
             (tailTr.getD j (⟨[], [], []⟩, 0)).2) := by
          intro j
          have hDropGet : tailTr.getD j (⟨[], [], []⟩, 0) =
              subTr.getD (st.foldK + 2 + j) (⟨[], [], []⟩, 0) := by
            dsimp only [tailTr]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
          have hRoundsNext : rhRoundsOf (pre ++ [st]) + j = rhRoundsOf pre + (st.foldK + 2 + j) := by
            rw [rhRoundsOf_append, rhRoundsOf, rhRoundsOf, Nat.add_zero, Nat.add_assoc]
          rw [hDropGet, hRoundsNext]
          exact hMsgAlign (st.foldK + 2 + j)
        have hPreNextLen : (pre ++ [st]).length = pre.length + 1 := by
          rw [List.length_append, List.length_singleton]
        change whirCheckStagesAux (rateHalfEnvOf w) allVs (pre.length + 1)
            ((stNext :: rest').map (·.toWhirStage)) vs'
            (combineClaim cl1 (rhField anTr.2 0)
              (anTr.1.answers ++ (List.range st.queryCount).map (fun j =>
                O_end (whirDistinctPosition anTr.2 j (2 ^ st.logDomain)))))
            ((allStageQueries (rateHalfEnvOf w) (pre.length + 1)
              ((stNext :: rest').map (·.toWhirStage)) vs').map
              (fun q => whirTable w.toSched x allMsgs q.1 q.2)) = true at hBranch
        have hRec := rh_verdict_imp_aux hiBits w x allMsgs allVs (pre ++ [st]) (stNext :: rest')
          tailTr vs' _ _
          (by rw [List.append_assoc, List.singleton_append]; exact hSplit)
          (checkStagesOk_transition hOk).2
          hTailAlign hSplitTail hFinalNext
          (by rw [hPreNextLen]; exact hBranch)
        simpa only [hPreNextLen] using hRec

/-- `verdict_imp`: accepting transcripts reach `.done true` under `rhRun`. -/
private theorem rh_verdict_imp (hiBits : Nat) (w : RateHalfSchedWitness)
    (hOk : w.checkOk hiBits = true)
    (x : WhirStmt K) (tr : List (WhirMsg K × Nat))
    (hVer : (whirOracleIop (rateHalfEnvOf w) w.toSched (hiBits + 2000)).verify x tr = true) :
    (rhRun w x tr).live = true := by
  rw [OracleIop.verify_eq] at hVer
  obtain ⟨_, hVerd⟩ := Bool.and_eq_true_iff.mp hVer
  dsimp only [whirOracleIop] at hVerd
  rw [whirVerdict.public_eq_1, whirQueries.public_eq_1] at hVerd
  cases hSp : splitStages w.toSched.stages (tr.map (fun mc => (⟨mc.1.poly, mc.1.answers⟩, mc.2))) with
  | none => rw [hSp] at hVerd; exact absurd hVerd Bool.false_ne_true
  | some allVs =>
    rw [hSp] at hVerd
    dsimp only at hVerd
    cases hSt : w.stages with
    | nil =>
      unfold RateHalfSchedWitness.checkOk at hOk; rw [hSt] at hOk
      exact absurd hOk Bool.false_ne_true
    | cons st0 rest0 =>
      have hDone := rh_verdict_imp_aux hiBits w x (tr.map Prod.fst) allVs [] (st0 :: rest0) tr allVs
        (initKernel (st0.rem + st0.foldK)) x.claim
        (by rw [List.nil_append]; exact hSt)
        (by rw [← hSt]; exact hOk)
        (fun j => by
          rw [rhRoundsOf, Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_map]
          cases hJ : tr[j]? with
          | none => rfl
          | some mc => rfl)
        (by rw [← hSt]; exact hSp)
        (by unfold rateHalfFinalClaimViews; rw [hSt])
        (by
          rw [whirCheckStages.public_eq_1] at hVerd
          rw [← hSt]
          exact hVerd)
      rw [List.length_nil] at hDone
      have hStartEq : rhRun w x tr = tr.foldl rhStep (.stage st0 rest0 st0.foldK
          (stageAdjOracle st0.foldK st0.logDomain (whirTable w.toSched x (tr.map Prod.fst) 0))
          (initKernel (st0.rem + st0.foldK)) x.claim) := by
        unfold rhRun rhStart
        rw [hSt]
        have hT0 : whirTable w.toSched x (tr.map Prod.fst) 0 =
            fun p => x.table.getD p CommRingOps.zero := by
          funext p; rw [whirTable.public_eq_1]
        rw [hT0]
      rw [hStartEq, hDone]
      rfl

/-- **Parametric constructive `WhirScheduleCert` builder for any multi-stage, multi-fold
    `RateHalfSchedWitness` passing `checkOk hiBits` at challenge width `hiBits + 2000`.** -/
def buildPackedWhirCert (hiBits : Nat) (w : RateHalfSchedWitness)
    (hOk : w.checkOk hiBits = true) :
    WhirScheduleCert (rateHalfEnvOf w) w.toSched (hiBits + 2000) w.roundBounds where
  cert :=
    { state := fun x tr => (rhRun w x tr).live
      bad := fun r => (rhBadListAux hiBits w.stages).getD r.1 0
      init := fun x hx => rhStart_false hiBits w hOk x hx
      accept := fun x tr hVer => rh_verdict_imp hiBits w hOk x tr hVer
      flip := fun x _ r pref m hLen hDoomed => by
        change qsum (2 ^ (hiBits + 2000)) _ ≤ _
        have hr : pref.length < w.toSched.numRounds := hLen ▸ r.2
        have hfl := rh_round_flips hiBits w hOk x pref hr m hDoomed
        rw [hLen] at hfl
        exact Nat.le_trans (Nat.le_of_eq (qsum_congr (fun c => by
          cases (rhRun w x (pref ++ [(m, c.1)])).live <;> rfl))) hfl }
  covers := fun r =>
    rh_covers_aux hiBits w.stages hOk r.1 (by
      have hr := r.2
      unfold WhirVerifierSchedule.numRounds RateHalfSchedWitness.toSched at hr
      rwa [rhRoundsOf_eq_roundsOf])

/-- Specialization of `buildPackedWhirCert` to `rateHalfChallengeBits = 20240` (`hiBits = 18240`). -/
def buildRateHalfCert (w : RateHalfSchedWitness) (hOk : w.checkOk 18240 = true) :
    WhirScheduleCert (rateHalfEnvOf w) w.toSched rateHalfChallengeBits w.roundBounds :=
  buildPackedWhirCert 18240 w hOk

/-! ### §5e. Geometry-Matched Transport onto Deployed Schedules (e.g., `zkHemV2ProdSched`) -/

/-- Decidable check that an external `WhirVerifierSchedule` (such as `zkHemV2ProdSched logCells`)
    has identical per-stage `(foldK, logDomain, oodCount, queryCount)` geometry to `w` and a
    Stage-0 `whirInLang` condition implied by `w`'s Stage-0 witness predicate. -/
@[expose] def schedMatchesWitness (sched : WhirVerifierSchedule) (w : RateHalfSchedWitness) : Bool :=
  decide (sched.stages.length = w.stages.length) &&
  (sched.stages.zip w.stages).all (fun p =>
    decide (p.1.foldK = p.2.foldK ∧ p.1.logDomain = p.2.logDomain ∧
      p.1.oodCount = p.2.oodCount ∧ p.1.queryCount = p.2.queryCount)) &&
  match sched.stages, w.stages with
  | s0 :: _, ws0 :: _ =>
    decide (2 ^ (ws0.rem + ws0.foldK) + 2 ≤ 2 ^ s0.foldK * s0.degBound + 1 ∧
      2 ^ s0.foldK * s0.agree ≤ 2 ^ ws0.foldK * ws0.agreeBase + 2)
  | _, _ => false

private def StageGeomEq : List WhirStage → List WhirStage → Prop
  | [], [] => True
  | s₁ :: r₁, s₂ :: r₂ =>
    s₁.foldK = s₂.foldK ∧ s₁.logDomain = s₂.logDomain ∧
    s₁.oodCount = s₂.oodCount ∧ s₁.queryCount = s₂.queryCount ∧
    StageGeomEq r₁ r₂
  | _, _ => False

private theorem stageGeomEq_of_zip_all :
    ∀ (xs : List WhirStage) (ys : List RateHalfStageWitness),
      xs.length = ys.length →
      (xs.zip ys).all (fun p =>
        decide (p.1.foldK = p.2.foldK ∧ p.1.logDomain = p.2.logDomain ∧
          p.1.oodCount = p.2.oodCount ∧ p.1.queryCount = p.2.queryCount)) = true →
      StageGeomEq xs (ys.map (·.toWhirStage))
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | s :: xs, ws :: ys, hLen, hAll => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨hf, hl, ho, hq⟩ := of_decide_eq_true hAll.1
    exact ⟨hf, hl, ho, hq, stageGeomEq_of_zip_all xs ys (Nat.succ.inj hLen) hAll.2⟩

private theorem roundsOf_of_geom :
    ∀ {xs ys : List WhirStage}, StageGeomEq xs ys → roundsOf xs = roundsOf ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨hf, _, _, _, hr⟩ => by
    unfold roundsOf stageRounds; rw [hf, roundsOf_of_geom hr]

private theorem splitStages_of_geom :
    ∀ {xs ys : List WhirStage} (rounds : List (WhirPub K × Nat)),
      StageGeomEq xs ys → splitStages xs rounds = splitStages ys rounds
  | [], [], _, _ => rfl
  | s₁ :: r₁, s₂ :: r₂, rounds, ⟨hf, _, _, _, hr⟩ => by
    unfold splitStages
    rw [hf]
    cases rounds.drop s₂.foldK with
    | nil => rfl
    | cons cm t1 =>
      cases t1 with
      | nil => rfl
      | cons an tail => dsimp only; rw [splitStages_of_geom tail hr]

private theorem allStageQueries_of_geom (env : WhirEnv K) :
    ∀ {xs ys : List WhirStage} (i : Nat) (vs : List (StageView K)),
      StageGeomEq xs ys → allStageQueries env i xs vs = allStageQueries env i ys vs
  | [], [], _, _, _ => rfl
  | s₁ :: r₁, s₂ :: r₂, i, [], _ => by
    rw [allStageQueries.public_eq_2, allStageQueries.public_eq_2] <;> (intros; simp_all)
  | s₁ :: r₁, s₂ :: r₂, i, v :: vs, ⟨hf, hl, _, hq, hr⟩ => by
    rw [allStageQueries.public_eq_1, allStageQueries.public_eq_1,
        stageQueries.public_eq_1, stageQueries.public_eq_1]
    unfold WhirStage.domainSize
    rw [hf, hl, hq, allStageQueries_of_geom env (i + 1) vs hr]

private theorem commitRoundIdx_of_geom :
    ∀ {xs ys : List WhirStage} (j : Nat), StageGeomEq xs ys →
      commitRoundIdx xs j = commitRoundIdx ys j
  | [], [], _, _ => rfl
  | s₁ :: r₁, s₂ :: r₂, 0, ⟨hf, _, _, _, _⟩ => by
    rw [commitRoundIdx.public_eq_2, commitRoundIdx.public_eq_2, hf]
  | s₁ :: r₁, s₂ :: r₂, j + 1, ⟨hf, _, _, _, hr⟩ => by
    rw [commitRoundIdx.public_eq_3, commitRoundIdx.public_eq_3]
    unfold stageRounds
    rw [hf, commitRoundIdx_of_geom j hr]

private theorem whirCheckStagesAux_of_geom (w : RateHalfSchedWitness) (allVs : List (StageView K)) :
    ∀ {xs ys : List WhirStage} (i : Nat) (vs : List (StageView K)) (cl : K) (vals : List K),
      StageGeomEq xs ys →
      whirCheckStagesAux (rateHalfEnvOf w) allVs i xs vs cl vals =
      whirCheckStagesAux (rateHalfEnvOf w) allVs i ys vs cl vals
  | [], [], _, _, _, _, _ => rfl
  | s₁ :: r₁, s₂ :: r₂, _, [], _, _, _ => rfl
  | s₁ :: r₁, s₂ :: r₂, i, v :: vs, cl, vals, ⟨hf, hl, ho, hq, hr⟩ => by
    rw [whirCheckStagesAux.eq_1, whirCheckStagesAux.eq_1]
    have hFoldEq : stageFoldRun (rateHalfEnvOf w) i s₁.sumcheckDeg cl v.folds =
        stageFoldRun (rateHalfEnvOf w) i s₂.sumcheckDeg cl v.folds := by
      rw [stageFoldRun.public_eq_1, stageFoldRun.public_eq_1]
      rfl
    rw [hFoldEq]
    cases stageFoldRun (rateHalfEnvOf w) i s₂.sumcheckDeg cl v.folds with
    | none => rfl
    | some pair =>
      rcases pair with ⟨cl1, αs⟩
      dsimp only [WhirStage.domainSize]
      cases r₁ with
      | nil =>
        cases r₂ with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, hf, hl, ho, hq]; rfl
        | cons _ _ => exact False.elim hr
      | cons _ _ =>
        cases r₂ with
        | nil => exact False.elim hr
        | cons _ _ =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hf, hl, ho, hq]
          congr 1
          exact whirCheckStagesAux_of_geom w allVs (i + 1) vs _ _ hr

theorem schedMatchesWitness_numRounds (sched : WhirVerifierSchedule) (w : RateHalfSchedWitness)
    (hMatch : schedMatchesWitness sched w = true) :
    sched.numRounds = w.toSched.numRounds := by
  unfold schedMatchesWitness at hMatch
  rw [Bool.and_eq_true, Bool.and_eq_true] at hMatch
  have hG := stageGeomEq_of_zip_all sched.stages w.stages (of_decide_eq_true hMatch.1.1) hMatch.1.2
  exact roundsOf_of_geom hG

theorem schedMatchesWitness_verify_eq (sched : WhirVerifierSchedule) (w : RateHalfSchedWitness)
    (W : Nat) (hMatch : schedMatchesWitness sched w = true)
    (x : WhirStmt K) (tr : List (WhirMsg K × Nat)) :
    (whirOracleIop (rateHalfEnvOf w) sched W).verify x tr =
    (whirOracleIop (rateHalfEnvOf w) w.toSched W).verify x tr := by
  unfold schedMatchesWitness at hMatch
  rw [Bool.and_eq_true, Bool.and_eq_true] at hMatch
  have hG : StageGeomEq sched.stages w.toSched.stages :=
    stageGeomEq_of_zip_all sched.stages w.stages (of_decide_eq_true hMatch.1.1) hMatch.1.2
  rw [OracleIop.verify_eq, OracleIop.verify_eq]
  dsimp only [whirOracleIop]
  rw [WhirVerifierSchedule.numRounds, WhirVerifierSchedule.numRounds, roundsOf_of_geom hG,
      whirVerdict.public_eq_1, whirVerdict.public_eq_1,
      whirQueries.public_eq_1, whirQueries.public_eq_1,
      splitStages_of_geom _ hG]
  cases hSp : splitStages w.toSched.stages
      (tr.map (fun mc => (⟨mc.1.poly, mc.1.answers⟩, mc.2))) with
  | none => rfl
  | some vs =>
    dsimp only
    rw [whirCheckStages.public_eq_1, whirCheckStages.public_eq_1,
        allStageQueries_of_geom (rateHalfEnvOf w) 0 vs hG]
    have hTbl : (fun q : Nat × Nat => whirTable sched x (tr.map (fun mc => mc.1)) q.1 q.2) =
        (fun q : Nat × Nat => whirTable w.toSched x (tr.map (fun mc => mc.1)) q.1 q.2) := by
      funext q
      rcases q with ⟨q1, q2⟩
      cases q1 with
      | zero => rw [whirTable.public_eq_1, whirTable.public_eq_1]
      | succ j =>
        rw [whirTable.public_eq_2, whirTable.public_eq_2, commitRoundIdx_of_geom j hG]
    rw [hTbl, whirCheckStagesAux_of_geom w vs 0 vs x.claim _ hG]

private theorem schedMatchesWitness_rhStart_false (hiBits : Nat) (sched : WhirVerifierSchedule)
    (w : RateHalfSchedWitness) (hOk : w.checkOk hiBits = true)
    (hMatch : schedMatchesWitness sched w = true)
    (x : WhirStmt K) (hx : ¬ whirInLang (rateHalfEnvOf w) sched x) :
    (rhStart w x).live = false := by
  unfold schedMatchesWitness at hMatch
  rw [Bool.and_eq_true, Bool.and_eq_true] at hMatch
  cases hSt : w.stages with
  | nil =>
    unfold RateHalfSchedWitness.checkOk at hOk; rw [hSt] at hOk; exact absurd hOk Bool.false_ne_true
  | cons st0 rest0 =>
    cases hSc : sched.stages with
    | nil => rw [hSc, hSt] at hMatch; exact absurd hMatch.2 Bool.false_ne_true
    | cons s0 srest =>
      rw [hSc, hSt] at hMatch
      obtain ⟨hDegOk, hAgOk⟩ := of_decide_eq_true hMatch.2
      have hG := stageGeomEq_of_zip_all (s0 :: srest) (st0 :: rest0)
        (of_decide_eq_true hMatch.1.1) hMatch.1.2
      obtain ⟨hFkEq, hLdEq, _, _, _⟩ := hG
      dsimp only [RateHalfStageWitness.toWhirStage] at hFkEq hLdEq
      have hBase := checkStagesOk_head_base (by rw [← hSt]; exact hOk)
      unfold checkStageBaseOk at hBase
      rw [Bool.and_eq_true] at hBase
      obtain ⟨hK1, _, hLogLe, _, _, _, _, _, _, _, _⟩ := of_decide_eq_true hBase.1
      have hLvl0 : checkLevelOk st0.logDomain st0.rem st0.agreeBase (st0.foldK - 1)
          (st0.levels.getD (st0.foldK - 1) dfltLevel) = true :=
        List.all_eq_true.mp hBase.2 (st0.foldK - 1) (List.mem_range.mpr (by omega))
      unfold checkLevelOk at hLvl0
      rw [Bool.and_eq_true] at hLvl0
      have hdA : 2 ^ (st0.rem + (st0.foldK - 1)) + 2 ≤ 2 ^ (st0.foldK - 1) * st0.agreeBase + 1 :=
        (of_decide_eq_true hLvl0.1).1
      have hPowEq : 2 ^ st0.foldK = 2 * 2 ^ (st0.foldK - 1) := by
        have hSub : st0.foldK = (st0.foldK - 1) + 1 := by omega
        conv => lhs; rw [hSub, Nat.pow_succ']
      have hPowRem : 2 ^ (st0.rem + st0.foldK) = 2 * 2 ^ (st0.rem + (st0.foldK - 1)) := by
        have hSub : st0.rem + st0.foldK = (st0.rem + (st0.foldK - 1)) + 1 := by omega
        conv => lhs; rw [hSub, Nat.pow_succ']
      have hdATop : (2 ^ (st0.rem + st0.foldK) + 1) + 1 ≤ 2 ^ st0.foldK * st0.agreeBase + 2 := by
        rw [hPowRem, hPowEq, Nat.mul_assoc]; omega
      cases hLive : (rhStart w x).live with
      | false => rfl
      | true =>
        exfalso
        unfold rhStart at hLive
        rw [hSt] at hLive
        change rhStageLive_def_aux st0 st0.foldK _ _ _ = true at hLive
        unfold rhStageLive_def_aux at hLive
        obtain ⟨Q, hQ⟩ := (rhHasValidWitness_true_iff _ _ _
          (antipodalDom_nodup (st0.logDomain + st0.foldK) hLogLe) hdATop _ _ _).mp hLive
        rw [polyWitnessValid_def] at hQ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
        apply hx
        unfold whirInLang
        rw [hSc]
        refine ⟨Q, Nat.le_trans hQ.1.1 hDegOk, ?_, ?_⟩
        · have hAgEq := stageAdj_agreeCount_eq st0.foldK st0.logDomain (rateHalfEnvOf w) x.table Q
            (fun p _ => by
              unfold rateHalfEnvOf rateHalfDomPt
              dsimp only
              rw [ite_true_eq _ _ rfl, hSt])
          unfold WhirStage.domainSize
          rw [hFkEq, hLdEq, ← hAgEq]
          exact Nat.le_trans (by rwa [hFkEq] at hAgOk) hQ.1.2
        · unfold rateHalfEnvOf rateHalfInitKernelLen
          dsimp only
          rw [hSt]
          exact hQ.2

/-- **Parametric constructive `WhirScheduleCert` builder onto any geometry-matched deployed
    `WhirVerifierSchedule`** (such as `zkHemV2ProdSched logCells` at `packedRoundChallengeBits`,
    or `deployedRateHalfSched logCells` at `rateHalfChallengeBits`), with custom per-round bounds. -/
def buildPackedWhirCertForSched (hiBits : Nat) (sched : WhirVerifierSchedule)
    (w : RateHalfSchedWitness) (hOk : w.checkOk hiBits = true)
    (hMatch : schedMatchesWitness sched w = true)
    (bounds : List RatBound)
    (hBounds : ∀ r < w.toSched.numRounds,
      RatBound.le (w.roundBounds.getD r RatBound.one) (bounds.getD r RatBound.one)) :
    WhirScheduleCert (rateHalfEnvOf w) sched (hiBits + 2000) bounds where
  cert :=
    { state := fun x tr => (rhRun w x tr).live
      bad := fun r => (rhBadListAux hiBits w.stages).getD r.1 0
      init := fun x hx => schedMatchesWitness_rhStart_false hiBits sched w hOk hMatch x hx
      accept := fun x tr hVer => by
        rw [schedMatchesWitness_verify_eq sched w (hiBits + 2000) hMatch x tr] at hVer
        exact rh_verdict_imp hiBits w hOk x tr hVer
      flip := fun x _ r pref m hLen hDoomed => by
        change qsum (2 ^ (hiBits + 2000)) _ ≤ _
        have hr : pref.length < w.toSched.numRounds := by
          rw [hLen, ← schedMatchesWitness_numRounds sched w hMatch]; exact r.2
        have hfl := rh_round_flips hiBits w hOk x pref hr m hDoomed
        rw [hLen] at hfl
        exact Nat.le_trans (Nat.le_of_eq (qsum_congr (fun c => by
          cases (rhRun w x (pref ++ [(m, c.1)])).live <;> rfl))) hfl }
  covers := fun r => by
    have hrW : r.1 < w.toSched.numRounds := by
      rw [← schedMatchesWitness_numRounds sched w hMatch]; exact r.2
    have hCov := rh_covers_aux hiBits w.stages hOk r.1 (by
      unfold WhirVerifierSchedule.numRounds RateHalfSchedWitness.toSched at hrW
      rwa [rhRoundsOf_eq_roundsOf])
    exact RatBound.le_trans hCov (hBounds r.1 hrW)

/-- **Closed Succinct-Transcript QROM Soundness with Custom Per-Round Bounds**:
    Same DFM + explicit Merkle-collision reduction as `whir_succinct_closed_qrom_soundness`,
    parameterized by any certified per-round `bounds : List RatBound` of length `sched.numRounds`. -/
theorem whir_succinct_closed_qrom_soundness_of_bounds {D : Type} [DecidableEq D]
    {cardX cardAnc Q w : Nat}
    (env : WhirEnv K) (sched : WhirVerifierSchedule) (M : MerkleSetup D K)
    (dfltRoot : D)
    (bounds : List RatBound) (hBoundsLen : bounds.length = sched.numRounds)
    (sc : WhirScheduleCert env sched w bounds)
    (codec : FsCodec (SuccinctRoundMsg D (WhirPub K)) sched.numRounds cardX)
    (aux : Fin cardX → List (K × List D))
    (claim : K) (initRoots : Nat → D) (tblOf : Nat → D → Nat → K)
    (hx : ¬ whirInLang env sched
      ((whirSuccinctBridge env sched w dfltRoot).liftStmt claim initRoots tblOf))
    (hRoots : ∀ (H : Fin cardX → BitVec w) (o : Fin cardX),
      succinctFsAccept (whirOracleIop env sched w)
        (whirSuccinctBridge env sched w dfltRoot) M codec aux claim initRoots H o = true →
      let str := fsTranscript codec H (codec.dec o)
      ∀ q ∈ (whirOracleIop env sched w).queries claim (str.map (fun sc' => (sc'.1.pub, sc'.2))),
        M.root q.1 ((whirOracleIop env sched w).depth q.1)
          (tblOf q.1 ((whirSuccinctBridge env sched w dfltRoot).rootsOf
            initRoots (str.map Prod.fst) q.1)) =
          (whirSuccinctBridge env sched w dfltRoot).rootsOf initRoots (str.map Prod.fst) q.1)
    (A : QuantumAdv cardX w cardAnc Q) :
    RatBound.le
      ⟨uniformOracleSum w cardX (fun H =>
          QVec.queryMassOn
            (succinctFsAccept (whirOracleIop env sched w)
              (whirSuccinctBridge env sched w dfltRoot) M codec aux claim initRoots H)
            (runQuantumAdv A H)),
        (2 ^ w) ^ cardX * (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
        Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos w))
          (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
      (RatBound.add (RatBound.sumList (bounds.map (dfmRoundScale Q)))
        ⟨uniformOracleSum w cardX (fun H =>
            QVec.queryMassOn
              (succinctFsCollisionEvent (whirOracleIop env sched w)
                (whirSuccinctBridge env sched w dfltRoot) M codec aux claim initRoots tblOf H)
              (runQuantumAdv A H)),
          (2 ^ w) ^ cardX * (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
          Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos w))
            (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩) := by
  have hMain := succinct_fs_qrom_closed_soundness (whirOracleIop env sched w)
    (whirSuccinctBridge env sched w dfltRoot) M sc.cert codec aux claim initRoots tblOf hx hRoots A
  have hSum := dfm_sum_le Q w sched.numRounds sc.cert.bad bounds hBoundsLen sc.covers
  exact RatBound.le_trans hMain (RatBound.add_le_add hSum (RatBound.le_refl _))

/-- Sum of `dfmRoundScale Q` over uniform-denominator `rhBound` bounds simplifies to a single
    fraction `(2Q + 1)^2 * totalCap / 2^270`. -/
theorem rh_sumList_dfmRoundScale_le (Q : Nat) (caps : List Nat) :
    RatBound.le
      (RatBound.sumList ((caps.map rhBound).map (dfmRoundScale Q)))
      ⟨(2 * Q + 1) ^ 2 * (caps.foldl (· + ·) 0), rhDen, rhDen_pos⟩ := by
  have hGen : ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; rw [List.foldl_nil, List.foldl_nil, Nat.add_zero]
    | cons x tl ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, Nat.zero_add, ih (acc + x), ih x, Nat.add_assoc]
  induction caps with
  | nil =>
    show 0 * rhDen ≤ _
    rw [Nat.zero_mul]; exact Nat.zero_le _
  | cons c cs ih =>
    rw [List.map_cons, List.map_cons, RatBound.sumList, List.foldl_cons, Nat.zero_add, hGen cs c]
    have hAdd := RatBound.add_le_add (RatBound.le_refl (dfmRoundScale Q (rhBound c))) ih
    refine RatBound.le_trans hAdd ?_
    show ((2 * Q + 1) ^ 2 * c * rhDen + (2 * Q + 1) ^ 2 * (cs.foldl (· + ·) 0) * rhDen) * rhDen ≤
      (2 * Q + 1) ^ 2 * (c + cs.foldl (· + ·) 0) * (rhDen * rhDen)
    rw [Nat.mul_add ((2 * Q + 1) ^ 2), Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc ((2 * Q + 1) ^ 2 * c), Nat.mul_assoc ((2 * Q + 1) ^ 2 * _)]
    exact Nat.le_refl _

/-- Every entry of `(roundCapsAux stages).map rhBound` is bounded by `RatBound.invPow2 265`
    whenever every cap in `roundCapsAux stages` is `≤ 32`. -/
theorem roundBounds_le_invPow2_265 (w : RateHalfSchedWitness)
    (hCaps : (roundCapsAux w.stages).all (fun c => decide (c ≤ 32)) = true)
    (r : Nat) (hr : r < (roundCapsAux w.stages).length) :
    RatBound.le (w.roundBounds.getD r RatBound.one) (RatBound.invPow2 265) := by
  unfold RateHalfSchedWitness.roundBounds
  have hMapLen : ((roundCapsAux w.stages).map rhBound).length = (roundCapsAux w.stages).length :=
    List.length_map _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hMapLen]; exact hr),
      Option.getD_some, List.getElem_map]
  have hMem : (roundCapsAux w.stages)[r] ∈ roundCapsAux w.stages := List.getElem_mem hr
  have hLe32 : (roundCapsAux w.stages)[r] ≤ 32 := of_decide_eq_true (List.all_eq_true.mp hCaps _ hMem)
  show (roundCapsAux w.stages)[r] * 2 ^ 265 ≤ 1 * 2 ^ 270
  have hPow : 32 * 2 ^ 265 = 1 * 2 ^ 270 := by decide +kernel
  rw [← hPow]
  exact Nat.mul_le_mul_right _ hLe32

#export_eqns RateHalfSchedWitness.roundBounds rhRoundsOf

#verify_constructive
  Qsag.RateHalfCertCore.antipodalDom_pair
  Qsag.RateHalfCertCore.rhField_quad_mass
  Qsag.RateHalfCertCore.whirDistinctPosition_all_good_mass
  Qsag.RateHalfCertCore.whirDistinctPosition_reaches_second_leaf
  Qsag.RateHalfCertCore.tooth_400bit_seed_collapses_whirDistinctPosition
  Qsag.RateHalfCertCore.oodCollidesN_mass
  Qsag.RateHalfCertCore.schedMatchesWitness_numRounds
  Qsag.RateHalfCertCore.schedMatchesWitness_verify_eq
  Qsag.RateHalfCertCore.whir_succinct_closed_qrom_soundness_of_bounds
  Qsag.RateHalfCertCore.rh_sumList_dfmRoundScale_le
  Qsag.RateHalfCertCore.roundBounds_le_invPow2_265

end Qsag.RateHalfCertCore
end
