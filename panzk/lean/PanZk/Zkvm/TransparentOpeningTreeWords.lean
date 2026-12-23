-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningDigestBytes

/-!
# The index of a node and the address words of a block

The steps of a query compute the indices of the place's nodes from its bits, `idx_m = Σ_l b_(m+l) X^l` (`chainVals`), and check each
block's address value against `c + k idx`. Here:

* `chain_val`, `idx_at`: the index at level `m` is the element `W / 2^m` of `GF(2^64)`, `W` the place, its bits the given ones;
* `leaf_addr_word`: a leaf's address word, read alone with `F.base (s 2^56) + idx`, is `s << 56 | idx` (the verifier's `leafAddr`);
* `node_addr_words`: a node's three address words, read as one value with `ofLimbs [s, l + 1, 0] + Z^2 idx`, are `s`, `l + 1`, `idx`.
-/

namespace PanZk.Zkvm.TransparentOpeningTreeWords

open PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentClosingSpec (bitc)
open PanZk.Zkvm.TransparentOpeningPoints PanZk.Zkvm.TransparentOpeningFoldSteps PanZk.Zkvm.TransparentOpeningMeaning
open PanZk.Zkvm.TransparentOpeningFinalTrue (geo_chain xPow_zero)
open PanZk.Zkvm.TransparentOpeningQueryTrue (bitsNat_range)
open PanZk.Zkvm.TransparentOpeningDigestBytes (extAt_val192)
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (xPow)
open Dsig.Spine (bitsNat)

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## The sum of powers of `X` at the set bits of a number -/

theorem twBits_xPow_bit : ∀ (n c k N : Nat), c + n ≤ 64 → ∀ j,
    (twBits ((List.range n).map fun l => xPow (c + l)) k N).val.testBit j = (decide (c ≤ j) && decide (j < c + n) && N.testBit (k + (j - c)))
  | 0, c, k, N, _, j => by
    show (0 : Nat).testBit j = _
    simp only [Nat.zero_testBit]
    by_cases h : c ≤ j <;> simp [h] <;> omega
  | n + 1, c, k, N, hc, j => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : ((fun l => xPow (c + l)) ∘ Nat.succ) = fun l => xPow (c + 1 + l) := funext fun l => by
      show xPow (c + (l + 1)) = _; rw [show c + (l + 1) = c + 1 + l by omega]
    rw [e, twBits, GF2_64.add_val, Nat.testBit_xor, twBits_xPow_bit n (c + 1) (k + 1) N (by omega) j, Nat.add_zero]
    have hx : (xPow c).val = 2 ^ c := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hite : (if N.testBit k then xPow c else CommRingOps.zero).val.testBit j = (N.testBit k && decide (c = j)) := by
      by_cases hb : N.testBit k
      · simp only [hb, ite_true, hx, Nat.testBit_two_pow, Bool.true_and]
      · simp only [hb, Bool.false_eq_true, ite_false, Bool.false_and]
        exact Nat.zero_testBit j
    rw [hite]
    by_cases hj : j = c
    · subst hj
      simp [show ¬ (j + 1 ≤ j) by omega]
    · by_cases hlt : j < c
      · have h1 : decide (c = j) = false := by simp; omega
        have h2 : decide (c ≤ j) = false := by simp; omega
        have h3 : decide (c + 1 ≤ j) = false := by simp; omega
        rw [h1, h2, h3]; simp
      · have h1 : decide (c = j) = false := by simp; omega
        have h2 : decide (c ≤ j) = true := by simp; omega
        have h3 : decide (c + 1 ≤ j) = true := by simp; omega
        have h4 : decide (j < c + 1 + n) = decide (j < c + (n + 1)) := by congr 1; apply propext; omega
        rw [h1, h2, h3, h4, show k + 1 + (j - (c + 1)) = k + (j - c) by omega]
        simp

/-- **The sum of `X^l` at the set bits of `N` is `N` as an element of `GF(2^64)`.** -/
theorem twBits_xPow (n N : Nat) (hn : n ≤ 64) :
    twBits ((List.range n).map xPow) 0 N = GF2_64.ofNat (N % 2 ^ n) := by
  apply GF2_64.ext
  apply Nat.eq_of_testBit_eq
  intro j
  have e : ((List.range n).map xPow) = (List.range n).map fun l => xPow (0 + l) := by simp
  rw [e, twBits_xPow_bit n 0 0 N (by omega) j]
  show _ = (N % 2 ^ n % 2 ^ 64).testBit j
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos n)) (Nat.pow_le_pow_right (by decide) hn)),
    Nat.testBit_mod_two_pow]
  simp

/-! ## The index of a node -/

/-- **The index a chain of bits starts with is the number the bits are of.** -/
theorem chain_val [BaseEmb F] (bs : List Bool) (h : bs.length < 64) :
    (chainVals (F.base 2) (bs.map bitc)).getD 0 0 = ofLimb0 (GF2_64.ofNat (bitsNat bs)) := by
  have hg := geo_chain (F := F) bs 0 ((List.range bs.length).map xPow) (by simp) (by omega) fun l hl => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some, Option.getD_some, Nat.zero_add]
  rw [xPow_zero, BaseEmb.one, twBits_xPow _ _ (by omega), Nat.mod_eq_of_lt (Dsig.Spine.bitsNat_lt bs)] at hg
  rw [← hg]
  grind

theorem chainVals_tail (xc b : F.E) (rest : List F.E) : (chainVals xc (b :: rest)).tail = chainVals xc rest := by
  cases rest with
  | nil => rfl
  | cons b' bs => rfl

theorem chainVals_getD_drop (xc : F.E) : ∀ (l : List F.E) (m : Nat), (chainVals xc l).getD m 0 = (chainVals xc (l.drop m)).getD 0 0
  | [], m => by cases m <;> rfl
  | _ :: _, 0 => rfl
  | b :: rest, m + 1 => by
    rw [List.drop_succ_cons, ← chainVals_getD_drop xc rest m, ← chainVals_tail xc b rest]
    cases h : chainVals xc (b :: rest) with
    | nil => simp
    | cons x xs => simp [List.getD_eq_getElem?_getD]

/-- **The index of the place's node at level `m`** is `W / 2^m`, the place `W`'s bits being the given ones. -/
theorem idx_at [BaseEmb F] (pb W m : Nat) (hpb : pb < 64) (hW : W < 2 ^ pb) (hm : m ≤ pb) :
    (chainVals (F.base 2) (((List.range pb).map W.testBit).map bitc)).getD m 0 = (ofLimb0 (GF2_64.ofNat (W / 2 ^ m)) : F.E) := by
  have hd : ((List.range pb).map W.testBit).drop m = (List.range (pb - m)).map fun i => W.testBit (m + i) := by
    apply List.ext_getElem
    · simp
    intro i h1 h2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [chainVals_getD_drop, ← List.map_drop, hd, chain_val _ (by simp; omega), bitsNat_range]
  congr 2
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), ← Nat.pow_add, Nat.sub_add_cancel hm]
  exact hW

/-! ## Address words

The instances are those of every challenge field at `bin192`. -/

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance : Neg bin192.E := ChallengeField.instNegE bin192
local instance : Sub bin192.E := ChallengeField.instSubE bin192
local instance : NatCast bin192.E := ChallengeField.instNatCastE bin192
local instance : IntCast bin192.E := ChallengeField.instIntCastE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n
local instance : SMul Nat bin192.E := ChallengeField.instNSMulE bin192
local instance : SMul Int bin192.E := ChallengeField.instZSMulE bin192
local instance : HPow bin192.E Nat bin192.E := ChallengeField.instNPowE bin192
local instance : Lean.Grind.Semiring bin192.E := ChallengeField.instGrindSemiringE bin192
local instance : Lean.Grind.CommSemiring bin192.E := ChallengeField.instGrindCommSemiringE bin192
local instance : Lean.Grind.Ring bin192.E := ChallengeField.instGrindRingE bin192
local instance : Lean.Grind.CommRing bin192.E := ChallengeField.instGrindCommRingE bin192
local instance : Lean.Grind.IsCharP bin192.E 2 := ChallengeField.instIsCharPE bin192

theorem base_one192 : (bin192.base 1 : bin192.E) = 1 := by decide

theorem ofLimb0_limb0 (c : G) : ((ofLimb0 c : bin192.E).1.getD 0 CommRingOps.zero) = c := rfl

theorem ofNat_val_lt (n : Nat) (h : n < 2 ^ 64) : (GF2_64.ofNat n).val = n := Nat.mod_eq_of_lt h

theorem xor_shift_or (s idx : Nat) (hidx : idx < 2 ^ 56) : (s * 2 ^ 56) ^^^ idx = (s <<< 56) ||| idx := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  by_cases hj : 56 ≤ j
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) hj))]
    simp
  · simp [show ¬ 56 ≤ j from hj]

/-- **A leaf's address word**, read alone, is the verifier's `(tree << 56) | index` when its value is `F.base (s 2^56) + idx`. -/
theorem leaf_addr_word (S : Streams) (st o s idx : Nat) (hs : s < 256) (hidx : idx < 2 ^ 56)
    (h : (extAt (F := bin192) S st o) = bin192.base (s * 2 ^ 56) + bin192.base 1 * (ofLimb0 (GF2_64.ofNat idx) : bin192.E)) :
    (S st o).toNat = ((s % 256) <<< 56) ||| idx := by
  have h0 := extAt_val192 S st o 0 (by decide)
  rw [h, base_one192, Nat.add_zero] at h0
  have hb : (bin192.base (s * 2 ^ 56) : bin192.E) = ofLimb0 (GF2_64.ofNat (s * 2 ^ 56)) := by
    rw [← base_val]; rw [ofNat_val_lt _ (by omega)]
  rw [hb, show (1 : bin192.E) * (ofLimb0 (GF2_64.ofNat idx) : bin192.E) = ofLimb0 (GF2_64.ofNat idx) by grind, ← emb_add, ofLimb0_limb0,
    GF2_64.add_val, ofNat_val_lt _ (by omega), ofNat_val_lt _ (by omega)] at h0
  rw [← h0, Nat.mod_eq_of_lt hs, xor_shift_or s idx hidx]

/-- **A node's address words**, read as one value `ofLimbs [s, l + 1, 0] + Z^2 idx`, are its tree, level and index. -/
theorem node_addr_words (S : Streams) (st o s lv idx : Nat) (hs : s < 2 ^ 64) (hl : lv < 2 ^ 64) (hidx : idx < 2 ^ 64)
    (h : (extAt (F := bin192) S st o) = bin192.ofLimbs [s, lv, 0] + bin192.limb 2 1 * (ofLimb0 (GF2_64.ofNat idx) : bin192.E)) :
    (S st o).toNat = s ∧ (S st (o + 1)).toNat = lv ∧ (S st (o + 2)).toNat = idx := by
  have hz : (bin192.limb 2 1 * (ofLimb0 (GF2_64.ofNat idx) : bin192.E) : bin192.E) =
      (K192.mk3 CommRingOps.zero CommRingOps.zero (GF2_64.ofNat idx) : bin192.E) := by
    apply K.ext
    show (CommRingOps.mul (bin192.limb 2 1) (ofLimb0 (GF2_64.ofNat idx))).1 = _
    rw [LawfulCommRing.mul_comm, ofLimb0_mul_left192]
    show [CommRingOps.mul (GF2_64.ofNat idx) (GF2_64.ofNat 0), CommRingOps.mul (GF2_64.ofNat idx) (GF2_64.ofNat 0),
      CommRingOps.mul (GF2_64.ofNat idx) (GF2_64.ofNat 1)] = _
    rw [show GF2_64.ofNat 0 = CommRingOps.zero from rfl, show GF2_64.ofNat 1 = CommRingOps.one from rfl, LawfulCommRing.mul_zero,
      LawfulCommRing.mul_one]
    rfl
  rw [hz] at h
  have v : ∀ l, l < 3 → (S st (o + l)).toNat = ((bin192.ofLimbs [s, lv, 0] + (K192.mk3 CommRingOps.zero CommRingOps.zero (GF2_64.ofNat idx) : bin192.E)).1.getD l
      CommRingOps.zero).val := fun l hl => by
    rw [← extAt_val192 S st o l hl, h]
  refine ⟨?_, ?_, ?_⟩
  · have := v 0 (by decide)
    rw [Nat.add_zero] at this
    rw [this]
    show (CommRingOps.add (GF2_64.ofNat s) CommRingOps.zero).val = s
    rw [LawfulCommRing.add_zero, ofNat_val_lt _ hs]
  · rw [v 1 (by decide)]
    show (CommRingOps.add (GF2_64.ofNat lv) CommRingOps.zero).val = lv
    rw [LawfulCommRing.add_zero, ofNat_val_lt _ hl]
  · rw [v 2 (by decide)]
    show (CommRingOps.add (GF2_64.ofNat 0) (GF2_64.ofNat idx)).val = idx
    rw [show GF2_64.ofNat 0 = CommRingOps.zero from rfl, LawfulCommRing.zero_add, ofNat_val_lt _ hidx]

#assert_std_axioms twBits_xPow chain_val chainVals_getD_drop idx_at leaf_addr_word node_addr_words

end PanZk.Zkvm.TransparentOpeningTreeWords
