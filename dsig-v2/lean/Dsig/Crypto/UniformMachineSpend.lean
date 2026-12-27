-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformShippedBridge

/-!
# The three-word opening of the recursive spend

`Spending::prove_machine` fixes Common128, Chain and canopy paths. At 21 bits
the resolver tries two layouts. The second fits the spend. The Rust tests
`machine_spend_uses_the_three_word_bridge_row` and
`shipped_plan_maps_and_checks_match_lean_bridge` pin the choice and exercise
both candidates. The kernel checks the table, dimensions and pad budget here.
-/

namespace Dsig.Crypto.UniformMachineSpend

set_option autoImplicit false

open Dsig.BinField Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.ConcreteSecurity.BinPcsPlan (Row commonHidingChainRows padBits)
open Dsig.Crypto.UniformZkWholeProofHvzk (ExtWidth PublicStatement shippedHidingRows)
open Dsig.Crypto.UniformZkWholeProofHvzk.PadRows (f0 rows width)
open Dsig.Crypto.UniformZkWholeProofHvzk.BankRow (rowBits rowTable)
open Dsig.Crypto.UniformZkWholeProofHvzk.BankRow.AtWidth
open Dsig.Crypto.UniformZkWholeProofHvzk.Batch (InputsAt tableBitsAt clear stateAt)
open Dsig.Crypto.UniformShippedBridge (Table)
open Dsig.Crypto.UniformShippedBridge.AtWidth

def firstCandidate : Row := ⟨21, .common128, 5, [5, 2], 8, 20, 194177, 1990, 71671, 45⟩
def machineSpend : Row := ⟨21, .common128, 5, [6, 2], 7, 20, 197889, 18917, 496086, 45⟩

/-- Each distinct query removes one pad word. Full binary rank costs another
192 bits. The subtraction is a dimension calculation, not a Merkle claim. -/
def spareBits (r : Row) (opened : Nat) : Nat := 64 * (2 ^ width r - opened) - ExtWidth.three.bits

def familyRank (r : Row) : Nat :=
  ExtWidth.three.bits + ExtWidth.three.words * 4 * f0 r - ExtWidth.three.words

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pool5_machine_spend_rows_verified :
    commonHidingChainRows.filter (fun r => r.bitVars == 21) = [firstCandidate, machineSpend] ∧
    firstCandidate ∈ shippedHidingRows ∧ machineSpend ∈ shippedHidingRows ∧
    shippedBridgeShapeOk .three firstCandidate = true ∧
    shippedBridgeShapeOk .three machineSpend = true ∧
    familyRank firstCandidate = 249 ∧ familyRank machineSpend = 261 ∧
    spareBits firstCandidate firstCandidate.queries = 1024 ∧
    spareBits machineSpend machineSpend.queries = 1024 ∧
    -- 149 coprocessor masks and two messages per variable. The first
    -- 64 words of each row are pads and the last 16 rows are uniform.
    (149 + 2 * machineSpend.bitVars) * ExtWidth.three.words = 573 ∧
    (573 + (2 ^ rowBits machineSpend - 2 ^ width machineSpend) - 1) /
      (2 ^ rowBits machineSpend - 2 ^ width machineSpend) = 2 ∧
    2 ≤ rows machineSpend - 16 := by
  decide +kernel

/-- The opening uses the distinct queries, the pad block the scheduled count.
In particular this covers repeated canopy draws without assuming 45 distinct indices. -/
theorem machine_spend_distinct_budget (opened : Nat) (h : opened ≤ machineSpend.queries) :
    opened ≤ 2 ^ width machineSpend ∧ 1024 ≤ spareBits machineSpend opened := by
  change opened ≤ 45 at h
  change opened ≤ 64 ∧ 1024 ≤ 64 * (64 - opened) - 192
  omega

example : 1024 ≤ spareBits machineSpend 44 :=
  (machine_spend_distinct_budget 44 (by decide)).2

example : ExtWidth.three.E = K192 ∧ ExtWidth.three.bits = 192 ∧
    ExtWidth.three.words * 2 = 6 ∧ 64 * (2 ^ width machineSpend - machineSpend.queries) = 1216 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- On the same layout, two free pad words cannot supply three limbs. -/
theorem two_words_refused :
    shippedBridgeShapeOk .three { machineSpend with queries := 62 } = false ∧
    shippedBridgeShapeOk .three { machineSpend with queries := 61 } = true ∧
    shippedBridgeShapeOk .five { machineSpend with queries := 61 } = false := by
  decide +kernel

private def atPoint (r : K192) : InputsAt .three :=
  ⟨machineSpend, [], zero, Vector.replicate 21 r⟩

private def unitPad (y : Nat) : GF2_64 := if y = 0 then 1 else 0

/-- All three degeneracies at the selected row with actual three-limb points.
The high-coordinate example uses a nonzero, pad-supported input. -/
theorem machine_spend_bad_points :
    rowFold (atPoint one) (rowTable 0 unitPad) 0 = zero ∧
    (∀ p, padEval (atPoint zero) p = bitVal ((p 0).val.testBit 0)) ∧
    topRowFactor (tier := .three) ((atPoint zero).point.toList.drop (6 + rowBits machineSpend + 4)) = zero := by
  refine ⟨tooth_hiNe_needed_for_pad_row_rank (atPoint one) 0 0 unitPad ?_ (by decide)
    (by decide) (by decide +kernel), ?_, ?_⟩
  · intro y hy
    change 64 ≤ y at hy
    simp [unitPad, show y ≠ 0 by omega]
  · intro p
    exact tooth_boolean_zero_low_point_collapses_padEval (atPoint zero) p (by decide +kernel)
  · exact tooth_topNe_needed_topRowFactor_zero (tier := .three) _ (by decide +kernel)

/-- A positive instance of the all-rounds implication, including the bounded
weight condition on both bank rows and all sixteen uniform rows. -/
example : ∀ i, i < 42 → clear (atPoint one) OpeningMask.zero i = zero := by
  apply bankRow_all_rounds_zero (atPoint one) 2 4 OpeningMask.zero (by decide) (by decide)
  · intros; rfl
  · intros; rfl
  · exact fun u _ => rowFold_zero _ u
  · intro r hr
    have h : r = (one : K192) := by
      have hm := List.mem_of_mem_drop hr
      change r ∈ List.replicate 21 (one : K192) at hm
      simpa using hm
    rw [h]
    exact fun eq => LawfulIntegralDomain.zero_ne_one eq.symm
  · have hz : tableBitsAt .three machineSpend OpeningMask.zero = fun _ => zero := by
      funext i
      unfold tableBitsAt OpeningShipped.flat OpeningMask.zero
      rw [show (0 : GF2_64).val = 0 from rfl, Nat.zero_testBit]
      rfl
    change Twist.mle (tableBitsAt .three machineSpend OpeningMask.zero) _ = _
    rw [hz]
    exact mle_const zero _

/-! ### A fully specified retry

The context hypotheses alone must be satisfiable, including the verifier
equations for every possible table. This example has a repeated draw, two
different data tables and a degenerate zero point. It tests the reject branch.
The accepting draws with real weights and ranks are exercised in Rust.
-/

private def sampleData (w : Bool) : Table :=
  fun k => if k = (2, 64) ∧ w then 1 else 0

private def sampleProof (x : Table) : Dsig.Spine.BinPcsVerify.ProofAt K192 where
  lanes := [(List.range 64).map (shippedLaneEval (tier := .three) 6 9 (atPoint zero).point.toList x)]
  sumcheck := []
  terms := []
  roots := []
  final := []
  openings := []
  nonce := 0
  canopies := []

private theorem zeroRound (x : Table) (r : Fin (4 * f0 (atPoint zero).plan)) :
    roundElemOf (tier := .three) (f0 (atPoint zero).plan) (rowBits (atPoint zero).plan)
      (fun _ _ => zero) x r = zero := by
  rw [roundElemOf_eq_zero_iff]
  intro l
  unfold shippedRounds
  rw [ZkSumcheckChar2.psum_congr _ _ (fun _ => (0 : GF2_64)), PadsInterpolation.psum_zero']
  intro i _
  have hc (k : Nat) : coeff (zero : K192).val k = (0 : GF2_64) :=
    Dsig.Spine.coeff_replicate_zero k 3
  rw [hc]
  grind

private theorem zeroClaim (x : Table) (c : K192) :
    Dsig.Spine.BinPcsVerify.claimGo (sampleProof x) 8 0 c
      (List.replicate 6 (zero, zero)) = zero := by
  simp [List.replicate_succ, Dsig.Spine.BinPcsVerify.claimGo, sampleProof, Dsig.Spine.affNext,
      Dsig.Spine.BinPcsVerify.qOf, Dsig.Spine.BinPcsVerify.eOf, UniPoly.eval,
      UniPoly.evalCoeffs, zero_mul, mul_zero, add_zero]

private def retry : ShippedZku1Context .three Unit Unit Unit Bool Unit Unit where
  B := atPoint zero
  opened := 44
  B_rows := 2
  jBits := 4
  totalSyz := 0
  padNullDim := 0
  idx := id
  c0 := fun _ _ => 0
  c1 := fun _ _ => 0
  roundW := fun _ _ => zero
  W := OpeningMask.quiet
  pfOf := sampleProof
  η := zero
  α := zero
  rsFold := List.replicate 6 (zero, zero)
  ν := fun _ _ => 0
  laterStages := fun _ _ => ()
  placeBank := fun _ _ => OpeningMask.zero
  placeBank_add := fun _ _ _ _ => OpeningMask.add_zero_zero.symm
  placeBank_off_unif := fun _ _ _ _ => rfl
  placeBank_only_bank := fun _ _ _ _ _ => rfl
  dataOfWitness := sampleData
  data_off_unif := by
    intro w k hk
    unfold sampleData
    split
    · rename_i h
      rw [h.1] at hk
      contradiction
    · rfl
  data_only_dataRows := by
    intro w u y h
    change u < 2 ∨ 48 ≤ u at h
    simp [sampleData, show u ≠ 2 by omega]
  validWitness := fun _ _ => True
  runsOf := fun _ _ => []
  runs_swap := fun _ _ => rfl
  runs_apart := fun _ _ _ _ _ => True.intro
  copClaimSum := fun _ => zero
  copClaimSum_add := fun _ _ => (add_zero _).symm
  valid_cop_claim_matches_data := by
    intro _ w₀ w₁ _ _ _
    dsimp only [stateAt, List.take_zero]
    rw [Dsig.Spine.HonestRounds.honestSum_nil]
    exact (sumTo_eq_zero _ (fun _ _ => zero_mul _)).symm
  hW := OpeningMask.quiet_additive
  hWu := OpeningMask.vanishesOn_quiet _
  W_zero_of_batchEval_zero := by intros; rfl
  hbit := rfl
  hD := by decide
  hf0 := by decide
  hj := by decide
  hw := by decide
  hB := by decide
  hq := by decide
  hfsn := by decide
  hidx := fun _ h => Nat.lt_trans h (by decide)
  hdist := fun _ _ _ _ h => h
  wDisjUnif := fun _ _ _ => rfl
  tf := 8
  htf := by decide
  hrs := rfl
  hpfLanes := by
    intro x u hu
    simp only [Dsig.Spine.BinPcsVerify.laneEvalsOf, sampleProof, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.getElem?_map, List.getElem?_range hu, Option.map_some]
    <;> rfl
  hpfSum := by
    intro x t ht
    rw [zeroRound, zeroRound]
    simp [sampleProof]
  hpfTerms := by
    intro x t ht
    rw [zeroRound, zeroRound]
    simp [sampleProof]
  hstageEnd := fun x _ _ => zeroClaim x _
  syzFam := ⟨fun _ _ _ => 0, fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩
  hνSupp := fun _ _ _ => rfl
  hνKer := fun _ _ _ => OpeningPads.mlRead_zero _ _

/-- Two different valid witnesses at a common public statement, with the
entire context supplied. Even the reject branch uses the five-check predicate. -/
example : retry.dataOfWitness false ≠ retry.dataOfWitness true ∧
    ¬ retry.runtimeChecksOk ∧
    ∃ f : ShippedZku1Tape .three 64 16 6 → ShippedZku1Tape .three 64 16 6,
      Function.Injective f ∧ Function.Surjective f ∧
      ∀ t, retry.proverOut () false true t = retry.proverOut () true false (f t) := by
  obtain ⟨f, _, _, _, hi, hs, he, _⟩ :=
    retry.shipped_zku1_triangular_bijection ⟨(), ()⟩ () false true True.intro True.intro
  refine ⟨fun h => ?_, fun h => ?_, f, hi, hs, he⟩
  · exact LawfulIntegralDomain.zero_ne_one (R := GF2_64) (congrFun h (2, 64))
  · exact h.2.2.2.2 zero (by decide +kernel) rfl

/-- The legacy codec would enumerate every function on Nat. Its diagonal
differs from entry i at coprocessor slot i. Both widths therefore need the
finite restriction of the triangular bijection for a distribution argument. -/
theorem unbounded_tape_has_no_finite_codec (tier : ExtWidth) (n j s size : Nat) :
    ¬ Nonempty (ShippedTapeCodec tier n j s size) := by
  rintro ⟨c⟩
  let t : ShippedZku1Tape tier n j s :=
    { copBank := fun i => if h : i < size then
        if (c.decode ⟨i, h⟩).copBank i = zero then one else zero
      else zero
      batchBank := fun _ => zero
      pcsTape := ⟨OpeningMask.zero, OpeningMask.zero,
        OpeningMask.supp_zero _, OpeningMask.supp_zero _⟩ }
  let k := c.encode t
  have he := congrArg (fun u => u.copBank k.val) (c.decode_encode t)
  change (c.decode k).copBank k.val =
    (if h : k.val < size then
      if (c.decode ⟨k.val, h⟩).copBank k.val = zero then one else zero
     else zero) at he
  rw [dif_pos k.isLt, Fin.eta] at he
  split at he
  · rename_i hz
    exact LawfulIntegralDomain.zero_ne_one (hz.symm.trans he)
  · rename_i hn
    exact hn he

example : ¬ Nonempty (ShippedTapeCodec .three 64 16 6 100) :=
  unbounded_tape_has_no_finite_codec .three 64 16 6 100

end Dsig.Crypto.UniformMachineSpend

#assert_std_axioms
  Dsig.Crypto.UniformMachineSpend.pool5_machine_spend_rows_verified
  Dsig.Crypto.UniformMachineSpend.machine_spend_distinct_budget
  Dsig.Crypto.UniformMachineSpend.two_words_refused
  Dsig.Crypto.UniformMachineSpend.machine_spend_bad_points
  Dsig.Crypto.UniformMachineSpend.unbounded_tape_has_no_finite_codec
