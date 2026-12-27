-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformCoinProgram
import Dsig.Crypto.UniformShippedBridge

/-!
# The emitted hidden-batch decision is the shipped bridge's predicate

Only pivot counting and the construction of its matrices are external to the
program. In particular, the high-coordinate exclusion is independent of the
binary rank. The Rust prover feeds both checks the original table-order point.
-/

namespace Dsig.Crypto.UniformCoinChecks

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Crypto.UniformShippedBridge
open Dsig.Crypto.UniformZkWholeProofHvzk (shippedHidingRows ExtWidth)
open Dsig.Crypto.UniformZkWholeProofHvzk.PadRows (width rows f0)
open Dsig.Crypto.UniformZkWholeProofHvzk.BankRow (rowBits)
open Dsig.Crypto.UniformZkWholeProofHvzk.BankRow.AtWidth (padRowMatrix)

local instance : Lean.Grind.Field GF2 := PadsInterpolation.fieldOfLawfulField GF2

variable {tier : ExtWidth} {KW Shape PubIo Witness Coins LaterOut : Type}

/-- Read the three pivot counts before any comparison. -/
noncomputable def draw (ctx : AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut) :
    Draw tier.E where
  words := tier.words
  first := f0 ctx.B.plan
  width := width ctx.B.plan
  rowBits := rowBits ctx.B.plan
  jBits := ctx.jBits
  point := ctx.B.point.toList
  pencil := (RowRank.eliminate (tier.words * (1 + 1)) (2 ^ ctx.jBits * 1)
    (RowRank.pencilMat (2 ^ ctx.jBits) 1
      (fun v => ctx.c0 (rows ctx.B.plan - 2 ^ ctx.jBits + v))
      (fun v => ctx.c1 (rows ctx.B.plan - 2 ^ ctx.jBits + v)))).2.length
  family := (RowRank.eliminate (tier.bits + tier.words * 4 * f0 ctx.B.plan - tier.words) ctx.totalSyz
    (AtWidth.gpMatrix (f0 ctx.B.plan) (rowBits ctx.B.plan) ctx.B.point.toList ctx.roundW ctx.hf0 ctx.syzFam)).2.length
  pad := (RowRank.eliminate tier.bits ctx.padNullDim (padRowMatrix ctx.B ctx.ν)).2.length

/-- Both directions, including retrying draws. -/
theorem emitted_iff_runtimeChecksOk
    (ctx : AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut) :
    accepts (draw ctx) zero one = true ↔ ctx.runtimeChecksOk :=
  by
    rw [accepts_iff]
    unfold AtWidth.ShippedZku1Context.runtimeChecksOk
    simp only [draw, show tier.words * 64 = tier.bits from Nat.mul_comm _ _]

/-! Concrete program inputs. These witness the decision at the rank interface,
not the existence of an opening with prescribed matrices. -/

private def full (row : Dsig.ConcreteSecurity.BinPcsPlan.Row) : Draw Nat :=
  let f := row.folds.headD 0
  ⟨5, f, Dsig.ConcreteSecurity.BinPcsPlan.padBits row.queries, row.bitVars - 6 - f,
    4, List.replicate row.bitVars 2, 10, 320 + 20 * f - 5, 320⟩

example : shippedHidingRows.all (fun r => accepts (full r) 0 1) = true := by decide +kernel

-- A square pad matrix can have just 319 pivots. Each other test also
-- rejects on its own, even when all the remaining inputs would pass.
private def micro := full row_for_slab_128_18_c

example : accepts micro 0 1 = true ∧
    accepts { micro with pencil := 9 } 0 1 = false ∧
    accepts { micro with family := 414 } 0 1 = false ∧
    accepts { micro with point := micro.point.set 12 1 } 0 1 = false ∧
    accepts { micro with pad := 319 } 0 1 = false ∧
    accepts { micro with point := micro.point.set 17 0 } 0 1 = false := by decide +kernel

example : accepts (α := Nat) ⟨3, 6, 6, 9, 4, List.replicate 21 2, 6, 261, 192⟩ 0 1 = true :=
  by decide +kernel

/-! A complete instance of the bridge on a refused draw. The batch has no
claims, one valid witness, zero fold coins, and a zero top selector on the
shipped 18/c row. Its lanes still have to agree for *every* input table. -/

section Retry
open Dsig.Piop.Twist LawfulCommRing Dsig.Spine.BinPcsVerify
open Dsig.Crypto.UniformZkWholeProofHvzk.Batch (stateAt)

private def batch : BatchInputs :=
  ⟨row_for_slab_128_18_c, [], zero, Vector.replicate _ zero⟩

private def messages (x : Table) : Proof :=
  ⟨[(List.range 64).map (shippedLaneEval 5 7 batch.point.toList x)], [], [], [], [], [], 0, []⟩

private theorem blankRound (f rb : Nat) (x : Table) (r : Fin (4 * f)) :
    AtWidth.roundElemOf (tier := .five) f rb (fun _ _ => zero) x r = zero := by
  apply (AtWidth.roundElemOf_eq_zero_iff ..).mpr
  intro l
  apply CosetZkBaseFold.psum_zero_of
  intro i _
  change coeff (zero : ExtWidth.five.E).val ((ExtWidth.five.words * r.val + l.val) % ExtWidth.five.words) * codeWord f rb x i = 0
  have h (k : Fin ExtWidth.five.words) : coeff (zero : ExtWidth.five.E).val k.val = 0 := by decide +revert
  rw [h ⟨_, Nat.mod_lt _ (by decide : 0 < ExtWidth.five.words)⟩]
  grind

private theorem blankEnd (x : Table) (n i : Nat) (v : BinExt320) :
    claimGo (messages x) 5 i v (List.replicate (n+1) (zero, zero)) = zero := by
  have step (j : Nat) (c : BinExt320) :
      Dsig.Spine.affNext (decide (j < 5)) (qOf c (zero, zero)) (eOf (zero, zero)) zero zero = zero := by
    simp [Dsig.Spine.affNext, qOf, eOf, UniPoly.eval, UniPoly.evalCoeffs, mul_zero, zero_mul, add_zero]
  induction n generalizing i v with
  | zero => simp [claimGo, messages, step]
  | succ n ih =>
    rw [List.replicate_succ, claimGo]
    apply ih

private def refused : ShippedZku1Context Unit Unit Unit Unit Unit Unit where
  B := batch
  B_rows := 1
  jBits := 4
  totalSyz := 0
  padNullDim := 0
  idx := id
  c0 := fun _ _ => 0
  c1 := fun _ _ => 0
  roundW := fun _ _ => zero
  W := fun _ => OpeningMask.zero
  pfOf := messages
  η := zero
  α := zero
  rsFold := List.replicate 5 (zero, zero)
  ν := fun _ _ => 0
  laterStages := fun _ _ => ()
  placeBank := fun _ _ => OpeningMask.zero
  placeBank_add := fun _ _ _ _ => OpeningMask.add_zero_zero.symm
  placeBank_off_unif := fun _ _ _ _ => rfl
  placeBank_only_bank := fun _ _ _ _ _ => rfl
  dataOfWitness := fun _ => OpeningMask.zero
  data_off_unif := fun _ _ _ => rfl
  data_only_dataRows := fun _ _ _ _ => rfl
  validWitness := fun _ _ => True
  runsOf := fun _ _ => []
  runs_swap := fun _ _ => rfl
  runs_apart := fun _ _ _ _ _ => True.intro
  copClaimSum := fun _ => zero
  copClaimSum_add := fun _ _ => (zero_add _).symm
  valid_cop_claim_matches_data := by
    intro _ _ _ _ _ _
    dsimp only
    symm
    unfold stateAt
    rw [List.take_zero, Dsig.Spine.HonestRounds.honestSum_nil]
    exact sumTo_eq_zero _ fun _ _ => zero_mul _
  hW := fun _ _ => OpeningMask.add_zero_zero.symm
  hWu := fun _ _ => rfl
  W_zero_of_batchEval_zero := fun _ _ _ _ _ _ _ _ => rfl
  hbit := by decide
  hD := by decide
  hf0 := by decide
  hj := by decide
  hw := by decide
  hB := by decide
  hq := by decide
  hfsn := by decide
  hidx := fun _ hi => Nat.lt_trans hi (by decide)
  hdist := fun _ _ _ _ h => h
  wDisjUnif := fun _ _ _ => rfl
  tf := 5
  htf := by decide
  hrs := by decide
  hpfLanes := by
    intro x u hu
    change ((List.range 64).map _).getD u zero = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
    rfl
  hpfSum := by intro x t ht; rw [blankRound, blankRound]; rfl
  hpfTerms := by intro x t ht; rw [blankRound, blankRound]; rfl
  hstageEnd := fun x _ _ => blankEnd x 4 0 _
  syzFam := ⟨fun _ _ _ => 0, fun _ h => by omega, fun _ h => by omega⟩
  hνSupp := fun _ _ _ => rfl
  hνKer := fun _ _ _ => OpeningPads.mlRead_zero _ _

example : accepts (draw refused) zero one = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := (emitted_iff_runtimeChecksOk refused).mp ok
  exact h.2.2.2.2 zero (by exact List.mem_cons_self) rfl

end Retry

end Dsig.Crypto.UniformCoinChecks

#assert_std_axioms
  Dsig.Crypto.UniformCoinChecks.accepts_iff
  Dsig.Crypto.UniformCoinChecks.emitted_iff_runtimeChecksOk
