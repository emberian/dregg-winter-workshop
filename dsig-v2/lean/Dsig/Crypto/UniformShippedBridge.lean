-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformBankRow
import Dsig.Crypto.UniformBatchCorrection
import Dsig.Crypto.HiddenRunView
import Dsig.Spine.BinPcsVerify

/-!
# `Dsig.Crypto.UniformShippedBridge` — Shipped `UniformPlan` (`ZKU1`) Privacy Bridge

Bridges the abstract `UniformWholeSystem` HVZK theorem (`Dsig.Crypto.UniformZkWholeProofHvzk`) to
the exact algebraic maps, layout, and runtime coin checks of the shipped hiding slab prover
(`ZkSlabProver::open_uniform_encoded` in `dsig-v2/crates/dsig-slab/src/zk.rs`,
`UniformPlan::open_hidden_batch_encoded` in `dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs`).

The proofs in `AtWidth` use the challenge field of the opening. The counts below
describe the five-word specialization. At three words the pencil needs 6 pivots,
the early view needs 192 + 12 * f0 - 3, and the binary pad matrix needs 192.

## What is proved

1. **Disjoint `UniformPlan` layout & row-by-row H1 (`dataRowPad`, `tableBlockFib`, `tablePadSolve`,
   `dataRowPad_padsReachFibers`, `tableBlockFib_stage_rowsReach`):**
   - `dataRowPad rows J s` marks the pad blocks `0 ≤ y < 2^s` of rows `u < rows - J`, strictly
     disjoint from `uniRow rows J` (`disjoint_dataRowPad_uniRow`), matching `UniformPlan::is_uniform`
     on every table row (`uniform_dataRowPad_eq_isUniform`).
   - `tablePadSolve` solves H1 row-by-row from `CosetPads.coset_pads_reach`, so two data differences
     that agree on a data row produce identical pad blocks on that row (`tablePadSolve_congr_row`).
   - H2 (`tableBlockFib_stage_rowsReach`) comes directly from `RowRank.eliminate` on
     `UniformPlan::pencil_flat` (`10 × 16` over `GF(2^64)`).

2. **Concrete `shippedLanes`, `shippedRounds`, `shippedLR`, `mle = 0` corollary, and H3 from
   `general_position` (`shippedLanes_eq_packedRow`, `mle_zero_of_shippedLanes_zero`,
   `claimGo_eq_last_c0`, `h3_of_general_position`):**
   - `shippedLanes` is the `320`-word `GF2_64`-linear map of `codeWord` (`flat rb x (tableIndex f0 rb c)`),
     proved equal to `Dsig.Spine.Batch.packedRow` of `shippedLaneEval` via `packedRow_eq_ring_row`.
   - `shippedLanes x = 0` implies all 64 lanes vanish, `BinPcsVerify.sigmaOf` vanishes, AND
     `Twist.mle (tableBits plan x) z = 0` (`mle_zero_of_shippedLanes_zero`), discharging `finalZero`
     of `BankRow.bankRow_all_rounds_zero` directly from `LR = 0`.
   - `claimGo_eq_last_c0` proves on the verifier's actual `BinPcsVerify.claimGo` that when
     `W x = 0`, `shippedLanes x = 0`, rounds `t < f0 - 1` vanish, and `c2_{f0-1} = e0_{f0-1} = e1_{f0-1} = 0`,
     the claim after `f0` fold rounds equals `c0_{f0-1}` (the 5 dropped limbs of `general_position`).
   - `h3_of_general_position` derives `KernelReachesEarlyKer` directly from `RowRank.eliminate` on
     the dropped syzygy family matrix (`320 + 20 * f0 - 5` pivots) and the stage-1 claim identity.

3. **H4 from `pad_row_rank` with zero lifted-table hypotheses (`h4_of_pad_row_rank`,
   `bankRow_shift_off_data`):**
   - Lifts a pad-null basis `ν` of `mlRead s` on each bank row `u < B_rows` using H2 + H3
     (`compensate_table`), establishing `PadKernelReachesCoupling` onto all `5 * B_rows` bank-row
     limbs from `RowRank.eliminate 320 (64 * d) (padRowMatrix B ν)` and `hiNe` alone, while keeping
     every shift strictly zero on all data-piece rows `B_rows ≤ v < rows - J`.

4. **Algebraic view and retry.** For two valid witnesses at fixed coins,
   `shipped_zku1_triangular_bijection` pairs the masks so `HiddenRun.views`, all claim-batch
   messages, opened base fibers, lanes, early rounds, the stage polynomial and any deterministic
   continuation of that polynomial agree. The public checks decide acceptance on both sides.
   The triangular form gives both corrections as a function of the same bank difference.
   The legacy `shipped_zku1_prhl_zero_dist` assumes a finite codec of an unrestricted tape.
   Such a codec cannot exist. Distribution arguments need the finite sampled slots instead.

5. **Unopened data rows.** `dataRow_padEval_ker_silent_lift` lifts a pad-null vector in
   `ker(padEval B)` without changing the opening or the folded data rows. This algebraic
   statement excludes the stage-0 Merkle root and siblings, adaptive Fiat-Shamir programming
   and verification of the Rust implementation itself.
-/

namespace Dsig.Crypto.UniformShippedBridge

set_option autoImplicit false

open Dsig.BinField Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Crypto.OpeningMask (Supp Off uniform VanishesOn PadsReachFibers RowsReachStage
  KernelReachesEarlyKer MaskedKer Reaches conv)
open Dsig.Crypto.OpeningPads (mlRead mlRead_add mlRead_zero mlRead_congr mlRead_pad_block
  blockPad blockFib blockFib_additive)
open Dsig.Crypto.CosetPads (Independent normKappa coset_pads_reach foldedBasis
  foldedBasis_independent codeBasis codeBasis_eq_foldedBasis gf64_independent basis_norm_ne_zero)
open Dsig.Crypto.OpeningShipped (flat tableIndex tableIndex_eq codeFib codeFib_eq codeFib_zero
  stage stage_additive uniRow pencil uniTable rowRead rowRead_uniTable_off rowRead_uniTable_on
  uniPoly vanishPoly vanishPoly_root mlRead_lin mlRead_poly poly_vanish mlRead_reaches_poly
  twiddleBasis lin_identity conv_apply inv_ne_zero' gf64_novel_coeffs_unique)
open Dsig.Crypto.CosetZkBaseFold (gf64StdBasis gf2_64_two_eq_zero psum_split)
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_congr psum_add psum_mul_left)
open Dsig.Crypto.UniformZkWholeProofHvzk (FLinear smul rsum rsum_congr linComb supp_linComb
  fLinear_linComb PadKernelReachesCoupling DisjointPadRow MaskTape PublicStatement
  shippedHidingRows coupling_solve coupling_rsum_nat)
open Dsig.Crypto.UniformZkWholeProofHvzk.PadRows (width rows f0 gamma)
open Dsig.Crypto.UniformZkWholeProofHvzk (ExtWidth)
open Dsig.Crypto.UniformZkWholeProofHvzk.Batch (weight clear sent stateAt tableBitsAt)
open Dsig.Crypto.UniformZkWholeProofHvzk.BankRow (rowBits rowTable scaledPad combinePad)
open Dsig.ConcreteSecurity.BinPcsPlan (Row padBits hidingRows0 microRows0)
open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare

local instance : Lean.Grind.Field GF2 := PadsInterpolation.fieldOfLawfulField GF2

abbrev Table := Nat × Nat → GF2_64

/-! ## 1. Disjoint `UniformPlan` layout, `tableBlockFib`, row-by-row H1, and H2 -/

/-- Pad blocks strictly on the non-uniform rows `0 ≤ u < rows - J`: words `0 ≤ y < 2^s`. -/
def dataRowPad (rows J s : Nat) : Nat × Nat → Bool :=
  fun k => decide (k.1 < rows - J ∧ k.2 < 2 ^ s)

/-- `dataRowPad` and `uniRow` are strictly disjoint (`UniformPlan::reserved_blocks`). -/
theorem disjoint_dataRowPad_uniRow (rows J s : Nat) :
    DisjointPadRow (dataRowPad rows J s) (uniRow rows J) := by
  intro k ⟨hp, hr⟩
  simp only [dataRowPad, uniRow, decide_eq_true_eq] at hp hr
  omega

/-- On table rows `k.1 < rows`, `uniform (dataRowPad rows J s) (uniRow rows J)` is exact
`UniformPlan::is_uniform`. -/
theorem uniform_dataRowPad_eq_isUniform {rows J s : Nat} {k : Nat × Nat}
    (hk : k.1 < rows) :
    uniform (dataRowPad rows J s) (uniRow rows J) k = decide (rows - J ≤ k.1 ∨ k.2 < 2 ^ s) := by
  unfold uniform dataRowPad uniRow
  by_cases h1 : rows - J ≤ k.1
  · have hlt : ¬ k.1 < rows - J := by omega
    simp [h1, hlt, hk]
  · have hlt : k.1 < rows - J := by omega
    by_cases h2 : k.2 < 2 ^ s <;> simp [h1, hlt, h2]

/-- `blockFib` restricted to the `rows` rows of the table (`0 ≤ u < rows`). -/
def tableBlockFib {F : Type} [Lean.Grind.Field F] (rows : Nat) (γ κ : Nat → F) (rb q : Nat)
    (X : Nat → F) (x : Nat × Nat → F) : Nat × Nat → F :=
  fun k => if k.1 < rows then blockFib (U := Nat) γ κ rb q X x k else 0

theorem tableBlockFib_fLinear {F : Type} [Lean.Grind.Field F] (rows : Nat) (γ κ : Nat → F)
    (rb q : Nat) (X : Nat → F) : FLinear (tableBlockFib rows γ κ rb q X) := by
  refine ⟨fun a b => ?_, fun c x => ?_⟩
  · funext k
    simp only [tableBlockFib, OpeningMask.add]
    split
    · have h := congrFun (blockFib_additive (U := Nat) γ κ rb q X a b) k
      simpa only [OpeningMask.add] using h
    · grind
  · funext k
    simp only [tableBlockFib, smul, blockFib]
    split
    · split
      · have h := mlRead_lin (fun t => κ t * Dsig.Crypto.PadsInterpolation.subspacePoly γ t (X k.2))
          rb c 0 (fun y => x (k.1, y)) (fun _ => 0)
        have hz : (fun y => c * x (k.1, y) + 0 * (0 : F)) = fun y => c * x (k.1, y) := by
          funext y; grind
        rw [hz, mlRead_zero] at h
        have h0 : ∀ a : F, a + 0 * 0 = a := fun a => by grind
        rw [h0] at h
        exact h
      · grind
    · grind

theorem codeFib_zero_of_tableBlockFib_zero {F : Type} [Lean.Grind.Field F] (h2 : (2 : F) = 0)
    (β : Nat → F) {D f0 : Nat} (hf : f0 ≤ D) {c : F} (hc : c ≠ 0) (rb q : Nat)
    (idx : Nat → Nat) (x : Nat × Nat → F)
    (hx : tableBlockFib (2 ^ f0) (foldedBasis β f0 c) (normKappa (foldedBasis β f0 c)) rb q
      (fun i => Dsig.Crypto.PadsInterpolation.affinePt (foldedBasis β f0 c) (D - f0) (idx i)) x =
      OpeningMask.zero) :
    codeFib β f0 rb q D idx x = OpeningMask.zero := by
  funext k
  by_cases hk : k.1 < q ∧ k.2 < 2 ^ f0
  · rw [show k = (k.1, k.2) from rfl, codeFib_eq h2 β hf hc rb q idx x hk.1 hk.2]
    rw [mlRead_congr _ f0 _ (fun _ => 0)]
    · exact mlRead_zero _ f0
    · intro u hu
      have hku := congrFun hx (u, k.1)
      simp only [tableBlockFib, hu, ↓reduceIte, OpeningMask.zero] at hku
      exact hku
  · simp only [codeFib, hk, ↓reduceIte, OpeningMask.zero]

theorem codeFib_fLinear {F : Type} [Lean.Grind.Field F] (h2 : (2 : F) = 0) (β : Nat → F)
    {D f0 : Nat} (hf : f0 ≤ D) {c : F} (hc : c ≠ 0) (rb q : Nat) (idx : Nat → Nat) :
    FLinear (codeFib β f0 rb q D idx) := by
  refine ⟨OpeningShipped.codeFib_additive h2 β hf hc rb q idx, fun s x => ?_⟩
  funext k
  by_cases hk : k.1 < q ∧ k.2 < 2 ^ f0
  · simp only [smul]
    rw [show k = (k.1, k.2) from rfl, codeFib_eq h2 β hf hc rb q idx _ hk.1 hk.2,
      codeFib_eq h2 β hf hc rb q idx x hk.1 hk.2]
    have hrow : (fun u => blockFib (U := Nat) (foldedBasis β f0 c)
        (normKappa (foldedBasis β f0 c)) rb q
        (fun i => Dsig.Crypto.PadsInterpolation.affinePt (foldedBasis β f0 c) (D - f0) (idx i))
        (smul s x) (u, k.1)) =
        fun u => s * blockFib (U := Nat) (foldedBasis β f0 c)
          (normKappa (foldedBasis β f0 c)) rb q
          (fun i => Dsig.Crypto.PadsInterpolation.affinePt (foldedBasis β f0 c) (D - f0) (idx i))
          x (u, k.1) + 0 * (0 : F) := by
      funext u
      simp only [blockFib, hk.1, ↓reduceIte, smul]
      have h := mlRead_lin (fun t => normKappa (foldedBasis β f0 c) t *
          Dsig.Crypto.PadsInterpolation.subspacePoly (foldedBasis β f0 c) t
            (Dsig.Crypto.PadsInterpolation.affinePt (foldedBasis β f0 c) (D - f0) (idx k.1)))
        rb s 0 (fun y => x (u, y)) (fun _ => 0)
      have hz : (fun y => s * x (u, y) + 0 * (0 : F)) = fun y => s * x (u, y) := by funext y; grind
      rw [hz, mlRead_zero] at h
      simpa only [show s * mlRead rb _ _ + 0 * (0 : F) = s * mlRead rb _ _ + 0 * (0 : F) by rfl] using h
    rw [hrow, mlRead_lin, mlRead_zero]; grind
  · simp only [codeFib, smul, hk, ↓reduceIte]; grind

theorem stage_fLinear {F : Type} [Lean.Grind.Field F] {R : Type} (γ κ : Nat → F)
    (rb rows : Nat) (c0 c1 : Nat → R → F) : FLinear (stage γ κ rb rows c0 c1) := by
  refine ⟨stage_additive γ κ rb rows c0 c1, fun s x => ?_⟩
  funext p
  simp only [stage, smul, rowRead]
  rw [← psum_mul_left]
  refine psum_congr _ _ _ fun u _ => ?_
  have h := mlRead_lin (fun t => κ t * Dsig.Crypto.PadsInterpolation.subspacePoly γ t p.1)
    rb s 0 (fun y => x (u, y)) (fun _ => 0)
  have hz : (fun y => s * x (u, y) + 0 * (0 : F)) = fun y => s * x (u, y) := by funext y; grind
  rw [hz, mlRead_zero] at h
  have h0 : ∀ a : F, a + 0 * 0 = a := fun a => by grind
  rw [h0] at h
  rw [h]
  grind

section RowByRowH1

variable {F : Type} [Lean.Grind.Field F]

/-- Single-row H1 existence extracted from `CosetPads.coset_pads_reach`: for any row `f` vanishing
on its pad block `y < 2^s`, there is a pad block `p` (`∀ y ≥ 2^s, p y = 0`) cancelling all `q`
opened coset reads. -/
theorem row_pad_exists (h2 : (2 : F) = 0) (γ : Nat → F) (D s n q : Nat)
    (hind : Independent γ D) (hsn : s + n ≤ D) (hq : q ≤ 2 ^ s) (idx : Nat → Nat)
    (hidx : ∀ i, i < q → idx i < 2 ^ D)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j)
    (f : Nat → F) (hf : ∀ y, y < 2 ^ s → f y = 0) :
    ∃ p : Nat → F, (∀ y, 2 ^ s ≤ y → p y = 0) ∧
      ∀ i, i < q →
        mlRead (s + n) (fun t => normKappa γ t *
          Dsig.Crypto.PadsInterpolation.subspacePoly γ t
            (Dsig.Crypto.PadsInterpolation.affinePt γ D (idx i)))
          (fun y => f y + p y) = 0 := by
  have hp := coset_pads_reach (U := Nat) h2 γ D s n q hind hsn hq idx hidx hdist
  let d : Nat × Nat → F := fun k => if k.1 = 0 then f k.2 else 0
  have hd : Off (uniform (blockPad s) (fun _ => false)) d := by
    intro k hk
    simp only [uniform, blockPad, Bool.or_false, decide_eq_true_eq] at hk
    simp only [d]
    split
    · exact hf k.2 hk
    · rfl
  obtain ⟨g, hgSupp, hgFib⟩ := hp d hd
  refine ⟨fun y => g (0, y), fun y hy => ?_, fun i hi => ?_⟩
  · apply hgSupp (0, y)
    simp only [blockPad, decide_eq_false_iff_not]
    omega
  · have h0 := congrFun hgFib (0, i)
    simp only [blockFib, hi, ↓reduceIte, OpeningMask.add, OpeningMask.zero, d] at h0
    exact h0

/-- Row-by-row H1 pad solver: depends solely on the single row `f : Nat → F` (never on other rows). -/
noncomputable def rowPadSolve (h2 : (2 : F) = 0) (γ : Nat → F) (D s n q : Nat)
    (hind : Independent γ D) (hsn : s + n ≤ D) (hq : q ≤ 2 ^ s) (idx : Nat → Nat)
    (hidx : ∀ i, i < q → idx i < 2 ^ D)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j)
    (f : Nat → F) : Nat → F := by
  classical
  exact if h : ∀ y, y < 2 ^ s → f y = 0 then
    Classical.choose (row_pad_exists h2 γ D s n q hind hsn hq idx hidx hdist f h)
  else fun _ => 0

/-- Table-wide H1 pad solver applying `rowPadSolve` independently to every row `u < rows - J`. -/
noncomputable def tablePadSolve (h2 : (2 : F) = 0) (γ : Nat → F) (D s n q rows J : Nat)
    (hind : Independent γ D) (hsn : s + n ≤ D) (hq : q ≤ 2 ^ s) (idx : Nat → Nat)
    (hidx : ∀ i, i < q → idx i < 2 ^ D)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j)
    (d : Nat × Nat → F) : Nat × Nat → F :=
  fun k => if k.1 < rows - J then
    rowPadSolve h2 γ D s n q hind hsn hq idx hidx hdist (fun y => d (k.1, y)) k.2
  else 0

theorem tablePadSolve_supp (h2 : (2 : F) = 0) (γ : Nat → F) (D s n q rows J : Nat)
    (hind : Independent γ D) (hsn : s + n ≤ D) (hq : q ≤ 2 ^ s) (idx : Nat → Nat)
    (hidx : ∀ i, i < q → idx i < 2 ^ D)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j)
    (d : Nat × Nat → F) :
    Supp (dataRowPad rows J s) (tablePadSolve h2 γ D s n q rows J hind hsn hq idx hidx hdist d) := by
  intro k hk
  simp only [dataRowPad, decide_eq_false_iff_not, not_and] at hk
  unfold tablePadSolve
  by_cases hu : k.1 < rows - J
  · simp only [hu, ↓reduceIte]
    have hy : 2 ^ s ≤ k.2 := Nat.le_of_not_lt (hk hu)
    unfold rowPadSolve
    split
    · rename_i h
      exact (Classical.choose_spec (row_pad_exists h2 γ D s n q hind hsn hq idx hidx hdist _ h)).1 k.2 hy
    · rfl
  · simp only [hu, ↓reduceIte]

/-- Row-locality: if `d₁` and `d₂` agree on row `u`, their H1 pad blocks on row `u` are identical. -/
theorem tablePadSolve_congr_row (h2 : (2 : F) = 0) (γ : Nat → F) (D s n q rows J : Nat)
    (hind : Independent γ D) (hsn : s + n ≤ D) (hq : q ≤ 2 ^ s) (idx : Nat → Nat)
    (hidx : ∀ i, i < q → idx i < 2 ^ D)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j)
    {d₁ d₂ : Nat × Nat → F} {u : Nat} (hrow : ∀ y, d₁ (u, y) = d₂ (u, y)) (y : Nat) :
    tablePadSolve h2 γ D s n q rows J hind hsn hq idx hidx hdist d₁ (u, y) =
    tablePadSolve h2 γ D s n q rows J hind hsn hq idx hidx hdist d₂ (u, y) := by
  have hfun : (fun w => d₁ (u, w)) = (fun w => d₂ (u, w)) := funext hrow
  unfold tablePadSolve
  rw [hfun]

theorem tablePadSolve_cancels (h2 : (2 : F) = 0) (γ : Nat → F) (D s n q rows J : Nat)
    (hind : Independent γ D) (hsn : s + n ≤ D) (hq : q ≤ 2 ^ s) (idx : Nat → Nat)
    (hidx : ∀ i, i < q → idx i < 2 ^ D)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j)
    (d : Nat × Nat → F) (hd : Off (uniform (dataRowPad rows J s) (uniRow rows J)) d) :
    tableBlockFib rows γ (normKappa γ) (s + n) q
      (fun i => Dsig.Crypto.PadsInterpolation.affinePt γ D (idx i))
      (OpeningMask.add d (tablePadSolve h2 γ D s n q rows J hind hsn hq idx hidx hdist d)) =
      OpeningMask.zero := by
  funext k
  simp only [tableBlockFib, OpeningMask.zero]
  by_cases hkr : k.1 < rows
  · simp only [hkr, ↓reduceIte, blockFib]
    by_cases hkq : k.2 < q
    · simp only [hkq, ↓reduceIte]
      by_cases hu : k.1 < rows - J
      · have hzeroPad : ∀ y, y < 2 ^ s → d (k.1, y) = 0 := fun y hy => by
          apply hd (k.1, y)
          simp only [uniform, dataRowPad, hu, hy, and_self, decide_true, Bool.true_or]
        have hspec := (Classical.choose_spec
          (row_pad_exists h2 γ D s n q hind hsn hq idx hidx hdist (fun y => d (k.1, y)) hzeroPad)).2 k.2 hkq
        have hfn : (fun y => OpeningMask.add d
            (tablePadSolve h2 γ D s n q rows J hind hsn hq idx hidx hdist d) (k.1, y)) =
            fun y => d (k.1, y) +
              Classical.choose (row_pad_exists h2 γ D s n q hind hsn hq idx hidx hdist
                (fun w => d (k.1, w)) hzeroPad) y := by
          funext y
          simp only [OpeningMask.add, tablePadSolve, hu, ↓reduceIte, rowPadSolve]
          rw [dite_eq_left hzeroPad]
        rw [hfn]
        exact hspec
      · have hzeroRow : (fun y => OpeningMask.add d
            (tablePadSolve h2 γ D s n q rows J hind hsn hq idx hidx hdist d) (k.1, y)) =
            fun _ => 0 := by
          funext y
          have hd0 : d (k.1, y) = 0 := by
            apply hd (k.1, y)
            simp only [uniform, uniRow, hkr, show rows - J ≤ k.1 by omega, and_self,
              decide_true, Bool.or_true]
          simp only [OpeningMask.add, tablePadSolve, hu, ↓reduceIte, hd0]; grind
        rw [hzeroRow, mlRead_zero]
    · simp only [hkq, ↓reduceIte]
  · simp only [hkr, ↓reduceIte]

/-- **H1 on the disjoint `UniformPlan` layout (`dataRowPad_padsReachFibers`).** -/
theorem dataRowPad_padsReachFibers (h2 : (2 : F) = 0) (γ : Nat → F) (D s n q rows J : Nat)
    (hind : Independent γ D) (hsn : s + n ≤ D) (hq : q ≤ 2 ^ s) (idx : Nat → Nat)
    (hidx : ∀ i, i < q → idx i < 2 ^ D)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j) :
    PadsReachFibers (dataRowPad rows J s) (uniRow rows J)
      (tableBlockFib rows γ (normKappa γ) (s + n) q
        (fun i => Dsig.Crypto.PadsInterpolation.affinePt γ D (idx i))) :=
  fun d hd =>
    ⟨tablePadSolve h2 γ D s n q rows J hind hsn hq idx hidx hdist d,
     tablePadSolve_supp h2 γ D s n q rows J hind hsn hq idx hidx hdist d,
     tablePadSolve_cancels h2 γ D s n q rows J hind hsn hq idx hidx hdist d hd⟩

end RowByRowH1

/-! ## 2. Shipped `LR` (`shippedLanes`, `shippedRounds`), `mle = 0`, and H3 from `general_position` -/

/-- The table word committed at code index `c` (`UniformPlan::table_index`). -/
def codeWord (f0 rb : Nat) (x : Table) (c : Nat) : GF2_64 :=
  flat rb x (tableIndex f0 rb c)

theorem codeWord_add (f0 rb : Nat) (a b : Table) (c : Nat) :
    codeWord f0 rb (OpeningMask.add a b) c = codeWord f0 rb a c + codeWord f0 rb b c := rfl

theorem codeWord_smul (f0 rb : Nat) (s : GF2_64) (x : Table) (c : Nat) :
    codeWord f0 rb (smul s x) c = s * codeWord f0 rb x c := rfl

/-- A syzygy family of `total` tables `uniTable (syz m)` as constructed by `UniformPlan::family`. -/
structure SyzygyFamily {limbs : Nat} (γ κ : Nat → GF2_64) (rb rows J q : Nat) (X : Nat → GF2_64)
    (c0 c1 : Nat → Fin limbs → GF2_64) (total : Nat) where
  syz : Nat → Nat → Nat → GF2_64
  degBound : ∀ m, m < total → ∀ d, 2 ^ rb - q ≤ d → syz m d = OpeningMask.zero
  isSyzygy : ∀ m, m < total → ∀ d, conv (pencil rows J c0) (pencil rows J c1) (syz m) d = OpeningMask.zero

/-- The `m`-th member table `σ_v V(w) w^e` of the syzygy family (`UniformPlan::family`). -/
noncomputable def SyzygyFamily.member {limbs : Nat} {γ κ : Nat → GF2_64} {rb rows J q : Nat} {X : Nat → GF2_64}
    {c0 c1 : Nat → Fin limbs → GF2_64} {total : Nat}
    (F : SyzygyFamily γ κ rb rows J q X c0 c1 total) (m : Nat) : Table :=
  uniTable γ κ rb rows J q X (2 ^ rb - q) (F.syz m)

theorem SyzygyFamily.member_supp {limbs : Nat} {γ κ : Nat → GF2_64} {rb rows J q : Nat} {X : Nat → GF2_64}
    {c0 c1 : Nat → Fin limbs → GF2_64} {total : Nat}
    (F : SyzygyFamily γ κ rb rows J q X c0 c1 total) (m : Nat) :
    Supp (uniRow rows J) (F.member m) := by
  intro k hk
  have hk' : ¬ (rows - J ≤ k.1 ∧ k.1 < rows) := by simpa [uniRow] using hk
  exact ite_eq_right hk'

theorem SyzygyFamily.member_fib {limbs : Nat} {γ κ : Nat → GF2_64} {rb rows J q : Nat} {X : Nat → GF2_64}
    {c0 c1 : Nat → Fin limbs → GF2_64} {total : Nat}
    (hκ : ∀ t, t < rb → κ t ≠ 0) (hq : q ≤ 2 ^ rb) (hJ : J ≤ rows)
    (F : SyzygyFamily γ κ rb rows J q X c0 c1 total) (m : Nat) :
    tableBlockFib rows γ κ rb q X (F.member m) = OpeningMask.zero := by
  have hNq : q + (2 ^ rb - q) ≤ 2 ^ rb := by omega
  funext k
  simp only [tableBlockFib, OpeningMask.zero]
  split
  · simp only [blockFib]
    split
    · rename_i hk
      by_cases hu : rows - J ≤ k.1 ∧ k.1 < rows
      · have hv : k.1 = rows - J + (k.1 - (rows - J)) := by omega
        change rowRead γ κ rb (F.member m) k.1 (X k.2) = 0
        rw [hv, SyzygyFamily.member, rowRead_uniTable_on γ κ rb rows J q X _ hκ hNq hJ _ (by omega)]
        unfold uniPoly
        rw [vanishPoly_root q X hk]; grind
      · exact rowRead_uniTable_off γ κ rb rows J q X _ _ hu _
    · rfl
  · rfl

theorem SyzygyFamily.member_stage {limbs : Nat} {γ κ : Nat → GF2_64} {rb rows J q : Nat} {X : Nat → GF2_64}
    {c0 c1 : Nat → Fin limbs → GF2_64} {total : Nat}
    (hκ : ∀ t, t < rb → κ t ≠ 0) (hq : q ≤ 2 ^ rb) (hJ : J ≤ rows)
    (F : SyzygyFamily γ κ rb rows J q X c0 c1 total) {m : Nat} (hm : m < total) :
    stage γ κ rb rows c0 c1 (F.member m) = OpeningMask.zero := by
  have hNq : q + (2 ^ rb - q) ≤ 2 ^ rb := by omega
  funext p
  obtain ⟨w, r⟩ := p
  show psum rows (fun u => (c0 u r + w * c1 u r) * rowRead γ κ rb (F.member m) u w) = 0
  have hsplit := psum_split (rows - J) J
    (fun u => (c0 u r + w * c1 u r) * rowRead γ κ rb (F.member m) u w)
  rw [Nat.sub_add_cancel hJ] at hsplit
  rw [hsplit, psum_congr (rows - J) _ (fun _ => 0) (fun u hu => by
      rw [SyzygyFamily.member, rowRead_uniTable_off γ κ rb rows J q X _ _ (by omega)]; grind),
    Dsig.Crypto.PadsInterpolation.psum_zero',
    psum_congr J _ (fun v => vanishPoly q X w * ((c0 (rows - J + v) r + w * c1 (rows - J + v) r) *
        psum (2 ^ rb - q) (fun d => F.syz m d v * w ^ d))) (fun v hv => by
      rw [SyzygyFamily.member, rowRead_uniTable_on γ κ rb rows J q X _ hκ hNq hJ _ hv]
      unfold uniPoly; grind),
    psum_mul_left,
    lin_identity w J (2 ^ rb - q) _ _ (F.syz m) (fun v => congrFun (F.degBound m hm _ (Nat.le_refl _)) v)]
  have hzero : psum (2 ^ rb - q + 1) (fun d =>
      (psum J (fun v => c0 (rows - J + v) r * F.syz m d v) +
        if d = 0 then 0 else psum J (fun v => c1 (rows - J + v) r * F.syz m (d - 1) v)) * w ^ d) = 0 := by
    rw [psum_congr _ _ (fun _ => 0) (fun d _ => by
      have hconv := congrFun (F.isSyzygy m hm d) r
      rw [conv_apply] at hconv
      change psum J (fun v => c0 (rows - J + v) r * F.syz m d v) +
        (if d = 0 then 0 else psum J (fun v => c1 (rows - J + v) r * F.syz m (d - 1) v)) = 0 at hconv
      rw [hconv]; grind)]
    exact Dsig.Crypto.PadsInterpolation.psum_zero' _
  rw [hzero]; grind

/-! ## 3. H4 directly from `pad_row_rank` (no `κ`/`quiet`/`onBank` hypotheses) -/

/-- Lift a pad-supported fiber-kernel shift `p` via H2 + H3 while preserving every non-uniform row
(all bank rows and all data-piece rows) untouched. -/
theorem compensate_table {KF KS KL KW : Type} {pad row : Nat × Nat → Bool}
    {Fib : Table → KF → GF2_64} {S : Table → KS → GF2_64}
    {LR : Table → KL → GF2_64} {W : Table → KW → GF2_64}
    (hFib : OpeningMask.Additive Fib) (hS : OpeningMask.Additive S)
    (hWu : VanishesOn (uniform pad row) W)
    (hrows : RowsReachStage row Fib S) (hearly : KernelReachesEarlyKer row Fib S LR W)
    (p : Table) (hp : Supp pad p) (hf : Fib p = OpeningMask.zero) :
    ∃ x : Table, Supp (uniform pad row) x ∧ Fib x = OpeningMask.zero ∧ S x = OpeningMask.zero ∧
      LR x = OpeningMask.zero ∧ W x = OpeningMask.zero ∧ ∀ a, row a = false → x a = p a := by
  obtain ⟨e, he, fe, se⟩ := hrows p hf
  have fpe : Fib (OpeningMask.add p e) = OpeningMask.zero := by
    rw [hFib p e, hf, fe, OpeningMask.add_zero_zero]
  have we : W (OpeningMask.add p e) = OpeningMask.zero := by
    apply hWu
    intro a ha
    simp only [uniform, Bool.or_eq_false_iff] at ha
    simp only [OpeningMask.add, hp a ha.1, he a ha.2]; grind
  obtain ⟨z, hz, fz, sz, lz⟩ := hearly (OpeningMask.add p e) we fpe se
  have hsupp : Supp (uniform pad row) (OpeningMask.add (OpeningMask.add p e) z) := by
    intro a ha
    simp only [uniform, Bool.or_eq_false_iff] at ha
    simp only [OpeningMask.add, hp a ha.1, he a ha.2, hz a ha.2]; grind
  refine ⟨OpeningMask.add (OpeningMask.add p e) z, hsupp, ?_, ?_, lz, hWu _ hsupp, ?_⟩
  · rw [hFib _ z, fpe, fz, OpeningMask.add_zero_zero]
  · rw [hS _ z, se, sz, OpeningMask.add_zero_zero]
  · intro a ha
    simp only [OpeningMask.add, he a ha, hz a ha]; grind

namespace AtWidth

open Dsig.Crypto.UniformZkWholeProofHvzk.BankRow.AtWidth

abbrev BatchInputs := Dsig.Crypto.UniformZkWholeProofHvzk.Batch.InputsAt
variable {tier : ExtWidth}

/-- **H2 for `tableBlockFib` directly from `RowRank.eliminate` on `UniformPlan::pencil_flat`.** -/
theorem tableBlockFib_stage_rowsReach {limbs : Nat} [NeZero limbs] {F : Type} [Lean.Grind.Field F] [DecidableEq F]
    (h2 : (2 : F) = 0) (γ κ : Nat → F) (rb : Nat) (hκ : ∀ t, t < rb → κ t ≠ 0)
    (rows J q N0 : Nat) (hJ0 : 0 < J) (hJ : J ≤ rows) (hN : N0 + q ≤ 2 ^ rb) (X : Nat → F)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → X i ≠ X j) (c0 c1 : Nat → Fin limbs → F)
    (hrank : (Dsig.Crypto.RowRank.eliminate (limbs * (N0 + 1)) (J * N0)
      (Dsig.Crypto.RowRank.pencilMat J N0
        (fun v => c0 (rows - J + v)) (fun v => c1 (rows - J + v)))).2.length = limbs * (N0 + 1)) :
    RowsReachStage (uniRow rows J) (tableBlockFib rows γ κ rb q X) (stage γ κ rb rows c0 c1) := by
  have hreach : Reaches (pencil rows J c0) (pencil rows J c1) N0 :=
    Dsig.Crypto.RowRank.reaches_of_rank h2 J N0 hJ0 _ _ hrank
  have hbase := OpeningShipped.stage_rowsReach h2 γ κ rb hκ rows J q N0 hJ hN X hdist c0 c1 hreach
  intro x hx
  let x' : Nat × Nat → F := fun k => if k.1 < rows then x k else 0
  have hx'F : blockFib (U := Nat) γ κ rb q X x' = OpeningMask.zero := by
    funext k
    by_cases hu : k.1 < rows
    · have heq : blockFib (U := Nat) γ κ rb q X x' k = blockFib (U := Nat) γ κ rb q X x k := by
        simp only [blockFib]
        split
        · exact mlRead_congr _ rb _ _ fun y _ => by simp [x', hu]
        · rfl
      rw [heq]
      have h0 := congrFun hx k
      simpa only [tableBlockFib, hu, ↓reduceIte] using h0
    · simp only [blockFib, OpeningMask.zero]
      split
      · rw [mlRead_congr _ rb _ (fun _ => 0) (fun y _ => by simp [x', hu]), mlRead_zero]
      · rfl
  obtain ⟨e, heSupp, heFib, heS⟩ := hbase x' hx'F
  refine ⟨e, heSupp, ?_, ?_⟩
  · funext k
    simp only [tableBlockFib, OpeningMask.zero]
    split
    · exact congrFun heFib k
    · rfl
  · have hSx : stage γ κ rb rows c0 c1 x = stage γ κ rb rows c0 c1 x' := by
      funext p
      simp only [stage, rowRead]
      refine psum_congr _ _ _ fun u hu => ?_
      rw [mlRead_congr _ rb _ (fun y => x' (u, y)) (fun y _ => by simp [x', hu])]
    rw [stage_additive, hSx, ← stage_additive]
    exact heS

/-- `UniformPlan::code_point` on a `bitVars`-length point `z`: `[z[0..6], z[6+rb..6+rb+f0], z[6..6+rb]]`. -/
def codePointList (rb f0 : Nat) (z : List tier.E) : List tier.E :=
  z.take 6 ++ (z.drop (6 + rb)).take f0 ++ (z.drop 6).take rb

/-- Exact lane evaluation `s_u = m_code~(u, z_code[6..])` emitted by the `BinPcs` prover. -/
def shippedLaneEval (f0 rb : Nat) (z : List tier.E) (x : Table) (u : Nat) : tier.E :=
  Dsig.Spine.trueLane (codeWord f0 rb x) ((codePointList rb f0 z).drop 6) u

/-- The packed lane words (`pack_lanes(lane_evals)`), directly as a `GF2_64`-linear map of `x`. -/
def shippedLanes (f0 rb : Nat) (z : List tier.E) (x : Table) (k : Fin tier.bits) : GF2_64 :=
  psum (2 ^ (f0 + rb)) fun c =>
    (if Dsig.Spine.extBit
        (Dsig.Spine.eqCube ((codePointList rb f0 z).drop 6)
          (Dsig.Spine.lsbBits (f0 + rb) c)) k.val
      then (1 : GF2_64) else 0) * codeWord f0 rb x c

theorem shippedLanes_fLinear (f0 rb : Nat) (z : List tier.E) :
    FLinear (shippedLanes f0 rb z) := by
  refine ⟨fun a b => ?_, fun s x => ?_⟩
  · funext k
    simp only [shippedLanes, OpeningMask.add, codeWord_add]
    rw [← psum_add]
    exact psum_congr _ _ _ fun c _ => by grind
  · funext k
    simp only [shippedLanes, smul, codeWord_smul]
    rw [← psum_mul_left]
    exact psum_congr _ _ _ fun c _ => by grind

private theorem ofLimb0_psum_gf64 (f : Nat → GF2_64) :
    ∀ n, (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (psum n f) : tier.E) =
      Dsig.Crypto.RingSwitchSubfield.rsum n (fun i => (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (f i) : tier.E))
  | 0 => by
    apply Dsig.Spine.extBit_inj
    intro k _
    simp only [psum, Dsig.Crypto.RingSwitchSubfield.rsum, Dsig.Spine.extBit_ofLimb0, Dsig.Spine.extBit_zero]
    change (decide (k < 64) && (0 : Nat).testBit k) = false
    simp [Nat.zero_testBit]
  | n + 1 => by
    simp only [psum, Dsig.Crypto.RingSwitchSubfield.rsum]
    rw [← ofLimb0_psum_gf64 f n]
    apply Dsig.Spine.extBit_inj
    intro k _
    rw [Dsig.Spine.extBit_add, Dsig.Spine.extBit_ofLimb0,
      Dsig.Spine.extBit_ofLimb0, Dsig.Spine.extBit_ofLimb0]
    by_cases hk : k < 64
    · simp only [hk, decide_true, Bool.true_and]
      exact Nat.testBit_xor _ _ _
    · simp [hk]

private theorem ofLimb0_ind_mul (b : Bool) (w : GF2_64) :
    (Dsig.Crypto.RingSwitchSubfield.ofLimb0 ((if b then (1 : GF2_64) else 0) * w) : tier.E) =
      mul (Dsig.Crypto.RingSwitchSubfield.ind b) (Dsig.Crypto.RingSwitchSubfield.ofLimb0 w) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Dsig.Crypto.RingSwitchSubfield.ind, zero_mul]
    have hz : (0 : GF2_64) * w = 0 := by grind
    rw [hz]
    apply Dsig.Spine.extBit_inj
    intro k _
    rw [Dsig.Spine.extBit_ofLimb0, Dsig.Spine.extBit_zero]
    change (decide (k < 64) && (0 : Nat).testBit k) = false
    simp [Nat.zero_testBit]
  · simp only [↓reduceIte, Dsig.Crypto.RingSwitchSubfield.ind, one_mul]
    have h1 : (1 : GF2_64) * w = w := by grind
    rw [h1]

theorem codePointList_drop6_length {rb f0 : Nat} {z : List tier.E}
    (hz : z.length = 6 + rb + f0) :
    ((codePointList rb f0 z).drop 6).length = f0 + rb := by
  unfold codePointList
  have ht6 : (z.take 6).length = 6 := by simp [hz]; omega
  rw [List.append_assoc, List.drop_left' ht6, List.length_append]
  simp only [List.length_take, List.length_drop, hz]
  omega

/-- **Bit-exact agreement of `shippedLanes` with the verifier's `BinPcsVerify.packedRow`.** -/
theorem shippedLanes_eq_packedRow {f0 rb : Nat} {z : List tier.E}
    (hz : z.length = 6 + rb + f0) (x : Table) (k : Fin tier.bits) :
    shippedLanes f0 rb z x k = Dsig.Spine.packedRow (shippedLaneEval f0 rb z x) k.val := by
  have hlen := codePointList_drop6_length hz
  apply Dsig.Spine.ofLimb0_inj (m := tier.field.m)
  have hpack := Dsig.Spine.packedRow_eq_ring_row tier.field
    (codeWord f0 rb x)
    (fun c => Dsig.Spine.eqCube ((codePointList rb f0 z).drop 6)
      (Dsig.Spine.lsbBits (f0 + rb) c))
    k.val (2 ^ (f0 + rb))
  have hl : (fun u => Dsig.Crypto.RingSwitchSubfield.rsum (2 ^ (f0 + rb))
      (fun y => mul (Dsig.Crypto.RingSwitchSubfield.ind ((codeWord f0 rb x y).val.testBit u))
        (Dsig.Spine.eqCube ((codePointList rb f0 z).drop 6)
          (Dsig.Spine.lsbBits (f0 + rb) y)))) = shippedLaneEval f0 rb z x := by
    funext u
    unfold shippedLaneEval
    rw [Dsig.Spine.trueLane_eq_rsum, hlen]
  rw [hl] at hpack
  rw [hpack]
  unfold shippedLanes Dsig.Crypto.RingSwitchSubfield.row
  rw [ofLimb0_psum_gf64 (tier := tier)]
  refine Dsig.Spine.rsum_congr (2 ^ (f0 + rb)) _ _ fun c _ => ?_
  exact ofLimb0_ind_mul _ _

/-- Zero `shippedLanes` forces all 64 prover lane evaluations to vanish. -/
theorem shippedLaneEval_zero_of_shippedLanes_zero {f0 rb : Nat} {z : List tier.E}
    (hz : z.length = 6 + rb + f0) {x : Table}
    (hL : shippedLanes f0 rb z x = OpeningMask.zero) (u : Nat) (hu : u < 64) :
    shippedLaneEval f0 rb z x u = zero := by
  apply Dsig.Spine.extBit_inj
  intro k hk
  change k < tier.bits at hk
  rw [Dsig.Spine.extBit_zero]
  have h0 : shippedLanes f0 rb z x ⟨k, hk⟩ = 0 := congrFun hL ⟨k, hk⟩
  rw [shippedLanes_eq_packedRow hz x ⟨k, hk⟩] at h0
  have htb : (Dsig.Spine.packedRow (shippedLaneEval f0 rb z x) k).val.testBit u = false := by
    rw [h0]
    exact Nat.zero_testBit u
  simpa [Dsig.Spine.packedRow, Dsig.Spine.packBits_testBit, hu] using htb

/-- Zero `shippedLanes` forces the verifier's initial ring-switch claim `BinPcsVerify.sigmaOf` to `0`. -/
theorem sigmaOf_zero_of_shippedLanes_zero {f0 rb : Nat} {z : List tier.E}
    (hz : z.length = 6 + rb + f0) {x : Table}
    (hL : shippedLanes f0 rb z x = OpeningMask.zero)
    (pf : Dsig.Spine.BinPcsVerify.ProofAt tier.E)
    (hlanes : ∀ u, u < 64 → Dsig.Spine.BinPcsVerify.laneEvalsOf pf 0 u = shippedLaneEval f0 rb z x u)
    (η α : tier.E) :
    Dsig.Spine.BinPcsVerify.sigmaOf pf 1 η α = zero := by
  unfold Dsig.Spine.BinPcsVerify.sigmaOf Dsig.Crypto.RingSwitchSubfield.sigma
  refine Dsig.Piop.UniPoly.evalCoeffs_eq_zero_of_all_zero α _ fun c hc => ?_
  obtain ⟨k, hk, rfl⟩ := Dsig.Crypto.RingSwitchSubfield.mem_cl tier.bits _ c hc
  have hcomb : ∀ u, u < 64 →
      (((List.range 64).map (Dsig.Spine.combinedProverLane 1
        (Dsig.Spine.BinPcsVerify.laneEvalsOf pf) η)).getD u zero) = zero := by
    intro u hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
    simp only [Option.map_some, Option.getD_some, Dsig.Spine.combinedProverLane]
    change add (Dsig.Spine.BinPcsVerify.laneEvalsOf pf 0 u) (mul η zero) = zero
    rw [hlanes u hu, shippedLaneEval_zero_of_shippedLanes_zero hz hL u hu, mul_zero, add_zero]
  have hpz : Dsig.Spine.packedRow
      (fun u => ((List.range 64).map (Dsig.Spine.combinedProverLane 1
        (Dsig.Spine.BinPcsVerify.laneEvalsOf pf) η)).getD u zero) k = 0 := by
    apply GF2_64.ext
    apply Nat.eq_of_testBit_eq
    intro u
    rw [show (0 : GF2_64).val = 0 from rfl, Nat.zero_testBit]
    simp only [Dsig.Spine.packedRow, Dsig.Spine.packBits_testBit]
    by_cases hu : u < 64
    · simp only [hu, decide_true, Bool.true_and, hcomb u hu, Dsig.Spine.extBit_zero]
    · simp [hu]
  rw [hpz]
  apply Dsig.Spine.extBit_inj
  intro t _
  rw [Dsig.Spine.extBit_ofLimb0, Dsig.Spine.extBit_zero]
  change (decide (t < 64) && (0 : Nat).testBit t) = false
  simp [Nat.zero_testBit]

private theorem bitsNat_append : ∀ (a b : List Bool),
    Dsig.Spine.bitsNat (a ++ b) =
      Dsig.Spine.bitsNat a + 2 ^ a.length * Dsig.Spine.bitsNat b
  | [], b => by simp [Dsig.Spine.bitsNat]
  | x :: a, b => by
    simp only [List.cons_append, Dsig.Spine.bitsNat, List.length_cons, Nat.pow_succ]
    rw [bitsNat_append a b, Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc]
    cases x <;> simp <;> omega

/-- **Table-order MLE equals code-order MLE at `codePointList` (`mle_tableBits_eq_codePoint_mle`).** -/
theorem mle_tableBits_eq_codePoint_mle (p : Row) (x : Table) (z : List tier.E)
    (hbit : p.bitVars = 6 + rowBits p + f0 p) (hz : z.length = p.bitVars) :
    Twist.mle (tableBitsAt tier p x) z =
      Dsig.Category.mle (codePointList (rowBits p) (f0 p) z)
        (Dsig.Spine.committedBitTable (codeWord (f0 p) (rowBits p) x)) := by
  let rb := rowBits p
  let f := f0 p
  let zLo := z.take 6
  let zCol := (z.drop 6).take rb
  let zRow := (z.drop (6 + rb)).take f
  have hlenLo : zLo.length = 6 := by simp [zLo]; omega
  have hlenCol : zCol.length = rb := by simp [zCol]; omega
  have hlenRow : zRow.length = f := by simp [zRow]; omega
  have hzSplit : z = zLo ++ (zCol ++ zRow) := by
    have h1 : z = z.take 6 ++ z.drop 6 := (List.take_append_drop 6 z).symm
    have h2 : z.drop 6 = (z.drop 6).take rb ++ (z.drop 6).drop rb :=
      (List.take_append_drop rb (z.drop 6)).symm
    have h3 : (z.drop 6).drop rb = z.drop (6 + rb) := by rw [List.drop_drop, Nat.add_comm]
    have h4 : (z.drop (6 + rb)).take f = z.drop (6 + rb) := List.take_of_length_le (by simp; omega)
    rw [h1, h2, h3, ← h4]
  have hcodeSplit : codePointList rb f z = zLo ++ (zRow ++ zCol) := by
    unfold codePointList
    exact List.append_assoc zLo zRow zCol
  have hL : Twist.mle (tableBitsAt tier p x) z =
      Dsig.Category.mle z (Dsig.Spine.committedBitTable (flat rb x)) := by
    rw [Dsig.Spine.ClaimBatch.mle_eq_twist]
    apply Twist.mle_congr
    intro i hi
    unfold tableBitsAt Dsig.Spine.committedBitTable
    have htake : (Dsig.Spine.lsbBits z.length i).take 6 =
        Dsig.Spine.lsbBits 6 (i % 64) := by
      have hlen6 : 6 ≤ z.length := by omega
      have go : ∀ (n m k : Nat), m ≤ n →
          (Dsig.Spine.lsbBits n k).take m = Dsig.Spine.lsbBits m (k % 2 ^ m) := by
        intro n m
        induction m generalizing n with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro k hmn
          cases n with
          | zero => omega
          | succ n =>
            simp only [Dsig.Spine.lsbBits, List.take_succ_cons, Nat.pow_succ]
            congr 1
            · have : (k % (2 ^ m * 2)) % 2 = k % 2 := by
                have h2 : 2 ∣ 2 ^ m * 2 := Nat.dvd_mul_left 2 (2 ^ m)
                exact Nat.mod_mod_of_dvd k h2
              simp only [this]
            · rw [ih n (k / 2) (by omega)]
              have : (k % (2 ^ m * 2)) / 2 = (k / 2) % 2 ^ m := by
                let q := k / 2 / 2 ^ m
                let r := k / 2 % 2 ^ m
                let b := k % 2
                have h1 : k = (2 ^ m * 2) * q + (2 * r + b) := by
                  have hdiv : 2 * (k / 2) + b = k := Nat.div_add_mod k 2
                  have hmod : 2 ^ m * q + r = k / 2 := Nat.div_add_mod (k / 2) (2 ^ m)
                  calc k = 2 * (k / 2) + b := hdiv.symm
                    _ = 2 * (2 ^ m * q + r) + b := by rw [← hmod]
                    _ = (2 ^ m * 2) * q + (2 * r + b) := by
                      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m), Nat.add_assoc]
                have hb : b < 2 := Nat.mod_lt _ (by decide)
                have hr : r < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
                have hrem : k % (2 ^ m * 2) = 2 * r + b := by
                  rw [congrArg (· % (2 ^ m * 2)) h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                rw [hrem, Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hb, Nat.add_zero]
              rw [this]
      exact go z.length 6 i hlen6
    have hdrop : (Dsig.Spine.lsbBits z.length i).drop 6 =
        Dsig.Spine.lsbBits (z.length - 6) (i / 64) := by
      have go : ∀ (n m k : Nat), m ≤ n →
          (Dsig.Spine.lsbBits n k).drop m = Dsig.Spine.lsbBits (n - m) (k / 2 ^ m) := by
        intro n m
        induction m generalizing n with
        | zero => intro k _; simp
        | succ m ih =>
          intro k hmn
          cases n with
          | zero => omega
          | succ n =>
            simp only [Dsig.Spine.lsbBits, List.drop_succ_cons]
            rw [ih n (k / 2) (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]
            congr 1; omega
      exact go z.length 6 i (by omega)
    rw [htake, hdrop, Dsig.Spine.bitsNat_lsbBits 6 (i % 64) (Nat.mod_lt _ (by decide)),
      Dsig.Spine.bitsNat_lsbBits (z.length - 6) (i / 64) (by
        have hpow : 2 ^ z.length = 64 * 2 ^ (z.length - 6) := by
          rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow] at hi; exact Nat.div_lt_of_lt_mul hi)]
    rfl
  rw [hL, hcodeSplit, hzSplit, Dsig.Spine.mle_append_split, Dsig.Spine.mle_append_split]
  apply Dsig.Spine.mle_congr_len
  intro bsLo hbsLo
  have h6 : bsLo.length = 6 := by rw [hlenLo] at hbsLo; exact hbsLo
  rw [Dsig.Spine.mle_append_split, Dsig.Spine.mle_append_split]
  rw [Dsig.Spine.ClaimBatch.mle_eq_twist zCol, Dsig.Spine.ClaimBatch.mle_eq_twist zRow]
  have hinnerL : (fun y => Dsig.Category.mle zRow (fun bsRow =>
      Dsig.Spine.committedBitTable (flat rb x)
        (bsLo ++ (Dsig.Spine.lsbBits zCol.length y ++ bsRow)))) =
      fun y => Twist.mle (fun u =>
        Dsig.Spine.committedBitTable (flat rb x)
          (bsLo ++ (Dsig.Spine.lsbBits rb y ++ Dsig.Spine.lsbBits f u))) zRow := by
    funext y
    rw [Dsig.Spine.ClaimBatch.mle_eq_twist zRow, hlenCol, hlenRow]
  have hinnerR : (fun u => Dsig.Category.mle zCol (fun bsCol =>
      Dsig.Spine.committedBitTable (codeWord f rb x)
        (bsLo ++ (Dsig.Spine.lsbBits zRow.length u ++ bsCol)))) =
      fun u => Twist.mle (fun y =>
        Dsig.Spine.committedBitTable (codeWord f rb x)
          (bsLo ++ (Dsig.Spine.lsbBits f u ++ Dsig.Spine.lsbBits rb y))) zCol := by
    funext u
    rw [Dsig.Spine.ClaimBatch.mle_eq_twist zCol, hlenCol, hlenRow]
  rw [hinnerL, hinnerR, Twist.mle_swap]
  apply Twist.mle_congr
  intro u hu
  rw [hlenRow] at hu
  apply Twist.mle_congr
  intro y hy
  rw [hlenCol] at hy
  unfold Dsig.Spine.committedBitTable codeWord
  have hdropL : (bsLo ++ (Dsig.Spine.lsbBits rb y ++ Dsig.Spine.lsbBits f u)).drop 6 =
      Dsig.Spine.lsbBits rb y ++ Dsig.Spine.lsbBits f u :=
    List.drop_left' h6
  have hdropR : (bsLo ++ (Dsig.Spine.lsbBits f u ++ Dsig.Spine.lsbBits rb y)).drop 6 =
      Dsig.Spine.lsbBits f u ++ Dsig.Spine.lsbBits rb y :=
    List.drop_left' h6
  have htakeL : (bsLo ++ (Dsig.Spine.lsbBits rb y ++ Dsig.Spine.lsbBits f u)).take 6 = bsLo := by
    rw [List.take_append_of_le_length (Nat.le_of_eq h6.symm), List.take_of_length_le (Nat.le_of_eq h6)]
  have htakeR : (bsLo ++ (Dsig.Spine.lsbBits f u ++ Dsig.Spine.lsbBits rb y)).take 6 = bsLo := by
    rw [List.take_append_of_le_length (Nat.le_of_eq h6.symm), List.take_of_length_le (Nat.le_of_eq h6)]
  rw [hdropL, hdropR, htakeL, htakeR, bitsNat_append, bitsNat_append,
    Dsig.Spine.lsbBits_length, Dsig.Spine.lsbBits_length,
    Dsig.Spine.bitsNat_lsbBits rb y hy, Dsig.Spine.bitsNat_lsbBits f u hu]
  have hidx : tableIndex f rb (u + 2 ^ f * y) = y + 2 ^ rb * u := by
    rw [Nat.add_comm u, Nat.mul_comm (2 ^ f) y, tableIndex_eq hy hu, Nat.mul_comm u, Nat.add_comm]
  rw [hidx]

/-- **Key corollary (`mle_zero_of_shippedLanes_zero`):**
Zero `shippedLanes` forces `Twist.mle (tableBitsAt tier p x) z = 0`, discharging `finalZero` of
`BankRow.bankRow_all_rounds_zero` directly from `LR = 0`. -/
theorem mle_zero_of_shippedLanes_zero (p : Row) (x : Table) (z : List tier.E)
    (hbit : p.bitVars = 6 + rowBits p + f0 p) (hz : z.length = p.bitVars)
    (hL : shippedLanes (f0 p) (rowBits p) z x = OpeningMask.zero) :
    Twist.mle (tableBitsAt tier p x) z = zero := by
  have hlen : (codePointList (rowBits p) (f0 p) z).length = p.bitVars := by
    unfold codePointList
    simp only [List.length_append, List.length_take, List.length_drop, hz]
    omega
  rw [mle_tableBits_eq_codePoint_mle p x z hbit hz,
    Dsig.Spine.mle_committedBitTable_eq_laneDot _ _ (by omega)]
  unfold Dsig.Spine.laneDot
  have htake6 : ((codePointList (rowBits p) (f0 p) z).take 6).length = 6 := by
    rw [List.length_take, hlen]; omega
  rw [Dsig.Spine.mle_congr_len _ _ (fun _ => zero)]
  · exact Dsig.Spine.ClaimBatch.mle_zero_fn _
  · intro bs hbs
    rw [htake6] at hbs
    have hu : Dsig.Spine.bitsNat bs < 64 := by
      have := Dsig.Spine.bitsNat_lt bs
      rwa [hbs] at this
    exact shippedLaneEval_zero_of_shippedLanes_zero (hz.trans hbit) hL _ hu

/-- Stage-0 early round messages `(c0_t, c2_t, e0_t, e1_t)` for `t < f0` (`4 * f0` `tier.E`
elements = `tier.words * 4 * f0` `GF2_64` limbs), given the coin-dependent linear weights `roundW` of
`stage_rounds_transpose`. -/
def shippedRounds (f0 rb : Nat) (roundW : Fin (4 * f0) → Nat → tier.E) (x : Table)
    (i : Fin (tier.words * 4 * f0)) : GF2_64 :=
  psum (2 ^ (f0 + rb)) fun c =>
    coeff (roundW ⟨i.val / tier.words, Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; exact i.isLt)⟩ c).val (i.val % tier.words) * codeWord f0 rb x c

theorem shippedRounds_fLinear (f0 rb : Nat) (roundW : Fin (4 * f0) → Nat → tier.E) :
    FLinear (shippedRounds f0 rb roundW) := by
  refine ⟨fun a b => ?_, fun s x => ?_⟩
  · funext i
    simp only [shippedRounds, OpeningMask.add, codeWord_add]
    rw [← psum_add]
    exact psum_congr _ _ _ fun c _ => by grind
  · funext i
    simp only [shippedRounds, smul, codeWord_smul]
    rw [← psum_mul_left]
    exact psum_congr _ _ _ fun c _ => by grind

private theorem roundLimb_lt {f0 r : Nat} (hr : r < 4 * f0) (l : Fin tier.words) :
    tier.words * r + l.val < tier.words * 4 * f0 := by
  rw [Nat.mul_assoc]
  exact limb_lt hr l

/-- Reconstruct a round entry from its consecutive little-endian limbs. -/
def roundElemOf (f0 rb : Nat) (roundW : Fin (4 * f0) → Nat → tier.E) (x : Table)
    (r : Fin (4 * f0)) : tier.E :=
  ofLimbs tier fun l =>
    shippedRounds f0 rb roundW x ⟨tier.words * r.val + l.val, roundLimb_lt r.isLt l⟩

theorem roundElemOf_eq_zero_iff (f0 rb : Nat) (roundW : Fin (4 * f0) → Nat → tier.E)
    (x : Table) (r : Fin (4 * f0)) :
    roundElemOf f0 rb roundW x r = zero ↔
      ∀ l : Fin tier.words, shippedRounds f0 rb roundW x
        ⟨tier.words * r.val + l.val, roundLimb_lt r.isLt l⟩ = 0 := by
  constructor
  · intro h l
    have hc := congrArg (fun a : tier.E => coeff a.val l.val) h
    change coeff (ofLimbs tier _).val l.val = coeff (List.replicate tier.words (zero : GF2_64)) l.val at hc
    rw [coeff_ofLimbs, Dsig.Spine.coeff_replicate_zero] at hc
    exact hc
  · intro h
    apply K.ext
    apply eq_of_peq_of_length_eq ((roundElemOf f0 rb roundW x r).2.trans (zero : tier.E).2.symm)
    intro l
    by_cases hl : l < tier.words
    · unfold roundElemOf
      rw [coeff_ofLimbs tier _ ⟨l, hl⟩, h ⟨l, hl⟩]
      exact (Dsig.Spine.coeff_replicate_zero l tier.words).symm
    · rw [coeff_of_length_le _ _ (by rw [(roundElemOf f0 rb roundW x r).2]; exact Nat.le_of_not_lt hl),
          coeff_of_length_le _ _ (by rw [(zero : tier.E).2]; exact Nat.le_of_not_lt hl)]

/-- Full Stage-0 early view `LR` (`tier.bits + tier.words * 4 * f0` `GF2_64` words): the packed lane words
followed by the `tier.words * 4 * f0` words of the `f0` fold rounds' `(c0, c2, e0, e1)`. -/
def shippedLR (f0 rb : Nat) (z : List tier.E) (roundW : Fin (4 * f0) → Nat → tier.E)
    (x : Table) (i : Fin (tier.bits + tier.words * 4 * f0)) : GF2_64 :=
  if h : i.val < tier.bits then shippedLanes f0 rb z x ⟨i.val, h⟩
  else shippedRounds f0 rb roundW x ⟨i.val - tier.bits, by omega⟩

theorem shippedLR_fLinear (f0 rb : Nat) (z : List tier.E)
    (roundW : Fin (4 * f0) → Nat → tier.E) :
    FLinear (shippedLR f0 rb z roundW) := by
  refine ⟨fun a b => ?_, fun s x => ?_⟩
  · funext i
    simp only [OpeningMask.add, shippedLR]
    split
    · exact congrFun ((shippedLanes_fLinear f0 rb z).1 a b) _
    · exact congrFun ((shippedRounds_fLinear f0 rb roundW).1 a b) _
  · funext i
    simp only [smul, shippedLR]
    split
    · exact congrFun ((shippedLanes_fLinear f0 rb z).2 s x) _
    · exact congrFun ((shippedRounds_fLinear f0 rb roundW).2 s x) _

/-! ### Exact `BinPcsVerify.claimGo` relation & H3 from `general_position` -/

private theorem affNext_zero_step (a b : tier.E) :
    Dsig.Spine.affNext true
      (Dsig.Spine.BinPcsVerify.qOf zero (zero, zero))
      (Dsig.Spine.BinPcsVerify.eOf (zero, zero)) a b = zero := by
  simp only [Dsig.Spine.affNext, ↓reduceIte, Dsig.Spine.BinPcsVerify.qOf,
    Dsig.Spine.BinPcsVerify.eOf, UniPoly.eval, UniPoly.evalCoeffs]
  field_alg

private theorem affNext_last_c0 (c0 a b : tier.E) :
    Dsig.Spine.affNext true
      (Dsig.Spine.BinPcsVerify.qOf zero (c0, zero))
      (Dsig.Spine.BinPcsVerify.eOf (zero, zero)) a b = c0 := by
  simp only [Dsig.Spine.affNext, ↓reduceIte, Dsig.Spine.BinPcsVerify.qOf,
    Dsig.Spine.BinPcsVerify.eOf, UniPoly.eval, UniPoly.evalCoeffs]
  field_alg

private theorem claimGo_zero_prefix (pf : Dsig.Spine.BinPcsVerify.ProofAt tier.E) (tf : Nat) :
    ∀ (i : Nat) (rs : List (tier.E × tier.E)),
      i + rs.length ≤ tf →
      (∀ t, i ≤ t → t < i + rs.length →
        pf.sumcheck.getD t (zero, zero) = (zero, zero) ∧
        pf.terms.getD t (zero, zero) = (zero, zero)) →
      Dsig.Spine.BinPcsVerify.claimGo pf tf i zero rs = zero
  | _, [], _, _ => rfl
  | i, x :: rs, htf, hzero => by
    have hi : i < tf := by simp at htf; omega
    obtain ⟨hs, ht⟩ := hzero i (Nat.le_refl _) (by simp)
    simp only [Dsig.Spine.BinPcsVerify.claimGo, decide_eq_true hi, hs, ht, affNext_zero_step]
    exact claimGo_zero_prefix pf tf (i + 1) rs (by simp at htf ⊢; omega)
      (fun t h1 h2 => hzero t (by omega) (by simp at h2 ⊢; omega))

private theorem claimGo_append (pf : Dsig.Spine.BinPcsVerify.ProofAt tier.E) (tf : Nat) :
    ∀ (i : Nat) (c : tier.E) (xs ys : List (tier.E × tier.E)),
      Dsig.Spine.BinPcsVerify.claimGo pf tf i c (xs ++ ys) =
        Dsig.Spine.BinPcsVerify.claimGo pf tf (i + xs.length)
          (Dsig.Spine.BinPcsVerify.claimGo pf tf i c xs) ys
  | i, c, [], ys => by simp [Dsig.Spine.BinPcsVerify.claimGo]
  | i, c, x :: xs, ys => by
    simp only [List.cons_append, Dsig.Spine.BinPcsVerify.claimGo, List.length_cons]
    rw [claimGo_append pf tf (i + 1) _ xs ys, show i + 1 + xs.length = i + (xs.length + 1) by omega]

private theorem list_split_last {α : Type} :
    ∀ (l : List α), 1 ≤ l.length → ∃ (init : List α) (last : α), init.length = l.length - 1 ∧ l = init ++ [last]
  | [], h => by simp at h
  | [x], _ => ⟨[], x, rfl, rfl⟩
  | x :: y :: xs, _ => by
    obtain ⟨init, last, hlen, heq⟩ := list_split_last (y :: xs) (by simp)
    exact ⟨x :: init, last, by simp [hlen], by simp [heq]⟩

/-- **Exact verifier sum-check relation on `BinPcsVerify.claimGo` (`claimGo_eq_last_c0`):**
When the incoming claim is `0`, rounds `0 .. f0 - 2` vanish, and `c2 = e0 = e1 = 0` in the final
stage-0 round `f0 - 1`, the claim after `f0` fold rounds equals `(pf.sumcheck[f0 - 1]).1` (`c0`),
the exact limbs dropped by `UniformPlan::general_position`. -/
theorem claimGo_eq_last_c0 (pf : Dsig.Spine.BinPcsVerify.ProofAt tier.E) (tf f0 : Nat)
    (hf0 : 1 ≤ f0) (htf : f0 ≤ tf) (rs : List (tier.E × tier.E)) (hrs : rs.length = f0)
    (hprev : ∀ t, t < f0 - 1 →
      pf.sumcheck.getD t (zero, zero) = (zero, zero) ∧
      pf.terms.getD t (zero, zero) = (zero, zero))
    (hlastC2 : (pf.sumcheck.getD (f0 - 1) (zero, zero)).2 = zero)
    (hlastT : pf.terms.getD (f0 - 1) (zero, zero) = (zero, zero)) :
    Dsig.Spine.BinPcsVerify.claimGo pf tf 0 zero rs =
      (pf.sumcheck.getD (f0 - 1) (zero, zero)).1 := by
  obtain ⟨init, last, hdl, hsplit⟩ := list_split_last rs (by omega)
  rw [hrs] at hdl
  rw [hsplit, claimGo_append, Nat.zero_add, hdl]
  rw [claimGo_zero_prefix pf tf 0 init (by omega) (fun t _ ht => hprev t (by omega))]
  simp only [Dsig.Spine.BinPcsVerify.claimGo, decide_eq_true (show f0 - 1 < tf by omega), hlastT]
  have hpair : pf.sumcheck.getD (f0 - 1) (zero, zero) =
      ((pf.sumcheck.getD (f0 - 1) (zero, zero)).1, zero) := by
    cases hp : pf.sumcheck.getD (f0 - 1) (zero, zero) with
    | mk a b =>
      simp only [hp] at hlastC2
      subst hlastC2
      rfl
  rw [hpair, affNext_last_c0]

/-- Column-index map skipping the dependent limbs of `c0_{f0-1}` at offset
`tier.bits + tier.words * 4 * (f0 - 1)` (`pcs_uniform.rs`: `c0 = need - 4 * E::WORDS`). -/
def dropLastC0 (tier : ExtWidth) (f0 i : Nat) : Nat :=
  if i < tier.bits + tier.words * 4 * (f0 - 1) then i else i + tier.words

theorem dropLastC0_lt {f0 i : Nat} (hf0 : 1 ≤ f0) (hi : i < tier.bits + tier.words * 4 * f0 - tier.words) :
    dropLastC0 tier f0 i < tier.bits + tier.words * 4 * f0 := by
  have := Nat.mul_le_mul_left (tier.words * 4) (show f0 - 1 + 1 ≤ f0 by omega)
  rw [Nat.mul_succ] at this
  unfold dropLastC0; split <;> omega

/-- The `(tier.bits + tier.words * 4 * f0 - tier.words) × total` dropped-column matrix checked by `UniformPlan::general_position`. -/
noncomputable def gpMatrix (f0 rb : Nat) (z : List tier.E)
    (roundW : Fin (4 * f0) → Nat → tier.E) (hf0 : 1 ≤ f0)
    {γ κ : Nat → GF2_64} {rows J q : Nat} {X : Nat → GF2_64}
    {c0 c1 : Nat → Fin tier.words → GF2_64} {total : Nat}
    (F : SyzygyFamily γ κ rb rows J q X c0 c1 total) (i m : Nat) : GF2_64 :=
  if h : i < tier.bits + tier.words * 4 * f0 - tier.words then
    shippedLR f0 rb z roundW (F.member m) ⟨dropLastC0 tier f0 i, dropLastC0_lt (tier := tier) hf0 h⟩
  else 0

/-- **H3 discharged from `UniformPlan::general_position` (`h3_of_general_position`):**
If `RowRank.eliminate` finds `tier.bits + tier.words * 4 * f0 - tier.words` pivots on the dropped syzygy-family matrix `gpMatrix`
and the stage-0 sum-check ends at a stage-1 claim determined by `stage x` (vanishing when `stage x = 0`),
then `KernelReachesEarlyKer` holds for the shipped `(tableBlockFib, stage, shippedLR, W)`. -/
theorem h3_of_general_position {KW : Type}
    (f0 rb rows J q total tf : Nat) (hf0 : 1 ≤ f0) (htf : f0 ≤ tf) (hq : q ≤ 2 ^ rb) (hJ : J ≤ rows)
    (γ κ : Nat → GF2_64) (hκ : ∀ t, t < rb → κ t ≠ 0) (X : Nat → GF2_64)
    (c0 c1 : Nat → Fin tier.words → GF2_64)
    (z : List tier.E) (hz : z.length = 6 + rb + f0)
    (roundW : Fin (4 * f0) → Nat → tier.E)
    (W : Table → KW → GF2_64)
    (pfOf : Table → Dsig.Spine.BinPcsVerify.ProofAt tier.E)
    (η α : tier.E) (rs : List (tier.E × tier.E)) (hrs : rs.length = f0)
    (hpfLanes : ∀ x u, u < 64 →
      Dsig.Spine.BinPcsVerify.laneEvalsOf (pfOf x) 0 u = shippedLaneEval f0 rb z x u)
    (hpfSum : ∀ x t, (ht : t < f0) →
      (pfOf x).sumcheck.getD t (zero, zero) =
        (roundElemOf f0 rb roundW x ⟨4 * t + 0, by omega⟩,
         roundElemOf f0 rb roundW x ⟨4 * t + 1, by omega⟩))
    (hpfTerms : ∀ x t, (ht : t < f0) →
      (pfOf x).terms.getD t (zero, zero) =
        (roundElemOf f0 rb roundW x ⟨4 * t + 2, by omega⟩,
         roundElemOf f0 rb roundW x ⟨4 * t + 3, by omega⟩))
    (hstageEnd : ∀ x, W x = OpeningMask.zero → stage γ κ rb rows c0 c1 x = OpeningMask.zero →
      Dsig.Spine.BinPcsVerify.claimGo (pfOf x) tf 0
        (Dsig.Spine.BinPcsVerify.sigmaOf (pfOf x) 1 η α) rs = zero)
    (F : SyzygyFamily γ κ rb rows J q X c0 c1 total)
    (hgp : (Dsig.Crypto.RowRank.eliminate (tier.bits + tier.words * 4 * f0 - tier.words) total
      (gpMatrix f0 rb z roundW hf0 F)).2.length = tier.bits + tier.words * 4 * f0 - tier.words)
    (hW : OpeningMask.Additive W) (hWrow : VanishesOn (uniRow rows J) W) :
    KernelReachesEarlyKer (uniRow rows J)
      (tableBlockFib rows γ κ rb q X)
      (stage γ κ rb rows c0 c1)
      (shippedLR f0 rb z roundW) W := by
  have size := Nat.mul_le_mul_left (tier.words * 4) (show f0 - 1 + 1 ≤ f0 by omega)
  rw [Nat.mul_succ] at size
  intro x hxW hxF hxS
  let target : Fin (tier.bits + tier.words * 4 * f0 - tier.words) → GF2_64 :=
    fun i => shippedLR f0 rb z roundW x ⟨dropLastC0 tier f0 i.val, dropLastC0_lt (tier := tier) hf0 i.isLt⟩
  obtain ⟨a, ha⟩ := coupling_solve gf2_64_two_eq_zero (tier.bits + tier.words * 4 * f0 - tier.words) total
    (gpMatrix f0 rb z roundW hf0 F) hgp target
  let corr : Table := linComb total a (fun m => F.member m.val)
  have hcorrSupp : Supp (uniRow rows J) corr :=
    supp_linComb (uniRow rows J) total a (fun m => F.member m.val) (fun m => F.member_supp m.val)
  have hcorrF : tableBlockFib rows γ κ rb q X corr = OpeningMask.zero := by
    rw [fLinear_linComb (tableBlockFib_fLinear rows γ κ rb q X)]
    funext k
    rw [rsum_congr (g := fun _ => (0 : GF2_64)), UniformZkWholeProofHvzk.rsum_zero]; · rfl
    · intro m; rw [F.member_fib hκ hq hJ m.val]; simp only [OpeningMask.zero]; grind
  have hcorrS : stage γ κ rb rows c0 c1 corr = OpeningMask.zero := by
    rw [fLinear_linComb (stage_fLinear γ κ rb rows c0 c1)]
    funext p
    rw [rsum_congr (g := fun _ => (0 : GF2_64)), UniformZkWholeProofHvzk.rsum_zero]; · rfl
    · intro m; rw [F.member_stage hκ hq hJ m.isLt]; simp only [OpeningMask.zero]; grind
  have hsumLR : ∀ i : Fin (tier.bits + tier.words * 4 * f0 - tier.words),
      shippedLR f0 rb z roundW (OpeningMask.add x corr) ⟨dropLastC0 tier f0 i.val, dropLastC0_lt (tier := tier) hf0 i.isLt⟩ = 0 := by
    intro i
    rw [(shippedLR_fLinear f0 rb z roundW).1 x corr]
    simp only [OpeningMask.add]
    rw [fLinear_linComb (shippedLR_fLinear f0 rb z roundW)]
    dsimp only
    have hai := ha i
    simp only [gpMatrix, i.isLt, ↓reduceDIte, target] at hai
    have hcomm : rsum total (fun m => a m * shippedLR f0 rb z roundW (F.member m.val)
        ⟨dropLastC0 tier f0 i.val, dropLastC0_lt (tier := tier) hf0 i.isLt⟩) =
        rsum total (fun m => shippedLR f0 rb z roundW (F.member m.val)
          ⟨dropLastC0 tier f0 i.val, dropLastC0_lt (tier := tier) hf0 i.isLt⟩ * a m) :=
      rsum_congr fun m => by grind
    rw [hcomm, hai]
    have h2 := gf2_64_two_eq_zero
    grind
  let x' := OpeningMask.add x corr
  have hx'W : W x' = OpeningMask.zero := by
    rw [hWrow.map_add_supp hW x corr hcorrSupp, hxW]
  have hx'S : stage γ κ rb rows c0 c1 x' = OpeningMask.zero := by
    rw [stage_additive, hxS, hcorrS, OpeningMask.add_zero_zero]
  have hx'Lanes : shippedLanes f0 rb z x' = OpeningMask.zero := by
    funext k
    have hi := hsumLR ⟨k.val, by omega⟩
    have hd : dropLastC0 tier f0 k.val = k.val := by unfold dropLastC0; split <;> omega
    have hlt : k.val < tier.bits := k.isLt
    simp only [shippedLR, hd, hlt, ↓reduceDIte] at hi
    exact hi
  have hx'Prev : ∀ t, t < f0 - 1 →
      (pfOf x').sumcheck.getD t (zero, zero) = (zero, zero) ∧
      (pfOf x').terms.getD t (zero, zero) = (zero, zero) := by
    intro t ht
    rw [hpfSum x' t (by omega), hpfTerms x' t (by omega)]
    have hslot : ∀ s : Nat, (hs : s < 4) → roundElemOf f0 rb roundW x' ⟨4 * t + s, by omega⟩ = zero := by
      intro s hs
      rw [roundElemOf_eq_zero_iff]
      intro l
      have prev := roundLimb_lt (f0 := f0 - 1) (r := 4 * t + s) (by omega) l
      have idx_lt : tier.bits + tier.words * (4 * t + s) + l.val < tier.bits + tier.words * 4 * (f0 - 1) := by omega
      have hi := hsumLR ⟨tier.bits + tier.words * (4 * t + s) + l.val, by omega⟩
      have hd : dropLastC0 tier f0 (tier.bits + tier.words * (4 * t + s) + l.val) = tier.bits + tier.words * (4 * t + s) + l.val := by
        unfold dropLastC0; simp [idx_lt]
      have hge : ¬ (tier.bits + tier.words * (4 * t + s) + l.val < tier.bits) := by omega
      simp only [shippedLR, hd, hge, ↓reduceDIte] at hi
      simpa only [show tier.bits + tier.words * (4 * t + s) + l.val - tier.bits = tier.words * (4 * t + s) + l.val by omega] using hi
    exact ⟨by rw [hslot 0 (by decide), hslot 1 (by decide)],
           by rw [hslot 2 (by decide), hslot 3 (by decide)]⟩
  have hslotLast : ∀ s : Nat, 1 ≤ s → (hs4 : s < 4) →
      roundElemOf f0 rb roundW x' ⟨4 * (f0 - 1) + s, by omega⟩ = zero := by
    intro s hs1 hs4
    rw [roundElemOf_eq_zero_iff]
    intro l
    have slotBound := limb_lt (n := 3) (i := s - 1) (by omega) l
    let idx := tier.bits + tier.words * 4 * (f0 - 1) + tier.words * (s - 1) + l.val
    have hi := hsumLR ⟨idx, by dsimp only [idx]; omega⟩
    have hnot : ¬ idx < tier.bits + tier.words * 4 * (f0 - 1) := by dsimp only [idx]; omega
    have hd : dropLastC0 tier f0 idx = idx + tier.words := by unfold dropLastC0; simp [hnot]
    have hge : ¬ (idx + tier.words < tier.bits) := by dsimp only [idx]; omega
    simp only [shippedLR, hd, hge, ↓reduceDIte] at hi
    have hsub : idx + tier.words - tier.bits = tier.words * (4 * (f0 - 1) + s) + l.val := by
      dsimp only [idx]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_sub tier.words s 1, Nat.mul_one]
      have := Nat.mul_le_mul_left tier.words hs1
      rw [Nat.mul_one] at this
      omega
    simpa only [hsub] using hi
  have hx'LastC2 : ((pfOf x').sumcheck.getD (f0 - 1) (zero, zero)).2 = zero := by
    rw [hpfSum x' (f0 - 1) (by omega)]
    exact hslotLast 1 (by decide) (by decide)
  have hx'LastT : (pfOf x').terms.getD (f0 - 1) (zero, zero) = (zero, zero) := by
    rw [hpfTerms x' (f0 - 1) (by omega)]
    rw [hslotLast 2 (by decide) (by decide), hslotLast 3 (by decide) (by decide)]
  have hlastC0_zero : roundElemOf f0 rb roundW x' ⟨4 * (f0 - 1) + 0, by omega⟩ = zero := by
    have hsig := sigmaOf_zero_of_shippedLanes_zero hz hx'Lanes (pfOf x') (hpfLanes x') η α
    have hend := hstageEnd x' hx'W hx'S
    rw [hsig] at hend
    have hgo := claimGo_eq_last_c0 (pfOf x') tf f0 hf0 htf rs hrs hx'Prev hx'LastC2 hx'LastT
    rw [hgo, hpfSum x' (f0 - 1) (by omega)] at hend
    exact hend
  have hlastC0_limbs : ∀ l : Fin tier.words,
      shippedRounds f0 rb roundW x' ⟨tier.words * (4 * (f0 - 1) + 0) + l.val, roundLimb_lt (by omega) l⟩ = 0 :=
    (roundElemOf_eq_zero_iff f0 rb roundW x' ⟨4 * (f0 - 1) + 0, by omega⟩).mp hlastC0_zero
  refine ⟨corr, hcorrSupp, hcorrF, hcorrS, ?_⟩
  funext i
  simp only [OpeningMask.zero]
  by_cases h1 : i.val < tier.bits + tier.words * 4 * (f0 - 1)
  · have hi := hsumLR ⟨i.val, by omega⟩
    have hd : dropLastC0 tier f0 i.val = i.val := by unfold dropLastC0; simp [h1]
    simpa only [hd, Fin.eta] using hi
  · by_cases h2 : i.val < tier.bits + tier.words * 4 * (f0 - 1) + tier.words
    · have hge : ¬ i.val < tier.bits := by omega
      unfold shippedLR
      simp only [hge, ↓reduceDIte]
      have hl := hlastC0_limbs ⟨i.val - (tier.bits + tier.words * 4 * (f0 - 1)), by omega⟩
      have heq : tier.words * (4 * (f0 - 1) + 0) + (i.val - (tier.bits + tier.words * 4 * (f0 - 1))) = i.val - tier.bits := by rw [Nat.add_zero, ← Nat.mul_assoc]; omega
      simpa only [heq] using hl
    · have hi := hsumLR ⟨i.val - tier.words, by omega⟩
      have hnot : ¬ (i.val - tier.words < tier.bits + tier.words * 4 * (f0 - 1)) := by omega
      have hd : dropLastC0 tier f0 (i.val - tier.words) = i.val := by unfold dropLastC0; simp [hnot]; omega
      simpa only [hd, Fin.eta] using hi

/-- **H4 discharged from `pad_row_rank` (`h4_of_pad_row_rank`) with zero lifted-table hypotheses:**
Given a pad-null basis `ν` of `mlRead s` on the `q` opened points, `hiNe`, `pad_row_rank == tier.bits`,
H2 (`RowsReachStage`), and H3 (`KernelReachesEarlyKer`), lifts each `rowTable u (ν j)` for bank
rows `u < B_rows` and proves BOTH `PadKernelReachesCoupling` onto all `tier.words * B_rows` bank-row limbs
AND strict vanishing on every data-piece row `B_rows ≤ v < 2^f0 - J`. -/
theorem bankRow_shift_off_data {KS KL KW : Type} {q : Nat}
    (B : BatchInputs tier) (B_rows J d : Nat)
    (γ κ_norm : Nat → GF2_64) (X : Nat → GF2_64)
    (hB : B_rows ≤ rows B.plan - J)
    (hw : width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (hiNe : ∀ r ∈ (B.point.toList.drop (6 + width B.plan)).take
      (rowBits B.plan - width B.plan), r ≠ one)
    (ν : Nat → Nat → GF2_64)
    (hνSupp : ∀ j y, 2 ^ width B.plan ≤ y → ν j y = 0)
    (hνKer : ∀ j i, i < q →
      mlRead (width B.plan)
        (fun t => κ_norm t * Dsig.Crypto.PadsInterpolation.subspacePoly γ t (X i)) (ν j) = 0)
    (pivot : (Dsig.Crypto.RowRank.eliminate tier.bits d (padRowMatrix B ν)).2.length = tier.bits)
    {S : Table → KS → GF2_64} {LR : Table → KL → GF2_64} {W : Table → KW → GF2_64}
    (hs : FLinear S) (hl : FLinear LR)
    (hWu : VanishesOn (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J)) W)
    (hrows : RowsReachStage (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X) S)
    (hearly : KernelReachesEarlyKer (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X) S LR W)
    (target : Fin (tier.words * B_rows) → GF2_64) :
    ∃ u_ker : Table,
      Supp (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J)) u_ker ∧
      (∀ v, B_rows ≤ v → v < rows B.plan - J → ∀ y, u_ker (v, y) = 0) ∧
      tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X u_ker = OpeningMask.zero ∧
      S u_ker = OpeningMask.zero ∧ LR u_ker = OpeningMask.zero ∧ W u_ker = OpeningMask.zero ∧
      bankRowLimbs B B_rows u_ker = target := by
  let pad := dataRowPad (rows B.plan) J (width B.plan)
  let row := uniRow (rows B.plan) J
  let Fib := tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X
  have hf : FLinear Fib := tableBlockFib_fLinear _ _ _ _ _ _
  have rowFibZero (u : Nat) (hu : u < B_rows) (k : Nat) :
      Fib (rowTable u (ν k)) = OpeningMask.zero := by
    funext p
    simp only [Fib, tableBlockFib, blockFib, OpeningMask.zero]
    split
    · split
      · rename_i hq
        by_cases hpu : p.1 = u
        · subst hpu
          have hfn : (fun y => rowTable p.1 (ν k) (p.1, y)) = ν k := by funext y; simp [rowTable]
          rw [hfn, show rowBits B.plan = width B.plan + (rowBits B.plan - width B.plan) by omega,
            mlRead_pad_block _ (width B.plan) (ν k) (hνSupp k), hνKer k p.2 hq]
          grind
        · have hfn : (fun y => rowTable u (ν k) (p.1, y)) = fun _ => 0 := by funext y; simp [rowTable, hpu]
          rw [hfn, mlRead_zero]
      · rfl
    · rfl
  have rowPadSupp (u : Nat) (hu : u < B_rows) (k : Nat) : Supp pad (rowTable u (ν k)) := by
    intro p hp
    simp only [pad, dataRowPad, decide_eq_false_iff_not, not_and] at hp
    unfold rowTable
    by_cases hpu : p.1 = u
    · subst hpu
      simp only [↓reduceIte]
      exact hνSupp k p.2 (Nat.le_of_not_lt (hp (by omega)))
    · simp only [hpu, ↓reduceIte]
  have lift (u : Nat) (hu : u < B_rows) (k : Nat) :=
    compensate_table hf.1 hs.1 hWu hrows hearly (rowTable u (ν k)) (rowPadSupp u hu k) (rowFibZero u hu k)
  let κ (u k : Nat) : Table :=
    if hu : u < B_rows then Classical.choose (lift u hu k) else OpeningMask.zero
  have hquiet : ∀ u, u < B_rows → ∀ j, j < d →
      Supp (uniform (fun k => decide (k.1 < B_rows ∧ k.2 < 2 ^ width B.plan)) row) (κ u (j / 64)) ∧
      Fib (κ u (j / 64)) = OpeningMask.zero ∧
      S (κ u (j / 64)) = OpeningMask.zero ∧
      LR (κ u (j / 64)) = OpeningMask.zero := by
    intro u hu j _
    have hsp := Classical.choose_spec (lift u hu (j / 64))
    simp only [κ, dite_eq_left hu]
    refine ⟨?_, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩
    intro a ha
    simp only [uniform, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ha
    rw [hsp.2.2.2.2.2 a ha.2]
    unfold rowTable
    by_cases hau : a.1 = u
    · subst hau
      simp only [↓reduceIte]
      exact hνSupp (j / 64) a.2 (Nat.le_of_not_lt (fun hy => ha.1 ⟨hu, hy⟩))
    · simp [hau]
  have honBank : ∀ u, u < B_rows → ∀ j, j < d → ∀ v, v < B_rows → ∀ y, y < 2 ^ rowBits B.plan →
      κ u (j / 64) (v, y) = rowTable u (ν (j / 64)) (v, y) := by
    intro u hu j _ v hv y _
    simp only [κ, dite_eq_left hu]
    exact (Classical.choose_spec (lift u hu (j / 64))).2.2.2.2.2 (v, y)
      (by simp [uniRow]; omega)
  let bankPad : Nat × Nat → Bool := fun k => decide (k.1 < B_rows ∧ k.2 < 2 ^ width B.plan)
  obtain ⟨u_ker, huSupp, huF, huS, huL, huC⟩ :=
    bankRow_h4_of_pad_rank B B_rows d ν κ hνSupp hw fit hiNe pivot (uniform bankPad row)
      hf hs hl hquiet honBank target
  have huSuppFull : Supp (uniform pad row) u_ker := by
    intro a ha
    apply huSupp a
    simp only [uniform, pad, bankPad, dataRowPad, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ha ⊢
    exact ⟨fun ⟨h1, h2⟩ => ha.1 ⟨by omega, h2⟩, ha.2⟩
  refine ⟨u_ker, huSuppFull, ?_, huF, huS, huL, hWu u_ker huSuppFull, huC⟩
  intro v hv1 hv2 y
  apply huSupp (v, y)
  simp only [uniform, bankPad, row, uniRow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨fun ⟨h, _⟩ => by omega, fun ⟨h, _⟩ => by omega⟩

theorem h4_of_pad_row_rank {KS KL KW : Type} {q : Nat}
    (B : BatchInputs tier) (B_rows J d : Nat)
    (γ κ_norm : Nat → GF2_64) (X : Nat → GF2_64)
    (hB : B_rows ≤ rows B.plan - J)
    (hw : width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (hiNe : ∀ r ∈ (B.point.toList.drop (6 + width B.plan)).take
      (rowBits B.plan - width B.plan), r ≠ one)
    (ν : Nat → Nat → GF2_64)
    (hνSupp : ∀ j y, 2 ^ width B.plan ≤ y → ν j y = 0)
    (hνKer : ∀ j i, i < q →
      mlRead (width B.plan)
        (fun t => κ_norm t * Dsig.Crypto.PadsInterpolation.subspacePoly γ t (X i)) (ν j) = 0)
    (pivot : (Dsig.Crypto.RowRank.eliminate tier.bits d (padRowMatrix B ν)).2.length = tier.bits)
    {S : Table → KS → GF2_64} {LR : Table → KL → GF2_64} {W : Table → KW → GF2_64}
    (hs : FLinear S) (hl : FLinear LR)
    (hWu : VanishesOn (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J)) W)
    (hrows : RowsReachStage (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X) S)
    (hearly : KernelReachesEarlyKer (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X) S LR W) :
    PadKernelReachesCoupling
      (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J))
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X)
      S LR (bankRowLimbs B B_rows) := fun target => by
  obtain ⟨u, h1, _, h2, h3, h4, _, h5⟩ :=
    bankRow_shift_off_data B B_rows J d γ κ_norm X hB hw fit hiNe ν hνSupp hνKer pivot hs hl hWu
      hrows hearly target
  exact ⟨u, h1, h2, h3, h4, h5⟩

/-! ## 4. Claim-Batch Query Recurrence (`batchEvalGo`) & Whole-Protocol `ZKU1` Bijection -/

private theorem ext_twice (a : tier.E) : add a a = zero := by
  apply Dsig.Spine.extBit_inj
  intro k _
  rw [Dsig.Spine.extBit_add, Dsig.Spine.extBit_zero, Bool.xor_self]

private theorem gf64_add_assoc (a b c : GF2_64) : a + (b + c) = (a + b) + c := by grind

private theorem gf64_add_zero (a : GF2_64) : a + 0 = a := by grind

private theorem gf64_add_self (a : GF2_64) : a + a = 0 :=
  Dsig.Crypto.CosetZkBaseFold.char2_add_self gf2_64_two_eq_zero a

private theorem gf64_cancel_data (d0 d1 b0 bΔ : GF2_64) :
    d1 + (b0 + bΔ) = (d0 + b0) + (((d0 + d1) + bΔ) + 0) := by
  have := gf64_add_self d0
  grind

private theorem gf64_cancel_pad (x u : GF2_64) :
    x + u = x + ((0 + 0) + u) := by grind

/-- Exact claim-batch linear query recurrence from `claim_batch.rs:685-690`:
`hid_claim ← m0 + (hid_claim + m2 + m2 * r) * r` across all rounds `r ∈ rs`. -/
def batchEvalGo (bat : Nat → tier.E) : Nat → tier.E → List tier.E → tier.E
  | _, cur, [] => cur
  | j, cur, r :: rs =>
    batchEvalGo bat (j + 1)
      (add (bat (2 * j)) (mul (add (add cur (bat (2 * j + 1))) (mul (bat (2 * j + 1)) r)) r)) rs

theorem batchEvalGo_add (b1 b2 : Nat → tier.E) :
    ∀ (j : Nat) (c1 c2 : tier.E) (rs : List tier.E),
      batchEvalGo (fun k => add (b1 k) (b2 k)) j (add c1 c2) rs =
        add (batchEvalGo b1 j c1 rs) (batchEvalGo b2 j c2 rs)
  | _, _, _, [] => rfl
  | j, c1, c2, r :: rs => by
    simp only [batchEvalGo]
    have hstep :
        add (add (b1 (2 * j)) (b2 (2 * j)))
          (mul (add (add (add c1 c2) (add (b1 (2 * j + 1)) (b2 (2 * j + 1))))
            (mul (add (b1 (2 * j + 1)) (b2 (2 * j + 1))) r)) r) =
        add (add (b1 (2 * j)) (mul (add (add c1 (b1 (2 * j + 1))) (mul (b1 (2 * j + 1)) r)) r))
            (add (b2 (2 * j)) (mul (add (add c2 (b2 (2 * j + 1))) (mul (b2 (2 * j + 1)) r)) r)) := by
      field_alg
    rw [hstep, batchEvalGo_add b1 b2 (j + 1) _ _ rs]

/-- Evaluating `batchEvalGo` on the honest clear round messages `clear B x` telescopes to `stateAt`. -/
theorem batchEvalGo_clear_eq_stateAt (B : BatchInputs tier) (x : Table) :
    ∀ (k : Nat), k ≤ B.plan.bitVars →
      batchEvalGo (clear B x) k (stateAt B x k) (B.point.toList.drop k) =
        stateAt B x B.plan.bitVars := by
  intro k hk
  have go : ∀ (m j : Nat), j + m = B.plan.bitVars →
      batchEvalGo (clear B x) j (stateAt B x j) (B.point.toList.drop j) =
        stateAt B x B.plan.bitVars := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj' : j = B.plan.bitVars := by omega
      subst hj'
      have hd : B.point.toList.drop B.plan.bitVars = [] := List.drop_of_length_le (by simp)
      rw [hd]; rfl
    | succ m ih =>
      intro j hj
      have hjlt : j < B.point.toList.length := by rw [Vector.length_toList]; omega
      have hdrop : B.point.toList.drop j = B.point.toList[j]'hjlt :: B.point.toList.drop (j + 1) :=
        List.drop_eq_getElem_cons hjlt
      rw [hdrop, batchEvalGo]
      let r := B.point.toList[j]'hjlt
      let rs := B.point.toList.take j
      have hlt : rs.length < B.plan.bitVars := by
        simp only [rs, List.length_take, Vector.length_toList]; omega
      have hsplit := Dsig.Spine.HonestRounds.honestSum_split B.plan.bitVars
        (weight B) (tableBitsAt tier B.plan x) rs hlt
      have he0 := Dsig.Spine.HonestRounds.honestPoly_eval B.plan.bitVars
        (weight B) (tableBitsAt tier B.plan x) rs hlt zero
      have he1 := Dsig.Spine.HonestRounds.honestPoly_eval B.plan.bitVars
        (weight B) (tableBitsAt tier B.plan x) rs hlt one
      have her := Dsig.Spine.HonestRounds.honestPoly_eval B.plan.bitVars
        (weight B) (tableBitsAt tier B.plan x) rs hlt r
      let g := Dsig.Spine.HonestRounds.honestPoly B.plan.bitVars
        (weight B) (tableBitsAt tier B.plan x) rs
      have hlen : g.coeffs.length = 3 := Dsig.Spine.HonestRounds.honestPoly_length _ _ _ _
      have hsum : add (g.eval zero) (g.eval one) = stateAt B x j := by
        rw [he0, he1]; exact hsplit.symm
      have hnext : g.eval r = stateAt B x (j + 1) := by
        rw [her]
        unfold stateAt
        have htake : B.point.toList.take (j + 1) = rs ++ [r] :=
          List.take_succ_eq_append_getElem hjlt
        rw [htake]
      have hgeval : add (clear B x (2 * j))
          (mul (add (add (stateAt B x j) (clear B x (2 * j + 1)))
            (mul (clear B x (2 * j + 1)) r)) r) = g.eval r := by
        simp only [clear, show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega,
          show (2 * j + 1) % 2 ≠ 0 by omega, show (2 * j + 1) / 2 = j by omega, ↓reduceIte]
        change add (g.coeffs.getD 0 zero)
          (mul (add (add (stateAt B x j) (g.coeffs.getD 2 zero))
            (mul (g.coeffs.getD 2 zero) r)) r) = g.eval r
        rw [← hsum]
        rcases hg : g with ⟨cs⟩
        rcases cs with _ | ⟨a0, cs⟩; · simp [hg] at hlen
        rcases cs with _ | ⟨a1, cs⟩; · simp [hg] at hlen
        rcases cs with _ | ⟨a2, l⟩; · simp [hg] at hlen
        have hl : l = [] := by simpa [hg] using hlen
        subst hl
        simp only [UniPoly.eval, UniPoly.evalCoeffs, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have h2a0 : add a0 a0 = zero := ext_twice a0
        have h2a2 : add a2 a2 = zero := ext_twice a2
        have h1 : add (add a0 (mul zero (add a1 (mul zero (add a2 (mul zero zero))))))
            (add a0 (mul one (add a1 (mul one (add a2 (mul one zero)))))) = add a1 a2 := by
          rw [mul_zero, add_zero, mul_zero, add_zero, zero_mul, add_zero, one_mul, one_mul,
            ← add_assoc a0 a0, h2a0, zero_add]
        rw [h1]
        have h2 : add (add a1 a2) a2 = a1 := by rw [add_assoc, h2a2, add_zero]
        rw [h2, mul_zero, add_zero]
        field_alg
      rw [hgeval, hnext]
      exact ih (j + 1) (by omega)
  exact go (B.plan.bitVars - k) k (by omega)

/-- Initial batch-slot vector cancelling any `copRhs` in the last `c0` slot `2 * (rs.length - 1)`
with coefficient `1` (no division, works for all `rs`). -/
def initBatch (copRhs : tier.E) (rs : List tier.E) (k : Nat) : tier.E :=
  if k = 2 * (rs.length - 1) then mul copRhs (topRowFactor rs) else zero

private theorem batchEvalGo_zero_bat (j : Nat) (cur : tier.E) :
    ∀ (rs : List tier.E),
      batchEvalGo (fun _ => zero) j cur rs = mul cur (topRowFactor rs)
  | [] => by simp [batchEvalGo, topRowFactor, mul_one]
  | r :: rs => by
    simp only [batchEvalGo, topRowFactor]
    have hstep : add zero (mul (add (add cur zero) (mul zero r)) r) = mul cur r := by field_alg
    rw [hstep, batchEvalGo_zero_bat (j + 1) (mul cur r) rs]
    field_alg

private theorem batchEvalGo_single_last (val : tier.E) :
    ∀ (j : Nat) (cur : tier.E) (rs : List tier.E),
      1 ≤ rs.length →
      batchEvalGo (fun k => if k = 2 * (j + rs.length - 1) then val else zero) j cur rs =
        add (mul cur (topRowFactor rs)) val
  | _, _, [], h => by simp at h
  | j, cur, [r], _ => by
    simp only [batchEvalGo, topRowFactor, List.length_singleton]
    have h2 : 2 * j + 1 ≠ 2 * (j + 1 - 1) := by omega
    have h1 : 2 * j = 2 * (j + 1 - 1) := by omega
    rw [ite_eq_right h2, ite_eq_left h1]
    field_alg
  | j, cur, r :: r' :: rs, _ => by
    have hlen : (r :: r' :: rs).length = rs.length + 2 := rfl
    have h1 : 2 * j ≠ 2 * (j + (r :: r' :: rs).length - 1) := by rw [hlen]; omega
    have h2 : 2 * j + 1 ≠ 2 * (j + (r :: r' :: rs).length - 1) := by rw [hlen]; omega
    change batchEvalGo (fun k => if k = 2 * (j + (r :: r' :: rs).length - 1) then val else zero)
      (j + 1)
      (add (if 2 * j = 2 * (j + (r :: r' :: rs).length - 1) then val else zero)
        (mul (add (add cur (if 2 * j + 1 = 2 * (j + (r :: r' :: rs).length - 1) then val else zero))
          (mul (if 2 * j + 1 = 2 * (j + (r :: r' :: rs).length - 1) then val else zero) r)) r))
      (r' :: rs) = add (mul cur (mul r (topRowFactor (r' :: rs)))) val
    rw [ite_eq_right h1, ite_eq_right h2]
    have hstep : add zero (mul (add (add cur zero) (mul zero r)) r) = mul cur r := by field_alg
    rw [hstep]
    have heq : (fun k => if k = 2 * (j + (r :: r' :: rs).length - 1) then val else zero) =
        fun k => if k = 2 * (j + 1 + (r' :: rs).length - 1) then val else zero := by
      have hlen' : (r' :: rs).length = rs.length + 1 := rfl
      have hidx : 2 * (j + (r :: r' :: rs).length - 1) = 2 * (j + 1 + (r' :: rs).length - 1) := by
        rw [hlen, hlen']; omega
      rw [hidx]
    rw [heq, batchEvalGo_single_last val (j + 1) (mul cur r) (r' :: rs) (by simp)]
    field_alg

/-- `initBatch copRhs rs` cancels `copRhs` in `batchEvalGo` with ZERO nonzero-coin hypothesis. -/
theorem batchEvalGo_initBatch (copRhs : tier.E) (rs : List tier.E) (hrs : 1 ≤ rs.length) :
    batchEvalGo (initBatch copRhs rs) 0 copRhs rs = zero := by
  have h := batchEvalGo_single_last (mul copRhs (topRowFactor rs)) 0 copRhs rs hrs
  simp only [Nat.zero_add] at h
  rw [show initBatch copRhs rs = fun k => if k = 2 * (rs.length - 1) then
      mul copRhs (topRowFactor rs) else zero from rfl, h, ext_twice]

/-- Algebraic masking tape of a `ZKU1` hiding slab proof: coprocessor bank slots (`< baseBatch`),
claim-batch mask slots (`< 2 * bitVars`), and the `UniformPlan` table mask `(uRows, padRand)`. -/
structure ShippedZku1Tape (tier : ExtWidth) (rows J s : Nat) where
  copBank : Nat → tier.E
  batchBank : Nat → tier.E
  pcsTape : MaskTape GF2_64 (Nat × Nat) (dataRowPad rows J s) (uniRow rows J)

namespace ShippedZku1Tape

theorem ext {rows J s : Nat} {t₁ t₂ : ShippedZku1Tape tier rows J s}
    (hc : t₁.copBank = t₂.copBank) (hb : t₁.batchBank = t₂.batchBank)
    (hp : t₁.pcsTape = t₂.pcsTape) : t₁ = t₂ := by
  cases t₁; cases t₂; simp only at hc hb hp; subst hc hb hp; rfl

end ShippedZku1Tape

/-- Complete algebraic transcript of a shipped `ZKU1` hiding slab proof at fixed coins (everything
the verifier checks except the stage-0 Merkle root and stage-0 Merkle siblings). -/
structure ShippedZku1View (tier : ExtWidth) (bitVars f0 : Nat) (LaterOut : Type) where
  copViews : List (HiddenRun.View tier.E)
  batchRounds : Fin (2 * bitVars) → tier.E
  batchValue : tier.E
  pcsLanes : Fin 64 → tier.E
  pcsEarlyRounds : Fin (tier.words * 4 * f0) → GF2_64
  pcsStage1Poly : GF2_64 × Fin tier.words → GF2_64
  pcsStage0Fibers : Nat × Nat → GF2_64
  pcsLaterStages : LaterOut

/-- Legacy codec hypothesis. The unrestricted banks prevent a finite bijection between `Fin tapeSize` and `ShippedZku1Tape`. -/
structure ShippedTapeCodec (tier : ExtWidth) (rows J s tapeSize : Nat) where
  encode : ShippedZku1Tape tier rows J s → Fin tapeSize
  decode : Fin tapeSize → ShippedZku1Tape tier rows J s
  encode_decode : ∀ i : Fin tapeSize, encode (decode i) = i
  decode_encode : ∀ r : ShippedZku1Tape tier rows J s, decode (encode r) = r

/-- All fixed-coin inputs and shipped layout bindings of `ZkSlabProver::open_uniform_encoded` +
`UniformPlan::open_hidden_batch_encoded` at a `Row` `B.plan`. Every rank condition (H1, H2, H3, H4)
is verified from the prover's actual coin checks (`pencil_flat`, `general_position`, `pad_row_rank`,
`hiNe`, `topNe`) rather than assumed abstractly. -/
structure ShippedZku1Context (tier : ExtWidth) (KW Shape PubIo Witness Coins LaterOut : Type) where
  B : BatchInputs tier
  /-- Distinct stage-0 fibers after Rust sorts and deduplicates the draws. The pad
  width remains fixed by the original schedule, even when several draws coincide. -/
  opened : Nat := B.plan.queries
  B_rows : Nat
  jBits : Nat
  totalSyz : Nat
  padNullDim : Nat
  idx : Nat → Nat
  c0 : Nat → Fin tier.words → GF2_64
  c1 : Nat → Fin tier.words → GF2_64
  roundW : Fin (4 * f0 B.plan) → Nat → tier.E
  W : Table → KW → GF2_64
  pfOf : Table → Dsig.Spine.BinPcsVerify.ProofAt tier.E
  η : tier.E
  α : tier.E
  rsFold : List (tier.E × tier.E)
  ν : Nat → Nat → GF2_64
  laterStages : (GF2_64 × Fin tier.words → GF2_64) → Coins → LaterOut
  -- Bank placement into bank rows `0 .. B_rows - 1` (outside pad blocks)
  placeBank : (Nat → tier.E) → (Nat → tier.E) → Table
  placeBank_add : ∀ c1 c2 b1 b2,
    placeBank (fun s => add (c1 s) (c2 s)) (fun s => add (b1 s) (b2 s)) =
      OpeningMask.add (placeBank c1 b1) (placeBank c2 b2)
  placeBank_off_unif : ∀ c b,
    Off (uniform (dataRowPad (rows B.plan) (2 ^ jBits) (width B.plan)) (uniRow (rows B.plan) (2 ^ jBits)))
      (placeBank c b)
  placeBank_only_bank : ∀ c b u y, B_rows ≤ u → placeBank c b (u, y) = 0
  -- Witness & coprocessor hiding runs
  dataOfWitness : Witness → Table
  data_off_unif : ∀ w,
    Off (uniform (dataRowPad (rows B.plan) (2 ^ jBits) (width B.plan)) (uniRow (rows B.plan) (2 ^ jBits)))
      (dataOfWitness w)
  data_only_dataRows : ∀ w u y, (u < B_rows ∨ rows B.plan - 2 ^ jBits ≤ u) → dataOfWitness w (u, y) = 0
  validWitness : PublicStatement Shape PubIo → Witness → Prop
  runsOf : Witness → Witness → List (HiddenRun.Run tier.E)
  runs_swap : ∀ w0 w1, (runsOf w0 w1).map HiddenRun.Run.swap = runsOf w1 w0
  runs_apart : ∀ stmt w0 w1, validWitness stmt w0 → validWitness stmt w1 →
    HiddenRun.Apart (runsOf w0 w1)
  -- Claim-batch and WordClaim consistency of honest witnesses
  copClaimSum : (Nat → tier.E) → tier.E
  copClaimSum_add : ∀ c1 c2, copClaimSum (fun s => add (c1 s) (c2 s)) =
    add (copClaimSum c1) (copClaimSum c2)
  valid_cop_claim_matches_data : ∀ stmt w0 w1 cop0,
    validWitness stmt w0 → validWitness stmt w1 →
    let cop1 := HiddenRun.rebankAll (runsOf w0 w1) cop0
    let Δ_cop := fun s => add (cop0 s) (cop1 s)
    copClaimSum Δ_cop = stateAt B (OpeningMask.add (dataOfWitness w0) (dataOfWitness w1)) 0
  -- WordClaim reads bank slots only; vanishes when cop-queries hold (rebankAll) and batchEvalGo = 0
  hW : OpeningMask.Additive W
  hWu : VanishesOn
    (uniform (dataRowPad (rows B.plan) (2 ^ jBits) (width B.plan)) (uniRow (rows B.plan) (2 ^ jBits))) W
  W_zero_of_batchEval_zero : ∀ stmt w0 w1 cop0 Δ_bat,
    validWitness stmt w0 → validWitness stmt w1 →
    let cop1 := HiddenRun.rebankAll (runsOf w0 w1) cop0
    let Δ_cop := fun s => add (cop0 s) (cop1 s)
    batchEvalGo Δ_bat 0 (copClaimSum Δ_cop) B.point.toList = zero →
    W (OpeningMask.add (OpeningMask.add (dataOfWitness w0) (dataOfWitness w1))
        (placeBank Δ_cop Δ_bat)) = OpeningMask.zero
  -- Plan shape & layout separation
  hbit : B.plan.bitVars = 6 + rowBits B.plan + f0 B.plan
  hD : B.plan.bitVars - 6 + B.plan.logInvRate < 64
  hf0 : 1 ≤ f0 B.plan
  hj : jBits < f0 B.plan
  hw : width B.plan < rowBits B.plan
  hB : B_rows ≤ rows B.plan - 2 ^ jBits
  hq : opened ≤ 2 ^ width B.plan
  hfsn : f0 B.plan + rowBits B.plan ≤ B.plan.bitVars - 6 + B.plan.logInvRate
  hidx : ∀ i, i < opened → idx i < 2 ^ (B.plan.bitVars - 6 + B.plan.logInvRate - f0 B.plan)
  hdist : ∀ i j, i < opened → j < opened → i ≠ j → idx i ≠ idx j
  wDisjUnif : ∀ i, i < 2 ^ B.plan.bitVars →
    ((i / 64) / 2 ^ rowBits B.plan < B_rows ∨
      rows B.plan - 2 ^ jBits ≤ (i / 64) / 2 ^ rowBits B.plan ∨
      (i / 64) % 2 ^ rowBits B.plan < 2 ^ width B.plan) →
    weight B i = zero
  -- Verifier `BinPcsVerify.claimGo` link for H3
  tf : Nat
  htf : f0 B.plan ≤ tf
  hrs : rsFold.length = f0 B.plan
  hpfLanes : ∀ x u, u < 64 →
    Dsig.Spine.BinPcsVerify.laneEvalsOf (pfOf x) 0 u = shippedLaneEval (f0 B.plan) (rowBits B.plan) B.point.toList x u
  hpfSum : ∀ x t, (ht : t < f0 B.plan) →
    (pfOf x).sumcheck.getD t (zero, zero) =
      (roundElemOf (f0 B.plan) (rowBits B.plan) roundW x ⟨4 * t + 0, by omega⟩,
       roundElemOf (f0 B.plan) (rowBits B.plan) roundW x ⟨4 * t + 1, by omega⟩)
  hpfTerms : ∀ x t, (ht : t < f0 B.plan) →
    (pfOf x).terms.getD t (zero, zero) =
      (roundElemOf (f0 B.plan) (rowBits B.plan) roundW x ⟨4 * t + 2, by omega⟩,
       roundElemOf (f0 B.plan) (rowBits B.plan) roundW x ⟨4 * t + 3, by omega⟩)
  hstageEnd : ∀ x, W x = OpeningMask.zero →
    stage (gamma B.plan) (normKappa (gamma B.plan)) (rowBits B.plan) (rows B.plan) c0 c1 x = OpeningMask.zero →
    Dsig.Spine.BinPcsVerify.claimGo (pfOf x) tf 0
      (Dsig.Spine.BinPcsVerify.sigmaOf (pfOf x) 1 η α) rsFold = zero
  -- Syzygy family and pad-null basis produced by the prover's public coin checks
  syzFam : SyzygyFamily (gamma B.plan) (normKappa (gamma B.plan)) (rowBits B.plan) (rows B.plan)
    (2 ^ jBits) opened
    (fun i => Dsig.Crypto.PadsInterpolation.affinePt (gamma B.plan)
      (B.plan.bitVars - 6 + B.plan.logInvRate - f0 B.plan) (idx i))
    c0 c1 totalSyz
  hνSupp : ∀ j y, 2 ^ width B.plan ≤ y → ν j y = 0
  hνKer : ∀ j i, i < opened →
    mlRead (width B.plan)
      (fun t => normKappa (gamma B.plan) t *
        Dsig.Crypto.PadsInterpolation.subspacePoly (gamma B.plan) t
          (Dsig.Crypto.PadsInterpolation.affinePt (gamma B.plan)
            (B.plan.bitVars - 6 + B.plan.logInvRate - f0 B.plan) (idx i)))
      (ν j) = 0

namespace ShippedZku1Context

variable {KW Shape PubIo Witness Coins LaterOut : Type}

/-- Exact conjunction of the prover's public runtime coin checks in
`UniformPlan::open_hidden_batch_encoded`:
1. `pencil_flat(weights, 1)` rank `2 * tier.words` (H2),
2. `general_position` dropped syzygy-family rank `tier.bits + tier.words * 4 * f0 - tier.words` (H3),
3. `hiNe`: `point[6 + s .. 6 + rb)` avoids `1`,
4. `pad_row_rank == tier.bits` over `GF(2)` (H4),
5. `topNe`: `point[6 + rb + jBits ..)` avoids `0`.

Because every conjunct depends strictly on the public plan and verifier coins (never on witness `w`
or tape `t`), this predicate is witness- and tape-independent by construction rather than by an
arbitrary Boolean gate. -/
def runtimeChecksOk (ctx : ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut) : Prop :=
  (Dsig.Crypto.RowRank.eliminate (tier.words * (1 + 1)) (2 ^ ctx.jBits * 1)
    (Dsig.Crypto.RowRank.pencilMat (2 ^ ctx.jBits) 1
      (fun v => ctx.c0 (rows ctx.B.plan - 2 ^ ctx.jBits + v))
      (fun v => ctx.c1 (rows ctx.B.plan - 2 ^ ctx.jBits + v)))).2.length = tier.words * (1 + 1) ∧
  (Dsig.Crypto.RowRank.eliminate (tier.bits + tier.words * 4 * f0 ctx.B.plan - tier.words) ctx.totalSyz
    (gpMatrix (f0 ctx.B.plan) (rowBits ctx.B.plan) ctx.B.point.toList ctx.roundW ctx.hf0 ctx.syzFam)).2.length =
    tier.bits + tier.words * 4 * f0 ctx.B.plan - tier.words ∧
  (∀ r ∈ (ctx.B.point.toList.drop (6 + width ctx.B.plan)).take
    (rowBits ctx.B.plan - width ctx.B.plan), r ≠ one) ∧
  (Dsig.Crypto.RowRank.eliminate tier.bits ctx.padNullDim
    (padRowMatrix ctx.B ctx.ν)).2.length = tier.bits ∧
  (∀ r ∈ ctx.B.point.toList.drop (6 + rowBits ctx.B.plan + ctx.jBits), r ≠ zero)

/-- Assemble the committed table from witness data, bank slots, and uniform tape. -/
def table (ctx : ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (w : Witness) (t : ShippedZku1Tape tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan)) : Table :=
  MaskTape.assemble (OpeningMask.add (ctx.dataOfWitness w) (ctx.placeBank t.copBank t.batchBank)) t.pcsTape

/-- The full algebraic transcript produced on witness `w` and tape `t` at fixed coins. -/
def view (ctx : ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (coins : Coins) (w : Witness) (wRef : Witness)
    (t : ShippedZku1Tape tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan)) :
    ShippedZku1View tier ctx.B.plan.bitVars (f0 ctx.B.plan) LaterOut :=
  let tbl := ctx.table w t
  let D := ctx.B.plan.bitVars - 6 + ctx.B.plan.logInvRate
  let st := stage (gamma ctx.B.plan) (normKappa (gamma ctx.B.plan)) (rowBits ctx.B.plan)
    (rows ctx.B.plan) ctx.c0 ctx.c1 tbl
  { copViews := HiddenRun.views (ctx.runsOf w wRef) t.copBank
    batchRounds := fun i => sent ctx.B tbl t.batchBank i.val
    batchValue := Twist.mle (tableBitsAt tier ctx.B.plan tbl) ctx.B.point.toList
    pcsLanes := fun u => shippedLaneEval (f0 ctx.B.plan) (rowBits ctx.B.plan) ctx.B.point.toList tbl u.val
    pcsEarlyRounds := shippedRounds (f0 ctx.B.plan) (rowBits ctx.B.plan) ctx.roundW tbl
    pcsStage1Poly := st
    pcsStage0Fibers := codeFib gf64StdBasis (f0 ctx.B.plan) (rowBits ctx.B.plan)
      ctx.opened D ctx.idx tbl
    pcsLaterStages := ctx.laterStages st coins }

noncomputable def proverOut (ctx : ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (coins : Coins) (w wRef : Witness)
    (t : ShippedZku1Tape tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan)) :
    Option (ShippedZku1View tier ctx.B.plan.bitVars (f0 ctx.B.plan) LaterOut) :=
  letI := Classical.propDecidable ctx.runtimeChecksOk
  if ctx.runtimeChecksOk then some (ctx.view coins w wRef t) else none

noncomputable def proverDist {tapeSize : Nat} (ctx : ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (codec : ShippedTapeCodec tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan) tapeSize)
    (coins : Coins) (w wRef : Witness) :
    Dist tapeSize (Option (ShippedZku1View tier ctx.B.plan.bitVars (f0 ctx.B.plan) LaterOut)) :=
  fun i => ctx.proverOut coins w wRef (codec.decode i)

/-- Acceptance (`proverOut.isSome = true`) holds if and only if the five concrete runtime coin
checks (`runtimeChecksOk`) hold (ruling out vacuous always-rejecting Boolean gates). -/
theorem proverOut_isSome_iff
    (ctx : ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (coins : Coins) (w wRef : Witness)
    (t : ShippedZku1Tape tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan)) :
    (ctx.proverOut coins w wRef t).isSome = true ↔ ctx.runtimeChecksOk := by
  classical
  unfold proverOut
  by_cases h : ctx.runtimeChecksOk
  · simp [h]
  · simp [h]

/-- **Whole-protocol triangular bijection.** The coprocessor bank changes first. The shifts of the
other masks depend only on that bank. This permits restriction to finite tapes.
Unconditionally at any fixed coins (whether the prover's five runtime coin checks
`runtimeChecksOk` pass or reject and trigger retry), constructs an explicit two-sided inverse
bijection `(φ₀₁, φ₁₀)` on `(copBank, batchBank, padRand, uRows)` preserving `proverOut` —
including when `runtimeChecksOk` holds the ENTIRE algebraic transcript (`copViews`, all
`2 * bitVars` `batchRounds`, `batchValue`, all `64` `pcsLanes`, all `tier.words * 4 * f0` `pcsEarlyRounds`,
`pcsStage1Poly`, `pcsStage0Fibers`, and `pcsLaterStages`). -/
theorem shipped_zku1_triangular_bijection
    (ctx : ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1) :
    ∃ (φ₀₁ φ₁₀ : ShippedZku1Tape tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan) →
                 ShippedZku1Tape tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan)),
      (∀ t, φ₁₀ (φ₀₁ t) = t) ∧
      (∀ t, φ₀₁ (φ₁₀ t) = t) ∧
      Function.Injective φ₀₁ ∧
      Function.Surjective φ₀₁ ∧
      (∀ t, ctx.proverOut coins w0 w1 t = ctx.proverOut coins w1 w0 (φ₀₁ t)) ∧
      (ctx.runtimeChecksOk → ∃ solve : (Nat → tier.E) → (Nat → tier.E) × Table,
        (∀ t, let Δ := fun i => add (t.copBank i) ((φ₀₁ t).copBank i)
              (φ₀₁ t).copBank = HiddenRun.rebankAll (ctx.runsOf w0 w1) t.copBank ∧
              (φ₀₁ t).batchBank = (fun i => add (t.batchBank i) ((solve Δ).1 i)) ∧
              (φ₀₁ t).pcsTape = MaskTape.shift (solve Δ).2 t.pcsTape) ∧
        (∀ t, let Δ := fun i => add ((φ₁₀ t).copBank i) (t.copBank i)
              (φ₁₀ t).copBank = HiddenRun.rebankAll (ctx.runsOf w1 w0) t.copBank ∧
              (φ₁₀ t).batchBank = (fun i => add (t.batchBank i) ((solve Δ).1 i)) ∧
              (φ₁₀ t).pcsTape = MaskTape.shift (solve Δ).2 t.pcsTape)) := by
  classical
  by_cases hNeg : ¬ ctx.runtimeChecksOk
  · refine ⟨id, id, fun _ => rfl, fun _ => rfl, Function.injective_id, Function.surjective_id, fun t => ?_,
      fun ok => (hNeg ok).elim⟩
    unfold proverOut
    simp [hNeg]
  obtain ⟨hPencil, hGP, hiNe, hPadRank, topNe⟩ := Classical.not_not.mp hNeg
  let p := ctx.B.plan
  let f := f0 p
  let rb := rowBits p
  let s := width p
  let n := rb - s
  let J := 2 ^ ctx.jBits
  let D := p.bitVars - 6 + p.logInvRate
  let pad := dataRowPad (rows p) J s
  let row := uniRow (rows p) J
  have h2 := gf2_64_two_eq_zero
  have hind0 := gf64_independent ctx.hD
  have hfD : f ≤ D := by dsimp only [p, f, D]; have := ctx.hfsn; omega
  obtain ⟨c_sc, hc_sc, hcb⟩ := codeBasis_eq_foldedBasis h2 hind0 f hfD
  have hb0 : foldedBasis gf64StdBasis f c_sc 0 ≠ 0 :=
    Dsig.Crypto.PadsInterpolation.mul_ne_zero' hc_sc (basis_norm_ne_zero hind0 (show f + 0 ≤ D by omega))
  let c_tw := (foldedBasis gf64StdBasis f c_sc 0)⁻¹ * c_sc
  have hc_tw : c_tw ≠ 0 := Dsig.Crypto.PadsInterpolation.mul_ne_zero' (inv_ne_zero' hb0) hc_sc
  have hγ_eq : gamma p = foldedBasis gf64StdBasis f c_tw := by
    unfold gamma
    rw [hcb]
    funext t
    simp only [twiddleBasis, c_tw, foldedBasis]
    grind
  have hindγ : Independent (gamma p) (D - f) := by
    rw [hγ_eq]
    exact foldedBasis_independent h2 c_tw hc_tw hind0 hfD
  have hrb_eq : s + n = rb := by dsimp only [n, s, rb, p]; have := ctx.hw; omega
  have hsn : s + n ≤ D - f := by rw [hrb_eq]; dsimp only [rb, D, f, p]; have := ctx.hfsn; omega
  have hκ : ∀ t, t < rb → normKappa (gamma p) t ≠ 0 := fun t ht =>
    inv_ne_zero' (basis_norm_ne_zero hindγ (by omega))
  have hJ0 : 0 < J := Nat.two_pow_pos _
  have hJle : J ≤ rows p := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt ctx.hj)
  have hN1 : 1 + ctx.opened ≤ 2 ^ rb := by
    have hpow : 2 ^ (s + 1) ≤ 2 ^ rb := Nat.pow_le_pow_right (by decide) (by dsimp only [p, s, rb]; have := ctx.hw; omega)
    rw [Nat.pow_succ] at hpow
    have hq : ctx.opened ≤ 2 ^ s := ctx.hq
    have := Nat.two_pow_pos s
    omega
  let X := fun i => Dsig.Crypto.PadsInterpolation.affinePt (gamma p) (D - f) (ctx.idx i)
  have hXdist : ∀ i j, i < ctx.opened → j < ctx.opened → i ≠ j → X i ≠ X j :=
    fun i j hi hj hij => Dsig.Crypto.PadsInterpolation.affinePt_ne_of_ne (gamma p) hindγ
      (ctx.hidx i hi) (ctx.hidx j hj) (ctx.hdist i j hi hj hij)
  let Fib := tableBlockFib (rows p) (gamma p) (normKappa (gamma p)) rb ctx.opened X
  let Stg := stage (gamma p) (normKappa (gamma p)) rb (rows p) ctx.c0 ctx.c1
  let LR := shippedLR f rb ctx.B.point.toList ctx.roundW
  have hFibLin : FLinear Fib := tableBlockFib_fLinear _ _ _ _ _ _
  have hStgLin : FLinear Stg := stage_fLinear _ _ _ _ _ _
  have hLRLin : FLinear LR := shippedLR_fLinear _ _ _ _
  have hFibZeroCode : ∀ x, Fib x = OpeningMask.zero →
      codeFib gf64StdBasis f rb ctx.opened D ctx.idx x = OpeningMask.zero := by
    intro x hx
    have hx' : tableBlockFib (2 ^ f) (foldedBasis gf64StdBasis f c_tw)
        (normKappa (foldedBasis gf64StdBasis f c_tw)) rb ctx.opened
        (fun i => Dsig.Crypto.PadsInterpolation.affinePt (foldedBasis gf64StdBasis f c_tw)
          (D - f) (ctx.idx i)) x = OpeningMask.zero := by
      simpa only [Fib, X, ← hγ_eq, rows] using hx
    exact codeFib_zero_of_tableBlockFib_zero h2 gf64StdBasis hfD hc_tw rb ctx.opened ctx.idx x hx'
  have hrows : RowsReachStage row Fib Stg :=
    tableBlockFib_stage_rowsReach h2 (gamma p) (normKappa (gamma p)) rb hκ (rows p) J ctx.opened 1
      hJ0 hJle hN1 X hXdist ctx.c0 ctx.c1 hPencil
  have hqRb : ctx.opened ≤ 2 ^ rb := by omega
  have hearly : KernelReachesEarlyKer row Fib Stg LR ctx.W :=
    h3_of_general_position f rb (rows p) J ctx.opened ctx.totalSyz ctx.tf ctx.hf0 ctx.htf hqRb hJle
      (gamma p) (normKappa (gamma p)) hκ X ctx.c0 ctx.c1 ctx.B.point.toList
      (by simp [ctx.hbit, p, rb, f]) ctx.roundW ctx.W ctx.pfOf ctx.η ctx.α ctx.rsFold ctx.hrs
      ctx.hpfLanes ctx.hpfSum ctx.hpfTerms ctx.hstageEnd ctx.syzFam hGP ctx.hW ctx.hWu.of_row
  have hwDisj : ∀ u, u < rows p → (u < ctx.B_rows ∨ rows p - J ≤ u) →
      ∀ i, i < 2 ^ (6 + rb) → weight ctx.B (u * 2 ^ (6 + rb) + i) = zero := by
    intro u huLt hu i hi
    have hpow : 2 ^ (6 + rb) = 64 * 2 ^ rb := by rw [Nat.pow_add]
    have hdiv64 : (u * 2 ^ (6 + rb) + i) / 64 = u * 2 ^ rb + i / 64 := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm u 64, Nat.mul_assoc,
        Nat.mul_add_div (by decide : 0 < 64)]
    have hi64 : i / 64 < 2 ^ rb := by rw [hpow] at hi; exact Nat.div_lt_of_lt_mul hi
    have hru : ((u * 2 ^ (6 + rb) + i) / 64) / 2 ^ rb = u := by
      rw [hdiv64, Nat.mul_comm u, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hi64, Nat.add_zero]
    have hlt : u * 2 ^ (6 + rb) + i < 2 ^ p.bitVars := by
      have h1 : (u + 1) * 2 ^ (6 + rb) ≤ rows p * 2 ^ (6 + rb) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt huLt)
      have h2p : rows p * 2 ^ (6 + rb) = 2 ^ p.bitVars := by
        unfold rows; rw [← Nat.pow_add, show f0 p + (6 + rb) = p.bitVars by dsimp only [p, rb]; have := ctx.hbit; omega]
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    apply ctx.wDisjUnif _ hlt
    rw [hru]
    exact hu.elim Or.inl (fun h => Or.inr (Or.inl h))
  -- Row-by-row H1 + H2 + H3 deterministic solver
  have solveOpenExists (d : Table) (hdOff : Off (uniform pad row) d)
      (hdW : ctx.W d = OpeningMask.zero) :
      ∃ u : Table, Supp (uniform pad row) u ∧
        (∀ k, pad k = true → u k =
          tablePadSolve h2 (gamma p) (D - f) s n ctx.opened (rows p) J hindγ hsn ctx.hq
            ctx.idx ctx.hidx ctx.hdist d k) ∧
        Fib (OpeningMask.add d u) = OpeningMask.zero ∧
        Stg (OpeningMask.add d u) = OpeningMask.zero ∧
        LR (OpeningMask.add d u) = OpeningMask.zero ∧
        ctx.W (OpeningMask.add d u) = OpeningMask.zero := by
    let g := tablePadSolve h2 (gamma p) (D - f) s n ctx.opened (rows p) J hindγ hsn ctx.hq
      ctx.idx ctx.hidx ctx.hdist d
    have hgSupp : Supp pad g := tablePadSolve_supp h2 (gamma p) (D - f) s n ctx.opened (rows p) J
      hindγ hsn ctx.hq ctx.idx ctx.hidx ctx.hdist d
    have hgF : Fib (OpeningMask.add d g) = OpeningMask.zero := by
      have hc := tablePadSolve_cancels h2 (gamma p) (D - f) s n ctx.opened (rows p) J hindγ hsn
        ctx.hq ctx.idx ctx.hidx ctx.hdist d hdOff
      simpa only [Fib, X, hrb_eq] using hc
    obtain ⟨e, heSupp, heF, heS⟩ := hrows (OpeningMask.add d g) hgF
    have hdgW : ctx.W (OpeningMask.add d g) = OpeningMask.zero := by
      rw [ctx.hWu.of_pad.map_add_supp ctx.hW d g hgSupp, hdW]
    have hdgeF : Fib (OpeningMask.add (OpeningMask.add d g) e) = OpeningMask.zero := by
      rw [hFibLin.1, hgF, heF, OpeningMask.add_zero_zero]
    have hdgeW : ctx.W (OpeningMask.add (OpeningMask.add d g) e) = OpeningMask.zero := by
      rw [ctx.hWu.of_row.map_add_supp ctx.hW _ e heSupp, hdgW]
    obtain ⟨z, hzSupp, hzF, hzS, hzL⟩ := hearly (OpeningMask.add (OpeningMask.add d g) e) hdgeW hdgeF heS
    let u := OpeningMask.add (OpeningMask.add g e) z
    have hsum : OpeningMask.add d u = OpeningMask.add (OpeningMask.add (OpeningMask.add d g) e) z := by
      funext k; simp only [OpeningMask.add, u]; grind
    have huSupp : Supp (uniform pad row) u := by
      intro k hk
      simp only [uniform, Bool.or_eq_false_iff] at hk
      simp only [u, OpeningMask.add, hgSupp k hk.1, heSupp k hk.2, hzSupp k hk.2]; grind
    refine ⟨u, huSupp, fun k hk => ?_, ?_, ?_, ?_, ?_⟩
    · have hnr : row k = false := by
        cases hr : row k
        · rfl
        · exact absurd ⟨hk, hr⟩ (disjoint_dataRowPad_uniRow (rows p) J s k)
      simp only [u, OpeningMask.add, heSupp k hnr, hzSupp k hnr]; grind
    · rw [hsum, hFibLin.1, hdgeF, hzF, OpeningMask.add_zero_zero]
    · rw [hsum, hStgLin.1, heS, hzS, OpeningMask.add_zero_zero]
    · rw [hsum]; exact hzL
    · rw [ctx.hWu.map_add_supp ctx.hW d u huSupp, hdW]
  let Δ_data : Table := OpeningMask.add (ctx.dataOfWitness w0) (ctx.dataOfWitness w1)
  have hΔdataOff : Off (uniform pad row) Δ_data := fun k hk => by
    simp only [Δ_data, OpeningMask.add, ctx.data_off_unif w0 k hk, ctx.data_off_unif w1 k hk]; grind
  have hfitRow : 6 + rb ≤ p.bitVars := by dsimp only [p, rb]; have := ctx.hbit; omega
  have h1bit : 1 ≤ ctx.B.point.toList.length := by simp; have := ctx.hbit; omega
  let solvePair (Δ_cop : Nat → tier.E) : (Nat → tier.E) × Table :=
    let copRhs := ctx.copClaimSum Δ_cop
    let initB := initBatch copRhs ctx.B.point.toList
    let d0 := OpeningMask.add Δ_data (ctx.placeBank Δ_cop initB)
    if h0 : Off (uniform pad row) d0 ∧ ctx.W d0 = OpeningMask.zero then
      let u0 := Classical.choose (solveOpenExists d0 h0.1 h0.2)
      let d0_full := OpeningMask.add d0 u0
      let Δ_bat := clear ctx.B d0_full
      let d1 := OpeningMask.add Δ_data (ctx.placeBank Δ_cop Δ_bat)
      if h1 : Off (uniform pad row) d1 ∧ ctx.W d1 = OpeningMask.zero then
        let u1 := Classical.choose (solveOpenExists d1 h1.1 h1.2)
        let d1_full := OpeningMask.add d1 u1
        let z := OpeningMask.add d0_full d1_full
        let u_ker := Classical.choose (bankRow_shift_off_data ctx.B ctx.B_rows J ctx.padNullDim
          (gamma p) (normKappa (gamma p)) X ctx.hB (Nat.le_of_lt ctx.hw) hfitRow hiNe ctx.ν
          ctx.hνSupp ctx.hνKer hPadRank hStgLin hLRLin ctx.hWu hrows hearly
          (bankRowLimbs ctx.B ctx.B_rows z))
        (Δ_bat, OpeningMask.add u1 u_ker)
      else (fun _ => zero, OpeningMask.zero)
    else (fun _ => zero, OpeningMask.zero)
  have hsolveSpec (cop0 : Nat → tier.E) :
      let cop1 := HiddenRun.rebankAll (ctx.runsOf w0 w1) cop0
      let Δ_cop := fun i => add (cop0 i) (cop1 i)
      let (Δ_bat, u_tot) := solvePair Δ_cop
      let δ := OpeningMask.add (OpeningMask.add Δ_data (ctx.placeBank Δ_cop Δ_bat)) u_tot
      Supp (uniform pad row) u_tot ∧
      Fib δ = OpeningMask.zero ∧
      Stg δ = OpeningMask.zero ∧
      LR δ = OpeningMask.zero ∧
      (∀ i, i < 2 * p.bitVars → clear ctx.B δ i = Δ_bat i) ∧
      Twist.mle (tableBitsAt tier p δ) ctx.B.point.toList = zero := by
    intro cop1 Δ_cop
    let copRhs := ctx.copClaimSum Δ_cop
    let initB := initBatch copRhs ctx.B.point.toList
    let d0 := OpeningMask.add Δ_data (ctx.placeBank Δ_cop initB)
    have hd0Off : Off (uniform pad row) d0 := fun k hk => by
      simp only [d0, OpeningMask.add, hΔdataOff k hk, ctx.placeBank_off_unif Δ_cop initB k hk]; grind
    have hd0W : ctx.W d0 = OpeningMask.zero :=
      ctx.W_zero_of_batchEval_zero stmt w0 w1 cop0 initB hw0 hw1
        (batchEvalGo_initBatch copRhs ctx.B.point.toList h1bit)
    have h0 : Off (uniform pad row) d0 ∧ ctx.W d0 = OpeningMask.zero := ⟨hd0Off, hd0W⟩
    let u0 := Classical.choose (solveOpenExists d0 h0.1 h0.2)
    have hu0 := Classical.choose_spec (solveOpenExists d0 h0.1 h0.2)
    have hu0Supp : Supp (uniform pad row) u0 := hu0.1
    have hu0Pad : ∀ k, pad k = true → u0 k =
        tablePadSolve h2 (gamma p) (D - f) s n ctx.opened (rows p) J hindγ hsn ctx.hq
          ctx.idx ctx.hidx ctx.hdist d0 k := hu0.2.1
    let d0_full := OpeningMask.add d0 u0
    let Δ_bat := clear ctx.B d0_full
    have hd0_lanes : shippedLanes f rb ctx.B.point.toList d0_full = OpeningMask.zero := by
      have hu0L : LR d0_full = OpeningMask.zero := hu0.2.2.2.2.1
      funext k
      have hk := congrFun hu0L ⟨k.val, by omega⟩
      simpa only [LR, shippedLR, k.isLt, ↓reduceDIte, Fin.eta, OpeningMask.zero] using hk
    have hd0_mle : Twist.mle (tableBitsAt tier p d0_full) ctx.B.point.toList = zero :=
      mle_zero_of_shippedLanes_zero p d0_full ctx.B.point.toList ctx.hbit (by simp [p]) hd0_lanes
    have hd0_state0 : stateAt ctx.B d0_full 0 = copRhs := by
      dsimp only [copRhs, Δ_cop, cop1]
      rw [ctx.valid_cop_claim_matches_data stmt w0 w1 cop0 hw0 hw1]
      unfold stateAt
      rw [List.take_zero, Dsig.Spine.HonestRounds.honestSum_nil, Dsig.Spine.HonestRounds.honestSum_nil]
      refine Dsig.Piop.Twist.sumTo_congr _ fun i hi => ?_
      let u := (i / 64) / 2 ^ rb
      let y := (i / 64) % 2 ^ rb
      by_cases hbad : u < ctx.B_rows ∨ rows p - J ≤ u ∨ y < 2 ^ s
      · rw [ctx.wDisjUnif i hi hbad, zero_mul, zero_mul]
      · have hu1 : ctx.B_rows ≤ u := by omega
        have hu2 : u < rows p - J := by omega
        have hy1 : 2 ^ s ≤ y := by omega
        have hnotU : uniform pad row (u, y) = false := by
          simp only [uniform, pad, row, dataRowPad, uniRow, Bool.or_eq_false_iff,
            decide_eq_false_iff_not]
          exact ⟨fun ⟨_, h⟩ => by omega, fun ⟨h, _⟩ => by omega⟩
        have hval : d0_full (u, y) = Δ_data (u, y) := by
          show (Δ_data (u, y) + ctx.placeBank Δ_cop initB (u, y)) + u0 (u, y) = Δ_data (u, y)
          rw [ctx.placeBank_only_bank Δ_cop initB u y hu1, hu0Supp (u, y) hnotU,
            gf64_add_zero, gf64_add_zero]
        congr 1
        unfold tableBitsAt flat
        change bitVal ((d0_full (u, y)).val.testBit (i % 64)) =
          bitVal ((Δ_data (u, y)).val.testBit (i % 64))
        rw [hval]
    have hd0_batchEval : batchEvalGo Δ_bat 0 copRhs ctx.B.point.toList = zero := by
      have hb := batchEvalGo_clear_eq_stateAt ctx.B d0_full 0 (Nat.zero_le _)
      rw [List.drop_zero, hd0_state0] at hb
      rw [hb]
      unfold stateAt
      rw [List.take_of_length_le (by simp), Dsig.Spine.HonestRounds.honestSum_final _ _ _ _ (by simp),
        hd0_mle, mul_zero]
    let d1 := OpeningMask.add Δ_data (ctx.placeBank Δ_cop Δ_bat)
    have hd1Off : Off (uniform pad row) d1 := fun k hk => by
      simp only [d1, OpeningMask.add, hΔdataOff k hk, ctx.placeBank_off_unif Δ_cop Δ_bat k hk]; grind
    have hd1W : ctx.W d1 = OpeningMask.zero :=
      ctx.W_zero_of_batchEval_zero stmt w0 w1 cop0 Δ_bat hw0 hw1 hd0_batchEval
    have h1 : Off (uniform pad row) d1 ∧ ctx.W d1 = OpeningMask.zero := ⟨hd1Off, hd1W⟩
    let u1 := Classical.choose (solveOpenExists d1 h1.1 h1.2)
    have hu1 := Classical.choose_spec (solveOpenExists d1 h1.1 h1.2)
    let d1_full := OpeningMask.add d1 u1
    let z := OpeningMask.add d0_full d1_full
    have hkerSpec := Classical.choose_spec (bankRow_shift_off_data ctx.B ctx.B_rows J ctx.padNullDim
      (gamma p) (normKappa (gamma p)) X ctx.hB (Nat.le_of_lt ctx.hw) hfitRow hiNe ctx.ν
      ctx.hνSupp ctx.hνKer hPadRank hStgLin hLRLin ctx.hWu hrows hearly
      (bankRowLimbs ctx.B ctx.B_rows z))
    let u_ker := Classical.choose (bankRow_shift_off_data ctx.B ctx.B_rows J ctx.padNullDim
      (gamma p) (normKappa (gamma p)) X ctx.hB (Nat.le_of_lt ctx.hw) hfitRow hiNe ctx.ν
      ctx.hνSupp ctx.hνKer hPadRank hStgLin hLRLin ctx.hWu hrows hearly
      (bankRowLimbs ctx.B ctx.B_rows z))
    have hu1Supp : Supp (uniform pad row) u1 := hu1.1
    have hu1Pad : ∀ k, pad k = true → u1 k =
        tablePadSolve h2 (gamma p) (D - f) s n ctx.opened (rows p) J hindγ hsn ctx.hq
          ctx.idx ctx.hidx ctx.hdist d1 k := hu1.2.1
    have hu1F : Fib d1_full = OpeningMask.zero := hu1.2.2.1
    have hu1S : Stg d1_full = OpeningMask.zero := hu1.2.2.2.1
    have hu1L : LR d1_full = OpeningMask.zero := hu1.2.2.2.2.1
    have huKerSupp : Supp (uniform pad row) u_ker := hkerSpec.1
    have huKerData : ∀ u, ctx.B_rows ≤ u → u < rows p - J → ∀ y, u_ker (u, y) = 0 := hkerSpec.2.1
    have huKerF : Fib u_ker = OpeningMask.zero := hkerSpec.2.2.1
    have huKerS : Stg u_ker = OpeningMask.zero := hkerSpec.2.2.2.1
    have huKerL : LR u_ker = OpeningMask.zero := hkerSpec.2.2.2.2.1
    have huKerBank : bankRowLimbs ctx.B ctx.B_rows u_ker = bankRowLimbs ctx.B ctx.B_rows z :=
      hkerSpec.2.2.2.2.2.2
    have hspEq : solvePair Δ_cop = (Δ_bat, OpeningMask.add u1 u_ker) := by
      dsimp only [solvePair]
      rw [dite_eq_left h0, dite_eq_left h1]
    rw [hspEq]
    dsimp only
    let δ := OpeningMask.add d1 (OpeningMask.add u1 u_ker)
    have hδ_eq : δ = OpeningMask.add d1_full u_ker := by
      funext k
      exact gf64_add_assoc (d1 k) (u1 k) (u_ker k)
    have huTotSupp : Supp (uniform pad row) (OpeningMask.add u1 u_ker) := fun k hk => by
      show u1 k + u_ker k = 0
      rw [hu1Supp k hk, huKerSupp k hk]
      decide
    have hδF : Fib δ = OpeningMask.zero := by
      rw [hδ_eq, hFibLin.1, hu1F, huKerF, OpeningMask.add_zero_zero]
    have hδS : Stg δ = OpeningMask.zero := by
      rw [hδ_eq, hStgLin.1, hu1S, huKerS, OpeningMask.add_zero_zero]
    have hδL : LR δ = OpeningMask.zero := by
      rw [hδ_eq, hLRLin.1, hu1L, huKerL, OpeningMask.add_zero_zero]
    have hδLanes : shippedLanes f rb ctx.B.point.toList δ = OpeningMask.zero := by
      funext k
      have hk := congrFun hδL ⟨k.val, by omega⟩
      simpa only [LR, shippedLR, k.isLt, ↓reduceDIte, Fin.eta, OpeningMask.zero] using hk
    have hδMle : Twist.mle (tableBitsAt tier p δ) ctx.B.point.toList = zero :=
      mle_zero_of_shippedLanes_zero p δ ctx.B.point.toList ctx.hbit (by simp [p]) hδLanes
    -- Apply `bankRow_all_rounds_zero` to `z' = add d0_full δ = add z u_ker`
    let z' := OpeningMask.add z u_ker
    have hz'_eq : z' = OpeningMask.add d0_full δ := by
      rw [hδ_eq]
      funext k
      exact (gf64_add_assoc (d0_full k) (d1_full k) (u_ker k)).symm
    have hz'Data : ∀ u, ctx.B_rows ≤ u → u < rows p - J → ∀ y, y < 2 ^ rb → z' (u, y) = 0 := by
      intro u hu1' hu2' y _
      have hrowD : ∀ w, d0 (u, w) = d1 (u, w) := fun w => by
        simp only [d0, d1, OpeningMask.add, ctx.placeBank_only_bank _ _ u w hu1']
      have hu_eq : u0 (u, y) = u1 (u, y) := by
        by_cases hy : y < 2 ^ s
        · have hpad : pad (u, y) = true := by simp [pad, dataRowPad, hu2', hy]
          rw [hu0Pad (u, y) hpad, hu1Pad (u, y) hpad]
          exact tablePadSolve_congr_row h2 (gamma p) (D - f) s n ctx.opened (rows p) J hindγ hsn
            ctx.hq ctx.idx ctx.hidx ctx.hdist hrowD y
        · have hnotU : uniform pad row (u, y) = false := by
            simp only [uniform, pad, row, dataRowPad, uniRow, Bool.or_eq_false_iff,
              decide_eq_false_iff_not]
            exact ⟨fun ⟨_, h⟩ => hy h, fun ⟨h, _⟩ => by omega⟩
          rw [hu0Supp (u, y) hnotU, hu1Supp (u, y) hnotU]
      have hz0 : z (u, y) = 0 := by
        show (d0 (u, y) + u0 (u, y)) + (d1 (u, y) + u1 (u, y)) = 0
        rw [hrowD y, hu_eq]
        exact gf64_add_self (d1 (u, y) + u1 (u, y))
      show z (u, y) + u_ker (u, y) = 0
      rw [hz0, huKerData u hu1' hu2' y]
      decide
    have hz'Bank : ∀ u, u < ctx.B_rows → rowFold ctx.B z' u = zero := by
      intro u hu
      rw [show z' = OpeningMask.add z u_ker from rfl, rowFold_add]
      have heq : rowFold ctx.B u_ker u = rowFold ctx.B z u := by
        apply K.ext
        apply eq_of_peq_of_length_eq ((rowFold ctx.B u_ker u).2.trans (rowFold ctx.B z u).2.symm)
        intro l
        by_cases hl : l < tier.words
        · have hlimb := congrFun huKerBank ⟨tier.words * u + l, limb_lt hu ⟨l, hl⟩⟩
          unfold bankRowLimbs at hlimb
          simpa only [Nat.mul_add_div (show 0 < tier.words from tier.field.m.pos), Nat.div_eq_of_lt hl, Nat.add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hl] using hlimb
        · rw [coeff_of_length_le _ _ (by rw [(rowFold ctx.B u_ker u).2]; exact Nat.le_of_not_lt hl),
              coeff_of_length_le _ _ (by rw [(rowFold ctx.B z u).2]; exact Nat.le_of_not_lt hl)]
      rw [heq, ext_twice]
    have hz'Mle : Twist.mle (tableBitsAt tier p z') ctx.B.point.toList = zero := by
      have hu0L : LR d0_full = OpeningMask.zero := hu0.2.2.2.2.1
      have hz'L : LR z' = OpeningMask.zero := by
        rw [hz'_eq, hLRLin.1, hu0L, hδL, OpeningMask.add_zero_zero]
      have hz'Lanes : shippedLanes f rb ctx.B.point.toList z' = OpeningMask.zero := by
        funext k
        have hk := congrFun hz'L ⟨k.val, by omega⟩
        simpa only [LR, shippedLR, k.isLt, ↓reduceDIte, Fin.eta, OpeningMask.zero] using hk
      exact mle_zero_of_shippedLanes_zero p z' ctx.B.point.toList ctx.hbit (by simp [p]) hz'Lanes
    have hz'Clear : ∀ i, i < 2 * p.bitVars → clear ctx.B z' i = zero :=
      bankRow_all_rounds_zero ctx.B ctx.B_rows ctx.jBits z' ctx.hbit ctx.hj hwDisj hz'Data hz'Bank
        topNe hz'Mle
    refine ⟨huTotSupp, hδF, hδS, hδL, fun i hi => ?_, hδMle⟩
    have hc := hz'Clear i hi
    rw [hz'_eq, UniformZkWholeProofHvzk.Batch.clear_add] at hc
    have hadd := congrArg (fun v => add (clear ctx.B d0_full i) v) hc
    rw [← add_assoc, ext_twice, zero_add, add_zero] at hadd
    exact hadd
  -- Construct the exact two-sided inverse pair `(φ₀₁, φ₁₀)`
  let φ₀₁ (t : ShippedZku1Tape tier (rows p) J s) : ShippedZku1Tape tier (rows p) J s :=
    let cop1 := HiddenRun.rebankAll (ctx.runsOf w0 w1) t.copBank
    let Δ_cop := fun i => add (t.copBank i) (cop1 i)
    let (Δ_bat, u_tot) := solvePair Δ_cop
    { copBank := cop1
      batchBank := fun i => add (t.batchBank i) (Δ_bat i)
      pcsTape := MaskTape.shift u_tot t.pcsTape }
  let φ₁₀ (t : ShippedZku1Tape tier (rows p) J s) : ShippedZku1Tape tier (rows p) J s :=
    let cop0 := HiddenRun.rebankAll (ctx.runsOf w1 w0) t.copBank
    let Δ_cop := fun i => add (cop0 i) (t.copBank i)
    let (Δ_bat, u_tot) := solvePair Δ_cop
    { copBank := cop0
      batchBank := fun i => add (t.batchBank i) (Δ_bat i)
      pcsTape := MaskTape.shift u_tot t.pcsTape }
  have hchar2 : add (one : tier.E) one = zero := ext_twice one
  have hap01 : HiddenRun.Apart (ctx.runsOf w0 w1) := ctx.runs_apart stmt w0 w1 hw0 hw1
  have hap10 : HiddenRun.Apart (ctx.runsOf w1 w0) := ctx.runs_apart stmt w1 w0 hw1 hw0
  have h10_01 : ∀ t, φ₁₀ (φ₀₁ t) = t := by
    intro t
    have hcop : HiddenRun.rebankAll (ctx.runsOf w1 w0) (HiddenRun.rebankAll (ctx.runsOf w0 w1) t.copBank) =
        t.copBank := by
      funext i
      rw [← ctx.runs_swap w0 w1]
      exact HiddenRun.rebankAll_rebankAll hchar2 (ctx.runsOf w0 w1) hap01 t.copBank i
    apply ShippedZku1Tape.ext
    · exact hcop
    · funext i
      dsimp only [φ₁₀, φ₀₁]
      rw [hcop, add_assoc, ext_twice, add_zero]
    · dsimp only [φ₁₀, φ₀₁]
      rw [hcop]
      exact MaskTape.shift_invol h2 _ t.pcsTape
  have h01_10 : ∀ t, φ₀₁ (φ₁₀ t) = t := by
    intro t
    have hcop : HiddenRun.rebankAll (ctx.runsOf w0 w1) (HiddenRun.rebankAll (ctx.runsOf w1 w0) t.copBank) =
        t.copBank := by
      funext i
      rw [← ctx.runs_swap w1 w0]
      exact HiddenRun.rebankAll_rebankAll hchar2 (ctx.runsOf w1 w0) hap10 t.copBank i
    have hΔeq : (fun i => add (HiddenRun.rebankAll (ctx.runsOf w1 w0) t.copBank i)
        (HiddenRun.rebankAll (ctx.runsOf w0 w1) (HiddenRun.rebankAll (ctx.runsOf w1 w0) t.copBank) i)) =
        fun i => add (HiddenRun.rebankAll (ctx.runsOf w1 w0) t.copBank i) (t.copBank i) := by
      rw [hcop]
    apply ShippedZku1Tape.ext
    · exact hcop
    · funext i
      dsimp only [φ₀₁, φ₁₀]
      rw [hΔeq, add_assoc, ext_twice, add_zero]
    · dsimp only [φ₀₁, φ₁₀]
      rw [hΔeq]
      exact MaskTape.shift_invol h2 _ t.pcsTape
  have hinj : Function.Injective φ₀₁ := fun a b h => by
    have := congrArg φ₁₀ h; rwa [h10_01, h10_01] at this
  have hsurj : Function.Surjective φ₀₁ := fun y => ⟨φ₁₀ y, h01_10 y⟩
  refine ⟨φ₀₁, φ₁₀, h10_01, h01_10, hinj, hsurj, fun t => ?_, fun _ =>
    ⟨solvePair, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
  have hChecks' : ctx.runtimeChecksOk := ⟨hPencil, hGP, hiNe, hPadRank, topNe⟩
  unfold proverOut
  simp only [hChecks', ↓reduceIte]
  congr 1
  · let cop1 := HiddenRun.rebankAll (ctx.runsOf w0 w1) t.copBank
    let Δ_cop := fun i => add (t.copBank i) (cop1 i)
    let Δ_bat := (solvePair Δ_cop).1
    let u_tot := (solvePair Δ_cop).2
    let δ := OpeningMask.add (OpeningMask.add Δ_data (ctx.placeBank Δ_cop Δ_bat)) u_tot
    obtain ⟨huSupp0, hδF0, hδS0, hδL0, hδClear0, hδMle0⟩ := hsolveSpec t.copBank
    have huSupp : Supp (uniform pad row) u_tot := huSupp0
    have hδF : Fib δ = OpeningMask.zero := hδF0
    have hδS : Stg δ = OpeningMask.zero := hδS0
    have hδL : LR δ = OpeningMask.zero := hδL0
    have hδClear : ∀ i, i < 2 * p.bitVars → clear ctx.B δ i = Δ_bat i := hδClear0
    have hδMle : Twist.mle (tableBitsAt tier p δ) ctx.B.point.toList = zero := hδMle0
    have htbl : ctx.table w1 (φ₀₁ t) = OpeningMask.add (ctx.table w0 t) δ := by
      funext k
      have hbank : ctx.placeBank cop1 (fun i => add (t.batchBank i) (Δ_bat i)) =
          OpeningMask.add (ctx.placeBank t.copBank t.batchBank) (ctx.placeBank Δ_cop Δ_bat) := by
        rw [← ctx.placeBank_add]
        congr 1
        funext i
        dsimp only [Δ_cop]
        rw [← add_assoc, ext_twice, zero_add]
      change (if row k = true then (if row k = true then t.pcsTape.uRows k + u_tot k else 0)
              else if pad k = true then (if pad k = true then t.pcsTape.padRand k + u_tot k else 0)
              else (ctx.dataOfWitness w1 k + ctx.placeBank cop1 (fun i => add (t.batchBank i) (Δ_bat i)) k)) =
             (if row k = true then t.pcsTape.uRows k
              else if pad k = true then t.pcsTape.padRand k
              else (ctx.dataOfWitness w0 k + ctx.placeBank t.copBank t.batchBank k)) +
             (((ctx.dataOfWitness w0 k + ctx.dataOfWitness w1 k) + ctx.placeBank Δ_cop Δ_bat k) + u_tot k)
      cases hr : row k
      · cases hp : pad k
        · have hnotU : uniform pad row k = false := by simp [uniform, hp, hr]
          simp only [Bool.false_eq_true, ↓reduceIte, huSupp k hnotU]
          rw [congrFun hbank k]
          exact gf64_cancel_data (ctx.dataOfWitness w0 k) (ctx.dataOfWitness w1 k)
            (ctx.placeBank t.copBank t.batchBank k) (ctx.placeBank Δ_cop Δ_bat k)
        · have hdata0 : ctx.dataOfWitness w0 k + ctx.dataOfWitness w1 k = 0 :=
            hΔdataOff k (by simp [uniform, hp])
          have hbank0 : ctx.placeBank Δ_cop Δ_bat k = 0 :=
            ctx.placeBank_off_unif Δ_cop Δ_bat k (by show uniform pad row k = true; simp [uniform, hp])
          simp only [Bool.false_eq_true, ↓reduceIte, hdata0, hbank0]
          exact gf64_cancel_pad (t.pcsTape.padRand k) (u_tot k)
      · have hdata0 : ctx.dataOfWitness w0 k + ctx.dataOfWitness w1 k = 0 :=
          hΔdataOff k (by simp [uniform, hr])
        have hbank0 : ctx.placeBank Δ_cop Δ_bat k = 0 :=
          ctx.placeBank_off_unif Δ_cop Δ_bat k (by show uniform pad row k = true; simp [uniform, hr])
        simp only [↓reduceIte, hdata0, hbank0]
        exact gf64_cancel_pad (t.pcsTape.uRows k) (u_tot k)
    have hδLanes : shippedLanes f rb ctx.B.point.toList δ = OpeningMask.zero := by
      funext k
      have hk := congrFun hδL ⟨k.val, by omega⟩
      simpa only [LR, shippedLR, k.isLt, ↓reduceDIte, Fin.eta, OpeningMask.zero] using hk
    have hδRounds : shippedRounds f rb ctx.roundW δ = OpeningMask.zero := by
      funext i
      have hi := congrFun hδL ⟨tier.bits + i.val, by omega⟩
      have hge : ¬ (tier.bits + i.val < tier.bits) := by omega
      simp only [LR, shippedLR, hge, ↓reduceDIte, OpeningMask.zero] at hi
      simpa only [show tier.bits + i.val - tier.bits = i.val by omega, Fin.eta, OpeningMask.zero] using hi
    have hstageEq : Stg (ctx.table w1 (φ₀₁ t)) = Stg (ctx.table w0 t) := by
      rw [htbl, hStgLin.1, hδS]
      funext q; exact gf64_add_zero _
    have hcodeFibEq : codeFib gf64StdBasis f rb ctx.opened D ctx.idx (ctx.table w1 (φ₀₁ t)) =
        codeFib gf64StdBasis f rb ctx.opened D ctx.idx (ctx.table w0 t) := by
      rw [htbl, OpeningShipped.codeFib_additive h2 gf64StdBasis hfD hc_tw rb ctx.opened ctx.idx,
        hFibZeroCode δ hδF]
      funext q; exact gf64_add_zero _
    have hlanesEq : ∀ u : Fin 64,
        shippedLaneEval f rb ctx.B.point.toList (ctx.table w0 t) u.val =
        shippedLaneEval f rb ctx.B.point.toList (ctx.table w1 (φ₀₁ t)) u.val := by
      intro u
      have haddL : shippedLaneEval f rb ctx.B.point.toList (OpeningMask.add (ctx.table w0 t) δ) u.val =
          add (shippedLaneEval f rb ctx.B.point.toList (ctx.table w0 t) u.val)
              (shippedLaneEval f rb ctx.B.point.toList δ u.val) := by
        unfold shippedLaneEval
        rw [Dsig.Spine.trueLane_eq_rsum, Dsig.Spine.trueLane_eq_rsum,
          Dsig.Spine.trueLane_eq_rsum, ← Dsig.Spine.rsum_add_fn]
        refine Dsig.Spine.rsum_congr _ _ _ fun c _ => ?_
        have hxor : ((codeWord f rb (OpeningMask.add (ctx.table w0 t) δ) c).val).testBit u.val =
            xor ((codeWord f rb (ctx.table w0 t) c).val.testBit u.val)
                ((codeWord f rb δ c).val.testBit u.val) :=
          Nat.testBit_xor _ _ _
        rw [hxor]
        cases (codeWord f rb (ctx.table w0 t) c).val.testBit u.val <;>
          cases (codeWord f rb δ c).val.testBit u.val <;>
          simp [Dsig.Crypto.RingSwitchSubfield.ind, zero_mul, one_mul, zero_add, add_zero, ext_twice]
      rw [htbl, haddL, shippedLaneEval_zero_of_shippedLanes_zero (by simp [ctx.hbit, p, rb, f]) hδLanes u.val u.isLt,
        add_zero]
    have hroundsEq : shippedRounds f rb ctx.roundW (ctx.table w0 t) =
        shippedRounds f rb ctx.roundW (ctx.table w1 (φ₀₁ t)) := by
      rw [htbl, (shippedRounds_fLinear f rb ctx.roundW).1, hδRounds]
      funext i; exact (gf64_add_zero _).symm
    have hbatchEq : ∀ i : Fin (2 * p.bitVars),
        sent ctx.B (ctx.table w0 t) t.batchBank i.val =
        sent ctx.B (ctx.table w1 (φ₀₁ t)) (φ₀₁ t).batchBank i.val := by
      intro i
      unfold sent
      dsimp only [φ₀₁]
      rw [htbl, UniformZkWholeProofHvzk.Batch.clear_add, hδClear i.val i.isLt]
      generalize clear ctx.B (ctx.table w0 t) i.val = a
      generalize t.batchBank i.val = b
      change add a b = add (add a (Δ_bat i.val)) (add b (Δ_bat i.val))
      generalize Δ_bat i.val = c
      rw [add_assoc a c (add b c), add_comm c (add b c), add_assoc b c c, ext_twice, add_zero]
    have hvalEq : Twist.mle (tableBitsAt tier p (ctx.table w0 t)) ctx.B.point.toList =
        Twist.mle (tableBitsAt tier p (ctx.table w1 (φ₀₁ t))) ctx.B.point.toList := by
      rw [htbl]
      rw [UniformZkWholeProofHvzk.Batch.tableBits_add, Twist.mle_add, hδMle, add_zero]
    have hcopEq : HiddenRun.views (ctx.runsOf w0 w1) t.copBank =
        HiddenRun.views (ctx.runsOf w1 w0) (φ₀₁ t).copBank := by
      dsimp only [φ₀₁]
      rw [← ctx.runs_swap w0 w1]
      exact HiddenRun.views_rebankAll hchar2 (ctx.runsOf w0 w1) hap01 t.copBank
    unfold view
    dsimp only
    rw [hcopEq, hvalEq, hroundsEq]
    congr 1
    · exact funext hbatchEq
    · exact funext hlanesEq
    · exact hstageEq.symm
    · exact hcodeFibEq.symm
    · exact congrArg (fun s => ctx.laterStages s coins) hstageEq.symm

/-- Forget the triangular form when only the algebraic bijection is needed. -/
theorem shipped_zku1_two_witness_bijection
    (ctx : ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1) :
    ∃ (φ₀₁ φ₁₀ : ShippedZku1Tape tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan) →
                 ShippedZku1Tape tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan)),
      (∀ t, φ₁₀ (φ₀₁ t) = t) ∧
      (∀ t, φ₀₁ (φ₁₀ t) = t) ∧
      Function.Injective φ₀₁ ∧
      Function.Surjective φ₀₁ ∧
      (∀ t, ctx.proverOut coins w0 w1 t = ctx.proverOut coins w1 w0 (φ₀₁ t)) := by
  obtain ⟨f, g, h₁, h₂, hi, hs, heq, _⟩ :=
    ctx.shipped_zku1_triangular_bijection stmt coins w0 w1 hw0 hw1
  exact ⟨f, g, h₁, h₂, hi, hs, heq⟩

/-- **Legacy codec implication
(`shipped_zku1_prhl_zero_dist`):**
Conditional on a tape codec. At fixed verifier coins, gating output directly on the prover's five runtime coin checks
(`runtimeChecksOk`: `pencil_flat`, `general_position`, `hiNe`, `pad_row_rank == tier.bits`, `topNe`),
the full algebraic transcript distribution of `ZkSlabProver::open_uniform_encoded` has exact `0`
total-variation distance between any two valid witnesses `w0, w1` of `stmt` (both on accepting
coin draws and on rejecting/retrying draws). -/
theorem shipped_zku1_prhl_zero_dist {tapeSize : Nat}
    (ctx : ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (codec : ShippedTapeCodec tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan) tapeSize)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1) :
    PrhlTriple tapeSize
      (ctx.proverDist codec coins w0 w1)
      (ctx.proverDist codec coins w1 w0) Eq 0 ∧
    PrhlCoupling tapeSize tapeSize
      (ctx.proverDist codec coins w0 w1)
      (ctx.proverDist codec coins w1 w0) Eq 0 ∧
    ∀ D : Option (ShippedZku1View tier ctx.B.plan.bitVars (f0 ctx.B.plan) LaterOut) → Bool,
      natAbsDiff
        ((ctx.proverDist codec coins w0 w1).mass D)
        ((ctx.proverDist codec coins w1 w0).mass D) = 0 := by
  obtain ⟨φ₀₁, φ₁₀, h10_01, _, _, _, hOutEq⟩ :=
    ctx.shipped_zku1_two_witness_bijection stmt coins w0 w1 hw0 hw1
  let π : Fin tapeSize → Fin tapeSize := fun i => codec.encode (φ₀₁ (codec.decode i))
  let πInv : Fin tapeSize → Fin tapeSize := fun i => codec.encode (φ₁₀ (codec.decode i))
  have hπ_inj : Function.Injective π := fun a b h => by
    have := congrArg πInv h
    dsimp only [π, πInv] at this
    rw [codec.decode_encode, h10_01, codec.encode_decode,
        codec.decode_encode, h10_01, codec.encode_decode] at this
    exact this
  have hEq : ∀ i : Fin tapeSize,
      ctx.proverDist codec coins w0 w1 i = ctx.proverDist codec coins w1 w0 (π i) := by
    intro i
    dsimp only [proverDist, π]
    rw [codec.decode_encode]
    exact hOutEq (codec.decode i)
  refine ⟨prhl_bijection_zero_loss tapeSize _ _ Eq π hπ_inj hEq,
          prhl_bijection_coupling_zero_loss tapeSize _ _ Eq π hπ_inj hEq, fun D => ?_⟩
  rw [prhl_bijection_eq_mass tapeSize _ _ π hπ_inj hEq D, natAbsDiff_self]

/-- **Zero Witness-Dependent Retry/Abort Leakage (`shipped_zku1_zero_retry_leakage`):**
Whether `open_hidden_batch_encoded`'s five runtime checks (`runtimeChecksOk`) accept or reject
and retry depends exclusively on the public plan and verifier coins, never on witness or tape. -/
theorem shipped_zku1_zero_retry_leakage
    (ctx : ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (coins : Coins) (w0 w1 wRef0 wRef1 : Witness)
    (t0 t1 : ShippedZku1Tape tier (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan)) :
    (ctx.proverOut coins w0 wRef0 t0).isSome = (ctx.proverOut coins w1 wRef1 t1).isSome := by
  classical
  unfold proverOut
  by_cases h : ctx.runtimeChecksOk <;> simp [h]

end ShippedZku1Context

/-! ## 5. Unopened Stage-0 Fiber Hiding & Exact Transcript Boundary -/

/-- Any pad-null vector `p` in `ker(padEval B)` on a data row `u ∈ [B_rows, rows - J)` leaves
`rowFold B (rowTable u p) v = 0` for every row `v`, so its H2+H3 lift leaves every opening
observation `(tableBlockFib, stage, shippedLR, W)` AND every row fold of `u < rows - J` at zero. -/
theorem dataRow_padEval_ker_silent_lift {KS KL KW : Type} {q : Nat}
    (B : BatchInputs tier) (_B_rows J u : Nat)
    (γ κ_norm : Nat → GF2_64) (X : Nat → GF2_64)
    (hu : u < rows B.plan - J)
    (hw : width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (p : Nat → GF2_64)
    (hpSupp : ∀ y, 2 ^ width B.plan ≤ y → p y = 0)
    (hpFib : ∀ i, i < q →
      mlRead (width B.plan)
        (fun t => κ_norm t * Dsig.Crypto.PadsInterpolation.subspacePoly γ t (X i)) p = 0)
    (hpEval : padEval B p = zero)
    {S : Table → KS → GF2_64} {LR : Table → KL → GF2_64} {W : Table → KW → GF2_64}
    (hs : FLinear S)
    (hWu : VanishesOn (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J)) W)
    (hrows : RowsReachStage (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X) S)
    (hearly : KernelReachesEarlyKer (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X) S LR W) :
    ∃ κ : Table,
      Supp (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J)) κ ∧
      tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X κ = OpeningMask.zero ∧
      S κ = OpeningMask.zero ∧ LR κ = OpeningMask.zero ∧ W κ = OpeningMask.zero ∧
      (∀ v, v < rows B.plan - J → rowFold B κ v = zero) ∧
      (∀ y, κ (u, y) = p y) := by
  let Fib := tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) q X
  have hf : FLinear Fib := tableBlockFib_fLinear _ _ _ _ _ _
  have hpS : Supp (dataRowPad (rows B.plan) J (width B.plan)) (rowTable u p) := by
    intro a ha
    simp only [dataRowPad, decide_eq_false_iff_not, not_and] at ha
    unfold rowTable
    by_cases hau : a.1 = u
    · subst hau; simp only [↓reduceIte]; exact hpSupp a.2 (Nat.le_of_not_lt (ha hu))
    · simp [hau]
  have hpF : Fib (rowTable u p) = OpeningMask.zero := by
    funext a
    simp only [Fib, tableBlockFib, blockFib, OpeningMask.zero]
    split
    · split
      · rename_i hq
        by_cases hau : a.1 = u
        · subst hau
          have hfn : (fun y => rowTable a.1 p (a.1, y)) = p := by funext y; simp [rowTable]
          rw [hfn, show rowBits B.plan = width B.plan + (rowBits B.plan - width B.plan) by omega,
            mlRead_pad_block _ (width B.plan) p hpSupp, hpFib a.2 hq]; grind
        · have hfn : (fun y => rowTable u p (a.1, y)) = fun _ => 0 := by funext y; simp [rowTable, hau]
          rw [hfn, mlRead_zero]
      · rfl
    · rfl
  obtain ⟨κ, h1, h2, h3, h4, h5, h6⟩ := compensate_table hf.1 hs.1 hWu hrows hearly (rowTable u p) hpS hpF
  refine ⟨κ, h1, h2, h3, h4, h5, fun v hv => ?_, fun y => ?_⟩
  · rw [rowFold_congr_row B (y := rowTable u p) fit (fun y _ =>
      h6 (v, y) (by simp [uniRow]; omega)),
      rowFold_padBlock B u v p hpSupp hw fit, hpEval, mul_zero]
    split <;> rfl
  · rw [h6 (u, y) (by simp [uniRow]; omega)]
    simp [rowTable]

/-! ## 6. Shipped-Plan Shape Verification, Concrete Instances & Negative Teeth -/

/-- All shape preconditions required by `ShippedZku1Context` for a `Row` with `J = 16` (`jBits = 4`). -/
def shippedBridgeShapeOk (tier : ExtWidth) (r : Row) : Bool :=
  let f := r.folds.headD 0
  let rb := r.bitVars - 6 - f
  let s := padBits r.queries
  let D := r.bitVars - 6 + r.logInvRate
  decide (r.bitVars = 6 + rb + f ∧ D < 64 ∧ 1 ≤ f ∧ 4 < f ∧ s < rb ∧
    r.queries ≤ 2 ^ s ∧ tier.words ≤ 2 ^ s - r.queries ∧ f + rb ≤ D)
/-! ### Negative teeth: why each coin check of `open_hidden_batch_encoded` is required -/

/-- **Tooth 1 (`hiNe` is required):** if any high word coordinate in `rsHi` equals `1`, then
`highWordFactor rsHi = 0`, so `rowFold B (rowTable u p) v = 0` identically for EVERY pad-block
vector `p` — bank-row pad-kernel reach collapses to rank `0`. -/
theorem tooth_hiNe_needed_for_pad_row_rank (B : BatchInputs tier) (u v : Nat) (p : Nat → GF2_64)
    (hp : ∀ y, 2 ^ width B.plan ≤ y → p y = 0)
    (hw : width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (hbad : one ∈ (B.point.toList.drop (6 + width B.plan)).take (rowBits B.plan - width B.plan)) :
    rowFold B (rowTable u p) v = zero := by
  have hfac0 : ∀ rs : List tier.E, one ∈ rs → highWordFactor rs = zero := by
    intro rs hrs
    induction rs with
    | nil => cases hrs
    | cons r rs ih =>
      simp only [highWordFactor]
      rcases List.mem_cons.mp hrs with rfl | hmem
      · rw [sub_self, zero_mul]
      · rw [ih hmem, mul_zero]
  rw [rowFold_padBlock B u v p hp hw fit, hfac0 _ hbad, zero_mul]
  split <;> rfl

/-- **Tooth 2 (`pad_row_rank` is required; Boolean low point collapses `padEval`):**
when every low coordinate in `point[0 .. 6 + s)` is `0`, `padEval B p` evaluates to bit `0` of
word `0` alone (at most `1` bit in `{0, 1}`, never spanning `tier.bits` bits of `tier.E`). -/
theorem tooth_boolean_zero_low_point_collapses_padEval (B : BatchInputs tier) (p : Nat → GF2_64)
    (hzero : B.point.toList.take (6 + width B.plan) = List.replicate (6 + width B.plan) zero) :
    padEval B p = bitVal ((p 0).val.testBit 0) := by
  have go : ∀ (k : Nat) (f : Nat → tier.E), Twist.mle f (List.replicate k zero) = f 0 := by
    intro k
    induction k with
    | zero => intro f; rfl
    | succ k ih =>
      intro f
      change Twist.mle (foldLow f zero) (List.replicate k zero) = f 0
      rw [ih]
      simp only [foldLow, Nat.mul_zero, zero_mul, add_zero]
  unfold padEval
  rw [hzero, go]

/-- **Tooth 3 (`topNe` is required):** if `topRowFactor` vanishes because a top-row coordinate is `0`,
`topRowFactor = 0` so a nonzero aligned uniform block can still satisfy `mle = 0` while leaving
earlier claim-batch rounds nonzero. -/
theorem tooth_topNe_needed_topRowFactor_zero :
    ∀ (rs : List tier.E), zero ∈ rs → topRowFactor rs = zero := by
  intro rs hrs
  induction rs with
  | nil => cases hrs
  | cons r rs ih =>
    simp only [topRowFactor]
    rcases List.mem_cons.mp hrs with rfl | hmem
    · rw [zero_mul]
    · rw [ih hmem, mul_zero]


end AtWidth


/-! ## Five-word specializations for the existing verifier and wallet proofs -/

open Dsig.Crypto.UniformZkWholeProofHvzk.Batch (tableBits)
open Dsig.Crypto.UniformZkWholeProofHvzk.BankRow (rowFold padEval highWordFactor topRowFactor
  padRowMatrix bankRowLimbs)

abbrev BatchInputs := AtWidth.BatchInputs .five
abbrev codePointList := @AtWidth.codePointList .five
abbrev shippedLaneEval := @AtWidth.shippedLaneEval .five
abbrev shippedLanes (f0 rb : Nat) (z : List BinExt320) (x : Table) : Fin 320 → GF2_64 :=
  AtWidth.shippedLanes (tier := .five) f0 rb z x
abbrev shippedRounds (f0 rb : Nat) (roundW : Fin (4 * f0) → Nat → BinExt320) (x : Table) :
    Fin (20 * f0) → GF2_64 :=
  AtWidth.shippedRounds (tier := .five) f0 rb roundW x
abbrev roundElemOf := @AtWidth.roundElemOf .five
abbrev shippedLR (f0 rb : Nat) (z : List BinExt320) (roundW : Fin (4 * f0) → Nat → BinExt320)
    (x : Table) : Fin (320 + 20 * f0) → GF2_64 :=
  AtWidth.shippedLR (tier := .five) f0 rb z roundW x
abbrev dropLastC0 := @AtWidth.dropLastC0 .five
abbrev batchEvalGo := @AtWidth.batchEvalGo .five
abbrev initBatch := @AtWidth.initBatch .five
abbrev ShippedZku1Tape := @AtWidth.ShippedZku1Tape .five
abbrev ShippedZku1View := @AtWidth.ShippedZku1View .five
abbrev ShippedTapeCodec := @AtWidth.ShippedTapeCodec .five
abbrev ShippedZku1Context := @AtWidth.ShippedZku1Context .five
abbrev shippedBridgeShapeOk := @AtWidth.shippedBridgeShapeOk .five

noncomputable abbrev gpMatrix (f0 rb : Nat) (z : List BinExt320)
    (roundW : Fin (4 * f0) → Nat → BinExt320) (hf0 : 1 ≤ f0)
    {γ κ : Nat → GF2_64} {rows J q : Nat} {X : Nat → GF2_64}
    {c0 c1 : Nat → Fin 5 → GF2_64} {total : Nat}
    (F : SyzygyFamily γ κ rb rows J q X c0 c1 total) :=
  AtWidth.gpMatrix (tier := .five) f0 rb z roundW hf0 F

theorem tableBlockFib_stage_rowsReach {F : Type} [Lean.Grind.Field F] [DecidableEq F]
    (h2 : (2 : F) = 0) (γ κ : Nat → F) (rb : Nat) (hκ : ∀ t, t < rb → κ t ≠ 0)
    (rows J q N0 : Nat) (hJ0 : 0 < J) (hJ : J ≤ rows) (hN : N0 + q ≤ 2 ^ rb) (X : Nat → F)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → X i ≠ X j) (c0 c1 : Nat → Fin 5 → F)
    (hrank : (Dsig.Crypto.RowRank.eliminate (5 * (N0 + 1)) (J * N0)
      (Dsig.Crypto.RowRank.pencilMat J N0
        (fun v => c0 (rows - J + v)) (fun v => c1 (rows - J + v)))).2.length = 5 * (N0 + 1)) : RowsReachStage (uniRow rows J) (tableBlockFib rows γ κ rb q X) (stage γ κ rb rows c0 c1) :=
  @AtWidth.tableBlockFib_stage_rowsReach 5 inferInstance F inferInstance inferInstance h2 γ κ rb hκ rows J q N0 hJ0 hJ hN X hdist c0 c1 hrank

theorem shippedLanes_fLinear (f0 rb : Nat) (z : List BinExt320) : FLinear (shippedLanes f0 rb z) :=
  @AtWidth.shippedLanes_fLinear .five f0 rb z

theorem codePointList_drop6_length {rb f0 : Nat} {z : List BinExt320}
    (hz : z.length = 6 + rb + f0) : ((codePointList rb f0 z).drop 6).length = f0 + rb :=
  @AtWidth.codePointList_drop6_length .five rb f0 z hz

theorem shippedLanes_eq_packedRow {f0 rb : Nat} {z : List BinExt320}
    (hz : z.length = 6 + rb + f0) (x : Table) (k : Fin 320) : shippedLanes f0 rb z x k = Dsig.Spine.packedRow (shippedLaneEval f0 rb z x) k.val :=
  @AtWidth.shippedLanes_eq_packedRow .five f0 rb z hz x k

theorem shippedLaneEval_zero_of_shippedLanes_zero {f0 rb : Nat} {z : List BinExt320}
    (hz : z.length = 6 + rb + f0) {x : Table}
    (hL : shippedLanes f0 rb z x = OpeningMask.zero) (u : Nat) (hu : u < 64) : shippedLaneEval f0 rb z x u = zero :=
  @AtWidth.shippedLaneEval_zero_of_shippedLanes_zero .five f0 rb z hz x hL u hu

theorem sigmaOf_zero_of_shippedLanes_zero {f0 rb : Nat} {z : List BinExt320}
    (hz : z.length = 6 + rb + f0) {x : Table}
    (hL : shippedLanes f0 rb z x = OpeningMask.zero)
    (pf : Dsig.Spine.BinPcsVerify.Proof)
    (hlanes : ∀ u, u < 64 → Dsig.Spine.BinPcsVerify.laneEvalsOf pf 0 u = shippedLaneEval f0 rb z x u)
    (η α : BinExt320) : Dsig.Spine.BinPcsVerify.sigmaOf pf 1 η α = zero :=
  @AtWidth.sigmaOf_zero_of_shippedLanes_zero .five f0 rb z hz x hL pf hlanes η α

theorem mle_tableBits_eq_codePoint_mle (p : Row) (x : Table) (z : List BinExt320)
    (hbit : p.bitVars = 6 + rowBits p + f0 p) (hz : z.length = p.bitVars) : Twist.mle (tableBits p x) z =
      Dsig.Category.mle (codePointList (rowBits p) (f0 p) z)
        (Dsig.Spine.committedBitTable (codeWord (f0 p) (rowBits p) x)) :=
  @AtWidth.mle_tableBits_eq_codePoint_mle .five p x z hbit hz

theorem mle_zero_of_shippedLanes_zero (p : Row) (x : Table) (z : List BinExt320)
    (hbit : p.bitVars = 6 + rowBits p + f0 p) (hz : z.length = p.bitVars)
    (hL : shippedLanes (f0 p) (rowBits p) z x = OpeningMask.zero) : Twist.mle (tableBits p x) z = zero :=
  @AtWidth.mle_zero_of_shippedLanes_zero .five p x z hbit hz hL

theorem shippedRounds_fLinear (f0 rb : Nat) (roundW : Fin (4 * f0) → Nat → BinExt320) : FLinear (shippedRounds f0 rb roundW) :=
  @AtWidth.shippedRounds_fLinear .five f0 rb roundW

theorem roundElemOf_eq_zero_iff (f0 rb : Nat) (roundW : Fin (4 * f0) → Nat → BinExt320)
    (x : Table) (r : Fin (4 * f0)) : roundElemOf f0 rb roundW x r = zero ↔
      ∀ l : Fin 5, shippedRounds f0 rb roundW x ⟨5 * r.val + l.val, by omega⟩ = 0 :=
  @AtWidth.roundElemOf_eq_zero_iff .five f0 rb roundW x r

theorem shippedLR_fLinear (f0 rb : Nat) (z : List BinExt320)
    (roundW : Fin (4 * f0) → Nat → BinExt320) : FLinear (shippedLR f0 rb z roundW) :=
  @AtWidth.shippedLR_fLinear .five f0 rb z roundW

theorem claimGo_eq_last_c0 (pf : Dsig.Spine.BinPcsVerify.Proof) (tf f0 : Nat)
    (hf0 : 1 ≤ f0) (htf : f0 ≤ tf) (rs : List (BinExt320 × BinExt320)) (hrs : rs.length = f0)
    (hprev : ∀ t, t < f0 - 1 →
      pf.sumcheck.getD t (zero, zero) = (zero, zero) ∧
      pf.terms.getD t (zero, zero) = (zero, zero))
    (hlastC2 : (pf.sumcheck.getD (f0 - 1) (zero, zero)).2 = zero)
    (hlastT : pf.terms.getD (f0 - 1) (zero, zero) = (zero, zero)) : Dsig.Spine.BinPcsVerify.claimGo pf tf 0 zero rs =
      (pf.sumcheck.getD (f0 - 1) (zero, zero)).1 :=
  @AtWidth.claimGo_eq_last_c0 .five pf tf f0 hf0 htf rs hrs hprev hlastC2 hlastT

theorem dropLastC0_lt {f0 i : Nat} (hf0 : 1 ≤ f0) (hi : i < 320 + 20 * f0 - 5) : dropLastC0 f0 i < 320 + 20 * f0 :=
  @AtWidth.dropLastC0_lt .five f0 i hf0 hi

theorem h3_of_general_position {KW : Type}
    (f0 rb rows J q total tf : Nat) (hf0 : 1 ≤ f0) (htf : f0 ≤ tf) (hq : q ≤ 2 ^ rb) (hJ : J ≤ rows)
    (γ κ : Nat → GF2_64) (hκ : ∀ t, t < rb → κ t ≠ 0) (X : Nat → GF2_64)
    (c0 c1 : Nat → Fin 5 → GF2_64)
    (z : List BinExt320) (hz : z.length = 6 + rb + f0)
    (roundW : Fin (4 * f0) → Nat → BinExt320)
    (W : Table → KW → GF2_64)
    (pfOf : Table → Dsig.Spine.BinPcsVerify.Proof)
    (η α : BinExt320) (rs : List (BinExt320 × BinExt320)) (hrs : rs.length = f0)
    (hpfLanes : ∀ x u, u < 64 →
      Dsig.Spine.BinPcsVerify.laneEvalsOf (pfOf x) 0 u = shippedLaneEval f0 rb z x u)
    (hpfSum : ∀ x t, (ht : t < f0) →
      (pfOf x).sumcheck.getD t (zero, zero) =
        (roundElemOf f0 rb roundW x ⟨4 * t + 0, by omega⟩,
         roundElemOf f0 rb roundW x ⟨4 * t + 1, by omega⟩))
    (hpfTerms : ∀ x t, (ht : t < f0) →
      (pfOf x).terms.getD t (zero, zero) =
        (roundElemOf f0 rb roundW x ⟨4 * t + 2, by omega⟩,
         roundElemOf f0 rb roundW x ⟨4 * t + 3, by omega⟩))
    (hstageEnd : ∀ x, W x = OpeningMask.zero → stage γ κ rb rows c0 c1 x = OpeningMask.zero →
      Dsig.Spine.BinPcsVerify.claimGo (pfOf x) tf 0
        (Dsig.Spine.BinPcsVerify.sigmaOf (pfOf x) 1 η α) rs = zero)
    (F : SyzygyFamily γ κ rb rows J q X c0 c1 total)
    (hgp : (Dsig.Crypto.RowRank.eliminate (320 + 20 * f0 - 5) total
      (gpMatrix f0 rb z roundW hf0 F)).2.length = 320 + 20 * f0 - 5)
    (hW : OpeningMask.Additive W) (hWrow : VanishesOn (uniRow rows J) W) : KernelReachesEarlyKer (uniRow rows J)
      (tableBlockFib rows γ κ rb q X)
      (stage γ κ rb rows c0 c1)
      (shippedLR f0 rb z roundW) W :=
  @AtWidth.h3_of_general_position .five KW f0 rb rows J q total tf hf0 htf hq hJ γ κ hκ X c0 c1 z hz roundW W pfOf η α rs hrs hpfLanes hpfSum hpfTerms hstageEnd F hgp hW hWrow

theorem bankRow_shift_off_data {KS KL KW : Type}
    (B : BatchInputs) (B_rows J d : Nat)
    (γ κ_norm : Nat → GF2_64) (X : Nat → GF2_64)
    (hB : B_rows ≤ rows B.plan - J)
    (hw : width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (hiNe : ∀ r ∈ (B.point.toList.drop (6 + width B.plan)).take
      (rowBits B.plan - width B.plan), r ≠ one)
    (ν : Nat → Nat → GF2_64)
    (hνSupp : ∀ j y, 2 ^ width B.plan ≤ y → ν j y = 0)
    (hνKer : ∀ j i, i < B.plan.queries →
      mlRead (width B.plan)
        (fun t => κ_norm t * Dsig.Crypto.PadsInterpolation.subspacePoly γ t (X i)) (ν j) = 0)
    (pivot : (Dsig.Crypto.RowRank.eliminate 320 d (padRowMatrix B ν)).2.length = 320)
    {S : Table → KS → GF2_64} {LR : Table → KL → GF2_64} {W : Table → KW → GF2_64}
    (hs : FLinear S) (hl : FLinear LR)
    (hWu : VanishesOn (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J)) W)
    (hrows : RowsReachStage (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) B.plan.queries X) S)
    (hearly : KernelReachesEarlyKer (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) B.plan.queries X) S LR W)
    (target : Fin (5 * B_rows) → GF2_64) : ∃ u_ker : Table,
      Supp (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J)) u_ker ∧
      (∀ v, B_rows ≤ v → v < rows B.plan - J → ∀ y, u_ker (v, y) = 0) ∧
      tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) B.plan.queries X u_ker = OpeningMask.zero ∧
      S u_ker = OpeningMask.zero ∧ LR u_ker = OpeningMask.zero ∧ W u_ker = OpeningMask.zero ∧
      bankRowLimbs B B_rows u_ker = target :=
  @AtWidth.bankRow_shift_off_data .five KS KL KW B.plan.queries B B_rows J d γ κ_norm X hB hw fit hiNe ν hνSupp hνKer pivot S LR W hs hl hWu hrows hearly target

theorem h4_of_pad_row_rank {KS KL KW : Type}
    (B : BatchInputs) (B_rows J d : Nat)
    (γ κ_norm : Nat → GF2_64) (X : Nat → GF2_64)
    (hB : B_rows ≤ rows B.plan - J)
    (hw : width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (hiNe : ∀ r ∈ (B.point.toList.drop (6 + width B.plan)).take
      (rowBits B.plan - width B.plan), r ≠ one)
    (ν : Nat → Nat → GF2_64)
    (hνSupp : ∀ j y, 2 ^ width B.plan ≤ y → ν j y = 0)
    (hνKer : ∀ j i, i < B.plan.queries →
      mlRead (width B.plan)
        (fun t => κ_norm t * Dsig.Crypto.PadsInterpolation.subspacePoly γ t (X i)) (ν j) = 0)
    (pivot : (Dsig.Crypto.RowRank.eliminate 320 d (padRowMatrix B ν)).2.length = 320)
    {S : Table → KS → GF2_64} {LR : Table → KL → GF2_64} {W : Table → KW → GF2_64}
    (hs : FLinear S) (hl : FLinear LR)
    (hWu : VanishesOn (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J)) W)
    (hrows : RowsReachStage (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) B.plan.queries X) S)
    (hearly : KernelReachesEarlyKer (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) B.plan.queries X) S LR W) : PadKernelReachesCoupling
      (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J))
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) B.plan.queries X)
      S LR (bankRowLimbs B B_rows) :=
  @AtWidth.h4_of_pad_row_rank .five KS KL KW B.plan.queries B B_rows J d γ κ_norm X hB hw fit hiNe ν hνSupp hνKer pivot S LR W hs hl hWu hrows hearly

theorem batchEvalGo_add (b1 b2 : Nat → BinExt320) : ∀ (j : Nat) (c1 c2 : BinExt320) (rs : List BinExt320),
      batchEvalGo (fun k => add (b1 k) (b2 k)) j (add c1 c2) rs =
        add (batchEvalGo b1 j c1 rs) (batchEvalGo b2 j c2 rs) :=
  @AtWidth.batchEvalGo_add .five b1 b2

theorem batchEvalGo_clear_eq_stateAt (B : BatchInputs) (x : Table) : ∀ (k : Nat), k ≤ B.plan.bitVars →
      batchEvalGo (clear B x) k (stateAt B x k) (B.point.toList.drop k) =
        stateAt B x B.plan.bitVars :=
  @AtWidth.batchEvalGo_clear_eq_stateAt .five B x

theorem batchEvalGo_initBatch (copRhs : BinExt320) (rs : List BinExt320) (hrs : 1 ≤ rs.length) : batchEvalGo (initBatch copRhs rs) 0 copRhs rs = zero :=
  @AtWidth.batchEvalGo_initBatch .five copRhs rs hrs

theorem dataRow_padEval_ker_silent_lift {KS KL KW : Type}
    (B : BatchInputs) (_B_rows J u : Nat)
    (γ κ_norm : Nat → GF2_64) (X : Nat → GF2_64)
    (hu : u < rows B.plan - J)
    (hw : width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (p : Nat → GF2_64)
    (hpSupp : ∀ y, 2 ^ width B.plan ≤ y → p y = 0)
    (hpFib : ∀ i, i < B.plan.queries →
      mlRead (width B.plan)
        (fun t => κ_norm t * Dsig.Crypto.PadsInterpolation.subspacePoly γ t (X i)) p = 0)
    (hpEval : padEval B p = zero)
    {S : Table → KS → GF2_64} {LR : Table → KL → GF2_64} {W : Table → KW → GF2_64}
    (hs : FLinear S)
    (hWu : VanishesOn (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J)) W)
    (hrows : RowsReachStage (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) B.plan.queries X) S)
    (hearly : KernelReachesEarlyKer (uniRow (rows B.plan) J)
      (tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) B.plan.queries X) S LR W) : ∃ κ : Table,
      Supp (uniform (dataRowPad (rows B.plan) J (width B.plan)) (uniRow (rows B.plan) J)) κ ∧
      tableBlockFib (rows B.plan) γ κ_norm (rowBits B.plan) B.plan.queries X κ = OpeningMask.zero ∧
      S κ = OpeningMask.zero ∧ LR κ = OpeningMask.zero ∧ W κ = OpeningMask.zero ∧
      (∀ v, v < rows B.plan - J → rowFold B κ v = zero) ∧
      (∀ y, κ (u, y) = p y) :=
  @AtWidth.dataRow_padEval_ker_silent_lift .five KS KL KW B.plan.queries B _B_rows J u γ κ_norm X hu hw fit p hpSupp hpFib hpEval S LR W hs hWu hrows hearly

theorem tooth_hiNe_needed_for_pad_row_rank (B : BatchInputs) (u v : Nat) (p : Nat → GF2_64)
    (hp : ∀ y, 2 ^ width B.plan ≤ y → p y = 0)
    (hw : width B.plan ≤ rowBits B.plan)
    (fit : 6 + rowBits B.plan ≤ B.plan.bitVars)
    (hbad : one ∈ (B.point.toList.drop (6 + width B.plan)).take (rowBits B.plan - width B.plan)) : rowFold B (rowTable u p) v = zero :=
  @AtWidth.tooth_hiNe_needed_for_pad_row_rank .five B u v p hp hw fit hbad

theorem tooth_boolean_zero_low_point_collapses_padEval (B : BatchInputs) (p : Nat → GF2_64)
    (hzero : B.point.toList.take (6 + width B.plan) = List.replicate (6 + width B.plan) zero) : padEval B p = bitVal ((p 0).val.testBit 0) :=
  @AtWidth.tooth_boolean_zero_low_point_collapses_padEval .five B p hzero

theorem tooth_topNe_needed_topRowFactor_zero : ∀ (rs : List BinExt320), zero ∈ rs → topRowFactor rs = zero :=
  @AtWidth.tooth_topNe_needed_topRowFactor_zero .five

namespace ShippedZku1Tape

theorem ext {rows J s : Nat} {t₁ t₂ : ShippedZku1Tape rows J s}
    (hc : t₁.copBank = t₂.copBank) (hb : t₁.batchBank = t₂.batchBank)
    (hp : t₁.pcsTape = t₂.pcsTape) : t₁ = t₂ :=
  @AtWidth.ShippedZku1Tape.ext .five rows J s t₁ t₂ hc hb hp

end ShippedZku1Tape

namespace ShippedZku1Context

variable {KW Shape PubIo Witness Coins LaterOut : Type}

abbrev runtimeChecksOk (ctx : ShippedZku1Context KW Shape PubIo Witness Coins LaterOut) :=
  @AtWidth.ShippedZku1Context.runtimeChecksOk .five KW Shape PubIo Witness Coins LaterOut ctx

abbrev table (ctx : ShippedZku1Context KW Shape PubIo Witness Coins LaterOut) :=
  @AtWidth.ShippedZku1Context.table .five KW Shape PubIo Witness Coins LaterOut ctx

abbrev view (ctx : ShippedZku1Context KW Shape PubIo Witness Coins LaterOut) :=
  @AtWidth.ShippedZku1Context.view .five KW Shape PubIo Witness Coins LaterOut ctx

noncomputable abbrev proverOut (ctx : ShippedZku1Context KW Shape PubIo Witness Coins LaterOut) :=
  @AtWidth.ShippedZku1Context.proverOut .five KW Shape PubIo Witness Coins LaterOut ctx

noncomputable abbrev proverDist {tapeSize : Nat} (ctx : ShippedZku1Context KW Shape PubIo Witness Coins LaterOut) :=
  @AtWidth.ShippedZku1Context.proverDist .five KW Shape PubIo Witness Coins LaterOut tapeSize ctx

theorem proverOut_isSome_iff (ctx : ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (coins : Coins) (w wRef : Witness)
    (t : ShippedZku1Tape (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan)) : (ctx.proverOut coins w wRef t).isSome = true ↔ ctx.runtimeChecksOk :=
  @AtWidth.ShippedZku1Context.proverOut_isSome_iff .five KW Shape PubIo Witness Coins LaterOut ctx coins w wRef t

theorem shipped_zku1_two_witness_bijection (ctx : ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1) : ∃ (φ₀₁ φ₁₀ : ShippedZku1Tape (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan) →
                 ShippedZku1Tape (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan)),
      (∀ t, φ₁₀ (φ₀₁ t) = t) ∧
      (∀ t, φ₀₁ (φ₁₀ t) = t) ∧
      Function.Injective φ₀₁ ∧
      Function.Surjective φ₀₁ ∧
      (∀ t, ctx.proverOut coins w0 w1 t = ctx.proverOut coins w1 w0 (φ₀₁ t)) :=
  @AtWidth.ShippedZku1Context.shipped_zku1_two_witness_bijection .five KW Shape PubIo Witness Coins LaterOut ctx stmt coins w0 w1 hw0 hw1

theorem shipped_zku1_prhl_zero_dist {tapeSize : Nat}
    (ctx : ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (codec : ShippedTapeCodec (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan) tapeSize)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1) : PrhlTriple tapeSize
      (ctx.proverDist codec coins w0 w1)
      (ctx.proverDist codec coins w1 w0) Eq 0 ∧
    PrhlCoupling tapeSize tapeSize
      (ctx.proverDist codec coins w0 w1)
      (ctx.proverDist codec coins w1 w0) Eq 0 ∧
    ∀ D : Option (ShippedZku1View ctx.B.plan.bitVars (f0 ctx.B.plan) LaterOut) → Bool,
      natAbsDiff
        ((ctx.proverDist codec coins w0 w1).mass D)
        ((ctx.proverDist codec coins w1 w0).mass D) = 0 :=
  @AtWidth.ShippedZku1Context.shipped_zku1_prhl_zero_dist .five KW Shape PubIo Witness Coins LaterOut tapeSize ctx codec stmt coins w0 w1 hw0 hw1

theorem shipped_zku1_zero_retry_leakage (ctx : ShippedZku1Context KW Shape PubIo Witness Coins LaterOut)
    (coins : Coins) (w0 w1 wRef0 wRef1 : Witness)
    (t0 t1 : ShippedZku1Tape (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan)) : (ctx.proverOut coins w0 wRef0 t0).isSome = (ctx.proverOut coins w1 wRef1 t1).isSome :=
  @AtWidth.ShippedZku1Context.shipped_zku1_zero_retry_leakage .five KW Shape PubIo Witness Coins LaterOut ctx coins w0 w1 wRef0 wRef1 t0 t1

end ShippedZku1Context

/-- **Every shipped hiding row across all tiers satisfies every shape precondition of
`ShippedZku1Context`** (all 75 `hidingRows`, `everydayHiding{Chain,Offchain}Rows`,
`commonHiding{Chain,Offchain}Rows`, `smallTableRows`, `paymentRows`, `microRows`). -/
theorem shippedHidingRows_bridge_shape_ok :
    shippedHidingRows.all shippedBridgeShapeOk = true := by
  decide +kernel

/-- Concrete `UniformPlan::for_slab_128` shipped rows (`HidingRows` / `ShapedRows.microRows`). -/
def row_for_slab_128_18_c : Row := ⟨18, .classical128, 6, [5], 7, 21, 140289, 1278, 48597, 59⟩
def row_for_slab_128_19_c : Row := ⟨19, .classical128, 4, [5], 8, 8, 274177, 419, 10153, 96⟩
def row_for_slab_128_19_q : Row := ⟨19, .qrom128, 5, [5], 8, 8, 194177, 1990, 71671, 108⟩
def row_for_slab_128_20_q : Row := ⟨20, .qrom128, 3, [5], 9, 16, 381697, 876, 19458, 176⟩

/-- Every `for_slab_128` row is a member of `shippedHidingRows` and passes `shippedBridgeShapeOk`,
and every `n ≥ 19` row has `≥ 960` free bits per data row in `ker(mlRead s) ∩ ker(padEval B)`
for unopened stage-0 Merkle leaf hiding (`n = 18/c` has `2^6 - 59 = 5` so `64*5 - 320 = 0`, relying
on the `J = 16` uniform rows' free entropy). -/
theorem for_slab_128_rows_verified :
    row_for_slab_128_18_c ∈ hidingRows0 ∧ shippedBridgeShapeOk row_for_slab_128_18_c = true ∧
    row_for_slab_128_19_c ∈ hidingRows0 ∧ shippedBridgeShapeOk row_for_slab_128_19_c = true ∧
      64 * (2 ^ padBits row_for_slab_128_19_c.queries - row_for_slab_128_19_c.queries) - 320 = 1728 ∧
    row_for_slab_128_19_q ∈ hidingRows0 ∧ shippedBridgeShapeOk row_for_slab_128_19_q = true ∧
      64 * (2 ^ padBits row_for_slab_128_19_q.queries - row_for_slab_128_19_q.queries) - 320 = 960 ∧
    row_for_slab_128_20_q ∈ hidingRows0 ∧ shippedBridgeShapeOk row_for_slab_128_20_q = true ∧
      64 * (2 ^ padBits row_for_slab_128_20_q.queries - row_for_slab_128_20_q.queries) - 320 = 4800 := by
  decide +kernel

/-- Shipped `FlowAdmission` rows (`bitVars = 24`, `f0 = 6`): `Everyday80 Chain` (measured from
`flow_admission_proof_verifies_and_rejects_tampering`) and `Standard128` (`Qrom128`). -/
def row_flow_admit_everyday80 : Row := ⟨24, .everyday80, 4, [6, 3], 9, 20, 270465, 3440, 116081, 81⟩
def row_flow_admit_standard128 : Row := ⟨24, .qrom128, 3, [6, 2], 10, 18, 378369, 315402, 9771902, 174⟩

/-- Both shipped `FlowAdmission` rows belong to `shippedHidingRows`, pass `shippedBridgeShapeOk`,
and leave `2,688` (`Everyday80`) and `4,928` (`Standard128`) free bits per data row in
`ker(mlRead s) ∩ ker(padEval B)` behind unopened stage-0 Merkle siblings (so `P(pad_row_rank < 320)`
is at most `2^-2688` and `2^-4928`, respectively). -/
theorem flow_admission_rows_verified :
    row_flow_admit_everyday80 ∈ shippedHidingRows ∧ shippedBridgeShapeOk row_flow_admit_everyday80 = true ∧
      64 * (2 ^ padBits row_flow_admit_everyday80.queries - row_flow_admit_everyday80.queries) - 320 = 2688 ∧
    row_flow_admit_standard128 ∈ shippedHidingRows ∧ shippedBridgeShapeOk row_flow_admit_standard128 = true ∧
      64 * (2 ^ padBits row_flow_admit_standard128.queries - row_flow_admit_standard128.queries) - 320 = 4928 := by
  decide +kernel

/-- Shipped `Pool5Spend` rows (`Spending::prove`, `GF(2^320)`): `Everyday80 Offchain`
(`bitVars = 21`, `f0 = 6`, `queries = 112`) and `Standard128 Offchain` (`bitVars = 22`,
`f0 = 5`, `queries = 176`), as measured directly from `Spending::prove` on a real spend. -/
def row_pool5_spend_everyday80 : Row := ⟨21, .everyday80, 3, [6], 9, 12, 381697, 876, 19458, 112⟩
def row_pool5_spend_standard128 : Row := ⟨22, .qrom128, 3, [5, 2], 9, 16, 381697, 876, 19458, 176⟩

/-- Both shipped `Pool5Spend` rows (`GF(2^320)`) belong to `shippedHidingRows`, pass
`shippedBridgeShapeOk`, and leave `704` (`Everyday80`) and `4,800` (`Standard128`) free bits per
data row in `ker(mlRead s) ∩ ker(padEval B)` behind unopened stage-0 Merkle siblings. -/
theorem pool5_spend_rows_verified :
    row_pool5_spend_everyday80 ∈ shippedHidingRows ∧ shippedBridgeShapeOk row_pool5_spend_everyday80 = true ∧
      64 * (2 ^ padBits row_pool5_spend_everyday80.queries - row_pool5_spend_everyday80.queries) - 320 = 704 ∧
    row_pool5_spend_standard128 ∈ shippedHidingRows ∧ shippedBridgeShapeOk row_pool5_spend_standard128 = true ∧
      64 * (2 ^ padBits row_pool5_spend_standard128.queries - row_pool5_spend_standard128.queries) - 320 = 4800 := by
  decide +kernel

/-- Every `Qrom128` row in `hidingRows` leaves at least `64` free bits per data row in
`ker(mlRead s) ∩ ker(padEval B)` (in fact `≥ 960` bits per data row). -/
theorem hidingRows_qrom128_unopened_entropy :
    (Dsig.ConcreteSecurity.BinPcsPlan.hidingRows.filter (fun r => r.target == .qrom128)).all
      (fun r => decide (960 ≤ 64 * (2 ^ padBits r.queries - r.queries) - 320)) = true := by
  decide +kernel

end Dsig.Crypto.UniformShippedBridge

#assert_std_axioms
  Dsig.Crypto.UniformShippedBridge.AtWidth.h3_of_general_position
  Dsig.Crypto.UniformShippedBridge.AtWidth.h4_of_pad_row_rank
  Dsig.Crypto.UniformShippedBridge.AtWidth.ShippedZku1Context.shipped_zku1_triangular_bijection
  Dsig.Crypto.UniformShippedBridge.AtWidth.ShippedZku1Context.shipped_zku1_prhl_zero_dist
  Dsig.Crypto.UniformShippedBridge.disjoint_dataRowPad_uniRow
  Dsig.Crypto.UniformShippedBridge.uniform_dataRowPad_eq_isUniform
  Dsig.Crypto.UniformShippedBridge.tableBlockFib_fLinear
  Dsig.Crypto.UniformShippedBridge.codeFib_zero_of_tableBlockFib_zero
  Dsig.Crypto.UniformShippedBridge.codeFib_fLinear
  Dsig.Crypto.UniformShippedBridge.stage_fLinear
  Dsig.Crypto.UniformShippedBridge.row_pad_exists
  Dsig.Crypto.UniformShippedBridge.tablePadSolve_supp
  Dsig.Crypto.UniformShippedBridge.tablePadSolve_congr_row
  Dsig.Crypto.UniformShippedBridge.tablePadSolve_cancels
  Dsig.Crypto.UniformShippedBridge.dataRowPad_padsReachFibers
  Dsig.Crypto.UniformShippedBridge.tableBlockFib_stage_rowsReach
  Dsig.Crypto.UniformShippedBridge.shippedLanes_fLinear
  Dsig.Crypto.UniformShippedBridge.shippedLanes_eq_packedRow
  Dsig.Crypto.UniformShippedBridge.shippedLaneEval_zero_of_shippedLanes_zero
  Dsig.Crypto.UniformShippedBridge.sigmaOf_zero_of_shippedLanes_zero
  Dsig.Crypto.UniformShippedBridge.mle_tableBits_eq_codePoint_mle
  Dsig.Crypto.UniformShippedBridge.mle_zero_of_shippedLanes_zero
  Dsig.Crypto.UniformShippedBridge.shippedRounds_fLinear
  Dsig.Crypto.UniformShippedBridge.shippedLR_fLinear
  Dsig.Crypto.UniformShippedBridge.claimGo_eq_last_c0
  Dsig.Crypto.UniformShippedBridge.h3_of_general_position
  Dsig.Crypto.UniformShippedBridge.compensate_table
  Dsig.Crypto.UniformShippedBridge.bankRow_shift_off_data
  Dsig.Crypto.UniformShippedBridge.h4_of_pad_row_rank
  Dsig.Crypto.UniformShippedBridge.batchEvalGo_add
  Dsig.Crypto.UniformShippedBridge.batchEvalGo_clear_eq_stateAt
  Dsig.Crypto.UniformShippedBridge.batchEvalGo_initBatch
  Dsig.Crypto.UniformShippedBridge.ShippedZku1Context.proverOut_isSome_iff
  Dsig.Crypto.UniformShippedBridge.ShippedZku1Context.shipped_zku1_two_witness_bijection
  Dsig.Crypto.UniformShippedBridge.ShippedZku1Context.shipped_zku1_prhl_zero_dist
  Dsig.Crypto.UniformShippedBridge.ShippedZku1Context.shipped_zku1_zero_retry_leakage
  Dsig.Crypto.UniformShippedBridge.dataRow_padEval_ker_silent_lift
  Dsig.Crypto.UniformShippedBridge.shippedHidingRows_bridge_shape_ok
  Dsig.Crypto.UniformShippedBridge.for_slab_128_rows_verified
  Dsig.Crypto.UniformShippedBridge.flow_admission_rows_verified
  Dsig.Crypto.UniformShippedBridge.pool5_spend_rows_verified
  Dsig.Crypto.UniformShippedBridge.hidingRows_qrom128_unopened_entropy
  Dsig.Crypto.UniformShippedBridge.tooth_hiNe_needed_for_pad_row_rank
  Dsig.Crypto.UniformShippedBridge.tooth_boolean_zero_low_point_collapses_padEval
  Dsig.Crypto.UniformShippedBridge.tooth_topNe_needed_topRowFactor_zero

