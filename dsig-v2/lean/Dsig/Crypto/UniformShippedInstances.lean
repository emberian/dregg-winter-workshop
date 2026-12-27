-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformLaterStages
import Dsig.Crypto.UniformMachineSpend
import Dsig.Crypto.UniformCoinChecks
import Dsig.Spine.UniformZkByteVerify
import Dsig.Spine.OpeningIop
import Dsig.Spine.UniformZkFoldedBank
import Dsig.BinField.ChallengeFieldAlg

/-!
# Fixed-coin privacy of the algebraic opening

`mkShippedContext` builds the 320-bit bridge for Pool5Spend and FlowAdmission,
each at Everyday80 and Standard128. The resolver and placement proofs for
Pool5Spend use the single-segment verifier. The FlowAdmission builders take
a placement certificate. Its single-segment example only tests the interface.

With the public statement and coins fixed, two valid witnesses have the same
distribution of `Option ShippedZku1View` over independent uniform finite masks.
The general finite pairing works at both 192 and 320 bits. It bounds the
coprocessor bank by the runs, the batch bank by twice the number of variables
and the row masks by the actual row and pad widths. It doesn't assume a finite
encoding of arbitrary functions on Nat. The wallet corollaries use just one
witness per prover. Repeated draws produce one opening per distinct index.

The conclusion includes retries. If the checks fail both sides always return
`none`. The emitted decision on the model’s ranks accepts exactly when the finite output can vary (for a positive variable count). The examples
supply distinct inputs, without certifying that the ranks pass for those coins.

Applying the builders to an execution requires matching the witness relation,
coprocessor traces, pieces, coins, rank inputs and representation. In particular
`RustCoprocessorClaimsMatchData` is a hypothesis about every valid witness pair.
`RustFlowAdmissionMultiSegmentLayout` checks geometry, not correspondence to
the multi-segment Rust circuit. The view excludes stage-zero authentication,
post-root grinding and the non-interactive derivation of challenges.
-/

namespace Dsig.Crypto.UniformShippedInstances

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Crypto.OpeningMask (Supp Off uniform VanishesOn Additive conv)
open Dsig.Crypto.OpeningPads (mlRead mlRead_add mlRead_zero mlRead_congr)
open Dsig.Crypto.CosetPads (Independent normKappa foldedBasis foldedBasis_independent
  codeBasis_eq_foldedBasis gf64_independent basis_norm_ne_zero)
open Dsig.Crypto.OpeningShipped (flat tableIndex tableIndex_eq codeIndex codeIndex_eq
  codeFib codeFib_additive stage stage_additive uniRow pencil twiddleBasis inv_ne_zero')
open Dsig.Crypto.CosetZkBaseFold (gf64StdBasis gf2_64_two_eq_zero psum_split)
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_congr psum_add psum_mul_left psum_single)
open Dsig.Crypto.PadsInterpolation (subspacePoly affinePt affinePt_ne_of_ne psum_zero')
open Dsig.Crypto.UniformZkWholeProofHvzk (ExtWidth FLinear smul rsum rsum_congr MaskTape PublicStatement)
open Dsig.Crypto.UniformZkWholeProofHvzk.PadRows (width rows f0 gamma)
open Dsig.Crypto.UniformZkWholeProofHvzk.Batch (tableBitsAt tableBits weight clear sent stateAt)
open Dsig.Crypto.UniformZkWholeProofHvzk.BankRow (rowBits rowFold padEval highWordFactor
  topRowFactor padRowMatrix bankRowLimbs bankRow_all_rounds_zero rowFold_add)
open Dsig.Crypto.UniformShippedBridge (Table BatchInputs dataRowPad disjoint_dataRowPad_uniRow
  tableBlockFib tableBlockFib_fLinear codeFib_zero_of_tableBlockFib_zero
  stage_fLinear tablePadSolve tablePadSolve_supp tablePadSolve_congr_row tablePadSolve_cancels
  tableBlockFib_stage_rowsReach codeWord codePointList shippedLaneEval shippedLanes
  shippedLaneEval_zero_of_shippedLanes_zero mle_zero_of_shippedLanes_zero
  shippedRounds shippedRounds_fLinear shippedLR shippedLR_fLinear SyzygyFamily gpMatrix
  h3_of_general_position bankRow_shift_off_data batchEvalGo batchEvalGo_clear_eq_stateAt
  batchEvalGo_initBatch ShippedZku1Tape ShippedZku1View ShippedTapeCodec ShippedZku1Context
  row_pool5_spend_everyday80 row_flow_admit_everyday80
  row_pool5_spend_standard128 row_flow_admit_standard128)
open Dsig.Crypto.UniformLaterStages (coeffWeight foldWeightRounds stage0RoundW stage0C0 stage0C1
  stage0PfOf stage0PfOf_hpfLanes stage0PfOf_hpfSum stage0PfOf_hpfTerms stage0PfOf_hstageEnd
  LaterStageCoins LaterStageCoinsOk LaterStagesOut laterStagesOf)
open Dsig.Spine (wordTrue rlc)
open Dsig.Spine.ClaimBatch (Weight LinClaim eqPairs weightCube termsCube batchWeight)
open Dsig.Spine.BinPcsVerify (E Bytes Proof MerkleSuite wordVars totalFolds)
open Dsig.Spine.UniformZkByteCodec (BinZkProfile Hid SparseQuery PlacedPiece ReservedPlacement
  reduceQuadRound placeWithReserved bankWordIndex)
open Dsig.Spine.UniformZkByteVerify (UniformPlanConfig resolveUniformPlan bankDot)
open Dsig.Spine.UniformZkFoldedBank (bankAt)
open Dsig.ConcreteSecurity.BinPcsPlan (Row Destination padBits)
open Dsig.Emit.Duplex (Permutation)
open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare

local instance : Lean.Grind.Field GF2 := PadsInterpolation.fieldOfLawfulField GF2

/-! ## 1. Computable Nullspace Extractor from `RowRank.eliminate` -/

section Nullspace

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]

/-- `x` lies in the right kernel of the `m × n` matrix `M`. -/
def InKernel (n m : Nat) (M : Nat → Nat → F) (x : Nat → F) : Prop :=
  ∀ i, i < m → psum n (fun j => M i j * x j) = 0

omit [DecidableEq F] in
theorem inKernel_of_swap {n m : Nat} {M : Nat → Nat → F} {a b : Nat} {x : Nat → F}
    (ha : a < m) (hb : b < m) (h : InKernel n m (RowRank.swapFull M a b) x) :
    InKernel n m M x := by
  intro i hi
  by_cases hia : i = a
  · rw [hia]
    have hb' := h b hb
    by_cases hab : b = a
    · rw [hab] at hb'; simpa only [RowRank.swapFull, ↓reduceIte] using hb'
    · simpa only [RowRank.swapFull, hab, ↓reduceIte] using hb'
  · by_cases hib : i = b
    · rw [hib]
      have ha' := h a ha
      simpa only [RowRank.swapFull, ↓reduceIte] using ha'
    · have hi' := h i hi
      simpa only [RowRank.swapFull, hia, hib, ↓reduceIte] using hi'

omit [DecidableEq F] in
theorem inKernel_of_scale {n m : Nat} {M : Nat → Nat → F} {r : Nat} {k : F} {x : Nat → F}
    (hk : k ≠ 0) (h : InKernel n m (RowRank.scaleFull M r k) x) :
    InKernel n m M x := by
  intro i hi
  have hi' := h i hi
  by_cases hir : i = r
  · subst hir
    simp only [RowRank.scaleFull, ↓reduceIte] at hi'
    rw [psum_congr n _ (fun j => k * (M i j * x j)) (fun j _ => by grind), psum_mul_left] at hi'
    have hinv := Lean.Grind.Field.mul_inv_cancel hk
    calc psum n (fun j => M i j * x j) = (k⁻¹ * k) * psum n (fun j => M i j * x j) := by
          rw [show k⁻¹ * k = k * k⁻¹ by grind, hinv]; grind
      _ = k⁻¹ * (k * psum n (fun j => M i j * x j)) := by grind
      _ = 0 := by rw [hi']; grind
  · simp only [RowRank.scaleFull, hir, ↓reduceIte] at hi'
    exact hi'

omit [DecidableEq F] in
theorem inKernel_of_clear {n m : Nat} {M : Nat → Nat → F} {r : Nat} {f : Nat → F} {x : Nat → F}
    (hr : r < m) (h : InKernel n m (RowRank.clearFull M m r f) x) :
    InKernel n m M x := by
  intro i hi
  have hrow := h r hr
  simp only [RowRank.clearFull, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hrow
  by_cases hir : i = r
  · subst hir; exact hrow
  · have hi' := h i hi
    have hc : i ≠ r ∧ i < m := ⟨hir, hi⟩
    simp only [RowRank.clearFull, hc] at hi'
    rw [psum_congr n _ (fun j => M i j * x j + f i * (M r j * x j)) (fun j _ => by grind),
      psum_add, psum_mul_left, hrow] at hi'
    grind

theorem step_inKernel {m c n : Nat} {M : Nat → Nat → F} {ps : List Nat} {x : Nat → F}
    (hI : RowRank.Inv m c M ps)
    (h : InKernel n m (RowRank.step m (M, ps) c).1 x) :
    InKernel n m M x := by
  by_cases hfull : m ≤ ps.length
  · simp only [RowRank.step, hfull, ↓reduceIte] at h; exact h
  cases hp : RowRank.findPivot M c ps.length (m - ps.length) with
  | none =>
    simp only [RowRank.step, hfull, ↓reduceIte, hp] at h; exact h
  | some p =>
    obtain ⟨hp1, hp2, hpc⟩ := RowRank.findPivot_some M c _ _ _ hp
    have hr : ps.length < m := by omega
    have hpm : p < m := by omega
    let M1 := RowRank.swapFrom M ps.length p c
    let M2 := RowRank.scaleFrom M1 ps.length c (M1 ps.length c)⁻¹
    let M3 := RowRank.clearFrom M2 m ps.length c
    have hst : (RowRank.step m (M, ps) c).1 = M3 := by
      simp only [RowRank.step, hfull, ↓reduceIte, hp]; rfl
    rw [hst] at h
    have hzr : ∀ j, j < c → M ps.length j = 0 := fun j hj => hI.low ps.length (Nat.le_refl _) hr j hj
    have hzp : ∀ j, j < c → M p j = 0 := fun j hj => hI.low p hp1 hpm j hj
    have hM1lo : ∀ i j, j < c → M1 i j = M i j := by
      intro i j hj; simp only [M1, RowRank.swapFrom, show ¬ c ≤ j by omega, ↓reduceIte]
    have hM2lo : ∀ i j, j < c → M2 i j = M1 i j := by
      intro i j hj; simp only [M2, RowRank.scaleFrom, show ¬ c ≤ j by omega, and_false, ↓reduceIte]
    have hM1rc : M1 ps.length c = M p c := by simp only [M1, RowRank.swapFrom, Nat.le_refl, ↓reduceIte]
    have hk : (M1 ps.length c)⁻¹ ≠ 0 := RowRank.ne_zero_inv (by rw [hM1rc]; exact hpc)
    have e1 : M1 = RowRank.swapFull M ps.length p := by
      funext i j
      simp only [M1, RowRank.swapFrom, RowRank.swapFull]
      by_cases hj : c ≤ j
      · simp only [hj, ↓reduceIte]
      · have hj' : j < c := by omega
        simp only [hj, ↓reduceIte]
        by_cases hia : i = ps.length
        · rw [hia]; simp only [↓reduceIte]; rw [hzr j hj', hzp j hj']
        · by_cases hib : i = p
          · subst hib; simp only [hia, ↓reduceIte]; rw [hzr j hj', hzp j hj']
          · simp only [hia, hib, ↓reduceIte]
    have e2 : M2 = RowRank.scaleFull M1 ps.length (M1 ps.length c)⁻¹ := by
      funext i j
      simp only [M2, RowRank.scaleFrom, RowRank.scaleFull]
      by_cases hj : c ≤ j
      · simp only [hj, and_true]
      · have hj' : j < c := by omega
        simp only [hj, and_false, ↓reduceIte]
        by_cases hir : i = ps.length
        · rw [hir, hM1lo ps.length j hj', hzr j hj']; simp only [↓reduceIte]; grind
        · simp only [hir, ↓reduceIte]
    have e3 : M3 = RowRank.clearFull M2 m ps.length (fun i => M2 i c) := by
      funext i j
      simp only [M3, RowRank.clearFrom, RowRank.clearFull]
      by_cases hj : c ≤ j
      · simp only [hj, and_true]
      · have hj' : j < c := by omega
        simp only [hj, and_false, ↓reduceIte]
        have : M2 ps.length j = 0 := by rw [hM2lo ps.length j hj', hM1lo ps.length j hj', hzr j hj']
        by_cases hc : i ≠ ps.length ∧ i < m
        · simp only [hc, this]; grind
        · simp only [hc, ↓reduceIte]
    have s2 : InKernel n m M2 x := inKernel_of_clear hr (by rw [← e3]; exact h)
    have s1 : InKernel n m M1 x := inKernel_of_scale hk (by rw [← e2]; exact s2)
    exact inKernel_of_swap hr hpm (by rw [← e1]; exact s1)

theorem elimFrom_inKernel (h2 : (2 : F) = 0) (m n : Nat) :
    ∀ (k c : Nat) (M : Nat → Nat → F) (ps : List Nat) (x : Nat → F),
      RowRank.Inv m c M ps →
      InKernel n m (RowRank.elimFrom m c k (M, ps)).1 x →
      InKernel n m M x
  | 0, _, _, _, _, _, h => h
  | k + 1, c, M, ps, x, hI, h => by
    have hstep := RowRank.step_spec h2 hI n
    have hmid := elimFrom_inKernel h2 m n k (c + 1) _ _ x hstep.1 h
    exact step_inKernel hI hmid

/-- Free (non-pivot) columns of `eliminate m n M` in ascending order. -/
def elimFreeCols (n : Nat) (ps : List Nat) : List Nat :=
  (List.range n).filter fun c => decide (c ∉ ps)

/-- Canonical right-kernel vector of a row-reduced matrix `(R, ps)` for free column `c ∉ ps`
over characteristic 2: `1` at `c`, `R (ps.idxOf j) c` at each pivot column `j ∈ ps`, `0` elsewhere. -/
def elimNullVec (R : Nat → Nat → F) (ps : List Nat) (c : Nat) (j : Nat) : F :=
  if j = c then 1
  else if j ∈ ps then R (ps.idxOf j) c
  else 0

omit [DecidableEq F] in
theorem elimNullVec_supp {m n : Nat} {R : Nat → Nat → F} {ps : List Nat}
    (hI : RowRank.Inv m n R ps) {c : Nat} (hc : c < n) :
    ∀ j, n ≤ j → elimNullVec R ps c j = 0 := by
  intro j hj
  unfold elimNullVec
  have hne : j ≠ c := by omega
  have hnot : j ∉ ps := by
    intro hmem
    have hk := List.idxOf_lt_length_of_mem hmem
    have hlt := hI.lt _ hk
    rw [List.getElem_idxOf hk] at hlt
    omega
  simp [hne, hnot]

omit [DecidableEq F] in
theorem elimNullVec_inKernel (h2 : (2 : F) = 0) {m n : Nat} {R : Nat → Nat → F} {ps : List Nat}
    (hI : RowRank.Inv m n R ps) {c : Nat} (hc : c < n) (hcNot : c ∉ ps) :
    InKernel n m R (elimNullVec R ps c) := by
  intro i hi
  by_cases hil : i < ps.length
  · have hpiLt : ps[i] < n := hI.lt i hil
    have hpiNe : ps[i] ≠ c := fun h => hcNot (h ▸ List.getElem_mem hil)
    have hterm : ∀ j, j < n →
        R i j * elimNullVec R ps c j =
          (if j = c then R i c else 0) + (if j = ps[i] then R i c else 0) := by
      intro j _
      by_cases hjc : j = c
      · rw [hjc]
        have hne' : c ≠ ps[i] := Ne.symm hpiNe
        simp only [elimNullVec, ↓reduceIte, hne']; grind
      · by_cases hjps : j ∈ ps
        · have hk := List.idxOf_lt_length_of_mem hjps
          have hjk : ps[ps.idxOf j] = j := List.getElem_idxOf hk
          have hu := hI.unit _ hk i hi
          rw [hjk] at hu
          simp only [elimNullVec, hjc, hjps, ↓reduceIte]
          by_cases hik : i = ps.idxOf j
          · have hjpi : j = ps[i] := by simp only [hik]; exact hjk.symm
            rw [hu, ite_eq_left hik, ite_eq_left hjpi, ← hik]; grind
          · have hjne : j ≠ ps[i] := by
              intro he
              rw [← hjk] at he
              rcases Nat.lt_or_gt_of_ne hik with hlt | hgt
              · have := hI.mono i _ hil hk hlt; omega
              · have := hI.mono _ i hk hil hgt; omega
            rw [hu, ite_eq_right hik, ite_eq_right hjne]; grind
        · have hjne : j ≠ ps[i] := fun he => hjps (he ▸ List.getElem_mem hil)
          simp only [elimNullVec, hjc, hjps, hjne, ↓reduceIte]; grind
    rw [psum_congr n _ _ hterm, psum_add, psum_single n c (fun _ => R i c),
      psum_single n ps[i] (fun _ => R i c), ite_eq_left hc, ite_eq_left hpiLt]
    have := Dsig.Crypto.CosetZkBaseFold.char2_add_self h2 (R i c)
    exact this
  · rw [psum_congr n _ (fun _ => (0 : F)) (fun j hj => by
      rw [hI.low i (by omega) hi j hj]; grind), psum_zero']

/-- Computable nullspace basis of an `m × n` matrix `M` extracted from `RowRank.eliminate m n M`. -/
def elimNullBasis (m n : Nat) (M : Nat → Nat → F) (k : Nat) : Nat → F :=
  let res := RowRank.eliminate m n M
  match (elimFreeCols n res.2)[k]? with
  | some c => elimNullVec res.1 res.2 c
  | none => fun _ => 0

theorem elimNullBasis_supp (h2 : (2 : F) = 0) (m n : Nat) (M : Nat → Nat → F) (k : Nat) :
    ∀ j, n ≤ j → elimNullBasis m n M k j = 0 := by
  intro j hj
  unfold elimNullBasis
  have hspec := RowRank.elimFrom_spec h2 m n n 0 M [] (RowRank.inv_start m M)
  rw [Nat.zero_add] at hspec
  cases hc : (elimFreeCols n (RowRank.eliminate m n M).2)[k]? with
  | none => rfl
  | some c =>
    have hmem : c ∈ elimFreeCols n (RowRank.eliminate m n M).2 := List.mem_of_getElem? hc
    simp only [elimFreeCols, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
    exact elimNullVec_supp hspec.1 hmem.1 j hj

theorem elimNullBasis_inKernel (h2 : (2 : F) = 0) (m n : Nat) (M : Nat → Nat → F) (k : Nat) :
    InKernel n m M (elimNullBasis m n M k) := by
  unfold elimNullBasis
  dsimp only
  have hspec := RowRank.elimFrom_spec h2 m n n 0 M [] (RowRank.inv_start m M)
  rw [Nat.zero_add] at hspec
  cases hc : (elimFreeCols n (RowRank.eliminate m n M).2)[k]? with
  | none =>
    intro i _
    rw [psum_congr n _ (fun _ => (0 : F)) (fun j _ => by grind), psum_zero']
  | some c =>
    have hmem : c ∈ elimFreeCols n (RowRank.eliminate m n M).2 := List.mem_of_getElem? hc
    simp only [elimFreeCols, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
    exact elimFrom_inKernel h2 m n n 0 M [] _ (RowRank.inv_start m M)
      (elimNullVec_inKernel h2 hspec.1 hmem.1 hmem.2)

omit [DecidableEq F] in
/-- Express `mlRead s a v` as the linear dot product of `v` with the unit-basis evaluations. -/
theorem mlRead_eq_psum_unit (h2 : (2 : F) = 0) (a : Nat → F) :
    ∀ (s : Nat) (v : Nat → F),
      mlRead s a v = psum (2 ^ s) (fun y => mlRead s a (fun w => if w = y then 1 else 0) * v y)
  | 0, v => by simp [mlRead, psum]; grind
  | s + 1, v => by
    rw [mlRead, Nat.pow_succ, Nat.mul_two, psum_split]
    have hlo : psum (2 ^ s) (fun y => mlRead (s + 1) a (fun w => if w = y then 1 else 0) * v y) =
        (1 + a s) * mlRead s a v := by
      rw [mlRead_eq_psum_unit h2 a s v, ← psum_mul_left]
      apply psum_congr (2 ^ s)
      intro y hy
      rw [mlRead]
      have hhi0 : mlRead s a (fun w => if 2 ^ s + w = y then (1 : F) else 0) = 0 := by
        rw [mlRead_congr a s _ (fun _ => 0) (fun w _ => by simp [show 2 ^ s + w ≠ y by omega]),
          mlRead_zero]
      rw [hhi0]
      have hneg := Dsig.Crypto.CosetZkBaseFold.char2_neg_eq h2
        (mlRead s a (fun w => if w = y then 1 else 0))
      grind
    have hhi : psum (2 ^ s) (fun y =>
          mlRead (s + 1) a (fun w => if w = 2 ^ s + y then 1 else 0) * v (2 ^ s + y)) =
        a s * mlRead s a (fun y => v (2 ^ s + y)) := by
      rw [mlRead_eq_psum_unit h2 a s (fun y => v (2 ^ s + y)), ← psum_mul_left]
      apply psum_congr (2 ^ s)
      intro y _
      rw [mlRead]
      have hlo0 : mlRead s a (fun w => if w = 2 ^ s + y then (1 : F) else 0) = 0 := by
        rw [mlRead_congr a s _ (fun _ => 0) (fun w hw => by simp [show w ≠ 2 ^ s + y by omega]),
          mlRead_zero]
      have hshift : mlRead s a (fun w => if 2 ^ s + w = 2 ^ s + y then (1 : F) else 0) =
          mlRead s a (fun w => if w = y then 1 else 0) :=
        mlRead_congr a s _ _ (fun w _ => by simp)
      rw [hlo0, hshift]; grind
    rw [hlo, hhi]
    have hneg := Dsig.Crypto.CosetZkBaseFold.char2_neg_eq h2 (mlRead s a v)
    grind

end Nullspace

/-! ### Computable `padNullBasisOf` (`ν`) & `syzygyFamilyOf` (`syzFam`) over `GF(2^64)` -/

/-- The `q × 2^s` evaluation matrix of `mlRead s` at the `q` opened folded points `X`. -/
def padEvalMat (γ κ : Nat → GF2_64) (s : Nat) (X : Nat → GF2_64) (i y : Nat) : GF2_64 :=
  mlRead s (fun t => κ t * subspacePoly γ t (X i)) (fun w => if w = y then 1 else 0)

/-- Computable pad-null basis `ν` for `RowRank.eliminate` on `padEvalMat`. -/
def padNullBasisOf (γ κ : Nat → GF2_64) (s q : Nat) (X : Nat → GF2_64) : Nat → Nat → GF2_64 :=
  elimNullBasis q (2 ^ s) (padEvalMat γ κ s X)

/-- Number of binary-scaled columns `64 * freeCols` available from `padNullBasisOf`. -/
def padNullBinCols (γ κ : Nat → GF2_64) (s q : Nat) (X : Nat → GF2_64) : Nat :=
  64 * (elimFreeCols (2 ^ s) (RowRank.eliminate q (2 ^ s) (padEvalMat γ κ s X)).2).length

theorem padNullBasisOf_supp (γ κ : Nat → GF2_64) (s q : Nat) (X : Nat → GF2_64) :
    ∀ j y, 2 ^ s ≤ y → padNullBasisOf γ κ s q X j y = 0 :=
  fun j y hy => elimNullBasis_supp gf2_64_two_eq_zero q (2 ^ s) (padEvalMat γ κ s X) j y hy

theorem padNullBasisOf_ker (γ κ : Nat → GF2_64) (s q : Nat) (X : Nat → GF2_64) :
    ∀ j i, i < q →
      mlRead s (fun t => κ t * subspacePoly γ t (X i)) (padNullBasisOf γ κ s q X j) = 0 := by
  intro j i hi
  rw [mlRead_eq_psum_unit gf2_64_two_eq_zero]
  exact elimNullBasis_inKernel gf2_64_two_eq_zero q (2 ^ s) (padEvalMat γ κ s X) j i hi

/-- Number of degree-`< deg` base syzygies extracted from `pencilMat J deg`. -/
def syzBaseCount (rows J deg : Nat) (c0 c1 : Nat → Fin 5 → GF2_64) : Nat :=
  (elimFreeCols (J * deg)
    (RowRank.eliminate (5 * (deg + 1)) (J * deg)
      (RowRank.pencilMat J deg
        (fun v => c0 (rows - J + v)) (fun v => c1 (rows - J + v)))).2).length

/-- A syzygy family of `syzBaseCount * mults` members. Rust uses a smaller generating set.
The rank condition here is on the displayed Lean family, whose members are
base syzygies of degree `< deg` shifted by `w^sh` for `sh < mults` (`deg + mults ≤ 2 ^ rb - q`). -/
def syzygyFamilyOf (γ κ : Nat → GF2_64) (rb rows J q : Nat) (hJ0 : 0 < J)
    (X : Nat → GF2_64) (c0 c1 : Nat → Fin 5 → GF2_64) (deg mults : Nat)
    (hdeg : deg + mults ≤ 2 ^ rb - q) :
    SyzygyFamily γ κ rb rows J q X c0 c1 (syzBaseCount rows J deg c0 c1 * mults) where
  syz := fun m d v =>
    let k := m / mults
    let sh := m % mults
    if sh ≤ d ∧ d - sh < deg ∧ v < J then
      elimNullBasis (5 * (deg + 1)) (J * deg)
        (RowRank.pencilMat J deg (fun u => c0 (rows - J + u)) (fun u => c1 (rows - J + u)))
        k ((d - sh) * J + v)
    else 0
  degBound := fun m hm d hd => by
    have hmp : 0 < mults := by
      cases mults with
      | zero => simp at hm
      | succ _ => omega
    have hsh : m % mults < mults := Nat.mod_lt m hmp
    funext v
    have hnot : ¬ (m % mults ≤ d ∧ d - m % mults < deg ∧ v < J) := by omega
    simp [hnot, OpeningMask.zero]
  isSyzygy := fun m hm d => by
    have hmp : 0 < mults := by
      cases mults with
      | zero => simp at hm
      | succ _ => omega
    let k := m / mults
    let sh := m % mults
    let w0 := fun u => c0 (rows - J + u)
    let w1 := fun u => c1 (rows - J + u)
    let x := elimNullBasis (5 * (deg + 1)) (J * deg) (RowRank.pencilMat J deg w0 w1) k
    have hker := elimNullBasis_inKernel gf2_64_two_eq_zero (5 * (deg + 1)) (J * deg)
      (RowRank.pencilMat J deg w0 w1) k
    funext r
    rw [OpeningShipped.conv_apply]
    show psum J (fun v => w0 v r * (if sh ≤ d ∧ d - sh < deg ∧ v < J then x ((d - sh) * J + v) else 0)) +
      (if d = 0 then 0 else
        psum J (fun v => w1 v r * (if sh ≤ d - 1 ∧ d - 1 - sh < deg ∧ v < J then x ((d - 1 - sh) * J + v) else 0))) = 0
    by_cases hlt : d < sh
    · have h1 : ¬ (sh ≤ d) := by omega
      have h2 : ¬ (sh ≤ d - 1) := by omega
      have hz1 : psum J (fun v => w0 v r * (if sh ≤ d ∧ d - sh < deg ∧ v < J then x ((d - sh) * J + v) else 0)) = 0 := by
        rw [psum_congr J _ (fun _ => (0 : GF2_64)) (fun v _ => by simp [h1]; grind), psum_zero']
      have hz2 : (if d = 0 then (0 : GF2_64) else
          psum J (fun v => w1 v r * (if sh ≤ d - 1 ∧ d - 1 - sh < deg ∧ v < J then x ((d - 1 - sh) * J + v) else 0))) = 0 := by
        split
        · rfl
        · rw [psum_congr J _ (fun _ => (0 : GF2_64)) (fun v _ => by simp [h2]; grind), psum_zero']
      rw [hz1, hz2]; grind
    · by_cases hle : d - sh ≤ deg
      · have hrow := RowRank.pencilMat_row J deg hJ0 w0 w1 x (d - sh) r hle
        have hkerRow : psum (J * deg) (fun j => RowRank.pencilMat J deg w0 w1 (5 * (d - sh) + r.val) j * x j) = 0 :=
          hker (5 * (d - sh) + r.val) (by omega)
        rw [hkerRow] at hrow
        have hpart0 : psum J (fun v => w0 v r * (if sh ≤ d ∧ d - sh < deg ∧ v < J then x ((d - sh) * J + v) else 0)) =
            if d - sh < deg then psum J (fun v => w0 v r * x ((d - sh) * J + v)) else 0 := by
          by_cases hd0 : d - sh < deg
          · rw [ite_eq_left hd0]
            exact psum_congr J _ _ fun v hv => by simp [show sh ≤ d by omega, hd0, hv]
          · rw [ite_eq_right hd0]
            rw [psum_congr J _ (fun _ => (0 : GF2_64)) (fun v _ => by simp [hd0]; grind), psum_zero']
        have hpart1 : (if d = 0 then (0 : GF2_64) else
              psum J (fun v => w1 v r * (if sh ≤ d - 1 ∧ d - 1 - sh < deg ∧ v < J then x ((d - 1 - sh) * J + v) else 0))) =
            if d - sh = 0 then 0 else psum J (fun v => w1 v r * x ((d - sh - 1) * J + v)) := by
          by_cases hdsh : d - sh = 0
          · rw [ite_eq_left hdsh]
            split
            · rfl
            · have hnot : ¬ (sh ≤ d - 1) := by omega
              rw [psum_congr J _ (fun _ => (0 : GF2_64)) (fun v _ => by simp [hnot]; grind), psum_zero']
          · have hdne0 : d ≠ 0 := by omega
            rw [ite_eq_right hdne0, ite_eq_right hdsh]
            have hsh1 : sh ≤ d - 1 := by omega
            have hsubEq : d - 1 - sh = d - sh - 1 := by omega
            have hd1lt : d - sh - 1 < deg := by omega
            exact psum_congr J _ _ fun v hv => by simp [hsh1, hsubEq, hd1lt, hv]
        rw [hpart0, hpart1, ← hrow]
      · have h1 : ¬ (d - sh < deg) := by omega
        have h2 : ¬ (d - 1 - sh < deg) := by omega
        have hz1 : psum J (fun v => w0 v r * (if sh ≤ d ∧ d - sh < deg ∧ v < J then x ((d - sh) * J + v) else 0)) = 0 := by
          rw [psum_congr J _ (fun _ => (0 : GF2_64)) (fun v _ => by simp [h1]; grind), psum_zero']
        have hz2 : (if d = 0 then (0 : GF2_64) else
            psum J (fun v => w1 v r * (if sh ≤ d - 1 ∧ d - 1 - sh < deg ∧ v < J then x ((d - 1 - sh) * J + v) else 0))) = 0 := by
          split
          · rfl
          · rw [psum_congr J _ (fun _ => (0 : GF2_64)) (fun v _ => by simp [h2]; grind), psum_zero']
        rw [hz1, hz2]; grind

/-! ## 2. Distinct Queries, `ReservedPlacement`, `placeBankOf`, `pieceLinClaims` & Folded Bank `W` -/

/-- The opening verifier sorts its indices and drops repeats. Only the scheduled
draws count. The low bits select a fiber, as in the verifier's query draw. -/
def distinctQueryList (dBits q : Nat) (raw : List Nat) : List Nat :=
  let draws := (raw.take q).map (· % 2 ^ dBits)
  Dsig.Spine.BinPcsVerify.dedupSorted (draws.mergeSort (· ≤ ·))

def distinctQueriesOf (dBits q : Nat) (raw : List Nat) (i : Nat) : Nat :=
  (distinctQueryList dBits q raw).getD i 0

private theorem distinctQueryList_props (dBits q : Nat) (raw : List Nat) :
    (distinctQueryList dBits q raw).length ≤ q ∧
    (distinctQueryList dBits q raw).Nodup ∧
    ∀ x ∈ distinctQueryList dBits q raw, x < 2 ^ dBits := by
  let draws := (raw.take q).map (· % 2 ^ dBits)
  have hnd : (distinctQueryList dBits q raw).Nodup :=
    (Dsig.Spine.OpeningIop.sorted_queries draws).imp (fun h => Nat.ne_of_lt h)
  have hsub : distinctQueryList dBits q raw ⊆ draws := fun x hx =>
    List.mem_mergeSort.mp ((Dsig.Spine.OpeningIop.mem_dedupSorted _ x).mp hx)
  refine ⟨Nat.le_trans (hnd.length_le_of_subset hsub) ?_, hnd, fun x hx => ?_⟩
  · simpa only [draws, List.length_map] using List.length_take_le q raw
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hsub hx)
    exact Nat.mod_lt y (Nat.two_pow_pos dBits)

-- Four draws, two leaves. No replacement leaf enters the rank checks.
example : distinctQueryList 3 4 [2, 2, 7, 7] = [2, 7] := by
  change Dsig.Spine.BinPcsVerify.dedupSorted (([2, 2, 7, 7] : List Nat).mergeSort (· ≤ ·)) = [2, 7]
  rw [List.mergeSort_of_pairwise]
  · simp [Dsig.Spine.BinPcsVerify.dedupSorted]
  · decide

theorem distinctQueriesOf_lt (dBits q : Nat) (raw : List Nat) :
    ∀ i, i < (distinctQueryList dBits q raw).length → distinctQueriesOf dBits q raw i < 2 ^ dBits := by
  intro i hi
  unfold distinctQueriesOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact (distinctQueryList_props dBits q raw).2.2 _ (List.getElem_mem hi)

private theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: xs, hnd, 0, 0, _, _, _ => rfl
  | a :: xs, hnd, 0, j + 1, _, hj, heq => by
    obtain ⟨ha, _⟩ := List.nodup_cons.mp hnd
    have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    change a = xs[j]'(Nat.lt_of_succ_lt_succ hj) at heq
    exact absurd (heq ▸ hmem) ha
  | a :: xs, hnd, i + 1, 0, hi, _, heq => by
    obtain ⟨ha, _⟩ := List.nodup_cons.mp hnd
    have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    change xs[i]'(Nat.lt_of_succ_lt_succ hi) = a at heq
    exact absurd (heq ▸ hmem) ha
  | a :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    obtain ⟨_, hxs⟩ := List.nodup_cons.mp hnd
    exact congrArg Nat.succ (nodup_getElem_inj hxs (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem distinctQueriesOf_inj (dBits q : Nat) (raw : List Nat) :
    ∀ i j, i < (distinctQueryList dBits q raw).length →
      j < (distinctQueryList dBits q raw).length → i ≠ j →
      distinctQueriesOf dBits q raw i ≠ distinctQueriesOf dBits q raw j := by
  intro i j hi hj hij heq
  unfold distinctQueriesOf at heq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at heq
  exact hij (nodup_getElem_inj (distinctQueryList_props dBits q raw).2.1 hi hj heq)

/-! ### Decidable `BankPlacementOk` (`O(pieces.length)`) & `placeBankOf` -/

/-- Check that `(start, len)` ranges are non-overlapping and strictly ascending from `lo`. -/
def rangesAscFrom (lo : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (s, len) :: rest => decide (lo ≤ s) && rangesAscFrom (s + len) rest

/-- Total word count covered by `ranges`. -/
def rangesTotalLen : List (Nat × Nat) → Nat
  | [] => 0
  | (_, len) :: rest => len + rangesTotalLen rest

/-- O(`bankRanges.length + pieces.length`) decidable layout certificate tying `ReservedPlacement`
to `UniformPlanConfig`:
* bank ranges are ascending, sum to `limbs * (copSlots + 2 * bitVars)`, and lie strictly in bank rows
  `u < B_rows` outside pad blocks `y ≥ 2^s`;
* every placed piece fits within a single non-bank data row `B_rows ≤ u < dataRows`, aligned to
  `2 ^ freeVars`, outside pad blocks `y ≥ 2^s`. -/
def BankPlacementOk (u : UniformPlanConfig) (rp : ReservedPlacement)
    (B_rows copSlots : Nat) (limbs : Nat := 5) : Bool :=
  let rb := u.rowBits
  let rowLen := 2 ^ rb
  let padLen := 2 ^ u.padBits
  let numMasks := copSlots + 2 * u.row.bitVars
  decide (rp.committedVars = u.row.bitVars) &&
  decide (u.row.bitVars = 6 + rb + u.f0) &&
  decide (u.padBits < rb) &&
  decide (B_rows ≤ u.dataRows) &&
  decide (u.dataRows = 2 ^ u.f0 - u.uniformRows) &&
  decide (rp.bankWords = limbs * numMasks) &&
  decide (rangesTotalLen rp.bankRanges = rp.bankWords) &&
  rangesAscFrom 0 rp.bankRanges &&
  rp.bankRanges.all (fun (s, len) =>
    if len == 0 then true
    else decide (s / rowLen < B_rows ∧ padLen ≤ s % rowLen ∧ s % rowLen + len ≤ rowLen)) &&
  rp.pieces.all (fun p =>
    decide (p.freeVars ≤ rb ∧
      p.comWordOff % 2 ^ p.freeVars = 0 ∧
      B_rows ≤ p.comWordOff / rowLen ∧
      p.comWordOff / rowLen < u.dataRows ∧
      padLen ≤ p.comWordOff % rowLen ∧
      p.comWordOff % rowLen + 2 ^ p.freeVars ≤ rowLen))

/-- Reverse lookup of a committed table word `idx` inside `bankRanges`. -/
def bankOffsetOf?Go (acc : Nat) : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (s, len) :: rest, idx =>
    if s ≤ idx ∧ idx < s + len then some (acc + (idx - s))
    else bankOffsetOf?Go (acc + len) rest idx

def bankOffsetOf? (ranges : List (Nat × Nat)) (idx : Nat) : Option Nat :=
  bankOffsetOf?Go 0 ranges idx

/-- Place the `copBank` (`< copSlots`) and `batchBank` (`< 2 * bitVars`) into the exact table
words specified by `rp.bankRanges` (5 `GF2_64` limbs per `BinExt320` slot). -/
def placeBankOf (rb copSlots : Nat) (ranges : List (Nat × Nat))
    (copBank batchBank : Nat → BinExt320) : Table :=
  fun k =>
    if k.2 < 2 ^ rb then
      match bankOffsetOf? ranges (k.1 * 2 ^ rb + k.2) with
      | none => 0
      | some off =>
        let slot := off / 5
        let limb := off % 5
        let elem := if slot < copSlots then copBank slot else batchBank (slot - copSlots)
        coeff elem.val limb
    else 0

theorem placeBankOf_add (rb copSlots : Nat) (ranges : List (Nat × Nat))
    (c1 c2 b1 b2 : Nat → BinExt320) :
    placeBankOf rb copSlots ranges (fun s => add (c1 s) (c2 s)) (fun s => add (b1 s) (b2 s)) =
      OpeningMask.add (placeBankOf rb copSlots ranges c1 b1) (placeBankOf rb copSlots ranges c2 b2) := by
  funext k
  simp only [placeBankOf, OpeningMask.add]
  split
  · cases h : bankOffsetOf? ranges (k.1 * 2 ^ rb + k.2) with
    | none => simp only; grind
    | some off =>
      dsimp only
      split <;> exact coeff_padd _ _ _
  · grind

private theorem bankOffsetOf?Go_some_mem (acc : Nat) :
    ∀ (rs : List (Nat × Nat)) (idx off : Nat),
      bankOffsetOf?Go acc rs idx = some off →
      ∃ s len, (s, len) ∈ rs ∧ s ≤ idx ∧ idx < s + len
  | [], _, _, h => by cases h
  | (s, len) :: rest, idx, off, h => by
    unfold bankOffsetOf?Go at h
    split at h
    · rename_i hcond
      exact ⟨s, len, List.mem_cons_self, hcond.1, hcond.2⟩
    · obtain ⟨s', len', hm, h1, h2⟩ := bankOffsetOf?Go_some_mem (acc + len) rest idx off h
      exact ⟨s', len', List.mem_cons_of_mem _ hm, h1, h2⟩

private theorem bankWordIndex_go_spec :
    ∀ (rs : List (Nat × Nat)) (rem : Nat),
      rem < rangesTotalLen rs →
      ∃ s len, (s, len) ∈ rs ∧ s ≤ bankWordIndex.go rem rs ∧ bankWordIndex.go rem rs < s + len
  | [], _, h => by simp [rangesTotalLen] at h
  | (s, len) :: rest, rem, h => by
    unfold bankWordIndex.go
    by_cases hlt : rem < len
    · simp only [hlt, ↓reduceIte]
      exact ⟨s, len, List.mem_cons_self, by omega, by omega⟩
    · simp only [hlt, ↓reduceIte]
      simp only [rangesTotalLen] at h
      obtain ⟨s', len', hm, h1, h2⟩ := bankWordIndex_go_spec rest (rem - len) (by omega)
      exact ⟨s', len', List.mem_cons_of_mem _ hm, h1, h2⟩

private theorem rangesAscFrom_le_of_mem :
    ∀ (lo : Nat) (rs : List (Nat × Nat)),
      rangesAscFrom lo rs = true → ∀ s len, (s, len) ∈ rs → lo ≤ s
  | _, [], _, _, _, h => by cases h
  | lo, (s, len) :: rest, h, s', len', hm => by
    simp only [rangesAscFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hm with heq | hm'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact h.1
    · have h2 := rangesAscFrom_le_of_mem (s + len) rest h.2 s' len' hm'
      omega

private theorem bankOffsetOf?Go_bankWordIndex_go :
    ∀ (lo acc : Nat) (rs : List (Nat × Nat)) (rem : Nat),
      rangesAscFrom lo rs = true →
      rem < rangesTotalLen rs →
      bankOffsetOf?Go acc rs (bankWordIndex.go rem rs) = some (acc + rem)
  | _, _, [], _, _, h => by simp [rangesTotalLen] at h
  | lo, acc, (s, len) :: rest, rem, hasc, hlt => by
    simp only [rangesAscFrom, Bool.and_eq_true, decide_eq_true_eq] at hasc
    unfold bankWordIndex.go bankOffsetOf?Go
    by_cases hrem : rem < len
    · simp only [hrem, ↓reduceIte]
      have hcond : s ≤ s + rem ∧ s + rem < s + len := by omega
      rw [ite_eq_left hcond, Nat.add_sub_cancel_left]
    · simp only [hrem, ↓reduceIte]
      simp only [rangesTotalLen] at hlt
      obtain ⟨s', len', hm, h1, _⟩ := bankWordIndex_go_spec rest (rem - len) (by omega)
      have hsle : s + len ≤ s' := rangesAscFrom_le_of_mem (s + len) rest hasc.2 s' len' hm
      have hnot : ¬ (s ≤ bankWordIndex.go (rem - len) rest ∧ bankWordIndex.go (rem - len) rest < s + len) := by
        omega
      simp only [hnot, ↓reduceIte]
      rw [bankOffsetOf?Go_bankWordIndex_go (s + len) (acc + len) rest (rem - len) hasc.2 (by omega),
        show acc + len + (rem - len) = acc + rem by omega]

private structure BankPlacementProps (u : UniformPlanConfig) (rp : ReservedPlacement)
    (B_rows copSlots : Nat) : Prop where
  comVars : rp.committedVars = u.row.bitVars
  bitSplit : u.row.bitVars = 6 + u.rowBits + u.f0
  padLt : u.padBits < u.rowBits
  bLe : B_rows ≤ u.dataRows
  dataEq : u.dataRows = 2 ^ u.f0 - u.uniformRows
  bankWordsEq : rp.bankWords = 5 * (copSlots + 2 * u.row.bitVars)
  totLen : rangesTotalLen rp.bankRanges = rp.bankWords
  asc : rangesAscFrom 0 rp.bankRanges = true
  rangesOk : ∀ r ∈ rp.bankRanges, r.2 ≠ 0 →
    r.1 / 2 ^ u.rowBits < B_rows ∧ 2 ^ u.padBits ≤ r.1 % 2 ^ u.rowBits ∧
      r.1 % 2 ^ u.rowBits + r.2 ≤ 2 ^ u.rowBits
  piecesOk : ∀ p ∈ rp.pieces,
    p.freeVars ≤ u.rowBits ∧ p.comWordOff % 2 ^ p.freeVars = 0 ∧
      B_rows ≤ p.comWordOff / 2 ^ u.rowBits ∧ p.comWordOff / 2 ^ u.rowBits < u.dataRows ∧
      2 ^ u.padBits ≤ p.comWordOff % 2 ^ u.rowBits ∧
      p.comWordOff % 2 ^ u.rowBits + 2 ^ p.freeVars ≤ 2 ^ u.rowBits

private theorem bankPlacementOk_props {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true) :
    BankPlacementProps u rp B_rows copSlots := by
  unfold BankPlacementOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hok
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun r hr hne => ?_, fun p hp => ?_⟩
  · have hR := List.all_eq_true.mp h9 r hr
    rcases r with ⟨s, len⟩
    dsimp only at hne hR ⊢
    simp only [beq_iff_eq, hne, ↓reduceIte, decide_eq_true_eq] at hR
    exact hR
  · have hP := List.all_eq_true.mp h10 p hp
    simpa only [decide_eq_true_eq] using hP

theorem placeBankOf_only_bank {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true)
    (c b : Nat → BinExt320) (r y : Nat) (hr : B_rows ≤ r) :
    placeBankOf u.rowBits copSlots rp.bankRanges c b (r, y) = 0 := by
  have hp := bankPlacementOk_props hok
  unfold placeBankOf
  by_cases hy : y < 2 ^ u.rowBits
  · simp only [hy, ↓reduceIte]
    cases h : bankOffsetOf? rp.bankRanges (r * 2 ^ u.rowBits + y) with
    | none => rfl
    | some off =>
      exfalso
      obtain ⟨s, len, hm, h1, h2⟩ := bankOffsetOf?Go_some_mem 0 rp.bankRanges _ off h
      have hlen : len ≠ 0 := by omega
      have hR := hp.rangesOk (s, len) hm hlen
      dsimp only at hR
      have hdiv : (r * 2 ^ u.rowBits + y) / 2 ^ u.rowBits = r := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hy, Nat.add_zero]
      have hdivS : (r * 2 ^ u.rowBits + y) / 2 ^ u.rowBits = s / 2 ^ u.rowBits := by
        have hsEq := Nat.div_add_mod s (2 ^ u.rowBits)
        rw [Nat.mul_comm] at hsEq
        have hlt2 : r * 2 ^ u.rowBits + y < (s / 2 ^ u.rowBits + 1) * 2 ^ u.rowBits := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hge2 : (s / 2 ^ u.rowBits) * 2 ^ u.rowBits ≤ r * 2 ^ u.rowBits + y := by omega
        have h1' := Nat.div_le_div_right (c := 2 ^ u.rowBits) hge2
        rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at h1'
        have h2' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hlt2
        omega
      omega
  · simp [hy]

theorem placeBankOf_off_unif {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots jBits : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true)
    (hJ : u.uniformRows = 2 ^ jBits) (hPad : u.padBits = width u.row)
    (c b : Nat → BinExt320) :
    Off (uniform (dataRowPad (rows u.row) (2 ^ jBits) (width u.row)) (uniRow (rows u.row) (2 ^ jBits)))
      (placeBankOf u.rowBits copSlots rp.bankRanges c b) := by
  intro k hk
  have hp := bankPlacementOk_props hok
  have hB : B_rows ≤ rows u.row - 2 ^ jBits := by
    have h1 := hp.bLe; have h2 := hp.dataEq
    unfold UniformPlanConfig.f0 at h2; unfold rows; rw [← hJ]; omega
  unfold placeBankOf
  by_cases hy : k.2 < 2 ^ u.rowBits
  · simp only [hy, ↓reduceIte]
    cases h : bankOffsetOf? rp.bankRanges (k.1 * 2 ^ u.rowBits + k.2) with
    | none => rfl
    | some off =>
      exfalso
      obtain ⟨s, len, hm, h1, h2⟩ := bankOffsetOf?Go_some_mem 0 rp.bankRanges _ off h
      have hlen : len ≠ 0 := by omega
      have hR := hp.rangesOk (s, len) hm hlen
      dsimp only at hR
      have hsEq := Nat.div_add_mod s (2 ^ u.rowBits)
      rw [Nat.mul_comm] at hsEq
      have hlt2 : k.1 * 2 ^ u.rowBits + k.2 < (s / 2 ^ u.rowBits + 1) * 2 ^ u.rowBits := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hge2 : (s / 2 ^ u.rowBits) * 2 ^ u.rowBits ≤ k.1 * 2 ^ u.rowBits + k.2 := by omega
      have hdivEq : k.1 = s / 2 ^ u.rowBits := by
        have hdiv : (k.1 * 2 ^ u.rowBits + k.2) / 2 ^ u.rowBits = k.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hy, Nat.add_zero]
        have h1' := Nat.div_le_div_right (c := 2 ^ u.rowBits) hge2
        rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _), hdiv] at h1'
        have h2' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hlt2
        rw [hdiv] at h2'
        omega
      have hmodGe : s % 2 ^ u.rowBits ≤ k.2 := by
        have : s = k.1 * 2 ^ u.rowBits + s % 2 ^ u.rowBits := by rw [hdivEq]; exact hsEq.symm
        omega
      simp only [uniform, dataRowPad, uniRow, Bool.or_eq_true, decide_eq_true_eq] at hk
      rcases hk with ⟨_, hyPad⟩ | ⟨hrowGe, _⟩
      · rw [← hPad] at hyPad; omega
      · omega
  · simp [hy]

theorem UniformPlanConfig.codeIndex_eq_opening (u : UniformPlanConfig) (idx : Nat)
    (hidx : idx < 2 ^ (u.f0 + u.rowBits)) :
    u.codeIndex idx = OpeningShipped.codeIndex u.f0 u.rowBits idx := by
  have hy : idx % 2 ^ u.rowBits < 2 ^ u.rowBits := Nat.mod_lt idx (Nat.two_pow_pos _)
  have hu : idx / 2 ^ u.rowBits < 2 ^ u.f0 := by
    rw [Nat.pow_add, Nat.mul_comm] at hidx
    exact Nat.div_lt_of_lt_mul hidx
  have hsplit : idx = (idx / 2 ^ u.rowBits) * 2 ^ u.rowBits + idx % 2 ^ u.rowBits := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod idx _).symm
  conv => rhs; rw [hsplit]
  rw [codeIndex_eq hy hu]
  rfl

/-- Horner reconstruction of a 5-limb `BinExt320` element from its 5 `GF2_64` coefficients. -/
theorem binExt320_of_horner (e : BinExt320) :
    let x : Nat → BinExt320 := fun l => Dsig.Crypto.RingSwitchSubfield.ofLimb0 (coeff e.val l)
    let y := BinExt320.Y
    add (x 0) (mul y (add (x 1) (mul y (add (x 2) (mul y (add (x 3) (mul y (x 4)))))))) = e := by
  intro x y
  rcases e with ⟨xs, hlen⟩
  change xs.length = 5 at hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, tl⟩⟩⟩⟩⟩ <;> simp at hlen
  subst hlen
  have h0 : x 0 = Dsig.Crypto.RingSwitchSubfield.ofLimb0 a0 := rfl
  have h1 : x 1 = Dsig.Crypto.RingSwitchSubfield.ofLimb0 a1 := rfl
  have h2 : x 2 = Dsig.Crypto.RingSwitchSubfield.ofLimb0 a2 := rfl
  have h3 : x 3 = Dsig.Crypto.RingSwitchSubfield.ofLimb0 a3 := rfl
  have h4 : x 4 = Dsig.Crypto.RingSwitchSubfield.ofLimb0 a4 := rfl
  rw [h0, h1, h2, h3, h4]
  apply K.ext
  show (add (Dsig.Crypto.RingSwitchSubfield.ofLimb0 a0)
    (mul y (add (Dsig.Crypto.RingSwitchSubfield.ofLimb0 a1)
      (mul y (add (Dsig.Crypto.RingSwitchSubfield.ofLimb0 a2)
        (mul y (add (Dsig.Crypto.RingSwitchSubfield.ofLimb0 a3)
          (mul y (Dsig.Crypto.RingSwitchSubfield.ofLimb0 a4))))))))).val = [a0, a1, a2, a3, a4]
  have mulY_step (c : GF2_64) (b0 b1 b2 b3 : GF2_64) :
      add (Dsig.Crypto.RingSwitchSubfield.ofLimb0 c)
        (mul y (⟨[b0, b1, b2, b3, 0], rfl⟩ : BinExt320)) = ⟨[c, b0, b1, b2, b3], rfl⟩ := by
    let v : BinExt320 := ⟨[b0, b1, b2, b3, 0], rfl⟩
    have hmul : mul y v = ⟨[0, b0, b1, b2, b3], rfl⟩ := by
      rw [show y = BinExt320.Y from rfl, ← Dsig.Spine.BinPcsVerifyEval.mulY_eq]
      apply K.ext
      change [0, b0, b1 + 0, b2, b3] = [0, b0, b1, b2, b3]
      simp only [List.cons.injEq, true_and, and_true]
      grind
    show add (Dsig.Crypto.RingSwitchSubfield.ofLimb0 c) (mul y v) = _
    rw [hmul]
    apply K.ext
    change [c + 0, 0 + b0, 0 + b1, 0 + b2, 0 + b3] = [c, b0, b1, b2, b3]
    simp only [List.cons.injEq, and_true]
    exact ⟨by grind, by grind, by grind, by grind, by grind⟩
  have hof4 : Dsig.Crypto.RingSwitchSubfield.ofLimb0 a4 = (⟨[a4, 0, 0, 0, 0], rfl⟩ : BinExt320) := rfl
  rw [hof4, mulY_step a3 a4 0 0 0, mulY_step a2 a3 a4 0 0, mulY_step a1 a2 a3 a4 0, mulY_step a0 a1 a2 a3 a4]

/-- **Bank word placement bounds from `BankPlacementOk`:** every bank word `j < rp.bankWords`
lands in a bank row `< B_rows` outside the pad block (`≥ 2 ^ u.padBits`) and `< 2 ^ (u.f0 + u.rowBits)`. -/
theorem bankWordIndex_bounds {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true)
    (j : Nat) (hj : j < rp.bankWords) :
    let idx := bankWordIndex rp j
    idx / 2 ^ u.rowBits < B_rows ∧
    2 ^ u.padBits ≤ idx % 2 ^ u.rowBits ∧
    idx < 2 ^ (u.f0 + u.rowBits) ∧
    bankOffsetOf? rp.bankRanges idx = some j := by
  have hp := bankPlacementOk_props hok
  have hTot : rangesTotalLen rp.bankRanges = rp.bankWords := hp.totLen
  have hAsc : rangesAscFrom 0 rp.bankRanges = true := hp.asc
  have hB : B_rows ≤ 2 ^ u.f0 :=
    Nat.le_trans hp.bLe (by rw [hp.dataEq]; exact Nat.sub_le (2 ^ u.f0) u.uniformRows)
  obtain ⟨s, len, hm, h1, h2⟩ := bankWordIndex_go_spec rp.bankRanges j (by omega)
  have hlen : len ≠ 0 := by omega
  have hR := hp.rangesOk (s, len) hm hlen
  dsimp only at hR
  let idx := bankWordIndex rp j
  have hidxEqGo : idx = bankWordIndex.go j rp.bankRanges := rfl
  have hsEq := Nat.div_add_mod s (2 ^ u.rowBits)
  rw [Nat.mul_comm] at hsEq
  have hlt2 : idx < (s / 2 ^ u.rowBits + 1) * 2 ^ u.rowBits := by
    rw [Nat.add_mul, Nat.one_mul, hidxEqGo]; omega
  have hge2 : (s / 2 ^ u.rowBits) * 2 ^ u.rowBits ≤ idx := by
    rw [hidxEqGo]; omega
  have hdivEq : idx / 2 ^ u.rowBits = s / 2 ^ u.rowBits := by
    have h1' := Nat.div_le_div_right (c := 2 ^ u.rowBits) hge2
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at h1'
    have h2' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hlt2
    omega
  have hmodGe : s % 2 ^ u.rowBits ≤ idx % 2 ^ u.rowBits := by
    have hidxEq := Nat.div_add_mod idx (2 ^ u.rowBits)
    rw [Nat.mul_comm, hdivEq] at hidxEq
    rw [hidxEqGo] at hidxEq ⊢
    omega
  have hltTot : idx < 2 ^ (u.f0 + u.rowBits) := by
    rw [Nat.pow_add]
    have : (s / 2 ^ u.rowBits + 1) * 2 ^ u.rowBits ≤ 2 ^ u.f0 * 2 ^ u.rowBits :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨by rw [hdivEq]; omega, by change 2 ^ u.padBits ≤ idx % 2 ^ u.rowBits; omega, hltTot, ?_⟩
  have hoff := bankOffsetOf?Go_bankWordIndex_go 0 0 rp.bankRanges j hAsc (by omega)
  unfold bankOffsetOf? bankWordIndex
  simpa only [Nat.zero_add] using hoff

/-- **Exact bank read-back (`bankAt_add_placeBankOf`):** reading slot `s < copSlots + 2 * bitVars`
through `UniformZkFoldedBank.bankAt` on `data + placeBankOf cop batch` returns `cop s` (`s < copSlots`)
or `batch (s - copSlots)` whenever `data` vanishes on bank rows `u < B_rows`. -/
theorem bankAt_add_placeBankOf {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true)
    (d : Table) (hd : ∀ r y, r < B_rows → d (r, y) = 0)
    (c b : Nat → BinExt320) (s : Nat) (hs : s < copSlots + 2 * u.row.bitVars) :
    bankAt u rp (codeWord u.f0 u.rowBits
      (OpeningMask.add d (placeBankOf u.rowBits copSlots rp.bankRanges c b))) s =
      if s < copSlots then c s else b (s - copSlots) := by
  have hbw : rp.bankWords = 5 * (copSlots + 2 * u.row.bitVars) :=
    (bankPlacementOk_props hok).bankWordsEq
  have hlimb (l : Nat) (hl : l < 5) :
      codeWord u.f0 u.rowBits
        (OpeningMask.add d (placeBankOf u.rowBits copSlots rp.bankRanges c b))
        (u.codeIndex (bankWordIndex rp (5 * s + l))) =
        coeff (if s < copSlots then c s else b (s - copSlots)).val l := by
    have hj : 5 * s + l < rp.bankWords := by omega
    obtain ⟨hrow, _, hlt, hoff⟩ := bankWordIndex_bounds hok (5 * s + l) hj
    let idx := bankWordIndex rp (5 * s + l)
    have hci := UniformPlanConfig.codeIndex_eq_opening u idx hlt
    have hmod : idx % 2 ^ u.rowBits < 2 ^ u.rowBits := Nat.mod_lt idx (Nat.two_pow_pos _)
    have hdiv : idx / 2 ^ u.rowBits < 2 ^ u.f0 := by
      have hlt' : idx < 2 ^ u.rowBits * 2 ^ u.f0 := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ u.f0) (2 ^ u.rowBits)] at hlt
        exact hlt
      exact Nat.div_lt_of_lt_mul hlt'
    have hti : tableIndex u.f0 u.rowBits (u.codeIndex idx) = idx := by
      rw [hci]
      have hsplit : idx = (idx / 2 ^ u.rowBits) * 2 ^ u.rowBits + idx % 2 ^ u.rowBits := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod idx _).symm
      conv => lhs; arg 3; arg 3; rw [hsplit]
      rw [codeIndex_eq hmod hdiv, tableIndex_eq hmod hdiv, ← hsplit]
    unfold codeWord flat
    rw [hti]
    change d (idx / 2 ^ u.rowBits, idx % 2 ^ u.rowBits) +
      placeBankOf u.rowBits copSlots rp.bankRanges c b (idx / 2 ^ u.rowBits, idx % 2 ^ u.rowBits) = _
    rw [hd _ _ hrow]
    simp only [placeBankOf, hmod, ↓reduceIte]
    have hre : idx / 2 ^ u.rowBits * 2 ^ u.rowBits + idx % 2 ^ u.rowBits = idx := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx _
    rw [hre, hoff]
    simp only [show (5 * s + l) / 5 = s by omega, show (5 * s + l) % 5 = l by omega]
    grind
  have h0 := hlimb 0 (by decide)
  rw [Nat.add_zero] at h0
  unfold bankAt
  dsimp only
  rw [h0, hlimb 1 (by decide), hlimb 2 (by decide),
      hlimb 3 (by decide), hlimb 4 (by decide)]
  exact binExt320_of_horner _

/-! ### Witness Placement into `rp.pieces` (`placeWitnessData`) & `pieceLinClaims` -/

/-- Reverse lookup of a committed table word `idx` inside `rp.pieces`. -/
def pieceLogWordOf? : List PlacedPiece → Nat → Option Nat
  | [], _ => none
  | p :: rest, idx =>
    if p.comWordOff ≤ idx ∧ idx < p.comWordOff + 2 ^ p.freeVars then
      some (p.logWordOff + (idx - p.comWordOff))
    else pieceLogWordOf? rest idx

/-- Place raw witness words into the exact data-piece locations of `rp.pieces`. -/
def placeWitnessData (rb : Nat) (pieces : List PlacedPiece) (rawWords : Nat → GF2_64) : Table :=
  fun k =>
    if k.2 < 2 ^ rb then
      match pieceLogWordOf? pieces (k.1 * 2 ^ rb + k.2) with
      | none => 0
      | some lw => rawWords lw
    else 0

private theorem pieceLogWordOf?_some_mem :
    ∀ (ps : List PlacedPiece) (idx lw : Nat),
      pieceLogWordOf? ps idx = some lw →
      ∃ p ∈ ps, p.comWordOff ≤ idx ∧ idx < p.comWordOff + 2 ^ p.freeVars
  | [], _, _, h => by cases h
  | p :: rest, idx, lw, h => by
    unfold pieceLogWordOf? at h
    split at h
    · rename_i hc
      exact ⟨p, List.mem_cons_self, hc.1, hc.2⟩
    · obtain ⟨p', hm, h1, h2⟩ := pieceLogWordOf?_some_mem rest idx lw h
      exact ⟨p', List.mem_cons_of_mem _ hm, h1, h2⟩

theorem placeWitnessData_bounds {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true)
    (rawWords : Nat → GF2_64) (r y : Nat)
    (hbad : r < B_rows ∨ u.dataRows ≤ r ∨ y < 2 ^ u.padBits) :
    placeWitnessData u.rowBits rp.pieces rawWords (r, y) = 0 := by
  have hp := bankPlacementOk_props hok
  unfold placeWitnessData
  by_cases hy : y < 2 ^ u.rowBits
  · simp only [hy, ↓reduceIte]
    cases h : pieceLogWordOf? rp.pieces (r * 2 ^ u.rowBits + y) with
    | none => rfl
    | some lw =>
      exfalso
      obtain ⟨p, hm, h1, h2⟩ := pieceLogWordOf?_some_mem rp.pieces _ lw h
      have hP := hp.piecesOk p hm
      have hpEq := Nat.div_add_mod p.comWordOff (2 ^ u.rowBits)
      rw [Nat.mul_comm] at hpEq
      have hlt2 : r * 2 ^ u.rowBits + y < (p.comWordOff / 2 ^ u.rowBits + 1) * 2 ^ u.rowBits := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hge2 : (p.comWordOff / 2 ^ u.rowBits) * 2 ^ u.rowBits ≤ r * 2 ^ u.rowBits + y := by omega
      have hdiv : (r * 2 ^ u.rowBits + y) / 2 ^ u.rowBits = r := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hy, Nat.add_zero]
      have hdivEq : r = p.comWordOff / 2 ^ u.rowBits := by
        have h1' := Nat.div_le_div_right (c := 2 ^ u.rowBits) hge2
        rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _), hdiv] at h1'
        have h2' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hlt2
        rw [hdiv] at h2'
        omega
      have hmodGe : p.comWordOff % 2 ^ u.rowBits ≤ y := by
        have : p.comWordOff = r * 2 ^ u.rowBits + p.comWordOff % 2 ^ u.rowBits := by
          rw [hdivEq]; exact hpEq.symm
        omega
      omega
  · simp [hy]

theorem placeWitnessData_only_dataRows {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots jBits : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true)
    (hJ : u.uniformRows = 2 ^ jBits) (rawWords : Nat → GF2_64) (r y : Nat)
    (hbad : r < B_rows ∨ rows u.row - 2 ^ jBits ≤ r) :
    placeWitnessData u.rowBits rp.pieces rawWords (r, y) = 0 := by
  have hd : u.dataRows = rows u.row - 2 ^ jBits := by
    have h2 := (bankPlacementOk_props hok).dataEq
    unfold UniformPlanConfig.f0 at h2; unfold rows; rw [← hJ]; exact h2
  exact placeWitnessData_bounds hok rawWords r y (hbad.elim Or.inl (fun h => Or.inr (Or.inl (by omega))))

theorem placeWitnessData_off_unif {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots jBits : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true)
    (hJ : u.uniformRows = 2 ^ jBits) (hPad : u.padBits = width u.row)
    (rawWords : Nat → GF2_64) :
    Off (uniform (dataRowPad (rows u.row) (2 ^ jBits) (width u.row)) (uniRow (rows u.row) (2 ^ jBits)))
      (placeWitnessData u.rowBits rp.pieces rawWords) := by
  intro k hk
  have hd : u.dataRows = rows u.row - 2 ^ jBits := by
    have h2 := (bankPlacementOk_props hok).dataEq
    unfold UniformPlanConfig.f0 at h2; unfold rows; rw [← hJ]; exact h2
  simp only [uniform, dataRowPad, uniRow, Bool.or_eq_true, decide_eq_true_eq] at hk
  rcases hk with ⟨_, hy⟩ | ⟨hr, _⟩
  · rw [← hPad] at hy
    exact placeWitnessData_bounds hok rawWords k.1 k.2 (Or.inr (Or.inr hy))
  · exact placeWitnessData_bounds hok rawWords k.1 k.2 (Or.inr (Or.inl (by omega)))

/-- High-bit selector pairs fixing `n` bits to the little-endian bits of `val`. -/
def selectorPairs (n val : Nat) : Weight BinExt320 :=
  (List.range n).map fun k => if val.testBit k then (zero, one) else (one, zero)

/-- Product-form weight of a single placed piece `p` at logical claim point `z`
(matching `UniformZkByteCodec.reservedTermsWeightAt` and `ClaimBatch.LinClaim`). -/
def pieceWeight (rp : ReservedPlacement) (z : List BinExt320) (p : PlacedPiece) : Weight BinExt320 :=
  let comWordVars := rp.committedVars - 6
  let zBits := z.take 6
  let zLoWords := (z.drop 6).take p.freeVars
  let zBitsPad := zBits ++ List.replicate (6 - zBits.length) zero
  let zLoPad := zLoWords ++ List.replicate (p.freeVars - zLoWords.length) zero
  eqPairs zBitsPad ++ eqPairs zLoPad ++ selectorPairs (comWordVars - p.freeVars) (p.comWordOff >>> p.freeVars)

/-- The `ClaimBatch.LinClaim` list for logical claim points `pts` placed via `rp.pieces`. -/
def pieceLinClaims (rp : ReservedPlacement) (pts : List (List BinExt320 × BinExt320)) :
    List (LinClaim BinExt320) :=
  pts.map fun (z, val) =>
    let f := Dsig.Spine.UniformZkByteCodec.eqAtIndex (z.drop rp.segVars) 0
    let zWords := (z.drop 6).take (rp.segVars - 6)
    let terms := rp.pieces.map fun p =>
      let c := mul f (Dsig.Spine.UniformZkByteCodec.eqAtIndex (zWords.drop p.freeVars) (p.logWordOff >>> p.freeVars))
      (c, pieceWeight rp z p)
    (terms, val)

private theorem weightCube_append : ∀ (w1 w2 : Weight BinExt320) (b1 b2 : List Bool),
    w1.length = b1.length →
    weightCube (w1 ++ w2) (b1 ++ b2) = mul (weightCube w1 b1) (weightCube w2 b2)
  | [], _, [], _, _ => by simp [weightCube, one_mul]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | (a, b) :: w1, w2, x :: b1, b2, h => by
    have hl : w1.length = b1.length := by simpa using h
    cases x <;> simp only [List.cons_append, weightCube, weightCube_append w1 w2 b1 b2 hl, mul_assoc]

private theorem selectorPairs_weightCube_zero :
    ∀ (n val x : Nat), val < 2 ^ n → x < 2 ^ n → x ≠ val →
      weightCube (selectorPairs n val) (Dsig.Spine.lsbBits n x) = zero
  | 0, val, x, hv, hx, hne => by omega
  | n + 1, val, x, hv, hx, hne => by
    have hsel : selectorPairs (n + 1) val =
        (if val.testBit 0 then (zero, one) else (one, zero)) :: selectorPairs n (val / 2) := by
      unfold selectorPairs
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      show (if val.testBit (k + 1) then ((zero : BinExt320), (one : BinExt320)) else (one, zero)) =
        if (val / 2).testBit k then (zero, one) else (one, zero)
      rw [Nat.testBit_div_two]
    rw [hsel, Dsig.Spine.lsbBits]
    have hbit0 : val.testBit 0 = decide (val % 2 = 1) := Nat.testBit_zero val
    by_cases hmod : decide (x % 2 = 1) = val.testBit 0
    · have hneDiv : x / 2 ≠ val / 2 := by
        intro heq
        apply hne
        have hx2 := Nat.mod_lt x (by decide : 0 < 2)
        have hv2 := Nat.mod_lt val (by decide : 0 < 2)
        rw [hbit0] at hmod
        have hmEq : x % 2 = val % 2 := by
          by_cases hx1 : x % 2 = 1 <;> by_cases hv1 : val % 2 = 1 <;> simp_all
        omega
      have hv' : val / 2 < 2 ^ n := by rw [Nat.pow_succ] at hv; omega
      have hx' : x / 2 < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
      have ih := selectorPairs_weightCube_zero n (val / 2) (x / 2) hv' hx' hneDiv
      cases hxb : decide (x % 2 = 1)
      · rw [← hmod, hxb]; simp only [Bool.false_eq_true, ↓reduceIte, weightCube, ih, mul_zero]
      · rw [← hmod, hxb]; simp only [↓reduceIte, weightCube, ih, mul_zero]
    · cases hxb : decide (x % 2 = 1)
      · have hvt : val.testBit 0 = true := by
          cases hv0 : val.testBit 0
          · rw [hxb, hv0] at hmod; exact absurd rfl hmod
          · rfl
        rw [hvt]; simp only [↓reduceIte, weightCube, zero_mul]
      · have hvf : val.testBit 0 = false := by
          cases hv0 : val.testBit 0
          · rfl
          · rw [hxb, hv0] at hmod; exact absurd rfl hmod
        rw [hvf]; simp only [Bool.false_eq_true, ↓reduceIte, weightCube, zero_mul]

private theorem lsbBits_split (a b x : Nat) :
    Dsig.Spine.lsbBits (a + b) x = Dsig.Spine.lsbBits a x ++ Dsig.Spine.lsbBits b (x / 2 ^ a) := by
  induction a generalizing x with
  | zero => simp [Dsig.Spine.lsbBits]
  | succ a ih =>
    rw [Nat.succ_add, Dsig.Spine.lsbBits, Dsig.Spine.lsbBits, List.cons_append, ih (x / 2),
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2 ^ a) 2]

/-- **Claim-batch weight separation (`pieceLinClaims_wDisjUnif`):**
For any `ReservedPlacement` passing `BankPlacementOk`, every linear claim built from `rp.pieces`
vanishes on bank rows, uniform rows, and pad blocks. -/
theorem pieceLinClaims_wDisjUnif {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots jBits : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true)
    (hJ : u.uniformRows = 2 ^ jBits) (hPad : u.padBits = width u.row)
    (gammaB : BinExt320) (pts : List (List BinExt320 × BinExt320)) (pt : Vector BinExt320 u.row.bitVars) :
    let B : BatchInputs := ⟨u.row, pieceLinClaims rp pts, gammaB, pt⟩
    ∀ i, i < 2 ^ u.row.bitVars →
      ((i / 64) / 2 ^ rowBits u.row < B_rows ∨
        rows u.row - 2 ^ jBits ≤ (i / 64) / 2 ^ rowBits u.row ∨
        (i / 64) % 2 ^ rowBits u.row < 2 ^ width u.row) →
      weight B i = zero := by
  intro B i hi hbad
  have hp := bankPlacementOk_props hok
  have hCom : rp.committedVars = u.row.bitVars := hp.comVars
  have hBit : u.row.bitVars = 6 + u.rowBits + u.f0 := hp.bitSplit
  have hData : u.dataRows = rows u.row - 2 ^ jBits := by
    have h2 := hp.dataEq; unfold UniformPlanConfig.f0 at h2; unfold rows; rw [← hJ]; exact h2
  have hRbEq : rowBits u.row = u.rowBits := rfl
  rw [hRbEq] at hbad
  unfold weight batchWeight
  refine Dsig.Piop.UniPoly.evalCoeffs_eq_zero_of_all_zero gammaB _ fun val hmem => ?_
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨⟨z, v⟩, _, rfl⟩ := List.mem_map.mp hcl
  suffices hzero : ∀ ps : List PlacedPiece, (∀ p ∈ ps, p ∈ rp.pieces) →
      termsCube (ps.map fun p => (mul (Dsig.Spine.UniformZkByteCodec.eqAtIndex (z.drop rp.segVars) 0)
        (Dsig.Spine.UniformZkByteCodec.eqAtIndex (((z.drop 6).take (rp.segVars - 6)).drop p.freeVars)
          (p.logWordOff >>> p.freeVars)), pieceWeight rp z p))
        (Dsig.Spine.lsbBits u.row.bitVars i) = zero by
    exact hzero rp.pieces (fun _ h => h)
  intro ps hps
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, termsCube]
    rw [ih (fun q hq => hps q (List.mem_cons_of_mem p hq)), add_zero]
    have hP := hp.piecesOk p (hps p List.mem_cons_self)
    have hfvLe : p.freeVars ≤ rp.committedVars - 6 := by omega
    have hsplitLen : u.row.bitVars = (6 + p.freeVars) + (rp.committedVars - 6 - p.freeVars) := by omega
    have hw1Len : (eqPairs (z.take 6 ++ List.replicate (6 - (z.take 6).length) zero) ++
        eqPairs ((z.drop 6).take p.freeVars ++ List.replicate (p.freeVars - ((z.drop 6).take p.freeVars).length) zero)).length =
        6 + p.freeVars := by
      simp [eqPairs, List.length_append, List.length_replicate]; omega
    have hwc : weightCube (pieceWeight rp z p) (Dsig.Spine.lsbBits u.row.bitVars i) = zero := by
      unfold pieceWeight
      rw [hsplitLen, lsbBits_split (6 + p.freeVars) (rp.committedVars - 6 - p.freeVars) i,
        weightCube_append _ _ _ _ (by rw [hw1Len, Dsig.Spine.lsbBits_length])]
      have hhiEq : i / 2 ^ (6 + p.freeVars) = (i / 64) / 2 ^ p.freeVars := by
        rw [Nat.pow_add, show 2 ^ 6 = 64 by decide, Nat.div_div_eq_div_mul]
      have hcomShift : p.comWordOff >>> p.freeVars = p.comWordOff / 2 ^ p.freeVars :=
        Nat.shiftRight_eq_div_pow _ _
      have hltX : (i / 64) / 2 ^ p.freeVars < 2 ^ (rp.committedVars - 6 - p.freeVars) := by
        rw [← hhiEq]
        have hpow : 2 ^ u.row.bitVars = 2 ^ (6 + p.freeVars) * 2 ^ (rp.committedVars - 6 - p.freeVars) := by
          rw [← Nat.pow_add, ← hsplitLen]
        rw [hpow] at hi
        exact Nat.div_lt_of_lt_mul hi
      have hltV : p.comWordOff / 2 ^ p.freeVars < 2 ^ (rp.committedVars - 6 - p.freeVars) := by
        have hcomLt : p.comWordOff < 2 ^ (u.f0 + u.rowBits) := by
          have hpEq := Nat.div_add_mod p.comWordOff (2 ^ u.rowBits)
          rw [Nat.mul_comm] at hpEq
          have h1 : (p.comWordOff / 2 ^ u.rowBits + 1) * 2 ^ u.rowBits ≤ 2 ^ u.f0 * 2 ^ u.rowBits :=
            Nat.mul_le_mul_right _ (by have := hp.dataEq; omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          rw [Nat.pow_add]; omega
        have hpow : 2 ^ (u.f0 + u.rowBits) = 2 ^ p.freeVars * 2 ^ (rp.committedVars - 6 - p.freeVars) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow] at hcomLt
        exact Nat.div_lt_of_lt_mul hcomLt
      have hne : (i / 64) / 2 ^ p.freeVars ≠ p.comWordOff / 2 ^ p.freeVars := by
        intro heq
        have hdivModW := Nat.div_add_mod (i / 64) (2 ^ p.freeVars)
        have hdivModP := Nat.div_add_mod p.comWordOff (2 ^ p.freeVars)
        rw [Nat.mul_comm] at hdivModW hdivModP
        have hremLt : (i / 64) % 2 ^ p.freeVars < 2 ^ p.freeVars := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hWge : p.comWordOff ≤ i / 64 := by rw [heq] at hdivModW; omega
        have hWlt : i / 64 < p.comWordOff + 2 ^ p.freeVars := by rw [heq] at hdivModW; omega
        have hpEq := Nat.div_add_mod p.comWordOff (2 ^ u.rowBits)
        rw [Nat.mul_comm] at hpEq
        have hlt2 : i / 64 < (p.comWordOff / 2 ^ u.rowBits + 1) * 2 ^ u.rowBits := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hge2 : (p.comWordOff / 2 ^ u.rowBits) * 2 ^ u.rowBits ≤ i / 64 := by omega
        have hrowEq : (i / 64) / 2 ^ u.rowBits = p.comWordOff / 2 ^ u.rowBits := by
          have h1' := Nat.div_le_div_right (c := 2 ^ u.rowBits) hge2
          rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at h1'
          have h2' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hlt2
          omega
        have hmodGe : p.comWordOff % 2 ^ u.rowBits ≤ (i / 64) % 2 ^ u.rowBits := by
          have hwEq := Nat.div_add_mod (i / 64) (2 ^ u.rowBits)
          rw [Nat.mul_comm, hrowEq] at hwEq
          omega
        rcases hbad with h1 | h2 | h3
        · omega
        · omega
        · rw [← hPad] at h3; omega
      rw [hhiEq, hcomShift, selectorPairs_weightCube_zero _ _ _ hltV hltX hne, mul_zero]
    rw [hwc, mul_zero]

/-! ### Folded Bank `WordClaim` (`batchHidFinal`, `foldedBankTerms`, `foldedBankW`) -/

private theorem bankDot_add (b1 b2 : Nat → E) : ∀ xs : List (Nat × E),
    bankDot (fun s => add (b1 s) (b2 s)) xs = add (bankDot b1 xs) (bankDot b2 xs)
  | [] => (add_zero zero).symm
  | (s, a) :: xs => by
    simp only [bankDot, bankDot_add b1 b2 xs]
    field_alg

private theorem bankDot_mergeTerms (b : Nat → E) : ∀ xs ys : List (Nat × E),
    bankDot b (Hid.mergeTerms xs ys) = add (bankDot b xs) (bankDot b ys)
  | [], ys => by rw [Hid.mergeTerms, bankDot, zero_add]
  | _ :: _, [] => by simp [Hid.mergeTerms, bankDot, add_zero]
  | (i, a) :: xs, (j, c) :: ys => by
    rw [Hid.mergeTerms]
    split
    · rename_i hij
      have : i = j := by simpa using hij
      subst j
      simp only [bankDot]
      rw [add_add_add_comm, ← right_distrib]
      split
      · rename_i hz
        have : add a c = zero := by simpa using hz
        rw [this, zero_mul, zero_add, bankDot_mergeTerms b xs ys]
      · rw [bankDot, bankDot_mergeTerms b xs ys]
    · split
      · rw [bankDot, bankDot_mergeTerms b xs _]
        simp only [bankDot, add_assoc]
      · rw [bankDot, bankDot_mergeTerms b _ ys, ← add_assoc, add_comm (mul c (b j)), add_assoc]
        simp only [bankDot]
termination_by xs ys => xs.length + ys.length

private theorem bankDot_scale (b : Nat → E) (x : Hid) (k : E) :
    bankDot b (Hid.scale x k).terms = mul (bankDot b x.terms) k := by
  unfold Hid.scale
  split
  · rename_i hz
    have hk : k = zero := by simpa using hz
    simp [hk, Hid.const, bankDot, mul_zero]
  · have hgo : ∀ ps : List (Nat × E),
        bankDot b (ps.filterMap fun (s, v) =>
          let v' := mul v k
          if v' == zero then none else some (s, v')) = mul (bankDot b ps) k := by
      intro ps
      induction ps with
      | nil => simp [bankDot, zero_mul]
      | cons p ps ih =>
        obtain ⟨i, a⟩ := p
        rw [List.filterMap_cons, bankDot, right_distrib]
        have hc : mul (mul a (b i)) k = mul (mul a k) (b i) := by
          rw [mul_assoc, mul_comm (b i), mul_assoc]
        rw [hc]
        dsimp only
        cases hif : (mul a k == zero)
        · simp only [Bool.false_eq_true, ↓reduceIte, bankDot, ih]
        · have hz' : mul a k = zero := beq_iff_eq.mp hif
          simp only [↓reduceIte, ih, hz', zero_mul, zero_add]
    exact hgo x.terms

/-- Exact claim-batch linear query recurrence (`UniformZkByteVerify.replayQuad`) on the mask-bank
slots starting at `slot` with initial hidden claim `h`. -/
def batchHidFinalGo (slot : Nat) : Hid → List E → Hid
  | h, [] => h
  | h, r :: rs =>
    batchHidFinalGo (slot + 2)
      (reduceQuadRound h (Hid.padded zero slot) (Hid.padded zero (slot + 1)) r) rs

theorem bankDot_batchHidFinalGo (b : Nat → E) (base : Nat) :
    ∀ (j : Nat) (h : Hid) (rs : List E),
      bankDot b (batchHidFinalGo (base + 2 * j) h rs).terms =
        batchEvalGo (fun k => b (base + k)) j (bankDot b h.terms) rs
  | _, _, [] => rfl
  | j, h, r :: rs => by
    simp only [batchHidFinalGo, batchEvalGo, Dsig.Crypto.UniformShippedBridge.AtWidth.batchEvalGo]
    rw [show base + 2 * j + 2 = base + 2 * (j + 1) by omega,
      bankDot_batchHidFinalGo b base (j + 1) _ rs]
    congr 1
    unfold reduceQuadRound Hid.add Hid.padded
    rw [bankDot_mergeTerms, bankDot_scale, bankDot_mergeTerms, bankDot_mergeTerms, bankDot_scale]
    simp only [bankDot, one_mul, add_zero, Nat.add_assoc]

private theorem slots_bounded_merge (n : Nat) : ∀ xs ys : List (Nat × E),
    (∀ t ∈ xs, t.1 < n) → (∀ t ∈ ys, t.1 < n) → ∀ t ∈ Hid.mergeTerms xs ys, t.1 < n
  | [], ys, _, hy, t, ht => by unfold Hid.mergeTerms at ht; exact hy t ht
  | x :: xs, [], hx, _, t, ht => by unfold Hid.mergeTerms at ht; exact hx t ht
  | (i, a) :: xs, (j, c) :: ys, hx, hy, t, ht => by
    rw [Hid.mergeTerms] at ht
    have hxs : ∀ q ∈ xs, q.1 < n := fun q hq => hx q (List.mem_cons_of_mem _ hq)
    have hys : ∀ q ∈ ys, q.1 < n := fun q hq => hy q (List.mem_cons_of_mem _ hq)
    split at ht
    · dsimp only at ht
      split at ht
      · exact slots_bounded_merge n xs ys hxs hys t ht
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact hx (i, a) List.mem_cons_self
        · exact slots_bounded_merge n xs ys hxs hys t ht'
    · split at ht
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact hx (i, a) List.mem_cons_self
        · exact slots_bounded_merge n xs ((j, c) :: ys) hxs hy t ht'
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact hy (j, c) List.mem_cons_self
        · exact slots_bounded_merge n ((i, a) :: xs) ys hx hys t ht'
termination_by xs ys => xs.length + ys.length

private theorem slots_bounded_scale (n : Nat) (x : Hid) (k : E) (hx : ∀ t ∈ x.terms, t.1 < n) :
    ∀ t ∈ (Hid.scale x k).terms, t.1 < n := by
  intro t ht
  unfold Hid.scale at ht
  split at ht
  · cases ht
  · obtain ⟨⟨s, v⟩, hp, heq⟩ := List.mem_filterMap.mp ht
    dsimp only at heq
    by_cases hz : (mul v k == zero) = true
    · rw [ite_eq_left hz] at heq; cases heq
    · rw [ite_eq_right hz] at heq
      cases heq
      exact hx (s, v) hp

theorem batchHidFinalGo_slots_bounded (base len : Nat) :
    ∀ (j : Nat) (h : Hid) (rs : List E),
      j + rs.length ≤ len →
      (∀ t ∈ h.terms, t.1 < base + 2 * len) →
      ∀ t ∈ (batchHidFinalGo (base + 2 * j) h rs).terms, t.1 < base + 2 * len
  | _, _, [], _, hh, t, ht => hh t ht
  | j, h, r :: rs, hlen, hh, t, ht => by
    simp only [batchHidFinalGo] at ht
    rw [show base + 2 * j + 2 = base + 2 * (j + 1) by omega] at ht
    apply batchHidFinalGo_slots_bounded base len (j + 1) _ rs (by simp at hlen; omega) _ t ht
    have h0 : ∀ q ∈ (Hid.padded zero (base + 2 * j)).terms, q.1 < base + 2 * len := by
      intro q hq; simp [Hid.padded] at hq; subst hq; simp at hlen; omega
    have h1 : ∀ q ∈ (Hid.padded zero (base + 2 * j + 1)).terms, q.1 < base + 2 * len := by
      intro q hq; simp [Hid.padded] at hq; subst hq; simp at hlen; omega
    exact slots_bounded_merge _ _ _ h0 (slots_bounded_scale _ _ _
      (slots_bounded_merge _ _ _ (slots_bounded_merge _ _ _ hh h1) (slots_bounded_scale _ _ _ h1)))

/-- Total folding of sparse bank queries at challenge `lam` into code-order `WordClaim` terms
(exact mirror of `UniformZkByteVerify.foldBankQueries` + `codeIndex` mapping). -/
def foldMaskCoeffs (numMasks : Nat) (lam : E) (qs : List SparseQuery) : Array E :=
  (qs.foldl (fun (coeffs, pow) q =>
    let coeffs' := q.terms.foldl (fun arr (s, c) =>
      if s < numMasks then arr.set! s (add (arr.getD s zero) (mul pow c)) else arr) coeffs
    (coeffs', mul pow lam)) (Array.replicate numMasks zero, one)).1

def foldedBankTerms (u : UniformPlanConfig) (rp : ReservedPlacement) (numMasks : Nat)
    (lam : E) (qs : List SparseQuery) : List (Nat × E) :=
  let coeffs := foldMaskCoeffs numMasks lam qs
  let rawRev := (List.range numMasks).foldl (fun (acc : List (Nat × E)) s =>
    let c := coeffs.getD s zero
    if c == zero then acc else
      let w0 := c
      let w1 := Dsig.Spine.BinPcsVerify.mulY w0
      let w2 := Dsig.Spine.BinPcsVerify.mulY w1
      let w3 := Dsig.Spine.BinPcsVerify.mulY w2
      let w4 := Dsig.Spine.BinPcsVerify.mulY w3
      (bankWordIndex rp (5 * s + 4), w4) ::
      (bankWordIndex rp (5 * s + 3), w3) ::
      (bankWordIndex rp (5 * s + 2), w2) ::
      (bankWordIndex rp (5 * s + 1), w1) ::
      (bankWordIndex rp (5 * s), w0) :: acc) []
  rawRev.reverse.map fun (i, w) => (u.codeIndex i, w)

private def arrDot (b : Nat → E) (a : Array E) : Nat → E
  | 0 => zero
  | n + 1 => add (arrDot b a n) (mul (a.getD n zero) (b n))

private theorem arrDot_init (b : Nat → E) (n : Nat) :
    arrDot b (Array.replicate n zero) n = zero := by
  suffices h : ∀ k, k ≤ n → arrDot b (Array.replicate n zero) k = zero from h n (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp [arrDot, ih (by omega), show k < n by omega, zero_mul, add_zero]

private theorem arrDot_update (b : Nat → E) (a : Array E) (i : Nat) (hi : i < a.size) (c : E) (n : Nat) :
    arrDot b (a.set! i (add (a.getD i zero) c)) n =
      add (arrDot b a n) (if i < n then mul c (b i) else zero) := by
  induction n with
  | zero => simp [arrDot, add_zero]
  | succ n ih =>
    simp only [arrDot, ih]
    by_cases h : i = n
    · subst n
      simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_self_of_lt hi, Option.getD_some,
        Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, add_zero, right_distrib, add_assoc]
    · have he : i < n + 1 ↔ i < n := by omega
      simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_ne h, he, add_assoc]
      rw [add_comm (if i < n then _ else _)]

private theorem foldTerms_arrDot (b : Nat → E) (n : Nat) (p : E) :
    ∀ (xs : List (Nat × E)) (a : Array E), a.size = n → (∀ t ∈ xs, t.1 < n) →
      let out := xs.foldl (fun arr (s, c) =>
        if s < n then arr.set! s (add (arr.getD s zero) (mul p c)) else arr) a
      out.size = n ∧ arrDot b out n = add (arrDot b a n) (mul p (bankDot b xs))
  | [], a, sz, _ => ⟨sz, by simp [bankDot, mul_zero, add_zero]⟩
  | (i, c) :: xs, a, sz, hbd => by
    have hi : i < n := hbd (i, c) List.mem_cons_self
    have hxs : ∀ t ∈ xs, t.1 < n := fun t ht => hbd t (List.mem_cons_of_mem _ ht)
    simp only [List.foldl_cons, hi, ↓reduceIte]
    have ih := foldTerms_arrDot b n p xs (a.set! i (add (a.getD i zero) (mul p c))) (by simp [sz]) hxs
    refine ⟨ih.1, ?_⟩
    rw [ih.2, arrDot_update b a i (by omega), ite_eq_left hi, bankDot, left_distrib, mul_assoc, add_assoc]

private theorem foldQueries_arrDot (b : Nat → E) (n : Nat) (lam : E) :
    ∀ (qs : List SparseQuery) (a : Array E) (p : E), a.size = n →
      (∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < n) →
      let out := (qs.foldl (fun (coeffs, pow) q =>
        let coeffs' := q.terms.foldl (fun arr (s, c) =>
          if s < n then arr.set! s (add (arr.getD s zero) (mul pow c)) else arr) coeffs
        (coeffs', mul pow lam)) (a, p)).1
      arrDot b out n = add (arrDot b a n) (mul p (rlc lam (qs.map fun q => bankDot b q.terms)))
  | [], a, _, _, _ => by simp [rlc, UniPoly.evalCoeffs, mul_zero, add_zero]
  | q :: qs, a, p, sz, hbd => by
    simp only [List.foldl_cons]
    have hq := foldTerms_arrDot b n p q.terms a sz (hbd q List.mem_cons_self)
    have ih := foldQueries_arrDot b n lam qs _ (mul p lam) hq.1
      (fun q' hq' => hbd q' (List.mem_cons_of_mem _ hq'))
    rw [ih, hq.2]
    simp only [List.map_cons, rlc, UniPoly.evalCoeffs, left_distrib, mul_assoc, add_assoc]

private def emitSlot (rp : ReservedPlacement) (a : Array E) (acc : List (Nat × E)) (s : Nat) :
    List (Nat × E) :=
  let c := a.getD s zero
  if c == zero then acc else
    let w1 := Dsig.Spine.BinPcsVerify.mulY c
    let w2 := Dsig.Spine.BinPcsVerify.mulY w1
    let w3 := Dsig.Spine.BinPcsVerify.mulY w2
    let w4 := Dsig.Spine.BinPcsVerify.mulY w3
    (bankWordIndex rp (5 * s + 4), w4) :: (bankWordIndex rp (5 * s + 3), w3) ::
    (bankWordIndex rp (5 * s + 2), w2) :: (bankWordIndex rp (5 * s + 1), w1) ::
    (bankWordIndex rp (5 * s), c) :: acc

private theorem wordTrue_emitSlots (u : UniformPlanConfig) (rp : ReservedPlacement)
    (table : Nat → GF2_64) (a : Array E) :
    ∀ n, wordTrue table (((List.range n).foldl (emitSlot rp a) []).reverse.map fun (i, w) => (u.codeIndex i, w)) =
      arrDot (bankAt u rp table) a n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, emitSlot, arrDot]
    dsimp only
    split
    · rename_i hz
      rw [wordTrue_emitSlots u rp table a n, beq_iff_eq.mp hz, zero_mul, add_zero]
    · have ih := wordTrue_emitSlots u rp table a n
      unfold wordTrue at ih ⊢
      simp only [List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih]
      simp only [bankAt, Dsig.Spine.BinPcsVerifyEval.mulY_eq]
      field_alg

/-- **Exact folded-bank evaluation (`wordTrue_foldedBankTerms`):**
Evaluating `wordTrue` on `foldedBankTerms` equals the random linear combination of all sparse
bank queries evaluated on `UniformZkFoldedBank.bankAt`. -/
theorem wordTrue_foldedBankTerms (u : UniformPlanConfig) (rp : ReservedPlacement)
    (numMasks : Nat) (lam : E) (qs : List SparseQuery)
    (hbd : ∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < numMasks) (table : Nat → GF2_64) :
    wordTrue table (foldedBankTerms u rp numMasks lam qs) =
      rlc lam (qs.map fun q => bankDot (bankAt u rp table) q.terms) := by
  have hEmit : wordTrue table (foldedBankTerms u rp numMasks lam qs) =
      arrDot (bankAt u rp table) (foldMaskCoeffs numMasks lam qs) numMasks :=
    wordTrue_emitSlots u rp table (foldMaskCoeffs numMasks lam qs) numMasks
  rw [hEmit]
  unfold foldMaskCoeffs
  rw [foldQueries_arrDot _ numMasks lam qs _ one (Array.size_replicate) hbd, arrDot_init, zero_add, one_mul]

/-- Every term index emitted by `foldedBankTerms` is `u.codeIndex (bankWordIndex rp j)` for some
`j < 5 * numMasks`. -/
theorem foldedBankTerms_mem_bankWord (u : UniformPlanConfig) (rp : ReservedPlacement)
    (numMasks : Nat) (lam : E) (qs : List SparseQuery) :
    ∀ t ∈ foldedBankTerms u rp numMasks lam qs,
      ∃ j, j < 5 * numMasks ∧ t.1 = u.codeIndex (bankWordIndex rp j) := by
  have go : ∀ (a : Array E) (n : Nat) (t : Nat × E),
      t ∈ (List.range n).foldl (emitSlot rp a) [] → ∃ j, j < 5 * n ∧ t.1 = bankWordIndex rp j := by
    intro a n
    induction n with
    | zero => intro _ h; cases h
    | succ n ih =>
      intro t ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, emitSlot] at ht
      dsimp only at ht
      split at ht
      · obtain ⟨j, hj, heq⟩ := ih t ht
        exact ⟨j, by omega, heq⟩
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | ht'
        · exact ⟨5 * n + 4, by omega, rfl⟩
        · exact ⟨5 * n + 3, by omega, rfl⟩
        · exact ⟨5 * n + 2, by omega, rfl⟩
        · exact ⟨5 * n + 1, by omega, rfl⟩
        · exact ⟨5 * n, by omega, rfl⟩
        · obtain ⟨j, hj, heq⟩ := ih t ht'
          exact ⟨j, by omega, heq⟩
  intro t ht
  unfold foldedBankTerms at ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  have hp' := List.mem_reverse.mp hp
  obtain ⟨j, hj, heq⟩ := go (foldMaskCoeffs numMasks lam qs) numMasks p hp'
  exact ⟨j, hj, congrArg u.codeIndex heq⟩

theorem foldedBankTerms_lt {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true)
    (lam : E) (qs : List SparseQuery) :
    ∀ t ∈ foldedBankTerms u rp (copSlots + 2 * u.row.bitVars) lam qs,
      t.1 < 2 ^ (u.f0 + u.rowBits) := by
  have hbw : rp.bankWords = 5 * (copSlots + 2 * u.row.bitVars) :=
    (bankPlacementOk_props hok).bankWordsEq
  intro t ht
  obtain ⟨j, hj, heq⟩ := foldedBankTerms_mem_bankWord u rp _ lam qs t ht
  obtain ⟨_, _, hlt, _⟩ := bankWordIndex_bounds hok j (by omega)
  rw [heq]
  unfold UniformPlanConfig.codeIndex
  have hmod : bankWordIndex rp j % 2 ^ u.rowBits < 2 ^ u.rowBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hdiv : bankWordIndex rp j / 2 ^ u.rowBits < 2 ^ u.f0 := by
    rw [Nat.pow_add, Nat.mul_comm] at hlt
    exact Nat.div_lt_of_lt_mul hlt
  have h1 : (bankWordIndex rp j % 2 ^ u.rowBits + 1) * 2 ^ u.f0 ≤ 2 ^ u.rowBits * 2 ^ u.f0 :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hmod)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : 2 ^ (u.f0 + u.rowBits) = 2 ^ u.rowBits * 2 ^ u.f0 := by
    rw [Nat.pow_add, Nat.mul_comm]
  omega

/-- The 5-limb `GF(2^64)` word-claim map `W` of `UniformPlan`: limbs of `wordTrue (codeWord x) wcTerms`. -/
def foldedBankW (u : UniformPlanConfig) (wcTerms : List (Nat × E)) (x : Table) (l : Fin 5) : GF2_64 :=
  coeff (wordTrue (codeWord u.f0 u.rowBits x) wcTerms).val l.val

private theorem wordTrue_add (t1 t2 : Nat → GF2_64) (ts : List (Nat × E)) :
    wordTrue (fun c => t1 c + t2 c) ts = add (wordTrue t1 ts) (wordTrue t2 ts) := by
  have go : ∀ (xs : List (Nat × E)) (a1 a2 : E),
      xs.foldl (fun acc t => add acc (mul t.2 (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (t1 t.1 + t2 t.1)))) (add a1 a2) =
      add (xs.foldl (fun acc t => add acc (mul t.2 (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (t1 t.1)))) a1)
          (xs.foldl (fun acc t => add acc (mul t.2 (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (t2 t.1)))) a2) := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons p ps ih =>
      intro a1 a2
      simp only [List.foldl_cons]
      have hof : (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (t1 p.1 + t2 p.1) : E) =
          add (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (t1 p.1)) (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (t2 p.1)) :=
        Dsig.Spine.BinPcsVerifyEval.ofLimb0_add (t1 p.1) (t2 p.1)
      rw [hof]
      have hstep : add (add a1 a2) (mul p.2 (add (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (t1 p.1))
          (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (t2 p.1)))) =
        add (add a1 (mul p.2 (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (t1 p.1))))
            (add a2 (mul p.2 (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (t2 p.1)))) := by field_alg
      rw [hstep, ih]
  unfold wordTrue
  have h := go ts zero zero
  rwa [add_zero] at h

theorem foldedBankW_additive (u : UniformPlanConfig) (wcTerms : List (Nat × E)) :
    Additive (foldedBankW u wcTerms) := by
  intro a b
  funext l
  unfold foldedBankW
  change coeff (wordTrue (fun c => codeWord u.f0 u.rowBits a c + codeWord u.f0 u.rowBits b c) wcTerms).val l.val = _
  rw [wordTrue_add]
  exact coeff_padd _ _ _

theorem wordTrue_zero_of_foldedBankW_zero (u : UniformPlanConfig) (wcTerms : List (Nat × E))
    (x : Table) (h : foldedBankW u wcTerms x = OpeningMask.zero) :
    wordTrue (codeWord u.f0 u.rowBits x) wcTerms = zero := by
  apply K.ext
  rcases he : wordTrue (codeWord u.f0 u.rowBits x) wcTerms with ⟨xs, hlen⟩
  change xs.length = 5 at hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, tl⟩⟩⟩⟩⟩ <;> simp at hlen
  subst hlen
  have hl (l : Fin 5) : coeff [a0, a1, a2, a3, a4] l.val = 0 := by
    have h0 := congrFun h l
    unfold foldedBankW at h0
    rw [he] at h0
    exact h0
  have c0 := hl ⟨0, by decide⟩; have c1 := hl ⟨1, by decide⟩; have c2 := hl ⟨2, by decide⟩
  have c3 := hl ⟨3, by decide⟩; have c4 := hl ⟨4, by decide⟩
  simp only [coeff] at c0 c1 c2 c3 c4
  change [a0, a1, a2, a3, a4] = [0, 0, 0, 0, 0]
  rw [c0, c1, c2, c3, c4]

theorem foldedBankW_vanishesOn {u : UniformPlanConfig} {rp : ReservedPlacement}
    {B_rows copSlots jBits : Nat} (hok : BankPlacementOk u rp B_rows copSlots = true)
    (hJ : u.uniformRows = 2 ^ jBits) (hPad : u.padBits = width u.row)
    (lam : E) (qs : List SparseQuery) :
    VanishesOn (uniform (dataRowPad (rows u.row) (2 ^ jBits) (width u.row)) (uniRow (rows u.row) (2 ^ jBits)))
      (foldedBankW u (foldedBankTerms u rp (copSlots + 2 * u.row.bitVars) lam qs)) := by
  have hp := bankPlacementOk_props hok
  have hbw : rp.bankWords = 5 * (copSlots + 2 * u.row.bitVars) := hp.bankWordsEq
  have hB : B_rows ≤ rows u.row - 2 ^ jBits := by
    have h1 := hp.bLe; have h2 := hp.dataEq
    unfold UniformPlanConfig.f0 at h2; unfold rows; rw [← hJ]; omega
  intro x hx
  have hwt : wordTrue (codeWord u.f0 u.rowBits x)
      (foldedBankTerms u rp (copSlots + 2 * u.row.bitVars) lam qs) = zero := by
    suffices go : ∀ (ts : List (Nat × E)),
        (∀ t ∈ ts, ∃ j, j < 5 * (copSlots + 2 * u.row.bitVars) ∧ t.1 = u.codeIndex (bankWordIndex rp j)) →
        wordTrue (codeWord u.f0 u.rowBits x) ts = zero from
      go _ (foldedBankTerms_mem_bankWord u rp _ lam qs)
    intro ts hts
    have hfold : ∀ (ys : List (Nat × E)) (acc : E),
        (∀ t ∈ ys, ∃ j, j < 5 * (copSlots + 2 * u.row.bitVars) ∧ t.1 = u.codeIndex (bankWordIndex rp j)) →
        ys.foldl (fun a t => add a (mul t.2 (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (codeWord u.f0 u.rowBits x t.1)))) acc = acc := by
      intro ys
      induction ys with
      | nil => intro acc _; rfl
      | cons t rest ih =>
        intro acc hys
        simp only [List.foldl_cons]
        obtain ⟨j, hj, heq⟩ := hys t List.mem_cons_self
        obtain ⟨hrow, hpadGe, hlt, _⟩ := bankWordIndex_bounds hok j (by omega)
        let idx := bankWordIndex rp j
        have hmod : idx % 2 ^ u.rowBits < 2 ^ u.rowBits := Nat.mod_lt idx (Nat.two_pow_pos _)
        have hdiv : idx / 2 ^ u.rowBits < 2 ^ u.f0 := by
          rw [Nat.pow_add, Nat.mul_comm] at hlt
          exact Nat.div_lt_of_lt_mul hlt
        have hti : tableIndex u.f0 u.rowBits (u.codeIndex idx) = idx := by
          rw [UniformPlanConfig.codeIndex_eq_opening u idx hlt]
          have hsplit : idx = (idx / 2 ^ u.rowBits) * 2 ^ u.rowBits + idx % 2 ^ u.rowBits := by
            rw [Nat.mul_comm]; exact (Nat.div_add_mod idx _).symm
          conv => lhs; arg 3; arg 3; rw [hsplit]
          rw [codeIndex_eq hmod hdiv, tableIndex_eq hmod hdiv, ← hsplit]
        have hx0 : codeWord u.f0 u.rowBits x t.1 = 0 := by
          rw [heq]; unfold codeWord flat; rw [hti]
          apply hx (idx / 2 ^ u.rowBits, idx % 2 ^ u.rowBits)
          simp only [uniform, dataRowPad, uniRow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
          refine ⟨fun ⟨_, hy⟩ => ?_, fun ⟨hr, _⟩ => ?_⟩
          · rw [← hPad] at hy; dsimp only [idx] at hy; omega
          · dsimp only [idx] at hr; omega
        rw [hx0, show (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (0 : GF2_64) : E) = zero from rfl,
          mul_zero, add_zero]
        exact ih acc (fun q hq => hys q (List.mem_cons_of_mem _ hq))
    exact hfold ts zero hts
  funext l
  unfold foldedBankW
  rw [hwt]
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

/-! ### Consecutive Coprocessor Blocks (`BlocksConsecutiveInside`) -/

/-- Decidable check that `blocks` form an exact contiguous, non-overlapping partition of
`[0, copSlots)` (no leading gap, no interior gap, no overlap, no trailing gap). -/
def blocksConsecutiveFrom (lo copSlots : Nat) : List HiddenRun.Block → Bool
  | [] => decide (lo = copSlots)
  | b :: bs => decide (lo = b.base) && blocksConsecutiveFrom (b.base + b.slots) copSlots bs

def BlocksConsecutiveInside (copSlots : Nat) (blocks : List HiddenRun.Block) : Bool :=
  blocksConsecutiveFrom 0 copSlots blocks

/-- Negative controls for `BlocksConsecutiveInside`: leading gap, empty list, and trailing gap
are all rejected. -/
example :
    BlocksConsecutiveInside 10 [⟨2, 3, 0⟩] = false ∧
    BlocksConsecutiveInside 10 [] = false ∧
    BlocksConsecutiveInside 10 [⟨0, 5, 0⟩] = false := by
  decide

/-- Assemble the coprocessor `HiddenRun.Run` list for witnesses `(w0, w1)` from `blocks`. -/
def copRunsOf {R Witness : Type} (blocks : List HiddenRun.Block) (prodChallenge : Nat → R)
    (clearOf : Witness → Nat → HiddenRun.Clear R) (w0 w1 : Witness) : List (HiddenRun.Run R) :=
  (blocks.zipIdx).map fun (b, i) => ⟨b, prodChallenge i, clearOf w0 i, clearOf w1 i⟩

theorem copRunsOf_swap {R Witness : Type} (blocks : List HiddenRun.Block) (prodChallenge : Nat → R)
    (clearOf : Witness → Nat → HiddenRun.Clear R) (w0 w1 : Witness) :
    (copRunsOf blocks prodChallenge clearOf w0 w1).map HiddenRun.Run.swap =
      copRunsOf blocks prodChallenge clearOf w1 w0 := by
  unfold copRunsOf
  rw [List.map_map]
  rfl

private theorem blocksConsecutiveFrom_mono :
    ∀ (lo hi : Nat) (bs : List HiddenRun.Block),
      blocksConsecutiveFrom lo hi bs = true → ∀ b ∈ bs, lo ≤ b.base ∧ b.base + b.slots ≤ hi
  | _, _, [], _, _, h => by cases h
  | lo, hi, b :: bs, h, b', hm => by
    simp only [blocksConsecutiveFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · refine ⟨by omega, ?_⟩
      have hle : ∀ (x : Nat) (ys : List HiddenRun.Block), blocksConsecutiveFrom x hi ys = true → x ≤ hi := by
        intro x ys
        induction ys generalizing x with
        | nil => intro hy; simp only [blocksConsecutiveFrom, decide_eq_true_eq] at hy; omega
        | cons y ys ih =>
          intro hy
          simp only [blocksConsecutiveFrom, Bool.and_eq_true, decide_eq_true_eq] at hy
          have := ih (y.base + y.slots) hy.2
          omega
      exact hle (b'.base + b'.slots) bs h.2
    · obtain ⟨h1, h2⟩ := blocksConsecutiveFrom_mono (b.base + b.slots) hi bs h.2 b' hm'
      exact ⟨by omega, h2⟩

private theorem mem_zipIdx_fst {α : Type} :
    ∀ (l : List α) (off : Nat) (x : α × Nat), x ∈ l.zipIdx off → x.1 ∈ l
  | [], _, _, h => by cases h
  | a :: xs, off, x, h => by
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_zipIdx_fst xs (off + 1) x h')

theorem copRunsOf_apart {R Witness : Type} {copSlots : Nat} {blocks : List HiddenRun.Block}
    (hblk : BlocksConsecutiveInside copSlots blocks = true)
    (prodChallenge : Nat → R) (clearOf : Witness → Nat → HiddenRun.Clear R) (w0 w1 : Witness) :
    HiddenRun.Apart (copRunsOf blocks prodChallenge clearOf w0 w1) := by
  have go : ∀ (lo : Nat) (bs : List HiddenRun.Block) (off : Nat),
      blocksConsecutiveFrom lo copSlots bs = true →
      HiddenRun.Apart ((bs.zipIdx off).map fun (b, i) => ⟨b, prodChallenge i, clearOf w0 i, clearOf w1 i⟩) := by
    intro lo bs
    induction bs generalizing lo with
    | nil => intro _ _; trivial
    | cons b bs ih =>
      intro off h
      simp only [blocksConsecutiveFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.zipIdx_cons, List.map_cons, HiddenRun.Apart]
      refine ⟨fun q hq => ?_, ih (b.base + b.slots) (off + 1) h.2⟩
      obtain ⟨⟨b', i'⟩, hm, rfl⟩ := List.mem_map.mp hq
      exact (blocksConsecutiveFrom_mono (b.base + b.slots) copSlots bs h.2 b' (mem_zipIdx_fst bs (off + 1) (b', i') hm)).1
  exact go 0 blocks 0 hblk

theorem copRunsOf_inside {R Witness : Type} {copSlots : Nat} {blocks : List HiddenRun.Block}
    (hblk : BlocksConsecutiveInside copSlots blocks = true)
    (prodChallenge : Nat → R) (clearOf : Witness → Nat → HiddenRun.Clear R) (w0 w1 : Witness) :
    HiddenRun.Inside copSlots (copRunsOf blocks prodChallenge clearOf w0 w1) := by
  intro r hr
  obtain ⟨⟨b, i⟩, hm, rfl⟩ := List.mem_map.mp hr
  exact (blocksConsecutiveFrom_mono 0 copSlots blocks hblk b (mem_zipIdx_fst blocks 0 (b, i) hm)).2

/-! ## 3. Coprocessor claim hypothesis -/

/-- **Named Rust premise #1 (`RustCoprocessorClaimsMatchData`):**
Requirements on the supplied `WordAndCo`, `Wiring` and, for admission, `IntMulCo` runs
1. All coprocessor claim-sum terms and sparse queries read strictly inside `[0, copSlots)`;
2. For any two valid witnesses `(w0, w1)` of `stmt` and any coprocessor mask bank `cop0`, re-banking
   via `HiddenRun.rebankAll` yields `Δ_cop` whose linear claim sum equals the witness data
   difference's initial claim-batch sum `stateAt B (data w0 ⊕ data w1) 0` and on which every
   coprocessor sparse linear query vanishes.

Related Rust tests exercise examples of the protocol. They do not establish this hypothesis.
* `dsig_slab::zk_shipped_privacy_tests::shipped_for_slab_128_bank_row_two_witness_exact_transcript_equality`
* `panzk_notes::solana_squared::flow_admit::tests::flow_admission_proof_verifies_and_rejects_tampering` -/
def RustCoprocessorClaimsMatchData {Shape PubIo Witness : Type}
    (u : UniformPlanConfig) (rp : ReservedPlacement) (B : BatchInputs)
    (copSlots : Nat) (copBlocks : List HiddenRun.Block)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E) : Prop :=
  (∀ t ∈ copClaimTerms, t.1 < copSlots) ∧
  (∀ q ∈ qsCop, ∀ t ∈ q.terms, t.1 < copSlots) ∧
  (∀ stmt w0 w1 cop0,
    validWitness stmt w0 → validWitness stmt w1 →
    let cop1 := HiddenRun.rebankAll (copRunsOf copBlocks prodChallenge clearOf w0 w1) cop0
    let Δ_cop := fun s => add (cop0 s) (cop1 s)
    bankDot Δ_cop copClaimTerms =
      stateAt B (OpeningMask.add
        (placeWitnessData u.rowBits rp.pieces (witnessWords w0))
        (placeWitnessData u.rowBits rp.pieces (witnessWords w1))) 0 ∧
    ∀ q ∈ qsCop, bankDot Δ_cop q.terms = zero)

/-! ## 4. Finite-Tape Codec (`ShippedFinTapeAt`) & Finite-Tape `pRHL` `TV = 0` -/

/-- The legacy unbounded `ShippedTapeCodec` in `UniformShippedBridge` has no inhabitants because
`ShippedZku1Tape.copBank : Nat → BinExt320` is unbounded (Cantor diagonalization). -/
theorem isEmpty_shippedTapeCodec (rows J s tapeSize : Nat) :
    ShippedTapeCodec rows J s tapeSize → False := by
  exact fun c => UniformMachineSpend.unbounded_tape_has_no_finite_codec .five rows J s tapeSize ⟨c⟩

/-- Constructive finite bijection between `α` and `Fin n` (with explicit inverse maps). -/
structure FinEquiv (α : Type) (n : Nat) where
  toFun : α → Fin n
  invFun : Fin n → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ i, toFun (invFun i) = i

def finEquivProd {α β : Type} {n m : Nat} (e₁ : FinEquiv α n) (e₂ : FinEquiv β m) :
    FinEquiv (α × β) (n * m) where
  toFun p := finProdJoin (e₁.toFun p.1) (e₂.toFun p.2)
  invFun k := let q := finProdSplit k; (e₁.invFun q.1, e₂.invFun q.2)
  left_inv p := by simp [e₁.left_inv, e₂.left_inv]
  right_inv k := by simp [e₁.right_inv, e₂.right_inv]

def finEquivGF64 : FinEquiv GF2_64 (2 ^ 64) where
  toFun a := ⟨a.val, a.isLt⟩
  invFun i := ⟨i.val, i.isLt⟩
  left_inv a := by cases a; rfl
  right_inv i := by cases i; rfl

/-- Constructive bijection `(Fin d → α) ≃ Fin (n ^ d)` for any `FinEquiv α n`. -/
def finEquivFun {α : Type} {n : Nat} (e : FinEquiv α n) :
    ∀ d : Nat, FinEquiv (Fin d → α) (n ^ d)
  | 0 =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ i => nomatch i
      left_inv := fun f => funext fun i => nomatch i
      right_inv := fun i => Fin.ext (by change 0 = i.val; have := i.isLt; simp only [Nat.pow_zero] at this; omega) }
  | d + 1 =>
    let ih := finEquivFun e d
    { toFun := fun f =>
        Fin.cast (Nat.pow_succ n d).symm
          (finProdJoin (ih.toFun (fun i => f i.castSucc)) (e.toFun (f (Fin.last d))))
      invFun := fun k =>
        let p := finProdSplit (Fin.cast (Nat.pow_succ n d) k)
        let head := ih.invFun p.1
        let tail := e.invFun p.2
        fun i => if h : i.val < d then head ⟨i.val, h⟩ else tail
      left_inv := fun f => by
        funext i
        rw [Fin.cast_cast, Fin.cast_refl, id_eq, finProdSplit_join, ih.left_inv, e.left_inv]
        by_cases h : i.val < d
        · rw [dite_eq_left h]; congr 1
        · rw [dite_eq_right h]; congr 1; apply Fin.ext; dsimp [Fin.last]; omega
      right_inv := fun k => by
        dsimp only
        have hhead : (fun i : Fin d =>
            if h : i.castSucc.val < d then
              ih.invFun (finProdSplit (Fin.cast (Nat.pow_succ n d) k)).1 ⟨i.castSucc.val, h⟩
            else e.invFun (finProdSplit (Fin.cast (Nat.pow_succ n d) k)).2) =
            ih.invFun (finProdSplit (Fin.cast (Nat.pow_succ n d) k)).1 := by
          funext i
          have hilt : i.castSucc.val < d := i.isLt
          rw [dite_eq_left hilt]
          rfl
        have hlast : ¬ (Fin.last d).val < d := by dsimp [Fin.last]; omega
        rw [hhead, dite_eq_right hlast, ih.right_inv, e.right_inv, finProdJoin_split]
        exact Fin.ext rfl }

/-- Constructive bijection `F.E ≃ Fin ((2 ^ 64) ^ F.words)` for any `ChallengeField F`
(covering both `bin320 = GF(2^320)` and `bin192 = GF(2^192)`). -/
def finEquivChallengeField (F : ChallengeField) : FinEquiv F.E ((2 ^ 64) ^ F.words) :=
  let eVec := finEquivFun finEquivGF64 F.words
  { toFun := fun x => eVec.toFun fun l => coeff x.val l.val
    invFun := fun k => ⟨List.ofFn (eVec.invFun k), by rw [List.length_ofFn]; rfl⟩
    left_inv := fun x => by
      change (⟨List.ofFn (eVec.invFun (eVec.toFun fun l => coeff x.val l.val)), _⟩ : F.E) = x
      rw [eVec.left_inv]
      apply K.ext
      apply List.ext_getElem (by rw [List.length_ofFn]; exact x.2.symm)
      intro i h1 h2
      rw [List.getElem_ofFn, GF64.coeff_eq_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2, Option.getD_some]
    right_inv := fun k => by
      change eVec.toFun (fun l : Fin F.words => coeff (List.ofFn (eVec.invFun k)) l.val) = k
      have hfn : (fun l : Fin F.words => coeff (List.ofFn (eVec.invFun k)) l.val) = eVec.invFun k := by
        funext l
        rw [GF64.coeff_eq_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact l.isLt),
          Option.getD_some, List.getElem_ofFn]
      rw [hfn, eVec.right_inv] }

/-- Exact finite masking tape of a `ZKU1` hiding slab proof over any `ChallengeField F`
(`bin320` or `bin192`): `copSlots` coprocessor mask slots, `2 * bitVars` batch mask slots,
`J` uniform rows of `2 ^ rb` words, and `rows - J` pad blocks of `2 ^ s` words. -/
structure ShippedFinTapeAt (F : ChallengeField) (copSlots bitVars rows J rb s : Nat) where
  copBank : Fin copSlots → F.E
  batchBank : Fin (2 * bitVars) → F.E
  uRows : Fin J → Fin (2 ^ rb) → GF2_64
  padRand : Fin (rows - J) → Fin (2 ^ s) → GF2_64

theorem ShippedFinTapeAt.ext {F : ChallengeField} {copSlots bitVars rows J rb s : Nat}
    {t₁ t₂ : ShippedFinTapeAt F copSlots bitVars rows J rb s}
    (h1 : t₁.copBank = t₂.copBank) (h2 : t₁.batchBank = t₂.batchBank)
    (h3 : t₁.uRows = t₂.uRows) (h4 : t₁.padRand = t₂.padRand) : t₁ = t₂ := by
  cases t₁; cases t₂; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

/-- Exact cardinality of `ShippedFinTapeAt F copSlots bitVars rows J rb s`. -/
def finTapeSizeAt (F : ChallengeField) (copSlots bitVars rows J rb s : Nat) : Nat :=
  ((2 ^ 64) ^ F.words) ^ copSlots *
    (((2 ^ 64) ^ F.words) ^ (2 * bitVars) *
      (((2 ^ 64) ^ (2 ^ rb)) ^ J * ((2 ^ 64) ^ (2 ^ s)) ^ (rows - J)))

/-- Constructive finite codec for `ShippedFinTapeAt` at EVERY `ChallengeField F` (`bin320`, `bin192`). -/
def shippedFinCodecAt (F : ChallengeField) (copSlots bitVars rows J rb s : Nat) :
    FinEquiv (ShippedFinTapeAt F copSlots bitVars rows J rb s)
      (finTapeSizeAt F copSlots bitVars rows J rb s) :=
  let eC := finEquivFun (finEquivChallengeField F) copSlots
  let eB := finEquivFun (finEquivChallengeField F) (2 * bitVars)
  let eU := finEquivFun (finEquivFun finEquivGF64 (2 ^ rb)) J
  let eP := finEquivFun (finEquivFun finEquivGF64 (2 ^ s)) (rows - J)
  let eAll := finEquivProd eC (finEquivProd eB (finEquivProd eU eP))
  { toFun := fun t => eAll.toFun (t.copBank, (t.batchBank, (t.uRows, t.padRand)))
    invFun := fun k =>
      let p := eAll.invFun k
      ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
    left_inv := fun t => by
      dsimp only
      have h := eAll.left_inv (t.copBank, (t.batchBank, (t.uRows, t.padRand)))
      exact ShippedFinTapeAt.ext
        (congrArg Prod.fst h)
        (congrArg (fun q => q.2.1) h)
        (congrArg (fun q => q.2.2.1) h)
        (congrArg (fun q => q.2.2.2) h)
    right_inv := fun k => by
      dsimp only
      exact eAll.right_inv k }

attribute [irreducible] finTapeSizeAt

/-- Finite `GF(2^320)` masking tape specialization. -/
abbrev ShippedFinTape (copSlots bitVars rows J rb s : Nat) :=
  ShippedFinTapeAt bin320 copSlots bitVars rows J rb s

/-- Embed a finite tape into `ShippedZku1Tape` by zero-extending outside the finite bounds. -/
def embedFinTapeAt (tier : ExtWidth) {copSlots bitVars rows J rb s : Nat}
    (t : ShippedFinTapeAt tier.field copSlots bitVars rows J rb s) :
    UniformShippedBridge.AtWidth.ShippedZku1Tape tier rows J s where
  copBank i := if h : i < copSlots then t.copBank ⟨i, h⟩ else zero
  batchBank i := if h : i < 2 * bitVars then t.batchBank ⟨i, h⟩ else zero
  pcsTape :=
    { uRows := fun k =>
        if h1 : rows - J ≤ k.1 ∧ k.1 < rows then
          if h2 : k.2 < 2 ^ rb then t.uRows ⟨k.1 - (rows - J), by omega⟩ ⟨k.2, h2⟩ else 0
        else 0
      padRand := fun k =>
        if h1 : k.1 < rows - J then
          if h2 : k.2 < 2 ^ s then t.padRand ⟨k.1, h1⟩ ⟨k.2, h2⟩ else 0
        else 0
      uRows_supp := fun k hk => by
        have hnot : ¬ (rows - J ≤ k.1 ∧ k.1 < rows) := by simpa [uniRow] using hk
        exact dite_eq_right hnot
      padRand_supp := fun k hk => by
        simp only [dataRowPad, decide_eq_false_iff_not, not_and] at hk
        by_cases h1 : k.1 < rows - J
        · simp [h1, hk h1]
        · simp [h1] }

abbrev embedFinTape {copSlots bitVars rows J rb s : Nat}
    (t : ShippedFinTape copSlots bitVars rows J rb s) : ShippedZku1Tape rows J s :=
  embedFinTapeAt .five t

/-- Finite uniform prover distribution over `Fin (finTapeSizeAt tier.field ...)`. -/
noncomputable def finProverDist {tier : ExtWidth} {KW Shape PubIo Witness Coins LaterOut : Type}
    (ctx : UniformShippedBridge.AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (copSlots : Nat) (coins : Coins) (w wRef : Witness) :
    Dist (finTapeSizeAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
      (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan))
      (Option (UniformShippedBridge.AtWidth.ShippedZku1View tier ctx.B.plan.bitVars (f0 ctx.B.plan) LaterOut)) :=
  fun i =>
    ctx.proverOut coins w wRef
      (embedFinTapeAt tier ((shippedFinCodecAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
        (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan)).invFun i))

/-! ### Finite-Tape Bijection & `pRHL` `TV = 0` -/

private theorem batchEvalGo_congr {tier : ExtWidth} (b1 b2 : Nat → tier.E) :
    ∀ (j : Nat) (cur : tier.E) (rs : List tier.E),
      (∀ k, 2 * j ≤ k → k < 2 * (j + rs.length) → b1 k = b2 k) →
      UniformShippedBridge.AtWidth.batchEvalGo b1 j cur rs = UniformShippedBridge.AtWidth.batchEvalGo b2 j cur rs
  | _, _, [], _ => rfl
  | j, cur, r :: rs, h => by
    simp only [Dsig.Crypto.UniformShippedBridge.AtWidth.batchEvalGo]
    rw [h (2 * j) (Nat.le_refl _) (by dsimp only [List.length_cons]; omega),
        h (2 * j + 1) (by omega) (by dsimp only [List.length_cons]; omega)]
    exact batchEvalGo_congr b1 b2 (j + 1) _ rs (fun k h1 h2 => h k (by omega) (by dsimp only [List.length_cons]; omega))

private theorem flat_congr_rowBits (rb : Nat) {t1 t2 : Table}
    (h : ∀ u y, y < 2 ^ rb → t1 (u, y) = t2 (u, y)) :
    flat rb t1 = flat rb t2 := by
  funext idx
  exact h (idx / 2 ^ rb) (idx % 2 ^ rb) (Nat.mod_lt _ (Nat.two_pow_pos rb))

private theorem ext320_add_self (a : BinExt320) : add a a = zero :=
  bin320.add_self a

private theorem gf64_add_cancel' (a d : GF2_64) : (a + d) + d = a := by
  have h2 := gf2_64_two_eq_zero; grind

/-- Discard unused batch slots before calling the bank placement function.
The first 2 * bitVars entries decide the batch evaluation, so the same
W-zero proof applies. No prefix assumption on the caller's placement is needed. -/
private def clipBatch (tier : ExtWidth) (n : Nat) (b : Nat → tier.E) (i : Nat) : tier.E :=
  if i < 2 * n then b i else zero

private def boundedBank {tier : ExtWidth} {KW Shape PubIo Witness Coins LaterOut : Type}
    (ctx : UniformShippedBridge.AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut) :
    UniformShippedBridge.AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut :=
  let cut := clipBatch tier ctx.B.plan.bitVars
  { ctx with
    placeBank := fun c b => ctx.placeBank c (cut b)
    placeBank_add := fun c d a b => by
      have hc : cut (fun i => add (a i) (b i)) = fun i => add (cut a i) (cut b i) := by
        funext i
        by_cases hi : i < 2 * ctx.B.plan.bitVars <;> simp [cut, clipBatch, hi, add_zero]
      rw [hc, ctx.placeBank_add]
    placeBank_off_unif := fun c b => ctx.placeBank_off_unif c (cut b)
    placeBank_only_bank := fun c b => ctx.placeBank_only_bank c (cut b)
    W_zero_of_batchEval_zero := fun stmt w0 w1 cop0 bat h0 h1 hb => by
      apply ctx.W_zero_of_batchEval_zero stmt w0 w1 cop0 (cut bat) h0 h1
      rw [batchEvalGo_congr (tier := tier) (cut bat) bat 0 _ ctx.B.point.toList
        (fun k _ hk => by simp only [Vector.length_toList, Nat.zero_add] at hk; exact ite_eq_left hk)]
      exact hb }

/-- Agreement on the actual tape coordinates suffices, even though a uniform row
in the original context is a function on all natural numbers. -/
private theorem output_bounded {tier : ExtWidth} {KW Shape PubIo Witness Coins LaterOut : Type}
    (ctx : UniformShippedBridge.AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (coins : Coins) (w wRef : Witness)
    (t t' : UniformShippedBridge.AtWidth.ShippedZku1Tape tier
      (rows ctx.B.plan) (2 ^ ctx.jBits) (width ctx.B.plan))
    (hc : t.copBank = t'.copBank)
    (hb : t.batchBank = clipBatch tier ctx.B.plan.bitVars t'.batchBank)
    (hu : ∀ u y, y < 2 ^ rowBits ctx.B.plan → t.pcsTape.uRows (u, y) = t'.pcsTape.uRows (u, y))
    (hp : t.pcsTape.padRand = t'.pcsTape.padRand) :
    ctx.proverOut coins w wRef t = (boundedBank ctx).proverOut coins w wRef t' := by
  let p := ctx.B.plan
  let rb := rowBits p
  let f := f0 p
  let x := ctx.table w t
  let y := (boundedBank ctx).table w t'
  have hxy : ∀ u v, v < 2 ^ rb → x (u, v) = y (u, v) := by
    intro u v hv
    dsimp only [x, y, UniformShippedBridge.AtWidth.ShippedZku1Context.table, boundedBank, MaskTape.assemble]
    rw [hc, hb, hu u v hv, hp]
  have hflat := flat_congr_rowBits rb hxy
  have hcw : codeWord f rb x = codeWord f rb y := by funext i; unfold codeWord; rw [hflat]
  have hbits : tableBitsAt tier p x = tableBitsAt tier p y := by
    funext i
    unfold tableBitsAt
    change Twist.bitVal ((flat rb x (i / 64)).val.testBit (i % 64)) =
           Twist.bitVal ((flat rb y (i / 64)).val.testBit (i % 64))
    rw [hflat]
  have hst : stage (gamma p) (normKappa (gamma p)) rb (rows p) ctx.c0 ctx.c1 x =
      stage (gamma p) (normKappa (gamma p)) rb (rows p) ctx.c0 ctx.c1 y := by
    funext q
    simp only [stage, OpeningShipped.rowRead]
    refine psum_congr _ _ _ fun u _ => ?_
    rw [mlRead_congr _ rb _ _ (hxy u)]
  have hv : ctx.view coins w wRef t = (boundedBank ctx).view coins w wRef t' := by
    unfold UniformShippedBridge.AtWidth.ShippedZku1Context.view
    dsimp only
    congr 1
    · rw [hc] <;> rfl
    · funext i
      change sent ctx.B x t.batchBank i.val = sent ctx.B y t'.batchBank i.val
      unfold sent clear
      rw [hbits, hb, clipBatch, ite_eq_left i.isLt]
    · exact congrArg (fun z => Twist.mle z ctx.B.point.toList) hbits
    · funext u
      change UniformShippedBridge.AtWidth.shippedLaneEval f rb ctx.B.point.toList x u.val =
        UniformShippedBridge.AtWidth.shippedLaneEval f rb ctx.B.point.toList y u.val
      unfold UniformShippedBridge.AtWidth.shippedLaneEval
      rw [hcw]
    · funext i
      change UniformShippedBridge.AtWidth.shippedRounds f rb ctx.roundW x i =
        UniformShippedBridge.AtWidth.shippedRounds f rb ctx.roundW y i
      unfold UniformShippedBridge.AtWidth.shippedRounds
      rw [hcw]
    · funext k
      change codeFib gf64StdBasis f rb ctx.opened (p.bitVars - 6 + p.logInvRate) ctx.idx x k =
        codeFib gf64StdBasis f rb ctx.opened (p.bitVars - 6 + p.logInvRate) ctx.idx y k
      unfold codeFib
      rw [hflat]
    · exact congrArg (fun st => ctx.laterStages st coins) hst
  unfold UniformShippedBridge.AtWidth.ShippedZku1Context.proverOut
  rw [hv] <;> rfl

set_option maxHeartbeats 600000 in
/-- **Finite-Tape Two-Witness Bijection (`shipped_zku1_fin_two_witness_bijection`):**
Directly on the finite masking tape `ShippedFinTapeAt` (requiring only `HiddenRun.Inside copSlots`),
constructs a two-sided inverse bijection `(φ₀₁, φ₁₀)` preserving `ctx.proverOut coins ... (embedFinTapeAt tier t)`
identically for both accepting and retrying coin draws. -/
theorem shipped_zku1_fin_two_witness_bijection
    {tier : ExtWidth} {KW Shape PubIo Witness Coins LaterOut : Type}
    (ctx : UniformShippedBridge.AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (copSlots : Nat)
    (hRunsIn : ∀ stmt w0 w1, ctx.validWitness stmt w0 → ctx.validWitness stmt w1 →
      HiddenRun.Inside copSlots (ctx.runsOf w0 w1))
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1) :
    ∃ (φ₀₁ φ₁₀ : ShippedFinTapeAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
                   (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan) →
                 ShippedFinTapeAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
                   (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan)),
      (∀ t, φ₁₀ (φ₀₁ t) = t) ∧
      (∀ t, φ₀₁ (φ₁₀ t) = t) ∧
      Function.Injective φ₀₁ ∧
      Function.Surjective φ₀₁ ∧
      (∀ t, ctx.proverOut coins w0 w1 (embedFinTapeAt tier t) =
            ctx.proverOut coins w1 w0 (embedFinTapeAt tier (φ₀₁ t))) := by
  classical
  by_cases hNeg : ¬ ctx.runtimeChecksOk
  · refine ⟨id, id, fun _ => rfl, fun _ => rfl, Function.injective_id, Function.surjective_id, fun t => ?_⟩
    unfold Dsig.Crypto.UniformShippedBridge.AtWidth.ShippedZku1Context.proverOut
    simp [hNeg]
  have hOk := Classical.not_not.mp hNeg
  let p := ctx.B.plan
  let rb := rowBits p
  let s := width p
  let J := 2 ^ ctx.jBits
  obtain ⟨forward, _, _, _, _, _, hout, htri⟩ :=
    (boundedBank ctx).shipped_zku1_triangular_bijection stmt coins w0 w1 hw0 hw1
  obtain ⟨solvePair, hforward, _⟩ := htri hOk
  -- Construct exact finite two-sided inverse pair `(φ₀₁, φ₁₀)` on `ShippedFinTape`
  let φ₀₁ (t : ShippedFinTapeAt tier.field copSlots p.bitVars (rows p) J rb s) :
      ShippedFinTapeAt tier.field copSlots p.bitVars (rows p) J rb s :=
    let cop0 := (embedFinTapeAt tier t).copBank
    let cop1 := HiddenRun.rebankAll (ctx.runsOf w0 w1) cop0
    let Δ_cop := fun i => add (cop0 i) (cop1 i)
    { copBank := fun i => cop1 i.val
      batchBank := fun i => add (t.batchBank i) ((solvePair Δ_cop).1 i.val)
      uRows := fun v y => t.uRows v y + (solvePair Δ_cop).2 (rows p - J + v.val, y.val)
      padRand := fun u y => t.padRand u y + (solvePair Δ_cop).2 (u.val, y.val) }
  let φ₁₀ (t : ShippedFinTapeAt tier.field copSlots p.bitVars (rows p) J rb s) :
      ShippedFinTapeAt tier.field copSlots p.bitVars (rows p) J rb s :=
    let cop1 := (embedFinTapeAt tier t).copBank
    let cop0 := HiddenRun.rebankAll (ctx.runsOf w1 w0) cop1
    let Δ_cop := fun i => add (cop0 i) (cop1 i)
    { copBank := fun i => cop0 i.val
      batchBank := fun i => add (t.batchBank i) ((solvePair Δ_cop).1 i.val)
      uRows := fun v y => t.uRows v y + (solvePair Δ_cop).2 (rows p - J + v.val, y.val)
      padRand := fun u y => t.padRand u y + (solvePair Δ_cop).2 (u.val, y.val) }
  have hchar2 : add (one : tier.E) one = zero := tier.field.add_self one
  have hap01 : HiddenRun.Apart (ctx.runsOf w0 w1) := ctx.runs_apart stmt w0 w1 hw0 hw1
  have hap10 : HiddenRun.Apart (ctx.runsOf w1 w0) := ctx.runs_apart stmt w1 w0 hw1 hw0
  have hin01 : HiddenRun.Inside copSlots (ctx.runsOf w0 w1) := hRunsIn stmt w0 w1 hw0 hw1
  have hin10 : HiddenRun.Inside copSlots (ctx.runsOf w1 w0) := hRunsIn stmt w1 w0 hw1 hw0
  have hembed_cop01 (t : ShippedFinTapeAt tier.field copSlots p.bitVars (rows p) J rb s) :
      (embedFinTapeAt tier (φ₀₁ t)).copBank = HiddenRun.rebankAll (ctx.runsOf w0 w1) (embedFinTapeAt tier t).copBank := by
    funext i
    by_cases hi : i < copSlots
    · simp [embedFinTapeAt, φ₀₁, hi]
    · simp only [embedFinTapeAt, hi, ↓reduceDIte]
      rw [HiddenRun.rebankAll_out _ _ i (fun r hr => Or.inr (by have := hin01 r hr; omega))]
      simp [hi]
  have hembed_cop10 (t : ShippedFinTapeAt tier.field copSlots p.bitVars (rows p) J rb s) :
      (embedFinTapeAt tier (φ₁₀ t)).copBank = HiddenRun.rebankAll (ctx.runsOf w1 w0) (embedFinTapeAt tier t).copBank := by
    funext i
    by_cases hi : i < copSlots
    · simp [embedFinTapeAt, φ₁₀, hi]
    · simp only [embedFinTapeAt, hi, ↓reduceDIte]
      rw [HiddenRun.rebankAll_out _ _ i (fun r hr => Or.inr (by have := hin10 r hr; omega))]
      simp [hi]
  have hextCancel : ∀ a d : tier.E, add (add a d) d = a := fun a d => by
    rw [add_assoc, tier.field.add_self, add_zero]
  have h10_01 : ∀ t, φ₁₀ (φ₀₁ t) = t := by
    intro t
    have hcop : HiddenRun.rebankAll (ctx.runsOf w1 w0) (embedFinTapeAt tier (φ₀₁ t)).copBank = (embedFinTapeAt tier t).copBank := by
      rw [hembed_cop01]; funext i; rw [← ctx.runs_swap w0 w1]
      exact HiddenRun.rebankAll_rebankAll hchar2 (ctx.runsOf w0 w1) hap01 _ i
    have hΔeq : (fun i => add (HiddenRun.rebankAll (ctx.runsOf w1 w0) (embedFinTapeAt tier (φ₀₁ t)).copBank i)
        ((embedFinTapeAt tier (φ₀₁ t)).copBank i)) =
        fun i => add ((embedFinTapeAt tier t).copBank i) (HiddenRun.rebankAll (ctx.runsOf w0 w1) (embedFinTapeAt tier t).copBank i) := by
      rw [hcop, hembed_cop01]
    apply ShippedFinTapeAt.ext
    · funext i; dsimp only [φ₁₀]; rw [hcop]; simp [embedFinTapeAt, i.isLt]
    · funext i; dsimp only [φ₁₀]; rw [hΔeq]; dsimp only [φ₀₁]; exact hextCancel _ _
    · funext v y; dsimp only [φ₁₀]; rw [hΔeq]; dsimp only [φ₀₁]; exact gf64_add_cancel' _ _
    · funext u y; dsimp only [φ₁₀]; rw [hΔeq]; dsimp only [φ₀₁]; exact gf64_add_cancel' _ _
  have h01_10 : ∀ t, φ₀₁ (φ₁₀ t) = t := by
    intro t
    have hcop : HiddenRun.rebankAll (ctx.runsOf w0 w1) (embedFinTapeAt tier (φ₁₀ t)).copBank = (embedFinTapeAt tier t).copBank := by
      rw [hembed_cop10]; funext i; rw [← ctx.runs_swap w1 w0]
      exact HiddenRun.rebankAll_rebankAll hchar2 (ctx.runsOf w1 w0) hap10 _ i
    have hΔeq : (fun i => add ((embedFinTapeAt tier (φ₁₀ t)).copBank i)
        (HiddenRun.rebankAll (ctx.runsOf w0 w1) (embedFinTapeAt tier (φ₁₀ t)).copBank i)) =
        fun i => add (HiddenRun.rebankAll (ctx.runsOf w1 w0) (embedFinTapeAt tier t).copBank i) ((embedFinTapeAt tier t).copBank i) := by
      rw [hcop, hembed_cop10]
    apply ShippedFinTapeAt.ext
    · funext i; dsimp only [φ₀₁]; rw [hcop]; simp [embedFinTapeAt, i.isLt]
    · funext i; dsimp only [φ₀₁]; rw [hΔeq]; dsimp only [φ₁₀]; exact hextCancel _ _
    · funext v y; dsimp only [φ₀₁]; rw [hΔeq]; dsimp only [φ₁₀]; exact gf64_add_cancel' _ _
    · funext u y; dsimp only [φ₀₁]; rw [hΔeq]; dsimp only [φ₁₀]; exact gf64_add_cancel' _ _
  have hinj : Function.Injective φ₀₁ := fun a b h => by
    have := congrArg φ₁₀ h; rwa [h10_01, h10_01] at this
  have hsurj : Function.Surjective φ₀₁ := fun y => ⟨φ₁₀ y, h01_10 y⟩
  refine ⟨φ₀₁, φ₁₀, h10_01, h01_10, hinj, hsurj, fun t => ?_⟩
  let e := embedFinTapeAt tier t
  let e' := embedFinTapeAt tier (φ₀₁ t)
  have ht : ctx.proverOut coins w0 w1 e = (boundedBank ctx).proverOut coins w0 w1 e := by
    apply output_bounded ctx coins w0 w1 e e rfl _ (fun _ _ _ => rfl) rfl
    funext i
    by_cases hi : i < 2 * ctx.B.plan.bitVars <;> simp [e, embedFinTapeAt, clipBatch, hi]
  change ctx.proverOut coins w0 w1 e = ctx.proverOut coins w1 w0 e'
  refine ht.trans ((hout e).trans ?_)
  symm
  obtain ⟨hf, hb, hm⟩ := hforward e
  change (forward e).copBank = HiddenRun.rebankAll (ctx.runsOf w0 w1) e.copBank at hf
  rw [hf] at hb hm
  apply output_bounded ctx coins w1 w0 e' (forward e)
  · exact (hembed_cop01 t).trans hf.symm
  · funext i
    rw [hb]
    by_cases hi : i < 2 * p.bitVars
    · change i < 2 * ctx.B.plan.bitVars at hi
      simp [e', e, φ₀₁, embedFinTapeAt, clipBatch, p, hi]
    · change ¬ i < 2 * ctx.B.plan.bitVars at hi
      simp [e', embedFinTapeAt, clipBatch, p, hi]
  · intro u y hy
    rw [hm]
    dsimp only [boundedBank, e', e, φ₀₁, embedFinTapeAt, MaskTape.shift, uniRow, rb, J, p] at hy ⊢
    by_cases hu : rows ctx.B.plan - 2 ^ ctx.jBits ≤ u ∧ u < rows ctx.B.plan
    · simp [hu, hy, Nat.add_sub_of_le hu.1]
    · have houtside : ¬ (rows ctx.B.plan ≤ u + 2 ^ ctx.jBits ∧ u < rows ctx.B.plan) := by omega
      simp [houtside]
  · funext k
    rcases k with ⟨u, y⟩
    rw [hm]
    by_cases hu : u < rows ctx.B.plan - 2 ^ ctx.jBits <;> by_cases hy : y < 2 ^ width ctx.B.plan <;>
      simp [boundedBank, e', e, φ₀₁, embedFinTapeAt, MaskTape.shift, dataRowPad, J, p, s, hu, hy]

/-- The finite pairing establishes exact `PrhlTriple`, `PrhlCoupling`, and `natAbsDiff = 0` over the constructive finite
uniform masking tape `Fin (finTapeSizeAt tier.field ...)` for any `ShippedZku1Context` whose
coprocessor blocks lie inside `copSlots`. -/
theorem shipped_zku1_fin_prhl_zero_dist
    {tier : ExtWidth} {KW Shape PubIo Witness Coins LaterOut : Type}
    (ctx : UniformShippedBridge.AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (copSlots : Nat)
    (hRunsIn : ∀ stmt w0 w1, ctx.validWitness stmt w0 → ctx.validWitness stmt w1 →
      HiddenRun.Inside copSlots (ctx.runsOf w0 w1))
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1) :
    let N := finTapeSizeAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
               (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan)
    PrhlTriple N
      (finProverDist ctx copSlots coins w0 w1)
      (finProverDist ctx copSlots coins w1 w0) Eq 0 ∧
    PrhlCoupling N N
      (finProverDist ctx copSlots coins w0 w1)
      (finProverDist ctx copSlots coins w1 w0) Eq 0 ∧
    ∀ D : Option (UniformShippedBridge.AtWidth.ShippedZku1View tier ctx.B.plan.bitVars (f0 ctx.B.plan) LaterOut) → Bool,
      natAbsDiff
        ((finProverDist ctx copSlots coins w0 w1).mass D)
        ((finProverDist ctx copSlots coins w1 w0).mass D) = 0 := by
  intro N
  let codec := shippedFinCodecAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
    (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan)
  obtain ⟨φ₀₁, φ₁₀, h10_01, _, _, _, hOutEq⟩ :=
    shipped_zku1_fin_two_witness_bijection ctx copSlots hRunsIn stmt coins w0 w1 hw0 hw1
  let π : Fin N → Fin N := fun i => codec.toFun (φ₀₁ (codec.invFun i))
  let πInv : Fin N → Fin N := fun i => codec.toFun (φ₁₀ (codec.invFun i))
  have hπ_inj : Function.Injective π := fun a b h => by
    have := congrArg πInv h
    dsimp only [π, πInv] at this
    rw [codec.left_inv, h10_01, codec.right_inv,
        codec.left_inv, h10_01, codec.right_inv] at this
    exact this
  have hEq : ∀ i : Fin N,
      finProverDist ctx copSlots coins w0 w1 i = finProverDist ctx copSlots coins w1 w0 (π i) := by
    intro i
    dsimp only [finProverDist, π]
    rw [codec.left_inv]
    exact hOutEq (codec.invFun i)
  refine ⟨prhl_bijection_zero_loss N _ _ Eq π hπ_inj hEq,
          prhl_bijection_coupling_zero_loss N _ _ Eq π hπ_inj hEq, fun D => ?_⟩
  rw [prhl_bijection_eq_mass N _ _ π hπ_inj hEq D, natAbsDiff_self]

/-- In the concrete builders, the reference witness is only used to describe the
map between masks. The observable distribution is a function of one witness. -/
theorem finProverDist_reference_independent {tier : ExtWidth} {KW Shape PubIo Witness Coins LaterOut : Type}
    (ctx : UniformShippedBridge.AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (blocks : List HiddenRun.Block) (prodChallenge : Nat → tier.E)
    (clearOf : Witness → Nat → HiddenRun.Clear tier.E)
    (hr : ctx.runsOf = copRunsOf blocks prodChallenge clearOf)
    (copSlots : Nat) (coins : Coins) (w a b : Witness) :
    finProverDist ctx copSlots coins w a = finProverDist ctx copSlots coins w b := by
  funext i
  unfold finProverDist UniformShippedBridge.AtWidth.ShippedZku1Context.proverOut
  split
  · unfold UniformShippedBridge.AtWidth.ShippedZku1Context.view
    rw [hr]
    simp only [HiddenRun.views, copRunsOf, List.map_map, Function.comp_def]
  · rfl

theorem fin_prhl_of_copRunsOf
    {tier : ExtWidth} {KW Shape PubIo Witness Coins LaterOut : Type}
    (ctx : UniformShippedBridge.AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (blocks : List HiddenRun.Block) (prodChallenge : Nat → tier.E)
    (clearOf : Witness → Nat → HiddenRun.Clear tier.E)
    (hr : ctx.runsOf = copRunsOf blocks prodChallenge clearOf)
    (copSlots : Nat)
    (hRunsIn : ∀ stmt w0 w1, ctx.validWitness stmt w0 → ctx.validWitness stmt w1 →
      HiddenRun.Inside copSlots (ctx.runsOf w0 w1))
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1) :
    let N := finTapeSizeAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
               (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan)
    PrhlTriple N
      (finProverDist ctx copSlots coins w0 w0)
      (finProverDist ctx copSlots coins w1 w1) Eq 0 ∧
    PrhlCoupling N N
      (finProverDist ctx copSlots coins w0 w0)
      (finProverDist ctx copSlots coins w1 w1) Eq 0 ∧
    ∀ D : Option (UniformShippedBridge.AtWidth.ShippedZku1View tier ctx.B.plan.bitVars (f0 ctx.B.plan) LaterOut) → Bool,
      natAbsDiff
        ((finProverDist ctx copSlots coins w0 w0).mass D)
        ((finProverDist ctx copSlots coins w1 w1).mass D) = 0 := by
  have h := shipped_zku1_fin_prhl_zero_dist ctx copSlots hRunsIn stmt coins w0 w1 hw0 hw1
  rw [finProverDist_reference_independent ctx blocks prodChallenge clearOf hr copSlots coins w0 w1 w0,
      finProverDist_reference_independent ctx blocks prodChallenge clearOf hr copSlots coins w1 w0 w1] at h
  exact h

/-- **Non-degeneracy under accepting coins (`shipped_zku1_fin_proverOut_nondegenerate_of_checks`):**
On every coin draw satisfying `ctx.runtimeChecksOk` (with `0 < bitVars`), `proverOut` is neither
constantly `none` nor constant on `some`: toggling `batchBank 0` from `zero` to `one` produces two
distinct accepting views `some v₁ ≠ some v₂` (since `wDisjUnif` zeroes bank-row weights in `clear`). -/
theorem shipped_zku1_fin_proverOut_nondegenerate_of_checks
    {tier : ExtWidth} {KW Shape PubIo Witness Coins LaterOut : Type}
    (ctx : UniformShippedBridge.AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (copSlots : Nat) (hbv : 0 < ctx.B.plan.bitVars)
    (hOk : ctx.runtimeChecksOk) (coins : Coins) (w0 w1 : Witness) :
    ∃ (t₁ t₂ : ShippedFinTapeAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
                (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan))
      (v₁ v₂ : UniformShippedBridge.AtWidth.ShippedZku1View tier ctx.B.plan.bitVars (f0 ctx.B.plan) LaterOut),
      ctx.proverOut coins w0 w1 (embedFinTapeAt tier t₁) = some v₁ ∧
      ctx.proverOut coins w0 w1 (embedFinTapeAt tier t₂) = some v₂ ∧
      v₁ ≠ v₂ := by
  let t₁ : ShippedFinTapeAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
      (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan) :=
    ⟨fun _ => zero, fun _ => zero, fun _ _ => 0, fun _ _ => 0⟩
  let t₂ : ShippedFinTapeAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
      (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan) :=
    ⟨fun _ => zero, fun i => if i.val = 0 then one else zero, fun _ _ => 0, fun _ _ => 0⟩
  let v₁ := ctx.view coins w0 w1 (embedFinTapeAt tier t₁)
  let v₂ := ctx.view coins w0 w1 (embedFinTapeAt tier t₂)
  have hout₁ : ctx.proverOut coins w0 w1 (embedFinTapeAt tier t₁) = some v₁ := by
    unfold Dsig.Crypto.UniformShippedBridge.AtWidth.ShippedZku1Context.proverOut
    simp only [hOk, ↓reduceIte] <;> rfl
  have hout₂ : ctx.proverOut coins w0 w1 (embedFinTapeAt tier t₂) = some v₂ := by
    unfold Dsig.Crypto.UniformShippedBridge.AtWidth.ShippedZku1Context.proverOut
    simp only [hOk, ↓reduceIte] <;> rfl
  refine ⟨t₁, t₂, v₁, v₂, hout₁, hout₂, fun hv => ?_⟩
  have h0 : 0 < 2 * ctx.B.plan.bitVars := by omega
  have hsent := congrArg (fun v => v.batchRounds ⟨0, h0⟩) hv
  change sent ctx.B (ctx.table w0 (embedFinTapeAt tier t₁)) (embedFinTapeAt tier t₁).batchBank 0 =
         sent ctx.B (ctx.table w0 (embedFinTapeAt tier t₂)) (embedFinTapeAt tier t₂).batchBank 0 at hsent
  have hclearEq : clear ctx.B (ctx.table w0 (embedFinTapeAt tier t₁)) 0 =
      clear ctx.B (ctx.table w0 (embedFinTapeAt tier t₂)) 0 := by
    change Dsig.Piop.Twist.sumTo (fun j => mul (Dsig.Crypto.UniformZkWholeProofHvzk.Batch.weight ctx.B (2 * j))
             (tableBitsAt tier ctx.B.plan (ctx.table w0 (embedFinTapeAt tier t₁)) (2 * j))) (2 ^ (ctx.B.plan.bitVars - 1)) =
           Dsig.Piop.Twist.sumTo (fun j => mul (Dsig.Crypto.UniformZkWholeProofHvzk.Batch.weight ctx.B (2 * j))
             (tableBitsAt tier ctx.B.plan (ctx.table w0 (embedFinTapeAt tier t₂)) (2 * j))) (2 ^ (ctx.B.plan.bitVars - 1))
    refine Dsig.Piop.Twist.sumTo_congr _ fun j hj => ?_
    have h2j : 2 * j < 2 ^ ctx.B.plan.bitVars := by
      have hpow : 2 * 2 ^ (ctx.B.plan.bitVars - 1) = 2 ^ ctx.B.plan.bitVars := by
        rw [Nat.mul_comm, ← Nat.pow_succ, show (ctx.B.plan.bitVars - 1).succ = ctx.B.plan.bitVars by omega]
      omega
    let u := ((2 * j) / 64) / 2 ^ rowBits ctx.B.plan
    let y := ((2 * j) / 64) % 2 ^ rowBits ctx.B.plan
    by_cases hu : u < ctx.B_rows
    · rw [ctx.wDisjUnif (2 * j) h2j (Or.inl hu), zero_mul, zero_mul]
    · apply congrArg (mul _)
      unfold Dsig.Crypto.UniformZkWholeProofHvzk.Batch.tableBitsAt flat
      change Dsig.Piop.Twist.bitVal ((ctx.table w0 (embedFinTapeAt tier t₁) (u, y)).val.testBit ((2 * j) % 64)) =
             Dsig.Piop.Twist.bitVal ((ctx.table w0 (embedFinTapeAt tier t₂) (u, y)).val.testBit ((2 * j) % 64))
      have htbl : ctx.table w0 (embedFinTapeAt tier t₁) (u, y) = ctx.table w0 (embedFinTapeAt tier t₂) (u, y) := by
        unfold Dsig.Crypto.UniformShippedBridge.AtWidth.ShippedZku1Context.table MaskTape.assemble OpeningMask.add
        rw [ctx.placeBank_only_bank _ _ u y (by omega), ctx.placeBank_only_bank _ _ u y (by omega)]
        rfl
      rw [htbl]
  unfold sent at hsent
  rw [hclearEq] at hsent
  have hb1 : (embedFinTapeAt tier t₁).batchBank 0 = zero := by simp [embedFinTapeAt, t₁]
  have hb2 : (embedFinTapeAt tier t₂).batchBank 0 = one := by simp [embedFinTapeAt, t₂, h0]
  rw [hb1, hb2] at hsent
  have hadd := congrArg (add (clear ctx.B (ctx.table w0 (embedFinTapeAt tier t₂)) 0)) hsent
  rw [← add_assoc, ← add_assoc, tier.field.add_self, zero_add, zero_add] at hadd
  exact LawfulIntegralDomain.zero_ne_one hadd

/-- The emitted public check, fed the ranks of this context, accepts exactly
when two samples from the finite distribution can give different views.
This equivalence needs no assumption that a particular draw passes. -/
theorem accepts_iff_fin_nonconstant {tier : ExtWidth} {KW Shape PubIo Witness Coins LaterOut : Type}
    (ctx : UniformShippedBridge.AtWidth.ShippedZku1Context tier KW Shape PubIo Witness Coins LaterOut)
    (copSlots : Nat) (hbv : 0 < ctx.B.plan.bitVars) (coins : Coins) (w : Witness) :
    UniformCoinChecks.accepts (UniformCoinChecks.draw ctx) zero one = true ↔
      ∃ i j, finProverDist ctx copSlots coins w w i ≠ finProverDist ctx copSlots coins w w j := by
  rw [UniformCoinChecks.emitted_iff_runtimeChecksOk]
  constructor
  · intro ok
    obtain ⟨a, b, x, y, ha, hb, hne⟩ :=
      shipped_zku1_fin_proverOut_nondegenerate_of_checks ctx copSlots hbv ok coins w w
    let codec := shippedFinCodecAt tier.field copSlots ctx.B.plan.bitVars (rows ctx.B.plan)
      (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan)
    refine ⟨codec.toFun a, codec.toFun b, ?_⟩
    unfold finProverDist
    rw [codec.left_inv, codec.left_inv, ha, hb]
    exact fun h => hne (Option.some.inj h)
  · rintro ⟨i, j, h⟩
    by_cases ok : ctx.runtimeChecksOk
    · exact ok
    · exact False.elim (h (by simp [finProverDist, UniformShippedBridge.AtWidth.ShippedZku1Context.proverOut, ok]))

/-! ## 5. Wallet contexts for Pool5Spend and FlowAdmission -/

/-- Public fixed-coin bundle for a shipped `ZKU1` instance. -/
structure ShippedPublicCoins (bitVars f0 : Nat) where
  gammaB : E
  batchPt : Vector E bitVars
  claimPts : List (List E × E)
  lamFold : E
  η : E
  α : E
  rsFold : Vector (E × E) f0
  rawQueries : List Nat

/-- Generic builder assembling every Lean-proved field of `ShippedZku1Context` from a certified
`(u, rp, B_rows, copSlots, copBlocks)` layout, public coins, and `RustCoprocessorClaimsMatchData`. -/
noncomputable def mkShippedContext [Permutation] {Shape PubIo Witness : Type}
    (u : UniformPlanConfig) (rp : ReservedPlacement)
    (B_rows copSlots deg mults : Nat) (copBlocks : List HiddenRun.Block)
    (hJ16 : u.uniformRows = 16)
    (hPad : u.padBits = width u.row)
    (hok : BankPlacementOk u rp B_rows copSlots = true)
    (hblks : BlocksConsecutiveInside copSlots copBlocks = true)
    (hbit : u.row.bitVars = 6 + rowBits u.row + f0 u.row)
    (hD : u.row.bitVars - 6 + u.row.logInvRate < 64)
    (hf0 : 1 ≤ f0 u.row)
    (hj : 4 < f0 u.row)
    (hw : width u.row < rowBits u.row)
    (hB : B_rows ≤ rows u.row - 2 ^ 4)
    (hq : u.row.queries ≤ 2 ^ width u.row)
    (hfsn : f0 u.row + rowBits u.row ≤ u.row.bitVars - 6 + u.row.logInvRate)
    (hrate : 1 ≤ u.row.logInvRate)
    (hdeg : deg + mults ≤ 2 ^ rowBits u.row - u.row.queries)
    (htf : f0 u.row ≤ totalFolds u.row)
    (pub : ShippedPublicCoins u.row.bitVars (f0 u.row))
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData u rp ⟨u.row, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
      copSlots copBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf) :
    ShippedZku1Context (Fin 5) Shape PubIo Witness LaterStageCoins LaterStagesOut :=
  let B : BatchInputs := ⟨u.row, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
  let dBits := u.row.bitVars - 6 + u.row.logInvRate - f0 u.row
  let qs := distinctQueryList dBits u.row.queries pub.rawQueries
  have hopen : qs.length ≤ u.row.queries := (distinctQueryList_props dBits u.row.queries pub.rawQueries).1
  let idx := distinctQueriesOf dBits u.row.queries pub.rawQueries
  let X := fun i => affinePt (gamma u.row) dBits (idx i)
  let c0 := stage0C0 gf64StdBasis pub.rsFold.toList
  let c1 := stage0C1 gf64StdBasis pub.rsFold.toList
  let qBatch : SparseQuery :=
    ⟨(batchHidFinalGo copSlots ⟨zero, copClaimTerms⟩ pub.batchPt.toList).terms, zero⟩
  let qsAll := qsCop ++ [qBatch]
  let numMasks := copSlots + 2 * u.row.bitVars
  let wcTerms := foldedBankTerms u rp numMasks pub.lamFold qsAll
  let w0 := coeffWeight ((codePointList (rowBits u.row) (f0 u.row) pub.batchPt.toList).drop 6)
    (f0 u.row + rowBits u.row) pub.η pub.α wcTerms
  let w1 := foldWeightRounds (f0 u.row + rowBits u.row) w0 pub.rsFold.toList
  let rW := stage0RoundW (f0 u.row) (rowBits u.row) (fun s => Dsig.Crypto.UniformLaterStages.scalesAt gf64StdBasis (s + 1)) w0 pub.rsFold.toList
  have hRbEq : rowBits u.row = u.rowBits := rfl
  have hF0Eq : f0 u.row = u.f0 := rfl
  have hQsBd : ∀ q ∈ qsAll, ∀ t ∈ q.terms, t.1 < numMasks := by
    intro q hqMem t ht
    rcases List.mem_append.mp hqMem with hc | hb
    · have := hRust.2.1 q hc t ht; omega
    · simp only [List.mem_singleton] at hb; subst hb
      have hb' := batchHidFinalGo_slots_bounded copSlots u.row.bitVars 0 ⟨zero, copClaimTerms⟩
        pub.batchPt.toList (by simp) (fun q' hq' => by have := hRust.1 q' hq'; omega) t ht
      simpa only [Nat.mul_zero, Nat.add_zero] using hb'
  have hWcLt : ∀ t ∈ wcTerms, t.1 < 2 ^ (f0 u.row + rowBits u.row) := by
    rw [hF0Eq, hRbEq]
    exact foldedBankTerms_lt hok pub.lamFold qsAll
  { B := B
    opened := qs.length
    B_rows := B_rows
    jBits := 4
    totalSyz := syzBaseCount (rows u.row) (2 ^ 4) deg c0 c1 * mults
    padNullDim := padNullBinCols (gamma u.row) (normKappa (gamma u.row)) (width u.row) qs.length X
    idx := idx
    c0 := c0
    c1 := c1
    roundW := rW
    W := foldedBankW u wcTerms
    pfOf := stage0PfOf (f0 u.row) (rowBits u.row) pub.batchPt.toList pub.η pub.α wcTerms pub.rsFold.toList
    η := pub.η
    α := pub.α
    rsFold := pub.rsFold.toList
    ν := padNullBasisOf (gamma u.row) (normKappa (gamma u.row)) (width u.row) qs.length X
    laterStages := fun st c =>
      laterStagesOf u.row w1 pub.rsFold.toList st { c with qIdx := qs }
    placeBank := placeBankOf u.rowBits copSlots rp.bankRanges
    placeBank_add := placeBankOf_add u.rowBits copSlots rp.bankRanges
    placeBank_off_unif := placeBankOf_off_unif hok (by rw [hJ16]) hPad
    placeBank_only_bank := placeBankOf_only_bank hok
    dataOfWitness := fun w => placeWitnessData u.rowBits rp.pieces (witnessWords w)
    data_off_unif := fun w => placeWitnessData_off_unif hok (by rw [hJ16]) hPad (witnessWords w)
    data_only_dataRows := fun w => placeWitnessData_only_dataRows hok (by rw [hJ16]) (witnessWords w)
    validWitness := validWitness
    runsOf := copRunsOf copBlocks prodChallenge clearOf
    runs_swap := copRunsOf_swap copBlocks prodChallenge clearOf
    runs_apart := fun _ w0 w1 _ _ => copRunsOf_apart hblks prodChallenge clearOf w0 w1
    copClaimSum := fun c => bankDot c copClaimTerms
    copClaimSum_add := fun c1 c2 => bankDot_add c1 c2 copClaimTerms
    valid_cop_claim_matches_data := fun stmt w0 w1 cop0 hw0 hw1 =>
      (hRust.2.2 stmt w0 w1 cop0 hw0 hw1).1
    hW := foldedBankW_additive u wcTerms
    hWu := foldedBankW_vanishesOn hok (by rw [hJ16]) hPad pub.lamFold qsAll
    W_zero_of_batchEval_zero := fun stmt w0 w1 cop0 Δ_bat hw0 hw1 hbat0 => by
      let cop1 := HiddenRun.rebankAll (copRunsOf copBlocks prodChallenge clearOf w0 w1) cop0
      let Δ_cop := fun s => add (cop0 s) (cop1 s)
      let Δ_data := OpeningMask.add
        (placeWitnessData u.rowBits rp.pieces (witnessWords w0))
        (placeWitnessData u.rowBits rp.pieces (witnessWords w1))
      let tbl := OpeningMask.add Δ_data (placeBankOf u.rowBits copSlots rp.bankRanges Δ_cop Δ_bat)
      have hΔdataBank : ∀ r y, r < B_rows → Δ_data (r, y) = 0 := by
        intro r y hr
        show placeWitnessData u.rowBits rp.pieces (witnessWords w0) (r, y) +
             placeWitnessData u.rowBits rp.pieces (witnessWords w1) (r, y) = 0
        rw [placeWitnessData_only_dataRows (jBits := 4) hok (by rw [hJ16]) (witnessWords w0) r y (Or.inl hr),
            placeWitnessData_only_dataRows (jBits := 4) hok (by rw [hJ16]) (witnessWords w1) r y (Or.inl hr)]
        decide
      have hbankAt (s : Nat) (hs : s < numMasks) :
          bankAt u rp (codeWord u.f0 u.rowBits tbl) s =
            if s < copSlots then Δ_cop s else Δ_bat (s - copSlots) :=
        bankAt_add_placeBankOf hok Δ_data hΔdataBank Δ_cop Δ_bat s hs
      have hdotCongr (b1 b2 : Nat → E) (xs : List (Nat × E)) (h : ∀ t ∈ xs, b1 t.1 = b2 t.1) :
          bankDot b1 xs = bankDot b2 xs := by
        induction xs with
        | nil => rfl
        | cons t rest ih =>
          simp only [bankDot, h t List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      have hwt0 : wordTrue (codeWord u.f0 u.rowBits tbl) wcTerms = zero := by
        rw [wordTrue_foldedBankTerms u rp numMasks pub.lamFold qsAll hQsBd]
        refine Dsig.Piop.UniPoly.evalCoeffs_eq_zero_of_all_zero pub.lamFold _ fun v hv => ?_
        obtain ⟨q, hqMem, rfl⟩ := List.mem_map.mp hv
        rcases List.mem_append.mp hqMem with hc | hb
        · rw [hdotCongr _ Δ_cop q.terms (fun t ht => by
            have hlt := hRust.2.1 q hc t ht
            rw [hbankAt t.1 (by omega), ite_eq_left hlt])]
          exact (hRust.2.2 stmt w0 w1 cop0 hw0 hw1).2 q hc
        · simp only [List.mem_singleton] at hb; subst hb
          let bFull : Nat → E := fun s => if s < copSlots then Δ_cop s else Δ_bat (s - copSlots)
          rw [hdotCongr _ bFull qBatch.terms (fun t ht => by
            have hlt := hQsBd qBatch (by simp [qsAll]) t ht
            exact hbankAt t.1 hlt)]
          have hbatEq := bankDot_batchHidFinalGo bFull copSlots 0 ⟨zero, copClaimTerms⟩ pub.batchPt.toList
          simp only [Nat.mul_zero, Nat.add_zero] at hbatEq
          rw [show qBatch.terms = (batchHidFinalGo copSlots ⟨zero, copClaimTerms⟩ pub.batchPt.toList).terms from rfl,
            hbatEq]
          have hShift : (fun k => bFull (copSlots + k)) = Δ_bat := by
            funext k; simp [bFull, show ¬ copSlots + k < copSlots by omega]
          have hStart : bankDot bFull copClaimTerms = bankDot Δ_cop copClaimTerms :=
            hdotCongr bFull Δ_cop copClaimTerms (fun t ht => by
              simp [bFull, hRust.1 t ht])
          rw [hShift, hStart]
          exact hbat0
      funext l
      unfold foldedBankW
      rw [hwt0]
      rcases l with ⟨l, hl⟩
      match l, hl with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    hbit := hbit
    hD := hD
    hf0 := hf0
    hj := hj
    hw := hw
    hB := hB
    hq := Nat.le_trans hopen hq
    hfsn := hfsn
    hidx := distinctQueriesOf_lt dBits u.row.queries pub.rawQueries
    hdist := distinctQueriesOf_inj dBits u.row.queries pub.rawQueries
    wDisjUnif := pieceLinClaims_wDisjUnif hok (by rw [hJ16]) hPad pub.gammaB pub.claimPts pub.batchPt
    tf := totalFolds u.row
    htf := htf
    hrs := by simp [B]
    hpfLanes := stage0PfOf_hpfLanes (f0 u.row) (rowBits u.row) pub.batchPt.toList pub.η pub.α wcTerms pub.rsFold.toList
    hpfSum := stage0PfOf_hpfSum (f0 u.row) (rowBits u.row) pub.batchPt.toList pub.η pub.α wcTerms pub.rsFold.toList
    hpfTerms := stage0PfOf_hpfTerms (f0 u.row) (rowBits u.row) pub.batchPt.toList pub.η pub.α wcTerms pub.rsFold.toList
    hstageEnd := fun x hW0 hS0 =>
      stage0PfOf_hstageEnd u.row hbit hD hfsn hrate (totalFolds u.row) htf
        pub.batchPt.toList (by simp) pub.η pub.α wcTerms hWcLt pub.rsFold.toList (by simp) x
        (by
          have h0 := wordTrue_zero_of_foldedBankW_zero u wcTerms x hW0
          simpa only [hF0Eq, hRbEq] using h0)
        hS0
    syzFam := syzygyFamilyOf (gamma u.row) (normKappa (gamma u.row)) (rowBits u.row) (rows u.row)
      (2 ^ 4) qs.length (by decide) X c0 c1 deg mults (by omega)
    hνSupp := padNullBasisOf_supp (gamma u.row) (normKappa (gamma u.row)) (width u.row) qs.length X
    hνKer := padNullBasisOf_ker (gamma u.row) (normKappa (gamma u.row)) (width u.row) qs.length X }

/-! ### Structural Soundness & Existence of `placeWithReserved` (`placeWithReserved_bankPlacementOk`) -/

private theorem pow_log2_le : ∀ n : Nat, 0 < n → 2 ^ Nat.log2 n ≤ n ∧ n < 2 ^ (Nat.log2 n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [Nat.log2_def]
    by_cases h2 : 2 ≤ n
    · simp only [h2, ↓reduceIte]
      obtain ⟨hlo, hhi⟩ := ih (n / 2) (by omega) (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    · simp only [h2, ↓reduceIte]; omega

private theorem log2_eq_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    Nat.log2 n = k := by
  obtain ⟨a, b⟩ := pow_log2_le n (by have := Nat.two_pow_pos k; omega)
  rcases Nat.lt_trichotomy (Nat.log2 n) k with hlt | heq | hgt
  · have : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact heq
  · have : 2 ^ (k + 1) ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private theorem log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k :=
  log2_eq_of_bounds (Nat.le_refl _) (by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega)

private theorem pow_lowZeroBitsGo_dvd : ∀ (fuel n : Nat), n ≠ 0 →
    2 ^ Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo fuel n ∣ n
  | 0, n, _ => ⟨n, (Nat.one_mul n).symm⟩
  | fuel + 1, n, hn => by
    unfold Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo
    split
    · exact ⟨n, (Nat.one_mul n).symm⟩
    · rename_i hne
      have hmod0 : n % 2 = 0 := by have := Nat.mod_lt n (by decide : 0 < 2); omega
      have hn2 : n / 2 ≠ 0 := by omega
      obtain ⟨k, hk⟩ := pow_lowZeroBitsGo_dvd fuel (n / 2) hn2
      refine ⟨k, ?_⟩
      rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, ← hk]
      omega

private theorem pow_trailingZerosNat_dvd (n : Nat) (hn : n ≠ 0) :
    2 ^ Dsig.Spine.UniformZkByteCodec.trailingZerosNat n ∣ n := by
  unfold Dsig.Spine.UniformZkByteCodec.trailingZerosNat
  simp only [hn, ↓reduceIte]
  exact pow_lowZeroBitsGo_dvd 64 n hn

private theorem lowZeroBitsGo_odd_mul_pow : ∀ (fuel k r : Nat), k ≤ fuel →
    Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo fuel ((2 * r + 1) * 2 ^ k) = k
  | 0, 0, _, _ => rfl
  | fuel + 1, 0, r, _ => by
    unfold Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo
    simp
  | 0, k + 1, _, hk => by omega
  | fuel + 1, k + 1, r, hk => by
    unfold Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo
    have hdiv : (2 * r + 1) * 2 ^ (k + 1) / 2 = (2 * r + 1) * 2 ^ k := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have hne1 : ¬ ((2 * r + 1) * 2 ^ (k + 1) % 2 = 1) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
    simp only [hne1, ↓reduceIte, hdiv]
    rw [lowZeroBitsGo_odd_mul_pow fuel k r (by omega)]
    omega

private theorem trailingZerosNat_row_pow (rb j r : Nat) (hjr : j < rb) (hj64 : j ≤ 64) :
    Dsig.Spine.UniformZkByteCodec.trailingZerosNat (r * 2 ^ rb + 2 ^ j) = j := by
  have hne : r * 2 ^ rb + 2 ^ j ≠ 0 := by have := Nat.two_pow_pos j; omega
  unfold Dsig.Spine.UniformZkByteCodec.trailingZerosNat
  simp only [hne, ↓reduceIte]
  have hpow : 2 ^ rb = 2 * 2 ^ (rb - j - 1) * 2 ^ j := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1; omega
  have hrew : r * 2 ^ rb + 2 ^ j = (2 * (r * 2 ^ (rb - j - 1)) + 1) * 2 ^ j := by
    rw [hpow, Nat.add_mul, Nat.one_mul]; congr 1
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc 2 r]
  rw [hrew]
  exact lowZeroBitsGo_odd_mul_pow 64 j (r * 2 ^ (rb - j - 1)) hj64

private def PieceBlockOk (B_rows dataRows rowBits padBits k off : Nat) : Prop :=
  k ≤ rowBits ∧ off % 2 ^ k = 0 ∧
  B_rows ≤ off / 2 ^ rowBits ∧ off / 2 ^ rowBits < dataRows ∧
  2 ^ padBits ≤ off % 2 ^ rowBits ∧ off % 2 ^ rowBits + 2 ^ k ≤ 2 ^ rowBits

private def BucketsOk (B_rows dataRows rowBits padBits : Nat) (bs : Array (List Nat)) : Prop :=
  ∀ k, ∀ off ∈ bs.getD k [], PieceBlockOk B_rows dataRows rowBits padBits k off

private theorem alignedBlocksGo_preserves_ok (B_rows dataRows rowBits padBits r : Nat)
    (hr1 : B_rows ≤ r) (hr2 : r < dataRows) :
    ∀ (fuel pos : Nat) (bs : Array (List Nat)),
      r * 2 ^ rowBits + 2 ^ padBits ≤ pos →
      pos ≤ (r + 1) * 2 ^ rowBits →
      BucketsOk B_rows dataRows rowBits padBits bs →
      BucketsOk B_rows dataRows rowBits padBits
        (Dsig.Spine.UniformZkByteCodec.alignedBlocksGo fuel pos ((r + 1) * 2 ^ rowBits) bs)
  | 0, _, _, _, _, hok => hok
  | fuel + 1, pos, bs, hlo, hhi, hok => by
    unfold Dsig.Spine.UniformZkByteCodec.alignedBlocksGo
    by_cases hdone : pos ≥ (r + 1) * 2 ^ rowBits
    · simp only [hdone, ↓reduceIte]; exact hok
    · simp only [hdone, ↓reduceIte]
      have hposPos : pos ≠ 0 := by have := Nat.two_pow_pos padBits; omega
      have hbeq : (pos == 0) = false := beq_false_of_ne hposPos
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      let a := Dsig.Spine.UniformZkByteCodec.trailingZerosNat pos
      let b := Nat.log2 ((r + 1) * 2 ^ rowBits - pos)
      let len := min (2 ^ a) (2 ^ b)
      let k := Nat.log2 len
      have hlenEq : len = 2 ^ min a b := by
        dsimp only [len]
        by_cases hab : a ≤ b
        · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide : 0 < 2) hab), Nat.min_eq_left hab]
        · have hba : b ≤ a := by omega
          rw [Nat.min_eq_right (Nat.pow_le_pow_right (by decide : 0 < 2) hba), Nat.min_eq_right hba]
      have hkEq : k = min a b := by dsimp only [k]; rw [hlenEq, log2_two_pow]
      have hpowK : 2 ^ k = len := by rw [hkEq, hlenEq]
      have hroom : 2 ^ b ≤ (r + 1) * 2 ^ rowBits - pos := (pow_log2_le _ (by omega)).1
      have hlenLeRoom : 2 ^ k ≤ (r + 1) * 2 ^ rowBits - pos := by
        rw [hpowK]; exact Nat.le_trans (Nat.min_le_right _ _) hroom
      have hdvdA : 2 ^ a ∣ pos := pow_trailingZerosNat_dvd pos hposPos
      have hdvdK : 2 ^ k ∣ pos := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by rw [hkEq]; exact Nat.min_le_left _ _)) hdvdA
      have hdivPos : pos / 2 ^ rowBits = r := by
        have h1' := Nat.div_le_div_right (c := 2 ^ rowBits) (Nat.le_trans (Nat.le_add_right _ _) hlo)
        rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at h1'
        have h2' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (Nat.lt_of_not_ge hdone)
        omega
      have hmodPos : pos % 2 ^ rowBits = pos - r * 2 ^ rowBits := by
        have := Nat.div_add_mod pos (2 ^ rowBits)
        rw [Nat.mul_comm, hdivPos] at this; omega
      have hsubRow : (r + 1) * 2 ^ rowBits - pos = 2 ^ rowBits - pos % 2 ^ rowBits := by
        have hlo0 : r * 2 ^ rowBits ≤ pos := Nat.le_trans (Nat.le_add_right _ _) hlo
        rw [Nat.add_mul, Nat.one_mul, hmodPos]; omega
      have hpowKLeRow : 2 ^ k ≤ 2 ^ rowBits := by rw [hsubRow] at hlenLeRoom; omega
      have hkLeRb : k ≤ rowBits := by
        by_cases h : k ≤ rowBits
        · exact h
        · exfalso
          have h1 : 2 ^ (rowBits + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          rw [Nat.pow_succ] at h1
          have := Nat.two_pow_pos rowBits; omega
      have hPiece : PieceBlockOk B_rows dataRows rowBits padBits k pos := by
        have hmodLt : pos % 2 ^ rowBits < 2 ^ rowBits := Nat.mod_lt pos (Nat.two_pow_pos rowBits)
        refine ⟨hkLeRb, Nat.mod_eq_zero_of_dvd hdvdK, by rw [hdivPos]; exact hr1,
          by rw [hdivPos]; exact hr2, by rw [hmodPos]; omega, ?_⟩
        rw [hsubRow] at hlenLeRoom; omega
      have hok' : BucketsOk B_rows dataRows rowBits padBits (bs.set! k (pos :: bs.getD k [])) := by
        intro j off hoff
        by_cases hj : j = k
        · subst j
          by_cases hlt : k < bs.size
          · simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
              Array.getElem?_setIfInBounds_self_of_lt hlt, Option.getD_some, List.mem_cons] at hoff
            rcases hoff with rfl | hmem
            · exact hPiece
            · exact hok k off (by simpa [Array.getD_eq_getD_getElem?] using hmem)
          · simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?] at hoff
            rw [Array.getElem?_eq_none (by simp; omega)] at hoff
            cases hoff
        · simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
            Array.getElem?_setIfInBounds_ne (Ne.symm hj)] at hoff
          exact hok j off (by simpa [Array.getD_eq_getD_getElem?] using hoff)
      exact alignedBlocksGo_preserves_ok B_rows dataRows rowBits padBits r hr1 hr2 fuel (pos + len) _
        (by omega) (by rw [← hpowK]; omega) hok'

private theorem popSmallestGe_ok (B_rows dataRows rowBits padBits w maxW : Nat)
    (bs : Array (List Nat)) (hok : BucketsOk B_rows dataRows rowBits padBits bs)
    {k off : Nat} {bs' : Array (List Nat)}
    (h : Dsig.Spine.UniformZkByteCodec.popSmallestGe w maxW bs = some (k, off, bs')) :
    w ≤ k ∧ PieceBlockOk B_rows dataRows rowBits padBits k off ∧
      BucketsOk B_rows dataRows rowBits padBits bs' := by
  have hgo : ∀ (cur fuel : Nat),
      Dsig.Spine.UniformZkByteCodec.popSmallestGe.go bs cur fuel = some (k, off, bs') →
      cur ≤ k ∧ PieceBlockOk B_rows dataRows rowBits padBits k off ∧
        BucketsOk B_rows dataRows rowBits padBits bs' := by
    intro cur fuel
    induction fuel generalizing cur with
    | zero => intro h0; cases h0
    | succ fuel ih =>
      intro hstep
      unfold Dsig.Spine.UniformZkByteCodec.popSmallestGe.go at hstep
      cases hget : bs.getD cur [] with
      | nil =>
        rw [hget] at hstep
        obtain ⟨h1, h2, h3⟩ := ih (cur + 1) hstep
        exact ⟨by omega, h2, h3⟩
      | cons x xs =>
        rw [hget] at hstep
        cases hstep
        refine ⟨Nat.le_refl _, hok k off (by rw [hget]; exact List.mem_cons_self), fun j y hy => ?_⟩
        by_cases hj : j = k
        · subst j
          by_cases hlt : k < bs.size
          · simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
              Array.getElem?_setIfInBounds_self_of_lt hlt, Option.getD_some] at hy
            exact hok k y (by rw [hget]; exact List.mem_cons_of_mem _ hy)
          · have hge : (bs.setIfInBounds k xs).size ≤ k := by simp; omega
            simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_none hge, Option.getD_none] at hy
            cases hy
        · simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
            Array.getElem?_setIfInBounds_ne (Ne.symm hj)] at hy
          exact hok j y (by simpa [Array.getD_eq_getD_getElem?] using hy)
  exact hgo w (maxW + 1 - w) h

private theorem mem_insertAsc {x y : Nat} : ∀ {xs : List Nat},
    y ∈ Dsig.Spine.UniformZkByteCodec.insertAsc x xs → y = x ∨ y ∈ xs
  | [], h => by simp [Dsig.Spine.UniformZkByteCodec.insertAsc] at h; exact Or.inl h
  | a :: xs, h => by
    unfold Dsig.Spine.UniformZkByteCodec.insertAsc at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr List.mem_cons_self
      · rcases mem_insertAsc h' with rfl | h''
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h'')

private theorem pieceBlockOk_split {B_rows dataRows rowBits padBits k off : Nat}
    (hk : 0 < k) (hp : PieceBlockOk B_rows dataRows rowBits padBits k off) :
    PieceBlockOk B_rows dataRows rowBits padBits (k - 1) off ∧
    PieceBlockOk B_rows dataRows rowBits padBits (k - 1) (off + 2 ^ (k - 1)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    have hp := Nat.pow_succ 2 (k - 1)
    rw [show (k - 1).succ = k by omega] at hp; omega
  have hdvd : 2 ^ (k - 1) ∣ off :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_of_mod_eq_zero h2)
  have hleft : PieceBlockOk B_rows dataRows rowBits padBits (k - 1) off :=
    ⟨by omega, Nat.mod_eq_zero_of_dvd hdvd, h3, h4, h5, by omega⟩
  have hmod2 : (off + 2 ^ (k - 1)) % 2 ^ (k - 1) = 0 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_self]; simp
  have hdivEq : (off + 2 ^ (k - 1)) / 2 ^ rowBits = off / 2 ^ rowBits := by
    have hoffEq := Nat.div_add_mod off (2 ^ rowBits)
    rw [Nat.mul_comm] at hoffEq
    have hlo : (off / 2 ^ rowBits) * 2 ^ rowBits ≤ off + 2 ^ (k - 1) := by omega
    have hhi : off + 2 ^ (k - 1) < (off / 2 ^ rowBits + 1) * 2 ^ rowBits := by
      rw [Nat.add_mul, Nat.one_mul]; have := Nat.two_pow_pos (k - 1); omega
    have h1' := Nat.div_le_div_right (c := 2 ^ rowBits) hlo
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at h1'
    have h2' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hhi
    omega
  have hmodEq : (off + 2 ^ (k - 1)) % 2 ^ rowBits = off % 2 ^ rowBits + 2 ^ (k - 1) := by
    have h1' := Nat.div_add_mod (off + 2 ^ (k - 1)) (2 ^ rowBits)
    have h2' := Nat.div_add_mod off (2 ^ rowBits)
    rw [Nat.mul_comm, hdivEq] at h1'; rw [Nat.mul_comm] at h2'; omega
  exact ⟨hleft, by omega, hmod2, by rw [hdivEq]; exact h3, by rw [hdivEq]; exact h4,
    by rw [hmodEq]; omega, by rw [hmodEq]; omega⟩

private theorem splitDown_ok (B_rows dataRows rowBits padBits k w off : Nat)
    (bs : Array (List Nat)) (hwk : w ≤ k)
    (hp : PieceBlockOk B_rows dataRows rowBits padBits k off)
    (hok : BucketsOk B_rows dataRows rowBits padBits bs) :
    PieceBlockOk B_rows dataRows rowBits padBits w off ∧
    BucketsOk B_rows dataRows rowBits padBits (Dsig.Spine.UniformZkByteCodec.splitDown k w off bs) := by
  have hgo : ∀ (fuel curK : Nat) (b : Array (List Nat)),
      w ≤ curK → curK - w ≤ fuel →
      PieceBlockOk B_rows dataRows rowBits padBits curK off →
      BucketsOk B_rows dataRows rowBits padBits b →
      PieceBlockOk B_rows dataRows rowBits padBits w off ∧
      BucketsOk B_rows dataRows rowBits padBits
        (Dsig.Spine.UniformZkByteCodec.splitDown.go w off curK b fuel) := by
    intro fuel
    induction fuel with
    | zero =>
      intro curK b h1 h2 hp' hok'
      have heq : curK = w := by omega
      subst heq; exact ⟨hp', hok'⟩
    | succ fuel ih =>
      intro curK b h1 h2 hp' hok'
      unfold Dsig.Spine.UniformZkByteCodec.splitDown.go
      by_cases hle : curK ≤ w
      · simp only [hle, ↓reduceIte]
        have heq : curK = w := by omega
        subst heq; exact ⟨hp', hok'⟩
      · simp only [hle, ↓reduceIte]
        obtain ⟨hl, hr⟩ := pieceBlockOk_split (by omega) hp'
        have hok2 : BucketsOk B_rows dataRows rowBits padBits
            (b.set! (curK - 1) (Dsig.Spine.UniformZkByteCodec.insertAsc (off + 2 ^ (curK - 1)) (b.getD (curK - 1) []))) := by
          intro j y hy
          by_cases hj : j = curK - 1
          · subst j
            by_cases hlt : curK - 1 < b.size
            · simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
                Array.getElem?_setIfInBounds_self_of_lt hlt, Option.getD_some] at hy
              rcases mem_insertAsc hy with rfl | hm
              · exact hr
              · exact hok' (curK - 1) y (by simpa [Array.getD_eq_getD_getElem?] using hm)
            · simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?] at hy
              rw [Array.getElem?_eq_none (by simp; omega)] at hy
              cases hy
          · simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
              Array.getElem?_setIfInBounds_ne (Ne.symm hj)] at hy
            exact hok' j y (by simpa [Array.getD_eq_getD_getElem?] using hy)
        exact ih (curK - 1) _ (by omega) (by omega) hl hok2
  exact hgo (k - w) k bs hwk (Nat.le_refl _) hp hok

private theorem placeLevel_ok (B_rows dataRows rowBits padBits wordVars w : Nat) :
    ∀ (xs : List Nat) (bs : Array (List Nat)) (acc : List PlacedPiece) (nextRev : List Nat)
      {bs' : Array (List Nat)} {acc' : List PlacedPiece} {next : List Nat},
      BucketsOk B_rows dataRows rowBits padBits bs →
      (∀ p ∈ acc, PieceBlockOk B_rows dataRows rowBits padBits p.freeVars p.comWordOff) →
      Dsig.Spine.UniformZkByteCodec.placeLevel wordVars w xs bs acc nextRev = some (bs', acc', next) →
      BucketsOk B_rows dataRows rowBits padBits bs' ∧
      (∀ p ∈ acc', PieceBlockOk B_rows dataRows rowBits padBits p.freeVars p.comWordOff)
  | [], _, _, _, _, _, _, hok, hacc, h => by cases h; exact ⟨hok, hacc⟩
  | logOff :: rest, bs, acc, nextRev, _, _, _, hok, hacc, h => by
    unfold Dsig.Spine.UniformZkByteCodec.placeLevel at h
    cases hpop : Dsig.Spine.UniformZkByteCodec.popSmallestGe w wordVars bs with
    | some val =>
      rcases val with ⟨k, off, b1⟩
      rw [hpop] at h
      obtain ⟨hwk, hpk, hok1⟩ := popSmallestGe_ok B_rows dataRows rowBits padBits w wordVars bs hok hpop
      obtain ⟨hpw, hok2⟩ := splitDown_ok B_rows dataRows rowBits padBits k w off b1 hwk hpk hok1
      exact placeLevel_ok B_rows dataRows rowBits padBits wordVars w rest _ _ nextRev hok2
        (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hm
          · exact hpw
          · exact hacc p hm) h
    | none =>
      rw [hpop] at h
      by_cases hw0 : (w == 0) = true
      · simp [hw0] at h
      · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at h
        exact placeLevel_ok B_rows dataRows rowBits padBits wordVars w rest bs acc _ hok hacc h

private theorem placeLevels_ok (B_rows dataRows rowBits padBits wordVars : Nat) :
    ∀ (w : Nat) (cur : List Nat) (bs : Array (List Nat)) (acc : List PlacedPiece)
      {placed : List PlacedPiece},
      BucketsOk B_rows dataRows rowBits padBits bs →
      (∀ p ∈ acc, PieceBlockOk B_rows dataRows rowBits padBits p.freeVars p.comWordOff) →
      Dsig.Spine.UniformZkByteCodec.placeLevels wordVars w cur bs acc = some placed →
      ∀ p ∈ placed, PieceBlockOk B_rows dataRows rowBits padBits p.freeVars p.comWordOff
  | 0, cur, bs, acc, placed, hok, hacc, h => by
    unfold Dsig.Spine.UniformZkByteCodec.placeLevels at h
    cases hpl : Dsig.Spine.UniformZkByteCodec.placeLevel wordVars 0 cur bs acc [] with
    | none => rw [hpl] at h; cases h
    | some val =>
      rcases val with ⟨b', acc', next⟩
      rw [hpl] at h
      cases next with
      | nil => cases h; exact (placeLevel_ok B_rows dataRows rowBits padBits wordVars 0 cur bs acc [] hok hacc hpl).2
      | cons _ _ => cases h
  | w + 1, cur, bs, acc, placed, hok, hacc, h => by
    unfold Dsig.Spine.UniformZkByteCodec.placeLevels at h
    cases hpl : Dsig.Spine.UniformZkByteCodec.placeLevel wordVars (w + 1) cur bs acc [] with
    | none => rw [hpl] at h; cases h
    | some val =>
      rcases val with ⟨b', acc', next⟩
      rw [hpl] at h
      obtain ⟨hok', hacc'⟩ := placeLevel_ok B_rows dataRows rowBits padBits wordVars (w + 1) cur bs acc [] hok hacc hpl
      exact placeLevels_ok B_rows dataRows rowBits padBits wordVars w next b' acc' hok' hacc' h

/-- The bank/free-interval prefix of `placeWithReserved` (pure arithmetic, no `Nat.log2` or `mergeSort`). -/
private def reserveBankSplit (dataRows rowBits padBits bankWords : Nat) :
    Nat × List (Nat × Nat) × List (Nat × Nat) :=
  let rowLen := 2 ^ rowBits
  let padLen := 2 ^ padBits
  let freeIvs := (List.range dataRows).map fun r => (r * rowLen + padLen, (r + 1) * rowLen)
  freeIvs.foldl
    (fun (rem, bAcc, fAcc) (s, e) =>
      if rem > 0 then
        let take := min rem (e - s)
        let endAl := min (Dsig.Spine.UniformZkByteCodec.nextMultipleOf (s + take) rowLen) e
        let fAcc' := if endAl < e then (endAl, e) :: fAcc else fAcc
        (rem - take, (s, take) :: bAcc, fAcc')
      else (0, bAcc, (s, e) :: fAcc)) (bankWords, [], [])

private theorem placeWithReserved_none_of_small
    (segVars layoutBitVars committedVars dataRows rowBits padBits bankWords : Nat)
    (hSmall :
      let sp := reserveBankSplit dataRows rowBits padBits bankWords
      sp.1 > 0 ∨ 2 ^ (segVars - 6) > sp.2.2.reverse.foldl (fun acc (s, e) => acc + (e - s)) 0) :
    placeWithReserved segVars layoutBitVars committedVars dataRows rowBits padBits bankWords = none := by
  unfold placeWithReserved
  rcases hsp : reserveBankSplit dataRows rowBits padBits bankWords with ⟨remBank, bankRev, remFreeRev⟩
  have hfold : ((List.range dataRows).map fun u => (u * 2 ^ rowBits + 2 ^ padBits, (u + 1) * 2 ^ rowBits)).foldl
      (fun (rem, bAcc, fAcc) (s, e) =>
        if rem > 0 then
          let take := min rem (e - s)
          let endAl := min (Dsig.Spine.UniformZkByteCodec.nextMultipleOf (s + take) (2 ^ rowBits)) e
          let fAcc' := if endAl < e then (endAl, e) :: fAcc else fAcc
          (rem - take, (s, take) :: bAcc, fAcc')
        else (0, bAcc, (s, e) :: fAcc)) (bankWords, [], []) = (remBank, bankRev, remFreeRev) := hsp
  dsimp only at hSmall ⊢
  rw [hsp] at hSmall
  rw [hfold]
  dsimp only at hSmall ⊢
  rcases hSmall with h1 | h2
  · simp [h1]
  · by_cases hr : remBank > 0
    · simp [hr]
    · rw [ite_eq_right hr, ite_eq_left h2]

private theorem placeWithReserved_bankRanges
    (segVars layoutBitVars committedVars dataRows rowBits padBits bankWords : Nat)
    (rp : ReservedPlacement)
    (h : placeWithReserved segVars layoutBitVars committedVars dataRows rowBits padBits bankWords = some rp) :
    rp.bankRanges = (reserveBankSplit dataRows rowBits padBits bankWords).2.1.reverse := by
  unfold placeWithReserved at h
  change (let sp := reserveBankSplit dataRows rowBits padBits bankWords; _) = some rp at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  cases hpl : Dsig.Spine.UniformZkByteCodec.placeLevels _ _ _ _ _ with
  | none => rw [hpl] at h; cases h
  | some _ => rw [hpl] at h; exact (congrArg ReservedPlacement.bankRanges (Option.some.inj h)).symm

/-- Universal structural soundness of `UniformZkByteCodec.placeWithReserved`:
whenever `placeWithReserved` succeeds and the bank fold satisfies the bank-row invariants
and leaves free intervals strictly inside `[B_rows, u.dataRows)` of the form
`(r * 2^rowBits + 2^padBits, (r + 1) * 2^rowBits)`, then `BankPlacementOk u rp B_rows copSlots limbs = true`. -/
theorem placeWithReserved_bankPlacementOk (limbs : Nat) (u : UniformPlanConfig) (segVars layoutBitVars B_rows copSlots : Nat)
    (rp : ReservedPlacement)
    (hBit : u.row.bitVars = 6 + u.rowBits + u.f0)
    (hPadLt : u.padBits < u.rowBits)
    (hBLe : B_rows ≤ u.dataRows)
    (hDataEq : u.dataRows = 2 ^ u.f0 - u.uniformRows)
    (hPlace : placeWithReserved segVars layoutBitVars u.row.bitVars u.dataRows u.rowBits u.padBits
      (limbs * (copSlots + 2 * u.row.bitVars)) = some rp)
    (hBankOk :
      let sp := reserveBankSplit u.dataRows u.rowBits u.padBits (limbs * (copSlots + 2 * u.row.bitVars))
      let rowLen := 2 ^ u.rowBits
      let padLen := 2 ^ u.padBits
      rangesTotalLen sp.2.1.reverse = limbs * (copSlots + 2 * u.row.bitVars) ∧
      rangesAscFrom 0 sp.2.1.reverse = true ∧
      (sp.2.1.reverse.all fun (s, len) =>
        if len == 0 then true
        else decide (s / rowLen < B_rows ∧ padLen ≤ s % rowLen ∧ s % rowLen + len ≤ rowLen)) = true ∧
      ∀ iv ∈ sp.2.2.reverse, ∃ r, B_rows ≤ r ∧ r < u.dataRows ∧
        iv = (r * rowLen + padLen, (r + 1) * rowLen)) :
    BankPlacementOk u rp B_rows copSlots limbs = true := by
  unfold placeWithReserved at hPlace
  change (let sp := reserveBankSplit u.dataRows u.rowBits u.padBits (limbs * (copSlots + 2 * u.row.bitVars)); _) = some rp at hPlace
  dsimp only at hPlace hBankOk
  split at hPlace
  · cases hPlace
  split at hPlace
  · cases hPlace
  let sp := reserveBankSplit u.dataRows u.rowBits u.padBits (limbs * (copSlots + 2 * u.row.bitVars))
  let bRaw : Array (List Nat) :=
    sp.2.2.reverse.foldl (fun bs (s, e) => Dsig.Spine.UniformZkByteCodec.alignedBlocksGo (e - s + 1) s e bs)
      (Array.replicate (u.row.bitVars - 6 + 1) [])
  let buckets : Array (List Nat) := bRaw.map fun xs => xs.mergeSort (fun a b => decide (a ≤ b))
  change (match Dsig.Spine.UniformZkByteCodec.placeLevels (u.row.bitVars - 6) (segVars - 6) [0] buckets [] with
    | none => none
    | some placed => some ⟨segVars, layoutBitVars, u.row.bitVars,
        placed.mergeSort (fun a b => decide (a.comWordOff ≤ b.comWordOff)),
        sp.2.1.reverse, limbs * (copSlots + 2 * u.row.bitVars)⟩) = some rp at hPlace
  cases hpl : Dsig.Spine.UniformZkByteCodec.placeLevels (u.row.bitVars - 6) (segVars - 6) [0] buckets [] with
  | none => rw [hpl] at hPlace; cases hPlace
  | some placed =>
    rw [hpl] at hPlace
    cases hPlace
    obtain ⟨hTot, hAsc, hRanges, hRem⟩ := hBankOk
    have hEmptyOk : BucketsOk B_rows u.dataRows u.rowBits u.padBits
        (Array.replicate (u.row.bitVars - 6 + 1) []) := by
      intro k off hoff
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hoff
      split at hoff <;> simp at hoff
    have hFoldOk : ∀ (ivs : List (Nat × Nat)) (bs : Array (List Nat)),
        (∀ iv ∈ ivs, ∃ r, B_rows ≤ r ∧ r < u.dataRows ∧
          iv = (r * 2 ^ u.rowBits + 2 ^ u.padBits, (r + 1) * 2 ^ u.rowBits)) →
        BucketsOk B_rows u.dataRows u.rowBits u.padBits bs →
        BucketsOk B_rows u.dataRows u.rowBits u.padBits
          (ivs.foldl (fun b (s, e) => Dsig.Spine.UniformZkByteCodec.alignedBlocksGo (e - s + 1) s e b) bs) := by
      intro ivs
      induction ivs with
      | nil => intro _ _ h; exact h
      | cons iv rest ih =>
        intro bs hivs hbs
        obtain ⟨r, hr1, hr2, rfl⟩ := hivs iv List.mem_cons_self
        exact ih _ (fun q hq => hivs q (List.mem_cons_of_mem _ hq))
          (alignedBlocksGo_preserves_ok B_rows u.dataRows u.rowBits u.padBits r hr1 hr2 _ _ bs
            (Nat.le_refl _) (by rw [Nat.add_mul, Nat.one_mul]; have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hPadLt); omega) hbs)
    have hRawOk : BucketsOk B_rows u.dataRows u.rowBits u.padBits bRaw := hFoldOk _ _ hRem hEmptyOk
    have hSortOk : BucketsOk B_rows u.dataRows u.rowBits u.padBits buckets := by
      intro k off hoff
      simp only [buckets, Array.getD_eq_getD_getElem?, Array.getElem?_map] at hoff
      cases hg : bRaw[k]? with
      | none => rw [hg] at hoff; cases hoff
      | some xs =>
        rw [hg] at hoff
        simp only [Option.map_some, Option.getD_some, List.mem_mergeSort] at hoff
        exact hRawOk k off (by simp [Array.getD_eq_getD_getElem?, hg, hoff])
    have hPlacedOk := placeLevels_ok B_rows u.dataRows u.rowBits u.padBits (u.row.bitVars - 6)
      (segVars - 6) [0] buckets [] hSortOk (fun _ h => nomatch h) hpl
    unfold BankPlacementOk
    dsimp only
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, hBit⟩, hPadLt⟩, hBLe⟩, hDataEq⟩, trivial⟩, hTot⟩, hAsc⟩, hRanges⟩, ?_⟩
    rw [List.all_eq_true]
    intro p hp
    have hp' : p ∈ placed := (List.mem_mergeSort).mp hp
    unfold PieceBlockOk at hPlacedOk
    simpa only [decide_eq_true_eq] using hPlacedOk p hp'

private theorem alignedBlocksGo_row_lengths (wordVars rb r : Nat) (hrbW : rb ≤ wordVars) (hrb64 : rb ≤ 64) :
    ∀ (steps j fuel : Nat) (bs : Array (List Nat)),
      j + steps = rb → steps < fuel → bs.size = wordVars + 1 →
      let out := Dsig.Spine.UniformZkByteCodec.alignedBlocksGo fuel (r * 2 ^ rb + 2 ^ j) ((r + 1) * 2 ^ rb) bs
      out.size = wordVars + 1 ∧
      ∀ k, (out.getD k []).length = (bs.getD k []).length + if j ≤ k ∧ k < rb then 1 else 0
  | 0, j, 0, _, _, hlt, _ => by omega
  | 0, j, fuel + 1, bs, hsum, _, hsz => by
    have hj : j = rb := by omega
    rw [hj]
    unfold Dsig.Spine.UniformZkByteCodec.alignedBlocksGo
    have hge : r * 2 ^ rb + 2 ^ rb ≥ (r + 1) * 2 ^ rb := by rw [Nat.add_mul, Nat.one_mul]; omega
    simp only [hge, ↓reduceIte]
    exact ⟨hsz, fun k => by simp [show ¬ (rb ≤ k ∧ k < rb) by omega]⟩
  | steps + 1, j, 0, _, _, hlt, _ => by omega
  | steps + 1, j, fuel + 1, bs, hsum, hlt, hsz => by
    have hjlt : j < rb := by omega
    unfold Dsig.Spine.UniformZkByteCodec.alignedBlocksGo
    have hnotGe : ¬ (r * 2 ^ rb + 2 ^ j ≥ (r + 1) * 2 ^ rb) := by
      rw [Nat.add_mul, Nat.one_mul]
      have : 2 ^ j < 2 ^ rb := Nat.pow_lt_pow_right (by decide) hjlt
      omega
    have hposNe : r * 2 ^ rb + 2 ^ j ≠ 0 := by have := Nat.two_pow_pos j; omega
    have hbeq : (r * 2 ^ rb + 2 ^ j == 0) = false := beq_false_of_ne hposNe
    simp only [hnotGe, hbeq, Bool.false_eq_true, ↓reduceIte]
    have htz : Dsig.Spine.UniformZkByteCodec.trailingZerosNat (r * 2 ^ rb + 2 ^ j) = j :=
      trailingZerosNat_row_pow rb j r hjlt (by omega)
    have hlogDiff : Nat.log2 ((r + 1) * 2 ^ rb - (r * 2 ^ rb + 2 ^ j)) = rb - 1 := by
      have hsub : (r + 1) * 2 ^ rb - (r * 2 ^ rb + 2 ^ j) = 2 ^ rb - 2 ^ j := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hsub]
      have hrb1 : rb = (rb - 1) + 1 := by omega
      have hpowRb : 2 ^ rb = 2 ^ (rb - 1) + 2 ^ (rb - 1) := by
        have hp := Nat.pow_succ 2 (rb - 1)
        rw [show (rb - 1).succ = rb by omega] at hp; omega
      have hle : 2 ^ j ≤ 2 ^ (rb - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hposJ : 0 < 2 ^ j := Nat.two_pow_pos j
      exact log2_eq_of_bounds (by omega) (by rw [← hrb1]; omega)
    have hmin : min (2 ^ j) (2 ^ (rb - 1)) = 2 ^ j :=
      Nat.min_eq_left (Nat.pow_le_pow_right (by decide) (by omega))
    rw [htz, hlogDiff, hmin, log2_two_pow]
    have hnextPos : r * 2 ^ rb + 2 ^ j + 2 ^ j = r * 2 ^ rb + 2 ^ (j + 1) := by
      rw [Nat.pow_succ]; omega
    rw [hnextPos]
    have hsz' : (bs.set! j ((r * 2 ^ rb + 2 ^ j) :: bs.getD j [])).size = wordVars + 1 := by
      simp [hsz]
    have ih := alignedBlocksGo_row_lengths wordVars rb r hrbW hrb64 steps (j + 1) fuel _ (by omega) (by omega) hsz'
    refine ⟨ih.1, fun k => ?_⟩
    rw [ih.2 k]
    by_cases hkj : k = j
    · subst k
      have hjltSz : j < bs.size := by omega
      have h1 : ¬ (j + 1 ≤ j ∧ j < rb) := by omega
      have h2 : j ≤ j ∧ j < rb := ⟨Nat.le_refl _, hjlt⟩
      rw [ite_eq_right h1, ite_eq_left h2]
      simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_self_of_lt hjltSz, Option.getD_some, List.length_cons]
    · simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_ne (Ne.symm hkj)]
      have hiff : (j + 1 ≤ k ∧ k < rb) ↔ (j ≤ k ∧ k < rb) := by omega
      simp [hiff]

private theorem popSmallestGe_none_of_empty (wordVars : Nat) :
    ∀ (cur fuel : Nat) (bs : Array (List Nat)),
      (∀ k, cur ≤ k → bs.getD k [] = []) →
      Dsig.Spine.UniformZkByteCodec.popSmallestGe.go bs cur fuel = none
  | _, 0, _, _ => rfl
  | cur, fuel + 1, bs, hemp => by
    unfold Dsig.Spine.UniformZkByteCodec.popSmallestGe.go
    rw [hemp cur (Nat.le_refl _)]
    exact popSmallestGe_none_of_empty wordVars (cur + 1) fuel bs (fun k hk => hemp k (by omega))

private theorem popSmallestGe_some_head (w wordVars : Nat) (bs : Array (List Nat))
    (hw : w ≤ wordVars) (x : Nat) (xs : List Nat) (hget : bs.getD w [] = x :: xs) :
    Dsig.Spine.UniformZkByteCodec.popSmallestGe w wordVars bs = some (w, x, bs.set! w xs) := by
  unfold Dsig.Spine.UniformZkByteCodec.popSmallestGe
  rw [show wordVars + 1 - w = (wordVars - w) + 1 by omega]
  unfold Dsig.Spine.UniformZkByteCodec.popSmallestGe.go
  rw [hget]

private theorem splitDown_self (w off : Nat) (bs : Array (List Nat)) :
    Dsig.Spine.UniformZkByteCodec.splitDown w w off bs = bs := by
  unfold Dsig.Spine.UniformZkByteCodec.splitDown
  simp [Dsig.Spine.UniformZkByteCodec.splitDown.go]

private theorem placeLevel_split_all (wordVars w : Nat) (hw : 0 < w)
    (bs : Array (List Nat)) (hemp : ∀ k, w ≤ k → bs.getD k [] = []) :
    ∀ (xs : List Nat) (acc : List PlacedPiece) (nextRev : List Nat),
      ∃ acc' next,
        Dsig.Spine.UniformZkByteCodec.placeLevel wordVars w xs bs acc nextRev = some (bs, acc', next) ∧
        next.length = nextRev.length + 2 * xs.length
  | [], acc, nextRev => ⟨acc, nextRev.reverse, rfl, by simp⟩
  | logOff :: rest, acc, nextRev => by
    unfold Dsig.Spine.UniformZkByteCodec.placeLevel
    rw [show Dsig.Spine.UniformZkByteCodec.popSmallestGe w wordVars bs = none
      from popSmallestGe_none_of_empty wordVars w _ bs hemp]
    have hne : (w == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨acc', next, hpl, hlen⟩ :=
      placeLevel_split_all wordVars w hw bs hemp rest acc ((logOff + 2 ^ (w - 1)) :: logOff :: nextRev)
    exact ⟨acc', next, hpl, by simp at hlen ⊢; omega⟩

private theorem placeLevel_pop_or_split (wordVars w : Nat) (hw0 : 0 < w) (hw : w ≤ wordVars) :
    ∀ (xs : List Nat) (bs : Array (List Nat)) (acc : List PlacedPiece) (nextRev : List Nat),
      bs.size = wordVars + 1 →
      (∀ k, w < k → bs.getD k [] = []) →
      ∃ bs' acc' next,
        Dsig.Spine.UniformZkByteCodec.placeLevel wordVars w xs bs acc nextRev = some (bs', acc', next) ∧
        bs'.size = wordVars + 1 ∧
        (∀ k, k ≠ w → bs'.getD k [] = bs.getD k []) ∧
        (bs'.getD w []).length = (bs.getD w []).length - xs.length ∧
        next.length = nextRev.length + 2 * (xs.length - (bs.getD w []).length)
  | [], bs, acc, nextRev, hsz, _ =>
    ⟨bs, acc, nextRev.reverse, rfl, hsz, fun _ _ => rfl, by simp, by simp⟩
  | logOff :: rest, bs, acc, nextRev, hsz, hemp => by
    unfold Dsig.Spine.UniformZkByteCodec.placeLevel
    cases hget : bs.getD w [] with
    | nil =>
      have hempAll : ∀ k, w ≤ k → bs.getD k [] = [] := fun k hk =>
        if h : k = w then h ▸ hget else hemp k (by omega)
      rw [show Dsig.Spine.UniformZkByteCodec.popSmallestGe w wordVars bs = none
        from popSmallestGe_none_of_empty wordVars w _ bs hempAll]
      have hne : (w == 0) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨acc', next, hpl, hlen⟩ :=
        placeLevel_split_all wordVars w hw0 bs hempAll rest acc ((logOff + 2 ^ (w - 1)) :: logOff :: nextRev)
      exact ⟨bs, acc', next, hpl, hsz, fun _ _ => rfl, by simp [hget], by simp at hlen ⊢; omega⟩
    | cons x btail =>
      rw [popSmallestGe_some_head w wordVars bs hw x btail hget]
      dsimp only
      rw [splitDown_self]
      have hsz1 : (bs.set! w btail).size = wordVars + 1 := by simp [hsz]
      have hgetNe : ∀ k, k ≠ w → (bs.set! w btail).getD k [] = bs.getD k [] := fun k hk => by
        simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds_ne (Ne.symm hk)]
      have hgetSelf : (bs.set! w btail).getD w [] = btail := by
        simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds_self_of_lt (by omega : w < bs.size), Option.getD_some]
      obtain ⟨bs', acc', next, hpl, hsz', hne', hlenW, hlenN⟩ :=
        placeLevel_pop_or_split wordVars w hw0 hw rest (bs.set! w btail) (⟨w, logOff, x⟩ :: acc) nextRev
          hsz1 (fun k hk => by rw [hgetNe k (by omega)]; exact hemp k hk)
      refine ⟨bs', acc', next, hpl, hsz', fun k hk => (hne' k hk).trans (hgetNe k hk), ?_, ?_⟩
      · rw [hlenW, hgetSelf]; simp
      · rw [hlenN, hgetSelf]; simp

private theorem placeLevels_nil (wordVars : Nat) :
    ∀ (w : Nat) (bs : Array (List Nat)) (acc : List PlacedPiece),
      (Dsig.Spine.UniformZkByteCodec.placeLevels wordVars w [] bs acc).isSome = true
  | 0, _, _ => rfl
  | w + 1, bs, acc => placeLevels_nil wordVars w bs acc

private theorem placeLevels_two_tier_isSome (wordVars t : Nat) (ht : 2 ≤ t) (htW : t ≤ wordVars) :
    ∀ (steps : Nat) (cur : List Nat) (bs : Array (List Nat)) (acc : List PlacedPiece),
      bs.size = wordVars + 1 →
      (∀ k, t < k → bs.getD k [] = []) →
      2 * (cur.length * 2 ^ steps - (bs.getD t []).length) ≤ (bs.getD (t - 1) []).length →
      (Dsig.Spine.UniformZkByteCodec.placeLevels wordVars (t + steps) cur bs acc).isSome = true
  | 0, cur, bs, acc, hsz, hemp, hcap => by
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at hcap ⊢
    obtain ⟨bs1, acc1, next1, hpl1, hsz1, hne1, hlenT, hlenN1⟩ :=
      placeLevel_pop_or_split wordVars t (by omega) htW cur bs acc [] hsz hemp
    have htEq : t = (t - 1) + 1 := by omega
    rw [htEq]
    unfold Dsig.Spine.UniformZkByteCodec.placeLevels
    rw [← htEq, hpl1]
    dsimp only
    by_cases hcurLe : cur.length ≤ (bs.getD t []).length
    · have hn0 : next1 = [] := List.eq_nil_of_length_eq_zero (by
        rw [Nat.sub_eq_zero_of_le hcurLe] at hlenN1; simpa using hlenN1)
      rw [hn0]; exact placeLevels_nil wordVars (t - 1) bs1 acc1
    · have hemp1 : ∀ k, t - 1 < k → bs1.getD k [] = [] := by
        intro k hk
        by_cases hkt : k = t
        · subst k; exact List.eq_nil_of_length_eq_zero (by omega)
        · rw [hne1 k hkt]; exact hemp k (by omega)
      have hlenPrev : (bs1.getD (t - 1) []).length = (bs.getD (t - 1) []).length := by
        rw [hne1 (t - 1) (by omega)]
      obtain ⟨bs2, acc2, next2, hpl2, _, _, _, hlenN2⟩ :=
        placeLevel_pop_or_split wordVars (t - 1) (by omega) (by omega) next1 bs1 acc1 [] hsz1 hemp1
      have hn2 : next2 = [] := List.eq_nil_of_length_eq_zero (by
        rw [hlenPrev] at hlenN2
        simp only [List.length_nil, Nat.zero_add] at hlenN1 hlenN2
        omega)
      rw [show t - 1 = (t - 2) + 1 by omega]
      unfold Dsig.Spine.UniformZkByteCodec.placeLevels
      rw [show t - 2 + 1 = t - 1 by omega, hpl2]
      dsimp only
      rw [hn2]
      exact placeLevels_nil wordVars (t - 2) bs2 acc2
  | steps + 1, cur, bs, acc, hsz, hemp, hcap => by
    rw [show t + (steps + 1) = (t + steps) + 1 by omega]
    unfold Dsig.Spine.UniformZkByteCodec.placeLevels
    obtain ⟨acc1, next1, hpl1, hlen1⟩ :=
      placeLevel_split_all wordVars (t + steps + 1) (by omega) bs (fun k hk => hemp k (by omega)) cur acc []
    rw [hpl1]
    dsimp only
    apply placeLevels_two_tier_isSome wordVars t ht htW steps next1 bs acc1 hsz hemp
    have hmul : next1.length * 2 ^ steps = cur.length * 2 ^ (steps + 1) := by
      rw [hlen1, List.length_nil, Nat.zero_add, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ steps) 2, ← Nat.mul_assoc, Nat.mul_comm cur.length 2]
    rw [hmul]
    exact hcap

private theorem placeWithReserved_isSome_of_rows (segVars layoutBitVars committedVars dataRows rowBits padBits bankWords : Nat)
    (M : Nat)
    (hsLt : padBits + 1 < rowBits)
    (hRowGe : 3 ≤ rowBits)
    (hrbW : rowBits ≤ committedVars - 6)
    (hrb64 : rowBits ≤ 64)
    (hSegGe : rowBits - 1 ≤ segVars - 6)
    (hCap : 2 * (2 ^ (segVars - 6 - (rowBits - 1)) - M) ≤ M)
    (hRows :
      let sp := reserveBankSplit dataRows rowBits padBits bankWords
      sp.1 = 0 ∧
      2 ^ (segVars - 6) ≤ sp.2.2.reverse.foldl (fun acc (s, e) => acc + (e - s)) 0 ∧
      sp.2.2.reverse.length = M ∧
      ∀ iv ∈ sp.2.2.reverse, ∃ r, iv = (r * 2 ^ rowBits + 2 ^ padBits, (r + 1) * 2 ^ rowBits)) :
    (placeWithReserved segVars layoutBitVars committedVars dataRows rowBits padBits bankWords).isSome = true := by
  unfold placeWithReserved
  rcases hsp : reserveBankSplit dataRows rowBits padBits bankWords with ⟨remBank, bankRev, remFreeRev⟩
  have hfold : ((List.range dataRows).map fun u => (u * 2 ^ rowBits + 2 ^ padBits, (u + 1) * 2 ^ rowBits)).foldl
      (fun (rem, bAcc, fAcc) (s, e) =>
        if rem > 0 then
          let take := min rem (e - s)
          let endAl := min (Dsig.Spine.UniformZkByteCodec.nextMultipleOf (s + take) (2 ^ rowBits)) e
          let fAcc' := if endAl < e then (endAl, e) :: fAcc else fAcc
          (rem - take, (s, take) :: bAcc, fAcc')
        else (0, bAcc, (s, e) :: fAcc)) (bankWords, [], []) = (remBank, bankRev, remFreeRev) := hsp
  dsimp only at hRows ⊢
  rw [hsp] at hRows
  rw [hfold]
  dsimp only at hRows ⊢
  obtain ⟨hRem0, hFreeGe, hLenM, hIvs⟩ := hRows
  have hnotRem : ¬ remBank > 0 := by omega
  have hnotFree : ¬ (2 ^ (segVars - 6) > remFreeRev.reverse.foldl (fun acc (s, e) => acc + (e - s)) 0) :=
    Nat.not_lt_of_ge hFreeGe
  simp only [hnotRem, hnotFree, ↓reduceIte]
  let bRaw : Array (List Nat) :=
    remFreeRev.reverse.foldl (fun b (s, e) => Dsig.Spine.UniformZkByteCodec.alignedBlocksGo (e - s + 1) s e b)
      (Array.replicate (committedVars - 6 + 1) [])
  let buckets : Array (List Nat) := bRaw.map fun xs => xs.mergeSort (fun a b => decide (a ≤ b))
  have hFoldLen : ∀ (ivs : List (Nat × Nat)) (bs : Array (List Nat)),
      (∀ iv ∈ ivs, ∃ r, iv = (r * 2 ^ rowBits + 2 ^ padBits, (r + 1) * 2 ^ rowBits)) →
      bs.size = committedVars - 6 + 1 →
      let out := ivs.foldl (fun b (s, e) => Dsig.Spine.UniformZkByteCodec.alignedBlocksGo (e - s + 1) s e b) bs
      out.size = committedVars - 6 + 1 ∧
      ∀ k, (out.getD k []).length = (bs.getD k []).length + if padBits ≤ k ∧ k < rowBits then ivs.length else 0 := by
    intro ivs
    induction ivs with
    | nil => intro bs _ hsz; exact ⟨hsz, fun k => by simp⟩
    | cons iv rest ih =>
      intro bs hivs hsz
      obtain ⟨r, rfl⟩ := hivs iv List.mem_cons_self
      have hfuel : rowBits - padBits < (r + 1) * 2 ^ rowBits - (r * 2 ^ rowBits + 2 ^ padBits) + 1 := by
        have hsub : (r + 1) * 2 ^ rowBits - (r * 2 ^ rowBits + 2 ^ padBits) = 2 ^ rowBits - 2 ^ padBits := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hsub]
        have hpow : 2 ^ padBits + (rowBits - padBits) ≤ 2 ^ rowBits := by
          have h1 : ∀ d, d + 1 ≤ 2 ^ d := by
            intro d; induction d with
            | zero => decide
            | succ d ihd => rw [Nat.pow_succ]; omega
          have h2 := h1 (rowBits - padBits)
          have h3 : 2 ^ rowBits = 2 ^ padBits * 2 ^ (rowBits - padBits) := by
            rw [← Nat.pow_add]; congr 1; omega
          have h4 := Nat.two_pow_pos padBits
          have h5 : 2 ^ padBits * 1 + (rowBits - padBits) ≤ 2 ^ padBits * (rowBits - padBits + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            have : rowBits - padBits ≤ 2 ^ padBits * (rowBits - padBits) :=
              Nat.le_mul_of_pos_left _ h4
            omega
          have h6 : 2 ^ padBits * (rowBits - padBits + 1) ≤ 2 ^ padBits * 2 ^ (rowBits - padBits) :=
            Nat.mul_le_mul_left _ h2
          omega
        omega
      have hstep := alignedBlocksGo_row_lengths (committedVars - 6) rowBits r hrbW hrb64
        (rowBits - padBits) padBits _ bs (by omega) hfuel hsz
      have hrest := ih _ (fun q hq => hivs q (List.mem_cons_of_mem _ hq)) hstep.1
      refine ⟨hrest.1, fun k => ?_⟩
      change ((rest.foldl (fun b (s, e) => Dsig.Spine.UniformZkByteCodec.alignedBlocksGo (e - s + 1) s e b)
        (Dsig.Spine.UniformZkByteCodec.alignedBlocksGo ((r + 1) * 2 ^ rowBits - (r * 2 ^ rowBits + 2 ^ padBits) + 1)
          (r * 2 ^ rowBits + 2 ^ padBits) ((r + 1) * 2 ^ rowBits) bs)).getD k []).length = _
      rw [hrest.2 k, hstep.2 k]
      by_cases hk : padBits ≤ k ∧ k < rowBits <;> simp [hk] <;> omega
  have hEmptySz : (Array.replicate (committedVars - 6 + 1) ([] : List Nat)).size = committedVars - 6 + 1 :=
    Array.size_replicate
  have hRaw : bRaw.size = committedVars - 6 + 1 ∧
      ∀ k, (bRaw.getD k []).length =
        ((Array.replicate (committedVars - 6 + 1) ([] : List Nat)).getD k []).length +
        if padBits ≤ k ∧ k < rowBits then remFreeRev.reverse.length else 0 :=
    hFoldLen remFreeRev.reverse _ hIvs hEmptySz
  have hEmptyGet : ∀ k, (Array.replicate (committedVars - 6 + 1) ([] : List Nat)).getD k [] = [] := fun k => by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  have hBsz : buckets.size = committedVars - 6 + 1 := by
    dsimp only [buckets]; rw [Array.size_map]; exact hRaw.1
  have hBlen : ∀ k, (buckets.getD k []).length = if padBits ≤ k ∧ k < rowBits then M else 0 := by
    intro k
    have hmapLen : (buckets.getD k []).length = (bRaw.getD k []).length := by
      simp only [buckets, Array.getD_eq_getD_getElem?, Array.getElem?_map]
      cases hg : bRaw[k]? with
      | none => rfl
      | some xs => simp [List.length_mergeSort]
    rw [hmapLen, hRaw.2 k, hEmptyGet k, List.length_nil, Nat.zero_add, hLenM]
  have hemp : ∀ k, rowBits - 1 < k → buckets.getD k [] = [] := fun k hk =>
    List.eq_nil_of_length_eq_zero (by rw [hBlen k]; simp [show ¬ (padBits ≤ k ∧ k < rowBits) by omega])
  have hSome := placeLevels_two_tier_isSome (committedVars - 6) (rowBits - 1) (by omega) (by omega)
    (segVars - 6 - (rowBits - 1)) [0] buckets [] hBsz hemp (by
      rw [hBlen (rowBits - 1), hBlen (rowBits - 1 - 1)]
      simp only [show padBits ≤ rowBits - 1 ∧ rowBits - 1 < rowBits by omega,
        show padBits ≤ rowBits - 1 - 1 ∧ rowBits - 1 - 1 < rowBits by omega,
        List.length_singleton, Nat.one_mul]
      exact hCap)
  rw [show rowBits - 1 + (segVars - 6 - (rowBits - 1)) = segVars - 6 by omega] at hSome
  change (match Dsig.Spine.UniformZkByteCodec.placeLevels (committedVars - 6) (segVars - 6) [0] buckets [] with
    | none => none
    | some placed => some (⟨segVars, layoutBitVars, committedVars,
        placed.mergeSort (fun a b => decide (a.comWordOff ≤ b.comWordOff)),
        bankRev.reverse, bankWords⟩ : ReservedPlacement)).isSome = true
  cases hpl : Dsig.Spine.UniformZkByteCodec.placeLevels (committedVars - 6) (segVars - 6) [0] buckets [] with
  | none => rw [hpl] at hSome; cases hSome
  | some _ => rfl

/-! ### Instance 1: Shipped `Pool5Spend Everyday80` (`row_pool5_spend_everyday80`) -/

/-- Exact `UniformPlanConfig` for `Pool5Spend Everyday80` (`Offchain`). -/
def pool5SpendPlan : UniformPlanConfig :=
  ⟨row_pool5_spend_everyday80, 5, 16, 7⟩

/-- Exact `ReservedPlacement` computed by `UniformZkByteCodec.placeWithReserved` for
`Pool5Spend` (`segVars = 20`, `layoutBitVars = 20`, `copSlots = 149`, `bankWords = 955`). -/
def pool5SpendReserved : ReservedPlacement :=
  (placeWithReserved 20 20 21 48 9 7 955).getD ⟨20, 20, 21, [], [], 0⟩

/-- Exact coprocessor mask blocks of `Pool5Spend`: `WordAndCo` (`104` sends + `1` product = `107`
slots `[0, 107)`) followed by `Wiring` (`42` sends + `0` products = `42` slots `[107, 149)`). -/
def pool5SpendCopBlocks : List HiddenRun.Block :=
  [⟨0, 104, 1⟩, ⟨107, 42, 0⟩]

private theorem pool5Spend_remFree_eq :
    (reserveBankSplit 48 9 7 955).2.2.reverse =
      (List.range 45).map fun i => ((i + 3) * 2 ^ 9 + 2 ^ 7, (i + 4) * 2 ^ 9) := by
  decide

private theorem pool5Spend_placeWithReserved_some :
    placeWithReserved 20 20 21 48 9 7 955 = some pool5SpendReserved := by
  have hSome : (placeWithReserved 20 20 21 48 9 7 955).isSome = true := by
    apply placeWithReserved_isSome_of_rows 20 20 21 48 9 7 955 45
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨by decide, by decide, by decide, fun iv hiv => ?_⟩
    rw [pool5Spend_remFree_eq] at hiv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hiv
    exact ⟨i + 3, rfl⟩
  cases h : placeWithReserved 20 20 21 48 9 7 955 with
  | none => rw [h] at hSome; cases hSome
  | some rp => simp [pool5SpendReserved, h]

theorem pool5Spend_everyday80_width : width row_pool5_spend_everyday80 = 7 := by decide

set_option exponentiation.threshold 512 in
/-- `UniformZkByteVerify.resolveUniformPlan .offchain 20 20 149 .everyday80` selects the exact
shipped `Pool5Spend Everyday80` plan (`row_pool5_spend_everyday80`) and `pool5SpendReserved`,
with `B_rows = 3` and `BankPlacementOk = true` proved structurally (by kernel reduction and layout lemmas). -/
theorem pool5Spend_everyday80_resolved :
    resolveUniformPlan .offchain 20 20 149 .everyday80 = some (pool5SpendPlan, pool5SpendReserved) ∧
    pool5SpendPlan.row = row_pool5_spend_everyday80 ∧
    BankPlacementOk pool5SpendPlan pool5SpendReserved 3 149 = true ∧
    BlocksConsecutiveInside 149 pool5SpendCopBlocks = true := by
  have hBankOk : BankPlacementOk pool5SpendPlan pool5SpendReserved 3 149 = true := by
    apply placeWithReserved_bankPlacementOk 5 pool5SpendPlan 20 20 3 149 pool5SpendReserved
      (by decide) (by decide) (by decide) (by decide) pool5Spend_placeWithReserved_some
    refine ⟨by decide, by decide, by decide, fun iv hiv => ?_⟩
    change iv ∈ (reserveBankSplit 48 9 7 955).2.2.reverse at hiv
    rw [pool5Spend_remFree_eq] at hiv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hiv
    rw [List.mem_range] at hi
    exact ⟨i + 3, by omega, by change i + 3 < 48; omega, rfl⟩
  have hBankRanges : pool5SpendReserved.bankRanges = [(128, 384), (640, 384), (1152, 187)] := by
    rw [placeWithReserved_bankRanges 20 20 21 48 9 7 955 pool5SpendReserved pool5Spend_placeWithReserved_some]
    decide
  have hPop : Dsig.Spine.UniformZkByteCodec.popcountNat
      (Dsig.Spine.UniformZkByteCodec.bankIndexMask pool5SpendReserved) ≤ 22 := by
    unfold Dsig.Spine.UniformZkByteCodec.bankIndexMask
    rw [hBankRanges]
    decide +kernel
  have hRes : resolveUniformPlan .offchain 20 20 149 .everyday80 = some (pool5SpendPlan, pool5SpendReserved) := by
    unfold resolveUniformPlan
    dsimp only
    rw [show max 20 16 = 20 by decide, show 41 - 20 = 21 by decide]
    unfold Dsig.Spine.UniformZkByteVerify.resolveUniformPlanGo
    have h20 : Dsig.Spine.UniformZkByteVerify.uniformPlanCandidates .offchain 20 .everyday80 =
        [⟨⟨20, .everyday80, 3, [5], 9, 12, 381697, 876, 19458, 112⟩, 5, 16, 7⟩] := by decide
    have h20None : Dsig.Spine.UniformZkByteVerify.placePlan 20 20 149 20
        ⟨⟨20, .everyday80, 3, [5], 9, 12, 381697, 876, 19458, 112⟩, 5, 16, 7⟩ = none := by
      unfold Dsig.Spine.UniformZkByteVerify.placePlan
      change (placeWithReserved 20 20 20 16 9 7 945).bind _ = none
      rw [placeWithReserved_none_of_small 20 20 20 16 9 7 945 (Or.inr (by decide))]
      rfl
    rw [h20, List.findSome?_cons, h20None]; dsimp only
    rw [List.findSome?_nil]
    unfold Dsig.Spine.UniformZkByteVerify.resolveUniformPlanGo
    have h21 : Dsig.Spine.UniformZkByteVerify.uniformPlanCandidates .offchain 21 .everyday80 =
        [⟨⟨21, .everyday80, 3, [5, 2], 8, 12, 386561, 265, 4250, 113⟩, 5, 16, 7⟩, pool5SpendPlan] := by decide
    have h21aNone : Dsig.Spine.UniformZkByteVerify.placePlan 20 20 149 21
        ⟨⟨21, .everyday80, 3, [5, 2], 8, 12, 386561, 265, 4250, 113⟩, 5, 16, 7⟩ = none := by
      unfold Dsig.Spine.UniformZkByteVerify.placePlan
      change (placeWithReserved 20 20 21 16 10 7 955).bind _ = none
      rw [placeWithReserved_none_of_small 20 20 21 16 10 7 955 (Or.inr (by decide))]
      rfl
    rw [h21, List.findSome?_cons, h21aNone]; dsimp only
    rw [List.findSome?_cons]
    have h21b : Dsig.Spine.UniformZkByteVerify.placePlan 20 20 149 21 pool5SpendPlan = some pool5SpendReserved := by
      unfold Dsig.Spine.UniformZkByteVerify.placePlan
      change (placeWithReserved 20 20 21 48 9 7 955).bind _ = some pool5SpendReserved
      rw [pool5Spend_placeWithReserved_some]
      simp [hPop]
    rw [h21b]; rfl
  exact ⟨hRes, rfl, hBankOk, by decide⟩

/-- Concrete `ShippedZku1Context` at the shipped `Pool5Spend Everyday80` plan
(`row_pool5_spend_everyday80`, `B_rows = 3`, `copSlots = 149`, `deg = 2`, `mults = 43`). -/
noncomputable def pool5SpendEveryday80Context [Permutation] {Shape PubIo Witness : Type}
    (pub : ShippedPublicCoins 21 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData pool5SpendPlan pool5SpendReserved
      ⟨row_pool5_spend_everyday80, pieceLinClaims pool5SpendReserved pub.claimPts, pub.gammaB, pub.batchPt⟩
      149 pool5SpendCopBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf) :
    ShippedZku1Context (Fin 5) Shape PubIo Witness LaterStageCoins LaterStagesOut :=
  mkShippedContext pool5SpendPlan pool5SpendReserved 3 149 2 43 pool5SpendCopBlocks
    rfl (by decide)
    pool5Spend_everyday80_resolved.2.2.1
    pool5Spend_everyday80_resolved.2.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust

/-- For valid witnesses satisfying `RustCoprocessorClaimsMatchData`, constructs the two-sided inverse
bijection on both the legacy `ShippedZku1Tape` and the exact finite `ShippedFinTape`
(`width row_pool5_spend_everyday80 = 7` via `pool5Spend_everyday80_width`). -/
theorem pool5Spend_everyday80_two_witness_bijection [Permutation] {Shape PubIo Witness : Type}
    (pub : ShippedPublicCoins 21 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData pool5SpendPlan pool5SpendReserved
      ⟨row_pool5_spend_everyday80, pieceLinClaims pool5SpendReserved pub.claimPts, pub.gammaB, pub.batchPt⟩
      149 pool5SpendCopBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf)
    (stmt : PublicStatement Shape PubIo) (coins : LaterStageCoins) (w0 w1 : Witness)
    (hw0 : validWitness stmt w0) (hw1 : validWitness stmt w1) :
    let ctx := pool5SpendEveryday80Context pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust
    (∃ (φ₀₁ φ₁₀ : ShippedZku1Tape 64 16 (width row_pool5_spend_everyday80) →
                  ShippedZku1Tape 64 16 (width row_pool5_spend_everyday80)),
      (∀ t, φ₁₀ (φ₀₁ t) = t) ∧ (∀ t, φ₀₁ (φ₁₀ t) = t) ∧
      Function.Injective φ₀₁ ∧ Function.Surjective φ₀₁ ∧
      (∀ t, ctx.proverOut coins w0 w1 t = ctx.proverOut coins w1 w0 (φ₀₁ t))) ∧
    (∃ (ψ₀₁ ψ₁₀ : ShippedFinTape 149 21 64 16 9 (width row_pool5_spend_everyday80) →
                  ShippedFinTape 149 21 64 16 9 (width row_pool5_spend_everyday80)),
      (∀ t, ψ₁₀ (ψ₀₁ t) = t) ∧ (∀ t, ψ₀₁ (ψ₁₀ t) = t) ∧
      Function.Injective ψ₀₁ ∧ Function.Surjective ψ₀₁ ∧
      (∀ t, ctx.proverOut coins w0 w1 (embedFinTape t) = ctx.proverOut coins w1 w0 (embedFinTape (ψ₀₁ t)))) := by
  intro ctx
  refine ⟨ctx.shipped_zku1_two_witness_bijection stmt coins w0 w1 hw0 hw1,
    shipped_zku1_fin_two_witness_bijection ctx 149
      (fun _ a b _ _ => copRunsOf_inside pool5Spend_everyday80_resolved.2.2.2 prodChallenge clearOf a b)
      stmt coins w0 w1 hw0 hw1⟩

/-- Exact `pRHL` zero statistical distance (`TV = 0`) over the constructive finite uniform masking tape
for the shipped `Pool5Spend Everyday80` plan, given the witness and claim hypotheses. -/
theorem pool5Spend_everyday80_prhl_zero_dist [Permutation] {Shape PubIo Witness : Type}
    (pub : ShippedPublicCoins 21 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData pool5SpendPlan pool5SpendReserved
      ⟨row_pool5_spend_everyday80, pieceLinClaims pool5SpendReserved pub.claimPts, pub.gammaB, pub.batchPt⟩
      149 pool5SpendCopBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf)
    (stmt : PublicStatement Shape PubIo) (coins : LaterStageCoins) (w0 w1 : Witness)
    (hw0 : validWitness stmt w0) (hw1 : validWitness stmt w1) :
    let ctx := pool5SpendEveryday80Context pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust
    let N := finTapeSizeAt bin320 149 21 64 16 9 (width row_pool5_spend_everyday80)
    PrhlTriple N
      (finProverDist ctx 149 coins w0 w0)
      (finProverDist ctx 149 coins w1 w1) Eq 0 ∧
    PrhlCoupling N N
      (finProverDist ctx 149 coins w0 w0)
      (finProverDist ctx 149 coins w1 w1) Eq 0 ∧
    ∀ D : Option (ShippedZku1View 21 6 LaterStagesOut) → Bool,
      natAbsDiff
        ((finProverDist ctx 149 coins w0 w0).mass D)
        ((finProverDist ctx 149 coins w1 w1).mass D) = 0 :=
  fin_prhl_of_copRunsOf
    (pool5SpendEveryday80Context pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust) pool5SpendCopBlocks prodChallenge clearOf rfl
    149
    (fun _ a b _ _ => copRunsOf_inside pool5Spend_everyday80_resolved.2.2.2 prodChallenge clearOf a b)
    stmt coins w0 w1 hw0 hw1

/-- Zero witness-dependent retry leakage at `Pool5Spend Everyday80`. -/
theorem pool5Spend_everyday80_zero_retry_leakage [Permutation] {Shape PubIo Witness : Type}
    (pub : ShippedPublicCoins 21 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData pool5SpendPlan pool5SpendReserved
      ⟨row_pool5_spend_everyday80, pieceLinClaims pool5SpendReserved pub.claimPts, pub.gammaB, pub.batchPt⟩
      149 pool5SpendCopBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf)
    (coins : LaterStageCoins) (w0 w1 wRef0 wRef1 : Witness)
    (t0 t1 : ShippedZku1Tape 64 16 (width row_pool5_spend_everyday80)) :
    let ctx := pool5SpendEveryday80Context pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust
    (ctx.proverOut coins w0 wRef0 t0).isSome = (ctx.proverOut coins w1 wRef1 t1).isSome :=
  (pool5SpendEveryday80Context pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust).shipped_zku1_zero_retry_leakage
    coins w0 w1 wRef0 wRef1 t0 t1

/-- Non-degeneracy at `Pool5Spend Everyday80`: whenever the 5 public coin checks pass
(`ctx.runtimeChecksOk`), `proverOut` produces distinct accepting views `some v₁ ≠ some v₂`. -/
theorem pool5Spend_everyday80_nondegenerate_of_checks [Permutation] {Shape PubIo Witness : Type}
    (pub : ShippedPublicCoins 21 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData pool5SpendPlan pool5SpendReserved
      ⟨row_pool5_spend_everyday80, pieceLinClaims pool5SpendReserved pub.claimPts, pub.gammaB, pub.batchPt⟩
      149 pool5SpendCopBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf)
    (hOk : (pool5SpendEveryday80Context pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust).runtimeChecksOk)
    (coins : LaterStageCoins) (w0 w1 : Witness) :
    let ctx := pool5SpendEveryday80Context pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust
    ∃ (t₁ t₂ : ShippedFinTape 149 21 64 16 9 (width row_pool5_spend_everyday80))
      (v₁ v₂ : ShippedZku1View 21 6 LaterStagesOut),
      ctx.proverOut coins w0 w1 (embedFinTape t₁) = some v₁ ∧
      ctx.proverOut coins w0 w1 (embedFinTape t₂) = some v₂ ∧
      v₁ ≠ v₂ :=
  shipped_zku1_fin_proverOut_nondegenerate_of_checks
    (pool5SpendEveryday80Context pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust)
    149 (by change 0 < 21; decide) hOk coins w0 w1

/-! ### Instance 2: Shipped `FlowAdmission Everyday80` (`row_flow_admit_everyday80`) -/

/-- Exact `UniformPlanConfig` for `FlowAdmission Everyday80` (`Chain`). -/
def flowAdmissionPlan : UniformPlanConfig :=
  ⟨row_flow_admit_everyday80, 5, 16, 7⟩

/-- Baseline single-segment `ReservedPlacement` resolved by `placeWithReserved` for `bv = 24`
(`segVars = 23`, `layoutBitVars = 23`, `copSlots = 173`, `bankWords = 5 * (173 + 48) = 1105`). -/
def flowAdmissionSingleSegReserved : ReservedPlacement :=
  (placeWithReserved 23 23 24 48 12 7 1105).getD ⟨23, 23, 24, [], [], 0⟩

def flowAdmissionSingleSegCopBlocks : List HiddenRun.Block :=
  [⟨0, 122, 1⟩, ⟨125, 48, 0⟩]

private theorem flowAdmission_singleSeg_remFree_eq :
    (reserveBankSplit 48 12 7 1105).2.2.reverse =
      (List.range 47).map fun i => ((i + 1) * 2 ^ 12 + 2 ^ 7, (i + 2) * 2 ^ 12) := by
  decide

private theorem flowAdmission_singleSeg_placeWithReserved_some :
    placeWithReserved 23 23 24 48 12 7 1105 = some flowAdmissionSingleSegReserved := by
  have hSome : (placeWithReserved 23 23 24 48 12 7 1105).isSome = true := by
    apply placeWithReserved_isSome_of_rows 23 23 24 48 12 7 1105 47
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨by decide, by decide, by decide, fun iv hiv => ?_⟩
    rw [flowAdmission_singleSeg_remFree_eq] at hiv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hiv
    exact ⟨i + 1, rfl⟩
  cases h : placeWithReserved 23 23 24 48 12 7 1105 with
  | none => rw [h] at hSome; cases hSome
  | some rp => simp [flowAdmissionSingleSegReserved, h]

theorem flowAdmission_everyday80_width : width row_flow_admit_everyday80 = 7 := by decide

set_option exponentiation.threshold 512 in
/-- `UniformZkByteVerify.resolveUniformPlan .chain 23 23 173 .everyday80` selects the exact
shipped `FlowAdmission Everyday80` row (`row_flow_admit_everyday80`) with `B_rows = 1` and
`BankPlacementOk = true` proved structurally (by kernel reduction and layout lemmas). -/
theorem flowAdmission_singleSeg_everyday80_resolved :
    resolveUniformPlan .chain 23 23 173 .everyday80 = some (flowAdmissionPlan, flowAdmissionSingleSegReserved) ∧
    flowAdmissionPlan.row = row_flow_admit_everyday80 ∧
    BankPlacementOk flowAdmissionPlan flowAdmissionSingleSegReserved 1 173 = true ∧
    BlocksConsecutiveInside 173 flowAdmissionSingleSegCopBlocks = true := by
  have hBankOk : BankPlacementOk flowAdmissionPlan flowAdmissionSingleSegReserved 1 173 = true := by
    apply placeWithReserved_bankPlacementOk 5 flowAdmissionPlan 23 23 1 173 flowAdmissionSingleSegReserved
      (by decide) (by decide) (by decide) (by decide) flowAdmission_singleSeg_placeWithReserved_some
    refine ⟨by decide, by decide, by decide, fun iv hiv => ?_⟩
    change iv ∈ (reserveBankSplit 48 12 7 1105).2.2.reverse at hiv
    rw [flowAdmission_singleSeg_remFree_eq] at hiv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hiv
    rw [List.mem_range] at hi
    exact ⟨i + 1, by omega, by change i + 1 < 48; omega, rfl⟩
  have hBankRanges : flowAdmissionSingleSegReserved.bankRanges = [(128, 1105)] := by
    rw [placeWithReserved_bankRanges 23 23 24 48 12 7 1105 flowAdmissionSingleSegReserved
      flowAdmission_singleSeg_placeWithReserved_some]
    decide
  have hPop : Dsig.Spine.UniformZkByteCodec.popcountNat
      (Dsig.Spine.UniformZkByteCodec.bankIndexMask flowAdmissionSingleSegReserved) ≤ 22 := by
    unfold Dsig.Spine.UniformZkByteCodec.bankIndexMask
    rw [hBankRanges]
    decide +kernel
  have hRes : resolveUniformPlan .chain 23 23 173 .everyday80 =
      some (flowAdmissionPlan, flowAdmissionSingleSegReserved) := by
    unfold resolveUniformPlan
    dsimp only
    rw [show max 23 16 = 23 by decide, show 41 - 23 = 18 by decide]
    unfold Dsig.Spine.UniformZkByteVerify.resolveUniformPlanGo
    have h23 : Dsig.Spine.UniformZkByteVerify.uniformPlanCandidates .chain 23 .everyday80 =
        [⟨⟨23, .everyday80, 4, [5, 3], 9, 20, 270465, 3440, 116081, 81⟩, 5, 16, 7⟩,
         ⟨⟨23, .everyday80, 4, [6, 2], 9, 20, 270465, 3440, 116081, 81⟩, 5, 16, 7⟩] := by decide
    have h23aNone : Dsig.Spine.UniformZkByteVerify.placePlan 23 23 173 23
        ⟨⟨23, .everyday80, 4, [5, 3], 9, 20, 270465, 3440, 116081, 81⟩, 5, 16, 7⟩ = none := by
      unfold Dsig.Spine.UniformZkByteVerify.placePlan
      change (placeWithReserved 23 23 23 16 12 7 1095).bind _ = none
      rw [placeWithReserved_none_of_small 23 23 23 16 12 7 1095 (Or.inr (by decide))]
      rfl
    have h23bNone : Dsig.Spine.UniformZkByteVerify.placePlan 23 23 173 23
        ⟨⟨23, .everyday80, 4, [6, 2], 9, 20, 270465, 3440, 116081, 81⟩, 5, 16, 7⟩ = none := by
      unfold Dsig.Spine.UniformZkByteVerify.placePlan
      change (placeWithReserved 23 23 23 48 11 7 1095).bind _ = none
      rw [placeWithReserved_none_of_small 23 23 23 48 11 7 1095 (Or.inr (by decide))]
      rfl
    rw [h23, List.findSome?_cons, h23aNone]; dsimp only [Option.map]
    rw [List.findSome?_cons, h23bNone]; dsimp only [Option.map]
    rw [List.findSome?_nil]
    unfold Dsig.Spine.UniformZkByteVerify.resolveUniformPlanGo
    have h24 : Dsig.Spine.UniformZkByteVerify.uniformPlanCandidates .chain 24 .everyday80 =
        [⟨⟨24, .everyday80, 4, [5, 3, 2], 8, 20, 274177, 419, 10153, 82⟩, 5, 16, 7⟩, flowAdmissionPlan] := by decide
    have h24aNone : Dsig.Spine.UniformZkByteVerify.placePlan 23 23 173 24
        ⟨⟨24, .everyday80, 4, [5, 3, 2], 8, 20, 274177, 419, 10153, 82⟩, 5, 16, 7⟩ = none := by
      unfold Dsig.Spine.UniformZkByteVerify.placePlan
      change (placeWithReserved 23 23 24 16 13 7 1105).bind _ = none
      rw [placeWithReserved_none_of_small 23 23 24 16 13 7 1105 (Or.inr (by decide))]
      rfl
    rw [h24, List.findSome?_cons, h24aNone]; dsimp only
    rw [List.findSome?_cons]
    have h24b : Dsig.Spine.UniformZkByteVerify.placePlan 23 23 173 24 flowAdmissionPlan =
        some flowAdmissionSingleSegReserved := by
      unfold Dsig.Spine.UniformZkByteVerify.placePlan
      change (placeWithReserved 23 23 24 48 12 7 1105).bind _ = some flowAdmissionSingleSegReserved
      rw [flowAdmission_singleSeg_placeWithReserved_some]
      simp [hPop]
    rw [h24b]; rfl
  exact ⟨hRes, rfl, hBankOk, by decide⟩

/-- Geometry required of a proposed representation of FlowAdmission. This checks
the bank and data rows and exact coverage by coprocessor blocks. It does not
derive the layout from Rust, or relate the single logical segment used in
`pieceLinClaims` to the words and multiplication masks of the production circuit. -/
def RustFlowAdmissionMultiSegmentLayout
    (rp : ReservedPlacement) (B_rows copSlots : Nat) (copBlocks : List HiddenRun.Block)
    (plan : UniformPlanConfig := flowAdmissionPlan) : Prop :=
  B_rows ≤ 48 ∧
  BankPlacementOk plan rp B_rows copSlots = true ∧
  BlocksConsecutiveInside copSlots copBlocks = true

/-- Concrete `ShippedZku1Context` at the shipped `FlowAdmission Everyday80` plan
(`row_flow_admit_everyday80`, `deg = 2`, `mults = 43`). -/
noncomputable def flowAdmissionEveryday80Context [Permutation] {Shape PubIo Witness : Type}
    (rp : ReservedPlacement) (B_rows copSlots : Nat) (copBlocks : List HiddenRun.Block)
    (hLayout : RustFlowAdmissionMultiSegmentLayout rp B_rows copSlots copBlocks)
    (pub : ShippedPublicCoins 24 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData flowAdmissionPlan rp
      ⟨row_flow_admit_everyday80, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
      copSlots copBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf) :
    ShippedZku1Context (Fin 5) Shape PubIo Witness LaterStageCoins LaterStagesOut :=
  mkShippedContext flowAdmissionPlan rp B_rows copSlots 2 43 copBlocks
    rfl (by decide)
    hLayout.2.1
    hLayout.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hLayout.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust

/-- For valid witnesses, given `RustFlowAdmissionMultiSegmentLayout` and
`RustCoprocessorClaimsMatchData`, constructs the two-sided inverse bijection on both the legacy
`ShippedZku1Tape` and the exact finite `ShippedFinTape`
(`width row_flow_admit_everyday80 = 7` via `flowAdmission_everyday80_width`). -/
theorem flowAdmission_everyday80_two_witness_bijection [Permutation] {Shape PubIo Witness : Type}
    (rp : ReservedPlacement) (B_rows copSlots : Nat) (copBlocks : List HiddenRun.Block)
    (hLayout : RustFlowAdmissionMultiSegmentLayout rp B_rows copSlots copBlocks)
    (pub : ShippedPublicCoins 24 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData flowAdmissionPlan rp
      ⟨row_flow_admit_everyday80, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
      copSlots copBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf)
    (stmt : PublicStatement Shape PubIo) (coins : LaterStageCoins) (w0 w1 : Witness)
    (hw0 : validWitness stmt w0) (hw1 : validWitness stmt w1) :
    let ctx := flowAdmissionEveryday80Context rp B_rows copSlots copBlocks hLayout pub
      copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust
    (∃ (φ₀₁ φ₁₀ : ShippedZku1Tape 64 16 (width row_flow_admit_everyday80) →
                  ShippedZku1Tape 64 16 (width row_flow_admit_everyday80)),
      (∀ t, φ₁₀ (φ₀₁ t) = t) ∧ (∀ t, φ₀₁ (φ₁₀ t) = t) ∧
      Function.Injective φ₀₁ ∧ Function.Surjective φ₀₁ ∧
      (∀ t, ctx.proverOut coins w0 w1 t = ctx.proverOut coins w1 w0 (φ₀₁ t))) ∧
    (∃ (ψ₀₁ ψ₁₀ : ShippedFinTape copSlots 24 64 16 12 (width row_flow_admit_everyday80) →
                  ShippedFinTape copSlots 24 64 16 12 (width row_flow_admit_everyday80)),
      (∀ t, ψ₁₀ (ψ₀₁ t) = t) ∧ (∀ t, ψ₀₁ (ψ₁₀ t) = t) ∧
      Function.Injective ψ₀₁ ∧ Function.Surjective ψ₀₁ ∧
      (∀ t, ctx.proverOut coins w0 w1 (embedFinTape t) = ctx.proverOut coins w1 w0 (embedFinTape (ψ₀₁ t)))) := by
  intro ctx
  refine ⟨ctx.shipped_zku1_two_witness_bijection stmt coins w0 w1 hw0 hw1,
    shipped_zku1_fin_two_witness_bijection ctx copSlots
      (fun _ a b _ _ => copRunsOf_inside hLayout.2.2 prodChallenge clearOf a b)
      stmt coins w0 w1 hw0 hw1⟩

/-- Exact `pRHL` zero statistical distance (`TV = 0`) over the constructive finite uniform masking tape
for the `FlowAdmission Everyday80` plan, given valid witnesses,
`RustFlowAdmissionMultiSegmentLayout` and `RustCoprocessorClaimsMatchData`. -/
theorem flowAdmission_everyday80_prhl_zero_dist [Permutation] {Shape PubIo Witness : Type}
    (rp : ReservedPlacement) (B_rows copSlots : Nat) (copBlocks : List HiddenRun.Block)
    (hLayout : RustFlowAdmissionMultiSegmentLayout rp B_rows copSlots copBlocks)
    (pub : ShippedPublicCoins 24 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData flowAdmissionPlan rp
      ⟨row_flow_admit_everyday80, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
      copSlots copBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf)
    (stmt : PublicStatement Shape PubIo) (coins : LaterStageCoins) (w0 w1 : Witness)
    (hw0 : validWitness stmt w0) (hw1 : validWitness stmt w1) :
    let ctx := flowAdmissionEveryday80Context rp B_rows copSlots copBlocks hLayout pub
      copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust
    let N := finTapeSizeAt bin320 copSlots 24 64 16 12 (width row_flow_admit_everyday80)
    PrhlTriple N
      (finProverDist ctx copSlots coins w0 w0)
      (finProverDist ctx copSlots coins w1 w1) Eq 0 ∧
    PrhlCoupling N N
      (finProverDist ctx copSlots coins w0 w0)
      (finProverDist ctx copSlots coins w1 w1) Eq 0 ∧
    ∀ D : Option (ShippedZku1View 24 6 LaterStagesOut) → Bool,
      natAbsDiff
        ((finProverDist ctx copSlots coins w0 w0).mass D)
        ((finProverDist ctx copSlots coins w1 w1).mass D) = 0 :=
  fin_prhl_of_copRunsOf
    (flowAdmissionEveryday80Context rp B_rows copSlots copBlocks hLayout pub
      copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust) copBlocks prodChallenge clearOf rfl
    copSlots
    (fun _ a b _ _ => copRunsOf_inside hLayout.2.2 prodChallenge clearOf a b)
    stmt coins w0 w1 hw0 hw1

/-- Zero witness-dependent retry leakage at `FlowAdmission Everyday80`. -/
theorem flowAdmission_everyday80_zero_retry_leakage [Permutation] {Shape PubIo Witness : Type}
    (rp : ReservedPlacement) (B_rows copSlots : Nat) (copBlocks : List HiddenRun.Block)
    (hLayout : RustFlowAdmissionMultiSegmentLayout rp B_rows copSlots copBlocks)
    (pub : ShippedPublicCoins 24 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData flowAdmissionPlan rp
      ⟨row_flow_admit_everyday80, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
      copSlots copBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf)
    (coins : LaterStageCoins) (w0 w1 wRef0 wRef1 : Witness)
    (t0 t1 : ShippedZku1Tape 64 16 (width row_flow_admit_everyday80)) :
    let ctx := flowAdmissionEveryday80Context rp B_rows copSlots copBlocks hLayout pub
      copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust
    (ctx.proverOut coins w0 wRef0 t0).isSome = (ctx.proverOut coins w1 wRef1 t1).isSome :=
  (flowAdmissionEveryday80Context rp B_rows copSlots copBlocks hLayout pub
    copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust).shipped_zku1_zero_retry_leakage
    coins w0 w1 wRef0 wRef1 t0 t1

/-- Non-degeneracy at `FlowAdmission Everyday80`: whenever the 5 public coin checks pass
(`ctx.runtimeChecksOk`), `proverOut` produces distinct accepting views `some v₁ ≠ some v₂`. -/
theorem flowAdmission_everyday80_nondegenerate_of_checks [Permutation] {Shape PubIo Witness : Type}
    (rp : ReservedPlacement) (B_rows copSlots : Nat) (copBlocks : List HiddenRun.Block)
    (hLayout : RustFlowAdmissionMultiSegmentLayout rp B_rows copSlots copBlocks)
    (pub : ShippedPublicCoins 24 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData flowAdmissionPlan rp
      ⟨row_flow_admit_everyday80, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
      copSlots copBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf)
    (hOk : (flowAdmissionEveryday80Context rp B_rows copSlots copBlocks hLayout pub
      copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust).runtimeChecksOk)
    (coins : LaterStageCoins) (w0 w1 : Witness) :
    let ctx := flowAdmissionEveryday80Context rp B_rows copSlots copBlocks hLayout pub
      copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust
    ∃ (t₁ t₂ : ShippedFinTape copSlots 24 64 16 12 (width row_flow_admit_everyday80))
      (v₁ v₂ : ShippedZku1View 24 6 LaterStagesOut),
      ctx.proverOut coins w0 w1 (embedFinTape t₁) = some v₁ ∧
      ctx.proverOut coins w0 w1 (embedFinTape t₂) = some v₂ ∧
      v₁ ≠ v₂ :=
  shipped_zku1_fin_proverOut_nondegenerate_of_checks
    (flowAdmissionEveryday80Context rp B_rows copSlots copBlocks hLayout pub
      copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust)
    copSlots (by change 0 < 24; decide) hOk coins w0 w1

/-! ## Standard128 wallet contexts

The spend uses one bank row and 32 rows in all. Admission uses 64 rows.
Both have eight pad bits. The counts of multiples below come from the
verifier's checkShape for one claim, with 5 or 6 initial folds. -/

def pool5SpendStandardPlan : UniformPlanConfig :=
  ⟨row_pool5_spend_standard128, 1, 16, 8⟩

def flowAdmissionStandardPlan : UniformPlanConfig :=
  ⟨row_flow_admit_standard128, 1, 16, 8⟩

theorem wallet_check_shapes :
    pool5SpendPlan.checkShape 1 112 = some (2, 43, 8) ∧
    flowAdmissionPlan.checkShape 1 81 = some (2, 43, 7) ∧
    pool5SpendStandardPlan.checkShape 1 176 = some (2, 41, 8) ∧
    flowAdmissionStandardPlan.checkShape 1 174 = some (2, 43, 8) := by decide

def pool5SpendStandardReserved : ReservedPlacement :=
  (placeWithReserved 20 20 22 16 11 8 965).getD ⟨20, 20, 22, [], [], 0⟩

private theorem standard_remFree :
    (reserveBankSplit 16 11 8 965).2.2.reverse =
      (List.range 15).map fun i => ((i + 1) * 2 ^ 11 + 2 ^ 8, (i + 2) * 2 ^ 11) := by
  decide

private theorem standard_placed :
    placeWithReserved 20 20 22 16 11 8 965 = some pool5SpendStandardReserved := by
  have hSome : (placeWithReserved 20 20 22 16 11 8 965).isSome = true := by
    apply placeWithReserved_isSome_of_rows 20 20 22 16 11 8 965 15
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨by decide, by decide, by decide, fun iv hiv => ?_⟩
    rw [standard_remFree] at hiv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hiv
    exact ⟨i + 1, rfl⟩
  cases h : placeWithReserved 20 20 22 16 11 8 965 with
  | none => rw [h] at hSome; cases hSome
  | some rp => simp [pool5SpendStandardReserved, h]

set_option exponentiation.threshold 1024 in
theorem pool5Spend_standard128_resolved :
    resolveUniformPlan .offchain 20 20 149 .standard128 =
      some (pool5SpendStandardPlan, pool5SpendStandardReserved) ∧
    BankPlacementOk pool5SpendStandardPlan pool5SpendStandardReserved 1 149 = true := by
  constructor
  · have hr : pool5SpendStandardReserved.bankRanges = [(256, 965)] := by
      rw [placeWithReserved_bankRanges 20 20 22 16 11 8 965 pool5SpendStandardReserved standard_placed]
      decide
    have hPop : Dsig.Spine.UniformZkByteCodec.popcountNat
        (Dsig.Spine.UniformZkByteCodec.bankIndexMask pool5SpendStandardReserved) ≤ 22 := by
      unfold Dsig.Spine.UniformZkByteCodec.bankIndexMask
      rw [hr]
      decide +kernel
    have h20 : Dsig.Spine.UniformZkByteVerify.uniformPlanCandidates .offchain 20 .standard128 =
        [⟨⟨20, .qrom128, 3, [5], 9, 16, 381697, 876, 19458, 176⟩, 1, 16, 8⟩] := by decide
    have h21 : Dsig.Spine.UniformZkByteVerify.uniformPlanCandidates .offchain 21 .standard128 =
        [⟨⟨21, .qrom128, 3, [5], 10, 18, 378369, 315402, 9771902, 174⟩, 1, 16, 8⟩] := by decide
    have h22 : Dsig.Spine.UniformZkByteVerify.uniformPlanCandidates .offchain 22 .standard128 =
        [pool5SpendStandardPlan,
          ⟨⟨22, .qrom128, 3, [6], 10, 16, 378369, 315402, 9771902, 175⟩, 1, 16, 8⟩] := by decide
    have h20None : Dsig.Spine.UniformZkByteVerify.placePlan 20 20 149 20
        ⟨⟨20, .qrom128, 3, [5], 9, 16, 381697, 876, 19458, 176⟩, 1, 16, 8⟩ = none := by
      unfold Dsig.Spine.UniformZkByteVerify.placePlan
      change (placeWithReserved 20 20 20 16 9 8 945).bind _ = none
      rw [placeWithReserved_none_of_small 20 20 20 16 9 8 945 (Or.inr (by decide))]
      rfl
    have h21None : Dsig.Spine.UniformZkByteVerify.placePlan 20 20 149 21
        ⟨⟨21, .qrom128, 3, [5], 10, 18, 378369, 315402, 9771902, 174⟩, 1, 16, 8⟩ = none := by
      unfold Dsig.Spine.UniformZkByteVerify.placePlan
      change (placeWithReserved 20 20 21 16 10 8 955).bind _ = none
      rw [placeWithReserved_none_of_small 20 20 21 16 10 8 955 (Or.inr (by decide))]
      rfl
    have h22Some : Dsig.Spine.UniformZkByteVerify.placePlan 20 20 149 22 pool5SpendStandardPlan =
        some pool5SpendStandardReserved := by
      unfold Dsig.Spine.UniformZkByteVerify.placePlan
      change (placeWithReserved 20 20 22 16 11 8 965).bind _ = some pool5SpendStandardReserved
      rw [standard_placed]
      simp [hPop]
    unfold resolveUniformPlan
    dsimp only
    rw [show max 20 16 = 20 by decide, show 41 - 20 = 21 by decide]
    unfold Dsig.Spine.UniformZkByteVerify.resolveUniformPlanGo
    rw [h20, List.findSome?_cons, h20None]; dsimp only
    rw [List.findSome?_nil]
    unfold Dsig.Spine.UniformZkByteVerify.resolveUniformPlanGo
    rw [h21, List.findSome?_cons, h21None]; dsimp only
    rw [List.findSome?_nil]
    unfold Dsig.Spine.UniformZkByteVerify.resolveUniformPlanGo
    rw [h22, List.findSome?_cons, h22Some]; rfl
  · apply placeWithReserved_bankPlacementOk 5 pool5SpendStandardPlan 20 20 1 149 pool5SpendStandardReserved
      (by decide) (by decide) (by decide) (by decide) standard_placed
    refine ⟨by decide, by decide, by decide, fun iv hiv => ?_⟩
    change iv ∈ (reserveBankSplit 16 11 8 965).2.2.reverse at hiv
    rw [standard_remFree] at hiv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hiv
    rw [List.mem_range] at hi
    exact ⟨i + 1, by omega, by change i + 1 < 16; omega, rfl⟩

noncomputable def pool5SpendStandard128Context [Permutation] {Shape PubIo Witness : Type}
    (pub : ShippedPublicCoins 22 5)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData pool5SpendStandardPlan pool5SpendStandardReserved
      ⟨row_pool5_spend_standard128, pieceLinClaims pool5SpendStandardReserved pub.claimPts, pub.gammaB, pub.batchPt⟩
      149 pool5SpendCopBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf) :
    ShippedZku1Context (Fin 5) Shape PubIo Witness LaterStageCoins LaterStagesOut :=
  mkShippedContext pool5SpendStandardPlan pool5SpendStandardReserved 1 149 2 41 pool5SpendCopBlocks
    rfl (by decide)
    pool5Spend_standard128_resolved.2
    pool5Spend_everyday80_resolved.2.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust

theorem pool5Spend_standard128_prhl_zero_dist [Permutation] {Shape PubIo Witness : Type}
    (pub : ShippedPublicCoins 22 5)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData pool5SpendStandardPlan pool5SpendStandardReserved
      ⟨row_pool5_spend_standard128, pieceLinClaims pool5SpendStandardReserved pub.claimPts, pub.gammaB, pub.batchPt⟩
      149 pool5SpendCopBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf)
    (stmt : PublicStatement Shape PubIo) (coins : LaterStageCoins) (w0 w1 : Witness)
    (hw0 : validWitness stmt w0) (hw1 : validWitness stmt w1) :
    let ctx := pool5SpendStandard128Context pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust
    let N := finTapeSizeAt bin320 149 22 32 16 11 (width row_pool5_spend_standard128)
    PrhlTriple N
      (finProverDist ctx 149 coins w0 w0)
      (finProverDist ctx 149 coins w1 w1) Eq 0 ∧
    PrhlCoupling N N
      (finProverDist ctx 149 coins w0 w0)
      (finProverDist ctx 149 coins w1 w1) Eq 0 ∧
    ∀ D : Option (ShippedZku1View 22 5 LaterStagesOut) → Bool,
      natAbsDiff
        ((finProverDist ctx 149 coins w0 w0).mass D)
        ((finProverDist ctx 149 coins w1 w1).mass D) = 0 :=
  fin_prhl_of_copRunsOf
    (pool5SpendStandard128Context pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust) pool5SpendCopBlocks prodChallenge clearOf rfl
    149
    (fun _ a b _ _ => copRunsOf_inside pool5Spend_everyday80_resolved.2.2.2 prodChallenge clearOf a b)
    stmt coins w0 w1 hw0 hw1

noncomputable def flowAdmissionStandard128Context [Permutation] {Shape PubIo Witness : Type}
    (rp : ReservedPlacement) (B_rows copSlots : Nat) (copBlocks : List HiddenRun.Block)
    (hLayout : RustFlowAdmissionMultiSegmentLayout rp B_rows copSlots copBlocks flowAdmissionStandardPlan)
    (pub : ShippedPublicCoins 24 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData flowAdmissionStandardPlan rp
      ⟨row_flow_admit_standard128, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
      copSlots copBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf) :
    ShippedZku1Context (Fin 5) Shape PubIo Witness LaterStageCoins LaterStagesOut :=
  mkShippedContext flowAdmissionStandardPlan rp B_rows copSlots 2 43 copBlocks
    rfl (by decide)
    hLayout.2.1
    hLayout.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hLayout.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    pub copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust

theorem flowAdmission_standard128_prhl_zero_dist [Permutation] {Shape PubIo Witness : Type}
    (rp : ReservedPlacement) (B_rows copSlots : Nat) (copBlocks : List HiddenRun.Block)
    (hLayout : RustFlowAdmissionMultiSegmentLayout rp B_rows copSlots copBlocks flowAdmissionStandardPlan)
    (pub : ShippedPublicCoins 24 6)
    (copClaimTerms : List (Nat × E)) (qsCop : List SparseQuery)
    (validWitness : PublicStatement Shape PubIo → Witness → Prop)
    (witnessWords : Witness → Nat → GF2_64)
    (prodChallenge : Nat → E) (clearOf : Witness → Nat → HiddenRun.Clear E)
    (hRust : RustCoprocessorClaimsMatchData flowAdmissionStandardPlan rp
      ⟨row_flow_admit_standard128, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩
      copSlots copBlocks copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf)
    (stmt : PublicStatement Shape PubIo) (coins : LaterStageCoins) (w0 w1 : Witness)
    (hw0 : validWitness stmt w0) (hw1 : validWitness stmt w1) :
    let ctx := flowAdmissionStandard128Context rp B_rows copSlots copBlocks hLayout pub
      copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust
    let N := finTapeSizeAt bin320 copSlots 24 64 16 12 (width row_flow_admit_standard128)
    PrhlTriple N
      (finProverDist ctx copSlots coins w0 w0)
      (finProverDist ctx copSlots coins w1 w1) Eq 0 ∧
    PrhlCoupling N N
      (finProverDist ctx copSlots coins w0 w0)
      (finProverDist ctx copSlots coins w1 w1) Eq 0 ∧
    ∀ D : Option (ShippedZku1View 24 6 LaterStagesOut) → Bool,
      natAbsDiff
        ((finProverDist ctx copSlots coins w0 w0).mass D)
        ((finProverDist ctx copSlots coins w1 w1).mass D) = 0 :=
  fin_prhl_of_copRunsOf
    (flowAdmissionStandard128Context rp B_rows copSlots copBlocks hLayout pub
      copClaimTerms qsCop validWitness witnessWords prodChallenge clearOf hRust) copBlocks prodChallenge clearOf rfl
    copSlots
    (fun _ a b _ _ => copRunsOf_inside hLayout.2.2 prodChallenge clearOf a b)
    stmt coins w0 w1 hw0 hw1

/-! ## Three-word Common128 spend

The byte verifier's resolver uses five words per bank entry. Here the same
single-segment placement algorithm runs with three. The conclusions below
supply geometry and a finite sampling result for a matching bridge context.
They do not construct the three-word opening verifier or prove that Rust's
coprocessor claims match the placed witness. -/

def machineSpendPlan : UniformPlanConfig :=
  ⟨UniformMachineSpend.machineSpend, 4, 16, 6⟩

def machineSpendReserved : ReservedPlacement :=
  (placeWithReserved 20 20 21 48 9 6 573).getD ⟨20, 20, 21, [], [], 0⟩

private theorem machineSpend_remFree_eq :
    (reserveBankSplit 48 9 6 573).2.2.reverse =
      (List.range 46).map fun i => ((i + 2) * 2 ^ 9 + 2 ^ 6, (i + 3) * 2 ^ 9) := by
  decide

private theorem machineSpend_placeWithReserved_some :
    placeWithReserved 20 20 21 48 9 6 573 = some machineSpendReserved := by
  have hSome : (placeWithReserved 20 20 21 48 9 6 573).isSome = true := by
    apply placeWithReserved_isSome_of_rows 20 20 21 48 9 6 573 46
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨by decide, by decide, by decide, fun iv hiv => ?_⟩
    rw [machineSpend_remFree_eq] at hiv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hiv
    exact ⟨i + 2, rfl⟩
  cases h : placeWithReserved 20 20 21 48 9 6 573 with
  | none => rw [h] at hSome; cases hSome
  | some rp => simp [machineSpendReserved, h]

/-- The five-fold candidate is too small even with only three limbs per entry.
The six-fold plan fits all the data on the 46 rows following the bank. -/
theorem machineSpend_common128_placement :
    placeWithReserved 20 20 21 16 10 6 573 = none ∧
    placeWithReserved 20 20 21 48 9 6 573 = some machineSpendReserved ∧
    machineSpendReserved.bankRanges = [(64, 448), (576, 125)] ∧
    BankPlacementOk machineSpendPlan machineSpendReserved 2 149 3 = true := by
  refine ⟨placeWithReserved_none_of_small 20 20 21 16 10 6 573 (Or.inr (by decide)),
    machineSpend_placeWithReserved_some, ?_, ?_⟩
  · rw [placeWithReserved_bankRanges 20 20 21 48 9 6 573 machineSpendReserved machineSpend_placeWithReserved_some]
    decide
  · apply placeWithReserved_bankPlacementOk 3 machineSpendPlan 20 20 2 149 machineSpendReserved
      (by decide) (by decide) (by decide) (by decide) machineSpend_placeWithReserved_some
    refine ⟨by decide, by decide, by decide, fun iv hiv => ?_⟩
    change iv ∈ (reserveBankSplit 48 9 6 573).2.2.reverse at hiv
    rw [machineSpend_remFree_eq] at hiv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hiv
    rw [List.mem_range] at hi
    exact ⟨i + 2, by omega, by change i + 2 < 48; omega, rfl⟩

/-- The exact code-order positions read by the recursive receiver. Mask 149
starts at offset 447, so its other two limbs start on the second row. -/
theorem machineSpend_bank_indices (i : Nat) (hi : i < 573) :
    let j := bankWordIndex machineSpendReserved i
    bankOffsetOf? machineSpendReserved.bankRanges j = some i ∧
    machineSpendPlan.codeIndex j =
      if i < 448 then (64 + i) * 64 else (64 + (i - 448)) * 64 + 1 := by
  dsimp only [bankWordIndex, bankOffsetOf?]
  rw [machineSpend_common128_placement.2.2.1]
  constructor
  · simpa only [Nat.zero_add] using
      bankOffsetOf?Go_bankWordIndex_go 0 0 [(64, 448), (576, 125)] i (by decide) hi
  · change (bankWordIndex.go i [(64, 448), (576, 125)] % 512) * 64 +
      bankWordIndex.go i [(64, 448), (576, 125)] / 512 = _
    by_cases h : i < 448
    · simp only [bankWordIndex.go, h, ↓reduceIte]
      omega
    · have h1 : i - 448 < 125 := by omega
      simp only [bankWordIndex.go, h, h1, ↓reduceIte]
      omega

/-- The five-word spend's bank fits after the first 256 pads on row zero.
The two formulas are pinned to the emitted spend circuit by the Rust test
`spend_bank_indices_match_the_three_and_five_word_placements`. -/
theorem pool5Spend_standard128_bank_indices (i : Nat) (hi : i < 965) :
    let j := bankWordIndex pool5SpendStandardReserved i
    bankOffsetOf? pool5SpendStandardReserved.bankRanges j = some i ∧
    pool5SpendStandardPlan.codeIndex j = (256 + i) * 32 := by
  have hr : pool5SpendStandardReserved.bankRanges = [(256, 965)] := by
    rw [placeWithReserved_bankRanges 20 20 22 16 11 8 965 pool5SpendStandardReserved standard_placed]
    decide
  dsimp only [bankWordIndex, bankOffsetOf?]
  rw [hr]
  constructor
  · simpa only [Nat.zero_add] using bankOffsetOf?Go_bankWordIndex_go 0 0 [(256, 965)] i (by decide) hi
  · simp only [bankWordIndex.go, hi, ↓reduceIte]
    change (256 + i) % 2048 * 32 + (256 + i) / 2048 = _
    omega

/-- At the recursive spend's dimensions, the WordAndCo and Wiring blocks give
the bank bound for every witness pair. No extra finite codec premise is needed. -/
theorem machineSpend_common128_fin_prhl {KW Shape PubIo Witness Coins LaterOut : Type}
    (ctx : UniformShippedBridge.AtWidth.ShippedZku1Context .three KW Shape PubIo Witness Coins LaterOut)
    (hplan : ctx.B.plan = UniformMachineSpend.machineSpend) (hj : ctx.jBits = 4)
    (prodChallenge : Nat → ExtWidth.three.E)
    (clearOf : Witness → Nat → HiddenRun.Clear ExtWidth.three.E)
    (hr : ctx.runsOf = copRunsOf pool5SpendCopBlocks prodChallenge clearOf)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : ctx.validWitness stmt w0) (hw1 : ctx.validWitness stmt w1) :
    let N := finTapeSizeAt bin192 149 ctx.B.plan.bitVars (rows ctx.B.plan)
      (2 ^ ctx.jBits) (rowBits ctx.B.plan) (width ctx.B.plan)
    N = finTapeSizeAt bin192 149 21 64 16 9 6 ∧
    PrhlTriple N (finProverDist ctx 149 coins w0 w0) (finProverDist ctx 149 coins w1 w1) Eq 0 ∧
    ∀ D, (finProverDist ctx 149 coins w0 w0).mass D = (finProverDist ctx 149 coins w1 w1).mass D := by
  intro N
  have h := fin_prhl_of_copRunsOf ctx pool5SpendCopBlocks prodChallenge clearOf hr 149
    (fun _ a b _ _ => by rw [hr]; exact copRunsOf_inside (by decide : BlocksConsecutiveInside 149 pool5SpendCopBlocks = true) prodChallenge clearOf a b)
    stmt coins w0 w1 hw0 hw1
  refine ⟨by unfold N; rw [hplan, hj]; rfl, h.1, fun D => ?_⟩
  have hd := h.2.2 D
  unfold natAbsDiff at hd
  omega

/-! ## Finite tape and constructor examples -/

/-- Constructive finite codec works for both `bin320` (`GF(2^320)`) and `bin192` (`GF(2^192)`). -/
example :
    Nonempty (FinEquiv (ShippedFinTapeAt bin320 149 21 64 16 9 7) (finTapeSizeAt bin320 149 21 64 16 9 7)) ∧
    Nonempty (FinEquiv (ShippedFinTapeAt bin192 149 21 64 16 9 6) (finTapeSizeAt bin192 149 21 64 16 9 6)) :=
  ⟨⟨shippedFinCodecAt bin320 149 21 64 16 9 7⟩, ⟨shippedFinCodecAt bin192 149 21 64 16 9 6⟩⟩

/-! Small witnesses for the interface. The same claim occurs twice with unit
batch challenge, so its two weights cancel. The witness changes the third
message and the first word. These examples exercise the finite distributions
and the block bounds. They make no claim that these coins pass the rank checks
or that these witnesses satisfy either Rust circuit. -/

private def sampleWords (w : Bool) (i : Nat) : GF2_64 :=
  if i = 0 ∧ w then 1 else 0

private def sampleClear (w : Bool) (i : Nat) : HiddenRun.Clear E :=
  if i = 0 ∧ w then ⟨fun k => if k = 2 then one else zero, fun _ => zero, fun _ => zero⟩
  else HiddenRun.Clear.zero

private def samplePub (n q : Nat) : ShippedPublicCoins n 6 :=
  let pt := (List.replicate n (zero : E), (zero : E))
  ⟨one, Vector.ofFn (fun i => if i.val < n - 2 then zero else one), [pt, pt], zero, zero, zero,
    Vector.replicate 6 (zero, zero), List.range q⟩

private theorem sampleBinding (u : UniformPlanConfig) (rp : ReservedPlacement)
    (q slots : Nat) (blocks : List HiddenRun.Block)
    (hblocks : BlocksConsecutiveInside slots blocks = true)
    (hhead : ∃ b : HiddenRun.Block, blocks.head? = some b ∧ b.base = 0 ∧ 2 ≤ b.sends)
    (hs : 2 ≤ slots) :
    let pub := samplePub u.row.bitVars q
    RustCoprocessorClaimsMatchData u rp
      ⟨u.row, pieceLinClaims rp pub.claimPts, pub.gammaB, pub.batchPt⟩ slots blocks
      [(0, one)] [⟨[(1, one)], zero⟩] (fun (_ : PublicStatement Unit Unit) _ => True)
      sampleWords (fun _ => zero) sampleClear := by
  intro pub
  refine ⟨fun t ht => ?_, fun a ha t ht => ?_, fun _ w0 w1 cop0 _ _ => ?_⟩
  · rw [List.mem_singleton] at ht
    subst t
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hs
  · rw [List.mem_singleton] at ha
    subst a
    change t ∈ [(1, (one : E))] at ht
    rw [List.mem_singleton] at ht
    subst t
    exact hs
  obtain ⟨b, hb, hbase, hsend⟩ := hhead
  let rs := copRunsOf blocks (fun _ => zero) sampleClear w0 w1
  let r : HiddenRun.Run E := ⟨b, zero, sampleClear w0 0, sampleClear w1 0⟩
  have hm : r ∈ rs := by
    cases blocks with
    | nil => cases hb
    | cons a as' =>
      have he : a = b := Option.some.inj hb
      subst a
      simp only [rs, copRunsOf, List.zipIdx_cons, List.map_cons]
      exact List.mem_cons_self
  have hdelta (s : Nat) (hlt : s < 2) :
      add (cop0 s) (HiddenRun.rebankAll rs cop0 s) = zero := by
    have hout := HiddenRun.rebankAll_in rs
      (copRunsOf_apart hblocks (fun _ => zero) sampleClear w0 w1) cop0 r hm s
      (by change b.base ≤ s; omega) (by change s < b.base + b.slots; unfold HiddenRun.Block.slots; omega)
    change HiddenRun.rebankAll rs cop0 s =
        HiddenRun.rebank b zero (sampleClear w0 0) (sampleClear w1 0) cop0 s at hout
    have hsm : b.msg s = s := by simp [HiddenRun.Block.msg, hbase]
    have hmsg (w : Bool) : (sampleClear w 0).msg s = zero := by
      cases w <;> simp [sampleClear, HiddenRun.Clear.zero, show s ≠ 2 by omega]
    have hreb := HiddenRun.rebank_msg b zero (sampleClear w0 0) (sampleClear w1 0) cop0
      (show s < b.sends by omega)
    rw [hsm, hmsg, hmsg, add_zero, add_zero] at hreb
    rw [hout, hreb, ext320_add_self]
  refine ⟨?_, fun a ha => ?_⟩
  · change add (mul one (add (cop0 0) (HiddenRun.rebankAll rs cop0 0))) zero = _
    rw [hdelta 0 (by decide), mul_zero, add_zero]
    unfold stateAt
    rw [List.take_zero, Dsig.Spine.HonestRounds.honestSum_nil]
    symm
    refine Twist.sumTo_eq_zero _ fun i _ => ?_
    simp only [weight, batchWeight, rlc, pub, samplePub, pieceLinClaims, List.map_cons, List.map_nil,
      UniPoly.evalCoeffs, mul_zero, add_zero, one_mul]
    rw [ext320_add_self, zero_mul]
  · rw [List.mem_singleton] at ha
    subst a
    change add (mul one (add (cop0 1) (HiddenRun.rebankAll rs cop0 1))) zero = zero
    rw [hdelta 1 (by decide), mul_zero, add_zero]

private abbrev samplePoolBinding := sampleBinding pool5SpendPlan pool5SpendReserved 112 149 pool5SpendCopBlocks
  pool5Spend_everyday80_resolved.2.2.2 ⟨⟨0, 104, 1⟩, rfl, rfl, by decide⟩ (by decide)

private abbrev sampleFlowBinding := sampleBinding flowAdmissionPlan flowAdmissionSingleSegReserved 81 173
  flowAdmissionSingleSegCopBlocks flowAdmission_singleSeg_everyday80_resolved.2.2.2
  ⟨⟨0, 122, 1⟩, rfl, rfl, by decide⟩ (by decide)

example :
    letI := Permutation.keccak
    let ctx := pool5SpendEveryday80Context (samplePub 21 112) [(0, one)] [⟨[(1, one)], zero⟩]
      (fun (_ : PublicStatement Unit Unit) _ => True) sampleWords (fun _ => zero) sampleClear samplePoolBinding
    let c : LaterStageCoins := ⟨.turboShake 32, [], List.replicate 9 zero, List.range 112⟩
    LaterStageCoinsOk row_pool5_spend_everyday80 c ∧
    PrhlTriple (finTapeSizeAt bin320 149 21 64 16 9 (width row_pool5_spend_everyday80))
      (finProverDist ctx 149 c false false) (finProverDist ctx 149 c true true) Eq 0 := by
  letI := Permutation.keccak
  intro ctx c
  exact ⟨UniformLaterStages.pool5Spend_everyday80_laterCoinsOk,
    (pool5Spend_everyday80_prhl_zero_dist (samplePub 21 112) [(0, one)] [⟨[(1, one)], zero⟩]
      (fun (_ : PublicStatement Unit Unit) _ => True) sampleWords (fun _ => zero) sampleClear
      samplePoolBinding ⟨(), ()⟩ c false true trivial trivial).1⟩

-- A single-segment witness of the layout conditions, separate from Rust's multi-segment layout.
private theorem sampleLayout : RustFlowAdmissionMultiSegmentLayout flowAdmissionSingleSegReserved 1 173
    flowAdmissionSingleSegCopBlocks :=
  ⟨by decide, flowAdmission_singleSeg_everyday80_resolved.2.2.1, flowAdmission_singleSeg_everyday80_resolved.2.2.2⟩

example :
    letI := Permutation.keccak
    let ctx := flowAdmissionEveryday80Context flowAdmissionSingleSegReserved 1 173 flowAdmissionSingleSegCopBlocks
      sampleLayout (samplePub 24 81) [(0, one)] [⟨[(1, one)], zero⟩]
      (fun (_ : PublicStatement Unit Unit) _ => True) sampleWords (fun _ => zero) sampleClear sampleFlowBinding
    let c : LaterStageCoins := ⟨.turboShake 32, List.replicate 3 (zero, zero), List.replicate 9 zero, List.range 81⟩
    LaterStageCoinsOk row_flow_admit_everyday80 c ∧
    PrhlTriple (finTapeSizeAt bin320 173 24 64 16 12 (width row_flow_admit_everyday80))
      (finProverDist ctx 173 c false false) (finProverDist ctx 173 c true true) Eq 0 := by
  letI := Permutation.keccak
  intro ctx c
  exact ⟨UniformLaterStages.flowAdmission_everyday80_laterCoinsOk,
    (flowAdmission_everyday80_prhl_zero_dist flowAdmissionSingleSegReserved 1 173 flowAdmissionSingleSegCopBlocks
      sampleLayout (samplePub 24 81) [(0, one)] [⟨[(1, one)], zero⟩]
      (fun (_ : PublicStatement Unit Unit) _ => True) sampleWords (fun _ => zero) sampleClear
      sampleFlowBinding ⟨(), ()⟩ c false true trivial trivial).1⟩

end Dsig.Crypto.UniformShippedInstances

#assert_std_axioms
  Dsig.Crypto.UniformShippedInstances.inKernel_of_swap
  Dsig.Crypto.UniformShippedInstances.inKernel_of_scale
  Dsig.Crypto.UniformShippedInstances.inKernel_of_clear
  Dsig.Crypto.UniformShippedInstances.step_inKernel
  Dsig.Crypto.UniformShippedInstances.elimFrom_inKernel
  Dsig.Crypto.UniformShippedInstances.elimNullVec_supp
  Dsig.Crypto.UniformShippedInstances.elimNullVec_inKernel
  Dsig.Crypto.UniformShippedInstances.elimNullBasis_supp
  Dsig.Crypto.UniformShippedInstances.elimNullBasis_inKernel
  Dsig.Crypto.UniformShippedInstances.mlRead_eq_psum_unit
  Dsig.Crypto.UniformShippedInstances.padNullBasisOf_supp
  Dsig.Crypto.UniformShippedInstances.padNullBasisOf_ker
  Dsig.Crypto.UniformShippedInstances.distinctQueriesOf_lt
  Dsig.Crypto.UniformShippedInstances.distinctQueriesOf_inj
  Dsig.Crypto.UniformShippedInstances.UniformPlanConfig.codeIndex_eq_opening
  Dsig.Crypto.UniformShippedInstances.placeBankOf_add
  Dsig.Crypto.UniformShippedInstances.placeBankOf_only_bank
  Dsig.Crypto.UniformShippedInstances.placeBankOf_off_unif
  Dsig.Crypto.UniformShippedInstances.binExt320_of_horner
  Dsig.Crypto.UniformShippedInstances.bankWordIndex_bounds
  Dsig.Crypto.UniformShippedInstances.bankAt_add_placeBankOf
  Dsig.Crypto.UniformShippedInstances.placeWitnessData_bounds
  Dsig.Crypto.UniformShippedInstances.placeWitnessData_only_dataRows
  Dsig.Crypto.UniformShippedInstances.placeWitnessData_off_unif
  Dsig.Crypto.UniformShippedInstances.pieceLinClaims_wDisjUnif
  Dsig.Crypto.UniformShippedInstances.bankDot_batchHidFinalGo
  Dsig.Crypto.UniformShippedInstances.batchHidFinalGo_slots_bounded
  Dsig.Crypto.UniformShippedInstances.wordTrue_foldedBankTerms
  Dsig.Crypto.UniformShippedInstances.foldedBankTerms_mem_bankWord
  Dsig.Crypto.UniformShippedInstances.foldedBankTerms_lt
  Dsig.Crypto.UniformShippedInstances.foldedBankW_additive
  Dsig.Crypto.UniformShippedInstances.wordTrue_zero_of_foldedBankW_zero
  Dsig.Crypto.UniformShippedInstances.foldedBankW_vanishesOn
  Dsig.Crypto.UniformShippedInstances.copRunsOf_swap
  Dsig.Crypto.UniformShippedInstances.copRunsOf_apart
  Dsig.Crypto.UniformShippedInstances.copRunsOf_inside
  Dsig.Crypto.UniformShippedInstances.isEmpty_shippedTapeCodec
  Dsig.Crypto.UniformShippedInstances.ShippedFinTapeAt.ext
  Dsig.Crypto.UniformShippedInstances.shipped_zku1_fin_two_witness_bijection
  Dsig.Crypto.UniformShippedInstances.shipped_zku1_fin_prhl_zero_dist
  Dsig.Crypto.UniformShippedInstances.finProverDist_reference_independent
  Dsig.Crypto.UniformShippedInstances.fin_prhl_of_copRunsOf
  Dsig.Crypto.UniformShippedInstances.accepts_iff_fin_nonconstant
  Dsig.Crypto.UniformShippedInstances.machineSpend_common128_placement
  Dsig.Crypto.UniformShippedInstances.machineSpend_bank_indices
  Dsig.Crypto.UniformShippedInstances.pool5Spend_standard128_bank_indices
  Dsig.Crypto.UniformShippedInstances.machineSpend_common128_fin_prhl
  Dsig.Crypto.UniformShippedInstances.shipped_zku1_fin_proverOut_nondegenerate_of_checks
  Dsig.Crypto.UniformShippedInstances.placeWithReserved_bankPlacementOk
  Dsig.Crypto.UniformShippedInstances.pool5Spend_everyday80_width
  Dsig.Crypto.UniformShippedInstances.pool5Spend_everyday80_resolved
  Dsig.Crypto.UniformShippedInstances.pool5Spend_everyday80_two_witness_bijection
  Dsig.Crypto.UniformShippedInstances.pool5Spend_everyday80_prhl_zero_dist
  Dsig.Crypto.UniformShippedInstances.pool5Spend_everyday80_zero_retry_leakage
  Dsig.Crypto.UniformShippedInstances.pool5Spend_everyday80_nondegenerate_of_checks
  Dsig.Crypto.UniformShippedInstances.flowAdmission_everyday80_width
  Dsig.Crypto.UniformShippedInstances.flowAdmission_singleSeg_everyday80_resolved
  Dsig.Crypto.UniformShippedInstances.flowAdmission_everyday80_two_witness_bijection
  Dsig.Crypto.UniformShippedInstances.flowAdmission_everyday80_prhl_zero_dist
  Dsig.Crypto.UniformShippedInstances.flowAdmission_everyday80_zero_retry_leakage
  Dsig.Crypto.UniformShippedInstances.flowAdmission_everyday80_nondegenerate_of_checks
  Dsig.Crypto.UniformShippedInstances.wallet_check_shapes
  Dsig.Crypto.UniformShippedInstances.pool5Spend_standard128_resolved
  Dsig.Crypto.UniformShippedInstances.pool5Spend_standard128_prhl_zero_dist
  Dsig.Crypto.UniformShippedInstances.flowAdmission_standard128_prhl_zero_dist
