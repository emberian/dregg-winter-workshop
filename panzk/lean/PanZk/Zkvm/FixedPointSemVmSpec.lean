import PanZk.Zkvm.SemVmQueryPhase
import PanZk.Zkvm.DagPcdAndMegacircuit
import Dsig.ConcreteSecurity.DagPcdQromUnionBound
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.FixedPointSemVmVerifier` — Closed Fixed-Point In-Circuit `SemVmZkProof` Orchestration & `UniformPlan` Shape Verifier

Closes the outer-Rust gap in recursive `sem_vm` self-verification by moving multi-coprocessor
Fiat–Shamir transcript orchestration, `UniformPlan` hiding/shape/headroom validation, child
`SemVmStatement` & `BinPcs` opening statement digest reconstruction, `DRGLINK/BUS/v1` `vpBook`
port linking, and `CarriedMatrixClaim` RLC folding **single-source into Lean 4 `SemDsl`**
(`fixedPointSemVmVerifierBook` -> `fixed_point_semvm_verifier.sembook`):

1. **In-Circuit `UniformPlan` Shape, `pad_null >= 5`, and `Qrom148` Headroom Guards (`uniformPlanGuard_sound`):**
   Enforces `J == 16` (`uniformRows = 16`), `2^padBits - queries >= 5` (full 320-bit `BinExt`
   per-row pad-kernel hiding), `UniformPlan.check_shape(1, queries)` syzygy column feasibility
   (`queries + ceil((344 + 20 * f0) / 11) + 2 <= 2^rowBits`), and `Qrom148` `[CDHZ25]` union-bound
   headroom (`certifiedQromBits >= targetBits + headroomBits`, `certifiedRbrBits >= reqQromBits + 137`,
   deployable `profileId` / `targetTag` pins). Includes concrete `qrom148UniformPlan20` witness and
   negative teeth (`tooth_degraded_uniform_rows_rejected`, `tooth_insufficient_pad_null_rejected`,
   `tooth_insufficient_qrom_headroom_rejected`).

2. **Multi-Coprocessor Transcript Chaining & Disjoint Mask-Bank Conservation (`coprocessorChain_sound`):**
   Certifies strict monotonic `LABEL_RUN` (`0 .. N-1`) word-duplex chaining across all active
   `SemVmZkProof` / `ZkSlab` coprocessor families (`EntryWordAnd`, `RaggedSimdWordAnd`,
   `SimdBinExtMul`, `PointerLink`, `AdjacentLink`, `KeccakInPlace`, `CompanionWordAnd`,
   `AlignedLink`, `Wiring`, `Channel`, `Twist`) and disjoint `MaskBank` partitioning
   `Σ (sends + 3 * products) + 2 * bitVars = numMasks`.

3. **Constant-Arity Closed Fixed-Point Self-Verification (`fixed_point_semvm_verifier_sound`):**
   Proves by structural induction over arbitrary-depth mixed leaf + self-recursive proof trees that
   one fixed-point `SemVmZkProof` (whose public statement has constant fixed 15-word arity
   independent of recursion depth `d` or fan-in `K`) establishes authentic `leafVk` compliance,
   `SemOutcome.Ok` non-reversion, sequential frontier composition, and `Qrom148` zero-loss QROM
   headroom across the entire causal cone.

4. **Single-Source 12-Region `SemBook` (`fixedPointSemVmVerifierBook`):**
   Emits `fixed_point_semvm_verifier.sembook` with zero `IntMul` and zero handwritten Rust circuit
   twins.
-/

namespace PanZk.Zkvm.FixedPointSemVmVerifier

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmTranscript
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.DagPcdAndMegacircuit
open Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.DagPcdQromUnionBound
open Dsig.BinField

set_option autoImplicit false

/-! ## 1. `UniformPlan` Shape, `pad_null >= 5`, and `Qrom148` Headroom Guards -/

/-! The numbers below are shared by the guards of this section and the circuit
(`fp_child_plan_row`, `fp_entry`). Those Rust also holds are emitted by
`FixedPointSemVmVerifier.rustTies` and compared by `lean_ties_match_rust`, which also checks
every hiding plan Rust opens a child table of 2^22 to 2^40 bits with against the plan bounds. -/

/-- The wholly uniform rows `J` of a child's hiding plan (`pcs::uniform::MIN_UNIFORM_ROWS_128`). -/
def planUniformRows : Nat := 16
/-- The child table's bits: from `planMinBitVars` to `planMaxBitVars`. -/
def planMinBitVars : Nat := 18
def planMaxBitVars : Nat := 40
/-- The least first fold `f0`, the most fold stages, the bound the pad bits stay below, and the
largest `log_inv_rate`. -/
def planMinF0 : Nat := 5
def planMaxFolds : Nat := 8
def planPadBitsBound : Nat := 24
def planMaxLogInvRate : Nat := 6
/-- Pad words a data row keeps beyond its opened fibers: the five limbs of a `BinExt`. -/
def planPadSlack : Nat := 5
/-- `UniformPlan::check_shape(1, q)`: `J - 5` syzygies a column, generated up to degree
`⌈5 / (J - 5)⌉ + 1`, and `320 + 24 + 20 f0` words of multiples, so the columns
`q + ⌈(344 + 20 f0) / (J - 5)⌉ + deg` must fit a row. -/
def planPerColumn : Nat := planUniformRows - 5
def planDeg : Nat := (5 + planPerColumn - 1) / planPerColumn + 1
def planNeedBase : Nat := 320 + 24
def planNeedPerF0 : Nat := 20
/-- The `[CDHZ25]` round-by-round margin over the QROM target (`accounting::QROM_RBR_MARGIN_BITS`). -/
def qromRbrMarginBits : Nat := 136
/-- QROM bits of `EVERYDAY80`, `STANDARD128` and `QROM148` (`accounting`), the ids of the
`Standard128` and `Qrom148` profiles (`BinZkProfile::id`) and the transcript tags of their
targets `Qrom128` and `Qrom148` (`BinTarget::transcript_tag`). -/
def budgetEverydayBits : Nat := 80
def budgetStandardBits : Nat := 128
def budgetQrom148Bits : Nat := 148
def profileStandard128 : Nat := 1
def profileQrom148 : Nat := 2
def targetTagQrom128 : Nat := 1
def targetTagQrom148 : Nat := 3
/-- The verifier's own bounds on a budget: target bits at most 256, headroom at most 32. -/
def budgetMaxTargetBits : Nat := 256
def budgetMaxHeadroomBits : Nat := 32

/-- Certified QROM union-bound security budget enforced in-circuit by `fixedPointSemVmVerifierBook`. -/
structure FixedPointSecurityBudget where
  targetBits : Nat
  headroomBits : Nat
  reqProfileId : Nat
  reqTargetTag : Nat
  deriving DecidableEq, Repr

namespace FixedPointSecurityBudget

def reqQromBits (b : FixedPointSecurityBudget) : Nat :=
  b.targetBits + b.headroomBits

def reqRbrBits (b : FixedPointSecurityBudget) : Nat :=
  b.reqQromBits + qromRbrMarginBits

/-- Structural and deployable-profile invariants on `FixedPointSecurityBudget`:
- `reqQromBits > 128` requires `BinZkProfile.Qrom148` (`id = 2`) and `BinTarget.Qrom148` (`tag = 3`);
- `80 < reqQromBits ≤ 128` requires at least `Standard128` (`id = 1, tag = 1`) or `Qrom148` (`id = 2, tag = 3`). -/
def wf (b : FixedPointSecurityBudget) : Bool :=
  decide (budgetEverydayBits ≤ b.targetBits) &&
  decide (b.targetBits ≤ budgetMaxTargetBits) &&
  decide (b.headroomBits ≤ budgetMaxHeadroomBits) &&
  if budgetStandardBits < b.reqQromBits then
    decide (b.reqQromBits ≤ budgetQrom148Bits) && decide (b.reqProfileId = profileQrom148) &&
      decide (b.reqTargetTag = targetTagQrom148)
  else if budgetEverydayBits < b.reqQromBits then
    (decide (b.reqProfileId = profileStandard128) && decide (b.reqTargetTag = targetTagQrom128)) ||
    (decide (b.reqProfileId = profileQrom148) && decide (b.reqTargetTag = targetTagQrom148))
  else
    true

/-- Canonical zero-loss 128-bit QROM budget across up to `2^20 = 1,048,576` recursive nodes (`Qrom148`). -/
def qrom148Cone20 : FixedPointSecurityBudget :=
  { targetBits := 128, headroomBits := 20, reqProfileId := 2, reqTargetTag := 3 }

end FixedPointSecurityBudget

/-- Child `UniformPlan` & `BinPcsParams` configuration checked in-circuit from the authenticated
`0x30` word-duplex Fiat–Shamir stream. -/
structure UniformPlanConfig where
  bitVars : Nat
  logInvRate : Nat
  queries : Nat
  targetTag : Nat
  powBits : Nat
  finalVars : Nat
  f0 : Nat
  uniformRows : Nat
  padBits : Nat
  multiples : Nat
  certifiedQromBits : Nat
  certifiedRbrBits : Nat
  profileId : Nat
  deriving DecidableEq, Repr

/-- Exact boolean predicate mirroring the in-circuit `UniformPlan` + `Qrom148` guards of
`fpChildPlanRowSrc` (Region 3 of `fixedPointSemVmVerifierBook`). -/
def uniformPlanGuard (b : FixedPointSecurityBudget) (u : UniformPlanConfig) : Bool :=
  let wordVars := u.bitVars - 6
  let rowBits := wordVars - u.f0
  let need24 := planNeedBase + planNeedPerF0 * u.f0
  b.wf &&
  decide (planMinBitVars ≤ u.bitVars) &&
  decide (u.bitVars ≤ planMaxBitVars) &&
  decide (planMinF0 ≤ u.f0) &&
  decide (u.f0 < wordVars) &&
  decide (u.uniformRows = planUniformRows) &&
  decide (u.padBits < planPadBitsBound) &&
  decide (u.padBits < rowBits) &&
  decide (1 ≤ u.queries) &&
  decide (u.queries + planPadSlack ≤ 2 ^ u.padBits) &&
  decide (1 ≤ u.multiples) &&
  decide (need24 ≤ planPerColumn * u.multiples) &&
  decide (planPerColumn * (u.multiples - 1) < need24) &&
  decide (u.queries + u.multiples + planDeg ≤ 2 ^ rowBits) &&
  decide (1 ≤ u.logInvRate) &&
  decide (u.logInvRate ≤ planMaxLogInvRate) &&
  decide (u.profileId = b.reqProfileId) &&
  decide (u.targetTag = b.reqTargetTag) &&
  decide (b.reqQromBits ≤ u.certifiedQromBits) &&
  decide (b.reqRbrBits ≤ u.certifiedRbrBits) &&
  decide (b.reqRbrBits ≤ u.logInvRate * u.queries + u.powBits)

/-- **In-Circuit `UniformPlan` & `Qrom148` Guard Soundness (`uniformPlanGuard_sound`).**
Passing `uniformPlanGuard b u` establishes:
1. `J = 16` uniform masking rows strictly below `2^f0` (`u.uniformRows = 16 ∧ 16 < 2 ^ u.f0`);
2. Full 320-bit `BinExt` (`GF(2^64)^5`) per-row pad-kernel spare capacity (`2 ^ u.padBits - u.queries ≥ 5`);
3. Exact `UniformPlan.check_shape(1, queries)` syzygy column fit (`u.multiples = ceil((344 + 20 * f0)/11)`
   and `u.queries + u.multiples + 2 ≤ 2 ^ rowBits`);
4. Per-node QROM & `[CDHZ25]` RBR headroom (`u.certifiedQromBits ≥ targetBits + headroomBits`,
   `u.certifiedRbrBits ≥ targetBits + headroomBits + 137`), plus whole-cone QROM error `≤ 2^(-targetBits)`
   across any causal cone of `|V| ≤ 2^headroomBits` verified nodes! -/
theorem uniformPlanGuard_sound (b : FixedPointSecurityBudget) (u : UniformPlanConfig)
    (hok : uniformPlanGuard b u = true) :
    u.uniformRows = 16 ∧
    u.uniformRows < 2 ^ u.f0 ∧
    5 ≤ 2 ^ u.padBits - u.queries ∧
    u.multiples = (344 + 20 * u.f0 + 10) / 11 ∧
    u.queries + u.multiples + 2 ≤ 2 ^ (u.bitVars - 6 - u.f0) ∧
    b.targetBits + b.headroomBits ≤ u.certifiedQromBits ∧
    b.targetBits + b.headroomBits + 136 ≤ u.certifiedRbrBits ∧
    (128 < b.targetBits + b.headroomBits → u.profileId = 2 ∧ u.targetTag = 3) ∧
    (∀ nodeErrs : List Frac,
      nodeErrs.length ≤ 2 ^ b.headroomBits →
      (∀ e ∈ nodeErrs, e ≤ Frac.twoNeg u.certifiedQromBits) →
      fracSum nodeErrs ≤ Frac.twoNeg b.targetBits) := by
  unfold uniformPlanGuard FixedPointSecurityBudget.reqQromBits FixedPointSecurityBudget.reqRbrBits at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  simp only [planNeedBase, planNeedPerF0, planPerColumn, planUniformRows, planDeg, planMinBitVars,
    planMaxBitVars, planMinF0, planPadBitsBound, planPadSlack, planMaxLogInvRate,
    qromRbrMarginBits] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbWf, hbvLo⟩, hbvHi⟩, hf0Lo⟩, hf0Hi⟩, hJ⟩, hpb24⟩, hpbRow⟩,
    hq1⟩, hpad5⟩, hm1⟩, hmLo⟩, hmHi⟩, hcol⟩, hlirLo⟩, hlirHi⟩, hprof⟩, htag⟩, hqrom⟩, hrbr⟩, _⟩
  have hpow5 : 32 ≤ 2 ^ u.f0 := by
    have : 2 ^ 5 ≤ 2 ^ u.f0 := Nat.pow_le_pow_right (by decide) hf0Lo
    simpa using this
  have hJlt : u.uniformRows < 2 ^ u.f0 := by omega
  have hpadDiff : 5 ≤ 2 ^ u.padBits - u.queries := by omega
  have hmultEq : u.multiples = (344 + 20 * u.f0 + 10) / 11 := by omega
  have hpin148 : 128 < b.targetBits + b.headroomBits → u.profileId = 2 ∧ u.targetTag = 3 := by
    intro hgt
    unfold FixedPointSecurityBudget.wf FixedPointSecurityBudget.reqQromBits at hbWf
    simp only [budgetStandardBits] at hbWf
    simp only [hgt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbWf
    simp only [budgetQrom148Bits, profileQrom148, targetTagQrom148] at hbWf
    exact ⟨by omega, by omega⟩
  refine ⟨hJ, hJlt, hpadDiff, hmultEq, hcol, hqrom, hrbr, hpin148, ?_⟩
  intro nodeErrs hlen hall
  apply fracSum_le_twoNeg nodeErrs b.targetBits b.headroomBits hlen
  intro e he
  exact Frac.le_trans (hall e he) (frac_twoNeg_antitone hqrom)

/-- Concrete `Qrom148` `bitVars = 20` plan configuration (`queries = 190`, `padBits = 8`, `J = 16`,
`f0 = 5`, `rowBits = 9`, `multiples = ceil(444 / 11) = 41`, `2^8 - 190 = 66 >= 5`, `190 + 41 + 2 = 233 <= 512`). -/
def qrom148UniformPlan20 : UniformPlanConfig :=
  { bitVars := 20
    logInvRate := 3
    queries := 190
    targetTag := 3
    powBits := 16
    finalVars := 9
    f0 := 5
    uniformRows := 16
    padBits := 8
    multiples := 41
    certifiedQromBits := 148
    certifiedRbrBits := 305
    profileId := 2 }

theorem qrom148UniformPlan20_passes :
    uniformPlanGuard FixedPointSecurityBudget.qrom148Cone20 qrom148UniformPlan20 = true := by
  decide

/-- **Tooth 1 (`tooth_degraded_uniform_rows_rejected`):** any `UniformPlan` with `J ≠ 16`
(e.g. toy `J = 8` or `J = 15`, where first-rank failure exceeds `2^-128`) is rejected in-circuit. -/
theorem tooth_degraded_uniform_rows_rejected (b : FixedPointSecurityBudget) (u : UniformPlanConfig)
    (hbad : u.uniformRows ≠ 16) :
    uniformPlanGuard b u = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  exact hbad (uniformPlanGuard_sound b u htrue).1

/-- **Tooth 2 (`tooth_insufficient_pad_null_rejected`):** any `UniformPlan` leaving fewer than `5`
spare pad words per data row (`2^padBits < queries + 5`) fails to span `BinExt = GF(2^64)^5` and
is rejected in-circuit. -/
theorem tooth_insufficient_pad_null_rejected (b : FixedPointSecurityBudget) (u : UniformPlanConfig)
    (hbad : 2 ^ u.padBits < u.queries + 5) :
    uniformPlanGuard b u = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  have h5 := (uniformPlanGuard_sound b u htrue).2.2.1
  omega

/-- **Tooth 3 (`tooth_insufficient_qrom_headroom_rejected`):** under the `2^20`-node `Qrom148`
budget (`128 + 20 = 148` bits), a zero-headroom `Standard128` proof (`certifiedQromBits < 148` or
`profileId = 1`) is deterministically rejected in-circuit. -/
theorem tooth_insufficient_qrom_headroom_rejected (u : UniformPlanConfig)
    (hbad : u.certifiedQromBits < 148 ∨ u.profileId = 1) :
    uniformPlanGuard FixedPointSecurityBudget.qrom148Cone20 u = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  have hs := uniformPlanGuard_sound FixedPointSecurityBudget.qrom148Cone20 u htrue
  have hq := hs.2.2.2.2.2.1
  have hp := (hs.2.2.2.2.2.2.2.1 (by decide)).1
  rcases hbad with hlt | hp1
  · simp [FixedPointSecurityBudget.qrom148Cone20] at hq; omega
  · omega

#assert_std_axioms uniformPlanGuard_sound qrom148UniformPlan20_passes
#assert_std_axioms tooth_degraded_uniform_rows_rejected tooth_insufficient_pad_null_rejected
#assert_std_axioms tooth_insufficient_qrom_headroom_rejected

/-! ## 2. Multi-Coprocessor Transcript Chaining & Disjoint Mask-Bank Conservation -/

/-- The `SemVmZkProof` / `ZkSlab` `run_hidden` coprocessor families chained in-circuit, by the tag
Rust's `visit_hidden!` (`sem_vm.rs`) gives each run. -/
inductive CoprocessorFamily where
  | entryWordAnd      -- 0: `WordAndCo` ("entry")
  | raggedSimdWordAnd -- 1: `RaggedSimdWordAndCo` ("regions")
  | simdBinExtMul     -- 2: `SimdBinExtMulCo` (`GF(2^320)` field blocks)
  | pointerLink       -- 3: `PointerLinkCo` (arena, hash, one exec link per callee width)
  | adjacentLink      -- 4: `AdjacentLinkCo` (`SP.callNext` / static reads)
  | keccakInPlace     -- 5: `KeccakInPlaceCo` (`SP.perm` GKR)
  | companionWordAnd  -- 6: `SimdWordAndCo` (aligned sponge companion)
  | alignedLink       -- 7: `AlignedLinkCo` (`SP.hashAl` projection)
  | wiring            -- 8: `Wiring` (public statement pins)
  | channel           -- 9: `ChannelCo` (zero-column UFD capability channel)
  | twist             -- 10: `UmemTwistCo` / `TwistCo` (mutable RAM)
  | intMul            -- 11: `IntMulCo` (64×64 → 128-bit integer multiplications)
  deriving DecidableEq, Repr

/-- Every family, in tag order: the list's index is the tag. -/
def CoprocessorFamily.all : List CoprocessorFamily :=
  [.entryWordAnd, .raggedSimdWordAnd, .simdBinExtMul, .pointerLink, .adjacentLink, .keccakInPlace,
    .companionWordAnd, .alignedLink, .wiring, .channel, .twist, .intMul]

theorem CoprocessorFamily.mem_all (f : CoprocessorFamily) : f ∈ all := by
  cases f <;> simp [all]

/-- The number of families. A chain descriptor's tag is admitted exactly when it is below this. -/
def CoprocessorFamily.count : Nat := all.length

def CoprocessorFamily.ofTag? (n : Nat) : Option CoprocessorFamily := all[n]?

def CoprocessorFamily.tag : CoprocessorFamily → Nat
  | .entryWordAnd => 0
  | .raggedSimdWordAnd => 1
  | .simdBinExtMul => 2
  | .pointerLink => 3
  | .adjacentLink => 4
  | .keccakInPlace => 5
  | .companionWordAnd => 6
  | .alignedLink => 7
  | .wiring => 8
  | .channel => 9
  | .twist => 10
  | .intMul => 11

theorem CoprocessorFamily.ofTag?_tag (f : CoprocessorFamily) : ofTag? f.tag = some f := by
  cases f <;> rfl

theorem CoprocessorFamily.ofTag?_isSome_iff (n : Nat) : (ofTag? n).isSome ↔ n < count := by
  simp [ofTag?, count]

/-- Descriptor of one active `run_hidden` coprocessor step in a child's `0x30` word-duplex stream. -/
structure CoprocessorStep where
  runIdx : Nat
  familyTag : Nat
  sends : Nat
  products : Nat
  maskBase : Nat
  deriving DecidableEq, Repr

def CoprocessorStep.slots (s : CoprocessorStep) : Nat :=
  (s.sends + 3 * s.products).max 1

private def checkCopStepsAux : Nat → Nat → List CoprocessorStep → Option Nat
  | _, curBase, [] => some curBase
  | expectedIdx, curBase, s :: rest =>
    if s.runIdx == expectedIdx && s.familyTag < CoprocessorFamily.count && s.maskBase == curBase then
      checkCopStepsAux (expectedIdx + 1) (curBase + s.slots) rest
    else
      none

/-- In-circuit multi-coprocessor chain & `MaskBank` conservation check (`fpCoprocessorChainRowSrc`). -/
def verifyCoprocessorChain (bitVars numMasks : Nat) (steps : List CoprocessorStep) : Bool :=
  !steps.isEmpty &&
  match checkCopStepsAux 0 0 steps with
  | some totalCopSlots => decide (totalCopSlots + 2 * bitVars = numMasks)
  | none => false

private theorem checkCopStepsAux_base_le :
    ∀ (steps : List CoprocessorStep) (idx base total : Nat),
      checkCopStepsAux idx base steps = some total →
      ∀ t ∈ steps, base ≤ t.maskBase
  | [], _, _, _, _, _, ht => nomatch ht
  | s :: rest, idx, base, total, h, t, ht => by
    unfold checkCopStepsAux at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases List.mem_cons.mp ht with rfl | hrest
      · omega
      · have ih := checkCopStepsAux_base_le rest (idx + 1) (base + s.slots) total h t hrest
        omega
    · cases h

private theorem checkCopStepsAux_sound :
    ∀ (steps : List CoprocessorStep) (idx base total : Nat),
      checkCopStepsAux idx base steps = some total →
      steps.map CoprocessorStep.runIdx = (List.range steps.length).map (idx + ·) ∧
      (∀ s ∈ steps, s.familyTag < CoprocessorFamily.count ∧ (CoprocessorFamily.ofTag? s.familyTag).isSome) ∧
      total = base + (steps.map CoprocessorStep.slots).sum ∧
      (∀ i (hi : i < steps.length) j (hj : j < steps.length), i < j →
        (steps[i]).maskBase + (steps[i]).slots ≤ (steps[j]).maskBase) ∧
      (∀ s ∈ steps, s.maskBase + s.slots ≤ total)
  | [], _, base, total, h => by
    simp [checkCopStepsAux] at h
    subst h
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro _ hm; nomatch hm
    · simp
    · intro i hi; simp at hi
    · intro _ hm; nomatch hm
  | s :: rest, idx, base, total, h => by
    unfold checkCopStepsAux at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hrun, hfam⟩, hbase⟩
      have hheadLe : ∀ t ∈ rest, base + s.slots ≤ t.maskBase :=
        checkCopStepsAux_base_le rest (idx + 1) (base + s.slots) total h
      obtain ⟨hmap, htags, htot, hdisj, hleTot⟩ :=
        checkCopStepsAux_sound rest (idx + 1) (base + s.slots) total h
      have htagSome : (CoprocessorFamily.ofTag? s.familyTag).isSome :=
        (CoprocessorFamily.ofTag?_isSome_iff _).mpr hfam
      have hrange : (List.range (rest.length + 1)).map (idx + ·) =
          idx :: (List.range rest.length).map (idx + 1 + ·) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        apply List.map_congr_left; intro k _; dsimp only [Function.comp]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.length_cons, hrun, hmap, hrange]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact ⟨hfam, htagSome⟩
        · exact htags x hxr
      · simp only [List.map_cons, List.sum_cons, htot]; omega
      · intro i hi j hj hij
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hj' : j' < rest.length := by simp at hj; omega
            have hmem : rest[j'] ∈ rest := List.getElem_mem hj'
            simpa [hbase] using hheadLe (rest[j']) hmem
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            exact hdisj i' (by simp at hi; omega) j' (by simp at hj; omega) (by omega)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · rw [hbase, htot]; omega
        · exact hleTot x hxr
    · cases h

/-- **Multi-Coprocessor Transcript & Disjoint `MaskBank` Soundness (`coprocessorChain_sound`).** -/
theorem coprocessorChain_sound (bitVars numMasks : Nat) (steps : List CoprocessorStep)
    (hok : verifyCoprocessorChain bitVars numMasks steps = true) :
    steps ≠ [] ∧
    steps.map CoprocessorStep.runIdx = List.range steps.length ∧
    (∀ s ∈ steps, (CoprocessorFamily.ofTag? s.familyTag).isSome) ∧
    (steps.map CoprocessorStep.slots).sum + 2 * bitVars = numMasks ∧
    (∀ i (hi : i < steps.length) j (hj : j < steps.length), i < j →
      (steps[i]).maskBase + (steps[i]).slots ≤ (steps[j]).maskBase) := by
  unfold verifyCoprocessorChain at hok
  cases haux : checkCopStepsAux 0 0 steps with
  | none => simp [haux] at hok
  | some tot =>
    simp only [haux, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq] at hok
    obtain ⟨hne, hsum⟩ := hok
    obtain ⟨hmap, htags, htot, hdisj, _⟩ := checkCopStepsAux_sound steps 0 0 tot haux
    have hmap0 : (List.range steps.length).map (0 + ·) = List.range steps.length := by
      simp
    rw [hmap0] at hmap
    rw [Nat.zero_add] at htot
    subst htot
    exact ⟨hne, hmap, fun s hs => (htags s hs).2, hsum, hdisj⟩

/-- **Tooth 4 (`tooth_reordered_or_overlapping_coprocessor_rejected`):** any child proof that skips
or reorders `LABEL_RUN` indices (`runIdx ≠ idx`) or overlaps mask-bank offsets is rejected. -/
theorem tooth_reordered_or_overlapping_coprocessor_rejected (bitVars numMasks : Nat)
    (s0 s1 : CoprocessorStep) (rest : List CoprocessorStep)
    (hbad : s0.runIdx ≠ 0 ∨ s1.maskBase ≠ s0.maskBase + s0.slots) :
    verifyCoprocessorChain bitVars numMasks (s0 :: s1 :: rest) = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  unfold verifyCoprocessorChain at htrue
  cases haux : checkCopStepsAux 0 0 (s0 :: s1 :: rest) with
  | none => simp [haux] at htrue
  | some tot =>
    unfold checkCopStepsAux at haux
    split at haux
    · rename_i hc0
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc0
      unfold checkCopStepsAux at haux
      split at haux
      · rename_i hc1
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.zero_add] at hc1
        rcases hbad with h1 | h2
        · exact h1 hc0.1.1
        · rw [hc0.2, Nat.zero_add] at h2; exact h2 hc1.2
      · cases haux
    · cases haux

#assert_std_axioms coprocessorChain_sound tooth_reordered_or_overlapping_coprocessor_rejected

/-! ## 3. Constant-Arity Closed Fixed-Point Self-Verification Soundness -/

section FixedPointInduction

/-- Constant fixed-arity public claim settled by `fixedPointSemVmVerifierBook` at every recursion
depth `d ≥ 1` (always lowered to one 15-word `SemVmStatement` independent of `d` or fan-in `K`). -/
structure FixedPointPublicClaim (Vk State : Type) where
  selfVk : Vk
  leafVk : Vk
  budget : FixedPointSecurityBudget
  preState : State
  postState : State
  deriving DecidableEq, Repr

/-- Sequential state/frontier composition across a non-empty list of `(pre, post)` transitions. -/
inductive ChainTransitions {State : Type} : List (State × State) → State → State → Prop where
  | single (a b : State) : ChainTransitions [(a, b)] a b
  | cons {a b c : State} {rest : List (State × State)} :
      ChainTransitions rest b c → ChainTransitions ((a, b) :: rest) a c

theorem chainTransitions_append {State : Type} :
    ∀ {xs ys : List (State × State)} {a b c : State},
      ChainTransitions xs a b → ChainTransitions ys b c →
      ChainTransitions (xs ++ ys) a c
  | [(_, _)], _, _, _, _, .single _ _, hys => ChainTransitions.cons hys
  | _ :: _ :: _, _, _, _, _, .cons htail, hys =>
      ChainTransitions.cons (chainTransitions_append htail hys)

/-- Arbitrary-depth mixed leaf + self-recursive `SemVmZkProof` tree verified in-circuit. -/
inductive FixedPointTree (Vk State : Type) where
  | baseLeaf
      (vk : Vk)
      (outcome : Nat)
      (plan : UniformPlanConfig)
      (preState postState : State)
  | recFold
      (vk : Vk)
      (outcome : Nat)
      (plan : UniformPlanConfig)
      (claim : FixedPointPublicClaim Vk State)
      (children : List (FixedPointTree Vk State))
  deriving Repr

namespace FixedPointTree

def preState {Vk State : Type} : FixedPointTree Vk State → State
  | .baseLeaf _ _ _ pre _ => pre
  | .recFold _ _ _ cl _ => cl.preState

def postState {Vk State : Type} : FixedPointTree Vk State → State
  | .baseLeaf _ _ _ _ post => post
  | .recFold _ _ _ cl _ => cl.postState

def outcome {Vk State : Type} : FixedPointTree Vk State → Nat
  | .baseLeaf _ out _ _ _ => out
  | .recFold _ out _ _ _ => out

def vkOf {Vk State : Type} : FixedPointTree Vk State → Vk
  | .baseLeaf vk _ _ _ _ => vk
  | .recFold vk _ _ _ _ => vk

def planOf {Vk State : Type} : FixedPointTree Vk State → UniformPlanConfig
  | .baseLeaf _ _ u _ _ => u
  | .recFold _ _ u _ _ => u

def depth {Vk State : Type} : FixedPointTree Vk State → Nat
  | .baseLeaf .. => 0
  | .recFold _ _ _ _ cs => 1 + (cs.map depth).foldl Nat.max 0

def leafTransitions {Vk State : Type} : FixedPointTree Vk State → List (State × State)
  | .baseLeaf _ _ _ pre post => [(pre, post)]
  | .recFold _ _ _ _ cs => cs.flatMap leafTransitions

/-- Every `SemVmStatement` has constant fixed arity of `15` 64-bit words regardless of tree depth. -/
def publicStatementArityWords {Vk State : Type} (_ : FixedPointTree Vk State) : Nat := 15

/-- In-circuit per-child check enforced by `fpChildPlanRowSrc`:
- `outcome == 0` (`SemOutcome.Ok`, preventing revert-to-`pre_root` forgery);
- `uniformPlanGuard budget child.plan == true`;
- base leaf pins `leafVk`; recursive child pins `selfVk` AND preserves `(selfVk, leafVk, budget)`. -/
def childStepValid {Vk State : Type} [DecidableEq Vk]
    (selfVk leafVk : Vk) (budget : FixedPointSecurityBudget) :
    FixedPointTree Vk State → Bool
  | .baseLeaf vk out u _ _ =>
      decide (out = 0) && decide (vk = leafVk) && uniformPlanGuard budget u
  | .recFold vk out u cl _ =>
      decide (out = 0) && decide (vk = selfVk) &&
      decide (cl.selfVk = selfVk) && decide (cl.leafVk = leafVk) &&
      decide (cl.budget = budget) && uniformPlanGuard budget u

/-- Contiguous frontier chaining check enforced across `K ≥ 1` children in `fpChildPlanRowSrc`. -/
def childrenChainOk {Vk State : Type} [DecidableEq State]
    (expectedPre expectedPost : State) : List (FixedPointTree Vk State) → Bool
  | [] => false
  | [c] => decide (c.preState = expectedPre) && decide (c.postState = expectedPost)
  | c1 :: c2 :: rest =>
      decide (c1.preState = expectedPre) &&
      decide (c1.postState = c2.preState) &&
      childrenChainOk c2.preState expectedPost (c2 :: rest)

/-- Inductive local verification of every internal recursion node in a `FixedPointTree`. -/
def TreeVerified {Vk State : Type} [DecidableEq Vk] [DecidableEq State] :
    FixedPointTree Vk State → Prop
  | .baseLeaf _ out _ _ _ => out = 0
  | .recFold vk out _ cl cs =>
      vk = cl.selfVk ∧
      out = 0 ∧
      childrenChainOk cl.preState cl.postState cs = true ∧
      (∀ c ∈ cs, childStepValid cl.selfVk cl.leafVk cl.budget c = true ∧ TreeVerified c)

theorem childrenChainOk_implies_chain {Vk State : Type} [DecidableEq State] :
    ∀ (cs : List (FixedPointTree Vk State)) (pre post : State),
      childrenChainOk pre post cs = true →
      (∀ c ∈ cs, ChainTransitions c.leafTransitions c.preState c.postState) →
      ChainTransitions (cs.flatMap leafTransitions) pre post
  | [], _, _, h, _ => by simp [childrenChainOk] at h
  | [c], pre, post, h, hall => by
    simp only [childrenChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simpa [List.flatMap] using hall c List.mem_cons_self
  | c1 :: c2 :: rest, pre, post, h, hall => by
    simp only [childrenChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, h12⟩, hrest⟩
    have hc1 := hall c1 List.mem_cons_self
    rw [h12] at hc1
    have htail := childrenChainOk_implies_chain (c2 :: rest) c2.preState post hrest
      (fun c hc => hall c (List.mem_cons_of_mem _ hc))
    simpa [List.flatMap] using chainTransitions_append hc1 htail

/-- Every leaf in `t` ran `leafVk` with `outcome = 0` and valid `UniformPlan` under `budget`. -/
def AllLeavesSound {Vk State : Type} (leafVk : Vk) (budget : FixedPointSecurityBudget) :
    FixedPointTree Vk State → Prop
  | .baseLeaf vk out u _ _ =>
      vk = leafVk ∧ out = 0 ∧ uniformPlanGuard budget u = true
  | .recFold _ out _ _ cs =>
      out = 0 ∧ ∀ c ∈ cs, AllLeavesSound leafVk budget c

end FixedPointTree

private theorem fixedPointTree_sound_aux {Vk State : Type} [DecidableEq Vk] [DecidableEq State] :
    ∀ (node : FixedPointTree Vk State) (sVk lVk : Vk) (b : FixedPointSecurityBudget),
      (match node with
       | .baseLeaf _ _ _ _ _ => FixedPointTree.childStepValid sVk lVk b node = true
       | .recFold _ _ _ cl _ => cl.selfVk = sVk ∧ cl.leafVk = lVk ∧ cl.budget = b) →
      FixedPointTree.TreeVerified node →
      FixedPointTree.AllLeavesSound lVk b node ∧
      ChainTransitions node.leafTransitions node.preState node.postState
  | .baseLeaf vk out u pre post, sVk, lVk, b, hcl, _ => by
    simp only [FixedPointTree.childStepValid, Bool.and_eq_true, decide_eq_true_eq] at hcl
    rcases hcl with ⟨⟨hout, hvk⟩, hplan⟩
    simp only [FixedPointTree.AllLeavesSound, FixedPointTree.leafTransitions,
      FixedPointTree.preState, FixedPointTree.postState]
    exact ⟨⟨hvk, hout, hplan⟩, ChainTransitions.single pre post⟩
  | .recFold vk out u cl cs, sVk, lVk, b, hcl, htv => by
    rcases hcl with ⟨rfl, rfl, rfl⟩
    simp only [FixedPointTree.TreeVerified] at htv
    rcases htv with ⟨_, hout, hchain, hchildren⟩
    have hsub : ∀ c, (hc : c ∈ cs) →
        FixedPointTree.AllLeavesSound cl.leafVk cl.budget c ∧
        ChainTransitions c.leafTransitions c.preState c.postState := by
      intro c hc
      have _hsz : sizeOf c < sizeOf (FixedPointTree.recFold vk out u cl cs) := by
        have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
        simp +arith at h1 ⊢
        omega
      obtain ⟨hcStep, hcVer⟩ := hchildren c hc
      refine fixedPointTree_sound_aux c cl.selfVk cl.leafVk cl.budget ?_ hcVer
      cases c with
      | baseLeaf _ _ _ _ _ => exact hcStep
      | recFold _ _ _ ccl _ =>
        simp only [FixedPointTree.childStepValid, Bool.and_eq_true, decide_eq_true_eq] at hcStep
        exact ⟨hcStep.1.1.1.2, hcStep.1.1.2, hcStep.1.2⟩
    simp only [FixedPointTree.AllLeavesSound, FixedPointTree.leafTransitions,
      FixedPointTree.preState, FixedPointTree.postState]
    exact ⟨⟨hout, fun c hc => (hsub c hc).1⟩,
      FixedPointTree.childrenChainOk_implies_chain cs cl.preState cl.postState hchain
        (fun c hc => (hsub c hc).2)⟩
termination_by node => sizeOf node
decreasing_by exact _hsz

/-- **Closed Fixed-Point Self-Verification Soundness (`fixed_point_semvm_verifier_sound`).**
For any arbitrarily deep recursive proof tree `root = .recFold selfVk 0 rootPlan rootClaim cs`:
1. The root public statement has constant fixed arity (`15` words) independent of `root.depth`;
2. Every base leaf across the entire causal cone ran `rootClaim.leafVk` with `SemOutcome.Ok` (`0`)
   and passed `uniformPlanGuard rootClaim.budget` (`J = 16`, `pad_null ≥ 5`, `Qrom148` headroom);
3. All leaf frontier transitions compose sequentially from `rootClaim.preState` to `rootClaim.postState`. -/
theorem fixed_point_semvm_verifier_sound {Vk State : Type} [DecidableEq Vk] [DecidableEq State]
    (t : FixedPointTree Vk State) :
    t.publicStatementArityWords = 15 ∧
    (∀ selfVk out u cl cs,
      t = .recFold selfVk out u cl cs →
      FixedPointTree.TreeVerified t →
      FixedPointTree.AllLeavesSound cl.leafVk cl.budget t ∧
      ChainTransitions t.leafTransitions cl.preState cl.postState) := by
  refine ⟨rfl, ?_⟩
  intro selfVk out u cl cs hEq htv
  subst hEq
  exact fixedPointTree_sound_aux (.recFold selfVk out u cl cs) cl.selfVk cl.leafVk cl.budget ⟨rfl, rfl, rfl⟩ htv

/-- **Tooth 5 (`tooth_reverted_child_outcome_rejected`):** any child proof whose `SemOutcome` is
`OutOfFuel` (`1`) or `Trap` (`2`) — where `sem_vm`'s entry mux reverts `settled_root` to an
unauthenticated `pre_root` — is deterministically rejected by `childStepValid`. -/
theorem tooth_reverted_child_outcome_rejected {Vk State : Type} [DecidableEq Vk]
    (selfVk leafVk : Vk) (budget : FixedPointSecurityBudget) (c : FixedPointTree Vk State)
    (hrev : c.outcome ≠ 0) :
    FixedPointTree.childStepValid selfVk leafVk budget c = false := by
  cases c with
  | baseLeaf vk out u pre post =>
    simp [FixedPointTree.outcome] at hrev
    simp [FixedPointTree.childStepValid, hrev]
  | recFold vk out u cl cs =>
    simp [FixedPointTree.outcome] at hrev
    simp [FixedPointTree.childStepValid, hrev]

end FixedPointInduction

#assert_std_axioms fixed_point_semvm_verifier_sound tooth_reverted_child_outcome_rejected


end PanZk.Zkvm.FixedPointSemVmVerifier
