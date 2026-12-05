module
/-
# Qsag.Protocol.Aggregation.ZkHemV2RateHalfCert — Whole-Schedule RBR/QROM Budget (`< 2^-128`) & Unconditional `WhirScheduleCert` Inhabitants for All 13 Deployed `RateHalfJohnson` Schedules (Wire Tags 18–19)

Constructs concrete, axiom-clean whole-schedule `WhirScheduleCert` inhabitants and proves the
complete whole-schedule RBR/QROM soundness budget (`< 2^-128` at `Q ≤ 2^64`) across **all 13
deployed table sizes** `16 ≤ logCells ≤ 28` for wire tags `18–19` (`cshakeRateHalf400`,
`turboShakeRateHalf400`) at full packed round challenge width
`rateHalfChallengeBits = 2000 + 32 * 570 = 20240` bits:

1. **Concrete Multi-Stage Rate-Half Witnesses (`deployedRateHalfWitness`):**
   Stage 0 runs at blowup `2` (`logInvRate = 1`) with the exact certified Stage-0 query table
   `[526, 526, 536, 543, 547, 549, 552, 555, 558, 561, 564, 567, 570]` matching
   `ZkHemV2.rateHalfStage0Queries` and `RateHalfJohnson.queries`; later stages match the exact
   deployed multi-stage blowup-16/64/256 geometry (`queries = 136, 92, 70`).
2. **Concrete `WhirScheduleCert` Inhabitants (`deployedRateHalfScheduleCert`):**
   Discharged unconditionally via `RateHalfCertCore.buildRateHalfCert` across all `16 ≤ logCells ≤ 28`.
3. **Whole-Schedule RBR/QROM Budget `< 2^-128` (`zkHemV2_rateHalf_all13_budget_lt_128`) &
   Closed Succinct-Transcript QROM Soundness (`zkHemV2_rateHalf_succinct_qrom_soundness_128`):**
   Total cap sum across all rounds of every deployed schedule is at most `240 / 2^270`, clearing
   `< 2^-128` at `Q ≤ 2^64` under both `.turboShake400` and `.poseidon2Gl24` commitment profiles
   with zero uninstantiated certificate assumptions.
-/

public import Qsag.Coding.RateHalfJohnson
public import Qsag.Protocol.Aggregation.RateHalfWhirCertCore
public import Qsag.Protocol.Aggregation.ZkHemV2
public import Qsag.Protocol.Aggregation.ZkHemV2PackedFiberCerts
import Qsag.Tactic.AssuranceKit

public section
namespace Qsag.ZkHemV2RateHalfCert

open Qsag Qsag.ClosedFs Qsag.ClosedWhir Qsag.ZkHemV2 Qsag.ZkHemV2Cert Qsag.ZkHemV2Packed Qsag.RateHalfCertCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 100000

/-- Concrete multi-stage sliced-CWYZ26 witness table for all 13 deployed `RateHalfJohnson`
    schedules (`16 ≤ logCells ≤ 28`, wire tags 18–19) at packed round challenge width
    `rateHalfChallengeBits = 18240 + 2000 = 20240` bits. -/
@[expose] def deployedRateHalfWitness : Nat → RateHalfSchedWitness
  | 16 => ⟨16, [
      ⟨4, 13, 1, 5, 526, 12, 5849, 19, 1, 1, [⟨5795, 53, 901, 1⟩, ⟨11587, 30, 753, 1⟩, ⟨23173, 23, 798, 1⟩, ⟨46345, 20, 773, 1⟩]⟩,
      ⟨3, 13, 4, 2, 136, 9, 2150, 8, 1, 1, [⟨2052, 23, 630, 1⟩, ⟨4101, 14, 579, 1⟩, ⟨8198, 11, 664, 1⟩]⟩,
      ⟨3, 12, 6, 2, 92, 6, 586, 7, 0, 0, [⟨520, 13, 322, 1⟩, ⟨1032, 7, 194, 1⟩, ⟨2057, 5, 182, 1⟩]⟩
    ]⟩
  | 17 => ⟨17, [
      ⟨5, 13, 1, 5, 526, 12, 5849, 19, 1, 1, [⟨5795, 53, 901, 1⟩, ⟨11587, 30, 753, 1⟩, ⟨23173, 23, 798, 1⟩, ⟨46345, 20, 773, 1⟩, ⟨92688, 20, 619, 1⟩]⟩,
      ⟨3, 13, 4, 2, 136, 9, 2150, 8, 1, 1, [⟨2052, 23, 630, 1⟩, ⟨4101, 14, 579, 1⟩, ⟨8198, 11, 664, 1⟩]⟩,
      ⟨4, 11, 6, 2, 92, 5, 313, 7, 0, 0, [⟨264, 8, 144, 1⟩, ⟨520, 4, 105, 1⟩, ⟨1033, 3, 95, 1⟩, ⟨2058, 3, 73, 1⟩]⟩
    ]⟩
  | 18 => ⟨18, [
      ⟨5, 14, 1, 5, 536, 13, 11697, 20, 1, 1, [⟨11587, 31, 735, 1⟩, ⟨23173, 24, 699, 1⟩, ⟨46345, 20, 843, 1⟩, ⟨92688, 20, 646, 1⟩, ⟨185374, 20, 600, 1⟩]⟩,
      ⟨3, 14, 4, 2, 136, 10, 4251, 8, 1, 1, [⟨4100, 26, 990, 1⟩, ⟨8197, 18, 849, 1⟩, ⟨16391, 14, 1164, 1⟩]⟩,
      ⟨4, 12, 6, 2, 92, 6, 586, 7, 0, 0, [⟨520, 13, 322, 1⟩, ⟨1032, 7, 194, 1⟩, ⟨2057, 5, 182, 1⟩, ⟨4106, 4, 224, 1⟩]⟩
    ]⟩
  | 19 => ⟨19, [
      ⟨5, 15, 1, 5, 543, 14, 23420, 20, 1, 1, [⟨23173, 20, 582, 1⟩, ⟨46345, 18, 581, 1⟩, ⟨92688, 18, 500, 1⟩, ⟨185375, 18, 475, 1⟩, ⟨370749, 18, 464, 1⟩]⟩,
      ⟨3, 15, 4, 2, 136, 11, 8452, 8, 1, 1, [⟨8197, 24, 1400, 1⟩, ⟨16390, 19, 1225, 1⟩, ⟨32777, 16, 1443, 1⟩]⟩,
      ⟨4, 13, 6, 2, 92, 7, 1134, 8, 0, 0, [⟨1032, 14, 458, 1⟩, ⟨2057, 8, 363, 1⟩, ⟨4106, 7, 276, 1⟩, ⟨8204, 6, 279, 1⟩]⟩
    ]⟩
  | 20 => ⟨20, [
      ⟨5, 16, 1, 5, 547, 15, 46879, 20, 1, 1, [⟨46345, 17, 448, 1⟩, ⟨92689, 17, 407, 1⟩, ⟨185376, 17, 391, 1⟩, ⟨370751, 17, 384, 1⟩, ⟨741500, 17, 381, 1⟩]⟩,
      ⟨3, 16, 4, 2, 136, 12, 16856, 8, 1, 1, [⟨16390, 22, 1508, 1⟩, ⟨32776, 18, 1868, 1⟩, ⟨65549, 17, 1604, 1⟩]⟩,
      ⟨4, 14, 6, 2, 92, 8, 2230, 8, 0, 0, [⟨2056, 13, 496, 1⟩, ⟨4105, 9, 425, 1⟩, ⟨8203, 7, 495, 1⟩, ⟨16399, 6, 722, 1⟩]⟩
    ]⟩
  | 21 => ⟨21, [
      ⟨6, 16, 1, 5, 549, 15, 46937, 20, 1, 1, [⟨46345, 15, 361, 1⟩, ⟨92689, 15, 334, 1⟩, ⟨185377, 15, 323, 1⟩, ⟨370753, 15, 318, 1⟩, ⟨741504, 15, 316, 1⟩, ⟨1483007, 15, 315, 1⟩]⟩,
      ⟨3, 16, 4, 2, 136, 12, 16856, 8, 1, 1, [⟨16390, 22, 1508, 1⟩, ⟨32776, 18, 1868, 1⟩, ⟨65549, 17, 1604, 1⟩]⟩,
      ⟨4, 14, 6, 2, 92, 8, 2230, 8, 0, 0, [⟨2056, 13, 496, 1⟩, ⟨4105, 9, 425, 1⟩, ⟨8203, 7, 495, 1⟩, ⟨16399, 6, 722, 1⟩]⟩
    ]⟩
  | 22 => ⟨22, [
      ⟨6, 17, 1, 5, 552, 16, 93968, 20, 1, 1, [⟨92690, 14, 297, 1⟩, ⟨185378, 14, 289, 1⟩, ⟨370755, 14, 285, 1⟩, ⟨741508, 14, 283, 1⟩, ⟨1483014, 14, 282, 1⟩, ⟨2966028, 14, 281, 1⟩]⟩,
      ⟨4, 16, 4, 2, 136, 12, 16856, 8, 1, 1, [⟨16390, 22, 1508, 1⟩, ⟨32776, 18, 1868, 1⟩, ⟨65549, 17, 1604, 1⟩, ⟨131094, 18, 1249, 1⟩]⟩,
      ⟨4, 14, 6, 2, 92, 8, 2230, 8, 0, 0, [⟨2056, 13, 496, 1⟩, ⟨4105, 9, 425, 1⟩, ⟨8203, 7, 495, 1⟩, ⟨16399, 6, 722, 1⟩]⟩
    ]⟩
  | 23 => ⟨23, [
      ⟨6, 18, 1, 5, 555, 17, 188198, 20, 1, 1, [⟨185380, 13, 218, 1⟩, ⟨370758, 13, 216, 1⟩, ⟨741513, 13, 215, 1⟩, ⟨1483025, 13, 215, 1⟩, ⟨2966049, 13, 215, 1⟩, ⟨5932097, 13, 214, 1⟩]⟩,
      ⟨4, 17, 4, 2, 136, 13, 33662, 8, 1, 1, [⟨32776, 20, 1736, 1⟩, ⟨65548, 19, 1542, 1⟩, ⟨131093, 27, 1105, 2⟩, ⟨262183, 27, 1092, 3⟩]⟩,
      ⟨3, 16, 6, 2, 92, 10, 8805, 8, 1, 1, [⟨8203, 9, 666, 1⟩, ⟨16398, 8, 650, 1⟩, ⟨32788, 7, 896, 1⟩]⟩,
      ⟨3, 15, 8, 2, 70, 7, 2360, 8, 0, 0, [⟨2065, 7, 406, 1⟩, ⟨4115, 5, 389, 1⟩, ⟨8214, 4, 522, 1⟩]⟩
    ]⟩
  | 24 => ⟨24, [
      ⟨6, 19, 1, 5, 558, 18, 376990, 20, 1, 1, [⟨370761, 11, 199, 1⟩, ⟨741519, 11, 198, 1⟩, ⟨1483037, 11, 197, 1⟩, ⟨2966073, 11, 197, 1⟩, ⟨5932144, 11, 197, 1⟩, ⟨11864286, 11, 197, 1⟩]⟩,
      ⟨4, 18, 4, 2, 136, 14, 67276, 8, 1, 1, [⟨65548, 20, 1556, 1⟩, ⟨131093, 28, 1166, 2⟩, ⟨262182, 28, 1152, 3⟩, ⟨524361, 26, 1150, 5⟩]⟩,
      ⟨3, 17, 6, 2, 92, 11, 17571, 8, 1, 1, [⟨16397, 8, 826, 1⟩, ⟨32787, 8, 643, 1⟩, ⟨65567, 7, 937, 1⟩]⟩,
      ⟨3, 16, 8, 2, 70, 8, 4689, 8, 0, 0, [⟨4114, 6, 374, 1⟩, ⟨8213, 5, 364, 1⟩, ⟨16411, 4, 501, 1⟩]⟩
    ]⟩
  | 25 => ⟨25, [
      ⟨6, 20, 1, 5, 561, 19, 755236, 20, 1, 1, [⟨741525, 10, 156, 1⟩, ⟨1483049, 10, 156, 1⟩, ⟨2966098, 10, 156, 1⟩, ⟨5932195, 10, 155, 1⟩, ⟨11864387, 10, 155, 1⟩, ⟨23728772, 10, 155, 1⟩]⟩,
      ⟨4, 19, 4, 2, 136, 15, 134504, 8, 1, 1, [⟨131093, 29, 1198, 2⟩, ⟨262182, 28, 1184, 3⟩, ⟨524360, 28, 1177, 6⟩, ⟨1048717, 27, 1175, 11⟩]⟩,
      ⟨4, 17, 6, 2, 92, 11, 17571, 8, 1, 1, [⟨16397, 8, 826, 1⟩, ⟨32787, 8, 643, 1⟩, ⟨65567, 7, 937, 1⟩, ⟨131127, 7, 846, 1⟩]⟩,
      ⟨3, 16, 8, 2, 70, 8, 4689, 8, 0, 0, [⟨4114, 6, 374, 1⟩, ⟨8213, 5, 364, 1⟩, ⟨16411, 4, 501, 1⟩]⟩
    ]⟩
  | 26 => ⟨26, [
      ⟨6, 21, 1, 5, 564, 20, 1513034, 20, 1, 1, [⟨1483062, 9, 149, 1⟩, ⟨2966124, 9, 149, 1⟩, ⟨5932246, 9, 149, 1⟩, ⟨11864489, 9, 149, 1⟩, ⟨23728977, 9, 149, 1⟩, ⟨47457954, 10, 118, 1⟩]⟩,
      ⟨5, 19, 4, 2, 136, 15, 134504, 8, 1, 1, [⟨131093, 29, 1198, 2⟩, ⟨262182, 28, 1184, 3⟩, ⟨524360, 28, 1177, 6⟩, ⟨1048717, 27, 1175, 11⟩, ⟨2097430, 25, 1189, 21⟩]⟩,
      ⟨4, 17, 6, 2, 92, 11, 17571, 8, 1, 1, [⟨16397, 8, 826, 1⟩, ⟨32787, 8, 643, 1⟩, ⟨65567, 7, 937, 1⟩, ⟨131127, 7, 846, 1⟩]⟩,
      ⟨3, 16, 8, 2, 70, 8, 4689, 8, 0, 0, [⟨4114, 6, 374, 1⟩, ⟨8213, 5, 364, 1⟩, ⟨16411, 4, 501, 1⟩]⟩
    ]⟩
  | 27 => ⟨27, [
      ⟨6, 22, 1, 5, 567, 21, 3031223, 20, 1, 1, [⟨2966150, 9, 111, 1⟩, ⟨5932298, 9, 111, 1⟩, ⟨11864593, 9, 111, 1⟩, ⟨23729184, 9, 111, 1⟩, ⟨47458367, 9, 111, 1⟩, ⟨94916732, 10, 95, 1⟩]⟩,
      ⟨5, 20, 4, 2, 136, 16, 268959, 8, 1, 1, [⟨262182, 28, 1201, 3⟩, ⟨524360, 28, 1193, 6⟩, ⟨1048716, 26, 1199, 11⟩, ⟨2097428, 26, 1196, 22⟩, ⟨4194853, 25, 1207, 43⟩]⟩,
      ⟨4, 18, 6, 2, 92, 12, 35105, 8, 1, 1, [⟨32787, 8, 695, 1⟩, ⟨65567, 7, 1087, 1⟩, ⟨131126, 7, 946, 1⟩, ⟨262245, 7, 899, 1⟩]⟩,
      ⟨4, 16, 8, 2, 70, 8, 4689, 8, 0, 0, [⟨4114, 6, 374, 1⟩, ⟨8213, 5, 364, 1⟩, ⟨16411, 4, 501, 1⟩, ⟨32807, 4, 432, 1⟩]⟩
    ]⟩
  | 28 => ⟨28, [
      ⟨6, 23, 1, 5, 570, 22, 6072741, 20, 1, 1, [⟨5932349, 8, 91, 1⟩, ⟨11864695, 8, 91, 1⟩, ⟨23729389, 8, 91, 1⟩, ⟨47458778, 8, 91, 1⟩, ⟨94917555, 8, 91, 1⟩, ⟨189835108, 10, 80, 2⟩]⟩,
      ⟨6, 20, 4, 2, 136, 16, 268959, 8, 1, 1, [⟨262182, 28, 1201, 3⟩, ⟨524360, 28, 1193, 6⟩, ⟨1048716, 26, 1199, 11⟩, ⟨2097428, 26, 1196, 22⟩, ⟨4194853, 25, 1207, 43⟩, ⟨8389702, 24, 1224, 85⟩]⟩,
      ⟨4, 18, 6, 2, 92, 12, 35105, 8, 1, 1, [⟨32787, 8, 695, 1⟩, ⟨65567, 7, 1087, 1⟩, ⟨131126, 7, 946, 1⟩, ⟨262245, 7, 899, 1⟩]⟩,
      ⟨4, 16, 8, 2, 70, 8, 4689, 8, 0, 0, [⟨4114, 6, 374, 1⟩, ⟨8213, 5, 364, 1⟩, ⟨16411, 4, 501, 1⟩, ⟨32807, 4, 432, 1⟩]⟩
    ]⟩
  | n => ⟨n, []⟩

/-- Deployed `RateHalfJohnson` `WhirVerifierSchedule` for table size `2^logCells` (`16 ≤ logCells ≤ 28`). -/
@[expose] def deployedRateHalfSched (logCells : Nat) : WhirVerifierSchedule :=
  (deployedRateHalfWitness logCells).toSched

/-- Deployed `RateHalfJohnson` executable WHIR verifier environment for table size `2^logCells`. -/
def deployedRateHalfEnv (logCells : Nat) : WhirEnv QuinticGoldilocks :=
  rateHalfEnvOf (deployedRateHalfWitness logCells)

/-- Whole-schedule DFM-scaled RBR QROM error across every fold, OOD, query, and combiner round
    of the deployed `RateHalfJohnson` schedule for `logCells`. -/
def rateHalfProdQromError (logCells Q : Nat) : RatBound :=
  RatBound.sumList ((deployedRateHalfWitness logCells).roundBounds.map (dfmRoundScale Q))

/-- Every deployed `RateHalfJohnson` witness (`16 ≤ logCells ≤ 28`) passes the full multi-stage
    sliced-CWYZ26, Johnson, OOD, combiner, and Lehmer distinct-fiber query verifier at
    `hiBits = 18240` (`rateHalfChallengeBits = 20240`). -/
theorem deployedRateHalfWitness_checkOk (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) :
    (deployedRateHalfWitness logCells).checkOk 18240 = true := by
  have hc : logCells = 16 ∨ logCells = 17 ∨ logCells = 18 ∨ logCells = 19 ∨ logCells = 20 ∨
      logCells = 21 ∨ logCells = 22 ∨ logCells = 23 ∨ logCells = 24 ∨ logCells = 25 ∨
      logCells = 26 ∨ logCells = 27 ∨ logCells = 28 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Every deployed `RateHalfJohnson` schedule (`16 ≤ logCells ≤ 28`, wire tags 18–19) matches
    the profile Stage-0 blowup-2 (`logInvRate = 1`) query table in `ZkHemV2.rateHalfStage0Queries`
    and `RateHalfJohnson.queries`, and has total per-round cap sum `≤ 240` (in units of `2^-270`). -/
theorem deployedRateHalfWitness_matches_profile (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) :
    (deployedRateHalfWitness logCells).totalCap ≤ 240 ∧
    match (deployedRateHalfWitness logCells).stages[0]? with
    | some st0 =>
      st0.logInvRate = 1 ∧
      some st0.queryCount = rateHalfStage0Queries logCells ∧
      some st0.queryCount = profileStage0Queries .cshakeRateHalf400 logCells ∧
      some st0.queryCount = profileStage0Queries .turboShakeRateHalf400 logCells ∧
      st0.queryCount = RateHalfJohnson.queries logCells
    | none => False := by
  have hc : logCells = 16 ∨ logCells = 17 ∨ logCells = 18 ∨ logCells = 19 ∨ logCells = 20 ∨
      logCells = 21 ∨ logCells = 22 ∨ logCells = 23 ∨ logCells = 24 ∨ logCells = 25 ∨
      logCells = 26 ∨ logCells = 27 ∨ logCells = 28 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (simp only [deployedRateHalfWitness, List.getElem?_cons_zero,
      profileStage0Queries.public_eq_1, rateHalfStage0Queries.public_eq_1,
      ZkHemV2Profile.rateHalf.public_eqs];
     refine ⟨by decide +kernel, True.intro, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)

/-- **Concrete `WhirScheduleCert` inhabitant for every deployed `RateHalfJohnson` table size
    `16 ≤ logCells ≤ 28` (wire tags 18–19) at full width `rateHalfChallengeBits = 20240` bits.** -/
def deployedRateHalfScheduleCert (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) :
    WhirScheduleCert (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
      rateHalfChallengeBits (deployedRateHalfWitness logCells).roundBounds :=
  buildRateHalfCert (deployedRateHalfWitness logCells)
    (deployedRateHalfWitness_checkOk logCells hLo hHi)

/-- **Whole-Schedule RBR/QROM Lean Budget `< 2^-128` for Wire Tags 18–19 (`RateHalfJohnson`):**
    Across all 13 deployed table sizes `16 ≤ logCells ≤ 28`, all `Q ≤ 2^64`, and both
    `.turboShake400` and `.poseidon2Gl24` commitment profiles, the full multi-stage QROM RBR sum
    plus Merkle collision bound is strictly below `2^-128`. -/
theorem zkHemV2_rateHalf_all13_budget_lt_128
    (prof : WhirCommitmentProfile) (logCells Q : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) (hQ : Q ≤ 2 ^ 64) :
    RatBound.lt
      (RatBound.add (rateHalfProdQromError logCells Q) (merkleProfileQromBound prof Q))
      (RatBound.invPow2 128) := by
  have hCapLe : (deployedRateHalfWitness logCells).totalCap ≤ 240 :=
    (deployedRateHalfWitness_matches_profile logCells hLo hHi).1
  have hMonoQ : RatBound.le
      (RatBound.add (rateHalfProdQromError logCells Q) (merkleProfileQromBound prof Q))
      (RatBound.add (rateHalfProdQromError logCells (2 ^ 64)) (merkle400QromBound (2 ^ 64))) :=
    RatBound.add_le_add (sumList_map_dfm_mono hQ _)
      (RatBound.le_trans (merkleProfileQromBound_mono prof hQ) (merkleProfileQromBound_le_400 prof (2 ^ 64)))
  have hSumLe : RatBound.le (rateHalfProdQromError logCells (2 ^ 64))
      ⟨(2 * 2 ^ 64 + 1) ^ 2 * (deployedRateHalfWitness logCells).totalCap, rhDen, rhDen_pos⟩ := by
    unfold rateHalfProdQromError
    rw [RateHalfSchedWitness.roundBounds.public_eq_1]
    exact rh_sumList_dfmRoundScale_le (2 ^ 64) (roundCapsAux (deployedRateHalfWitness logCells).stages)
  have hCap240 : RatBound.le
      ⟨(2 * 2 ^ 64 + 1) ^ 2 * (deployedRateHalfWitness logCells).totalCap, rhDen, rhDen_pos⟩
      ⟨(2 * 2 ^ 64 + 1) ^ 2 * 240, rhDen, rhDen_pos⟩ := by
    show (2 * 2 ^ 64 + 1) ^ 2 * (deployedRateHalfWitness logCells).totalCap * rhDen ≤
      (2 * 2 ^ 64 + 1) ^ 2 * 240 * rhDen
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCapLe)
  have hTop : RatBound.lt
      (RatBound.add ⟨(2 * 2 ^ 64 + 1) ^ 2 * 240, rhDen, rhDen_pos⟩ (merkle400QromBound (2 ^ 64)))
      (RatBound.invPow2 128) := by
    decide +kernel
  exact ratBound_lt_of_le_of_lt_packed
    (RatBound.le_trans hMonoQ (RatBound.add_le_add (RatBound.le_trans hSumLe hCap240) (RatBound.le_refl _)))
    hTop

/-- **Unconditional Closed Succinct-Transcript QROM Soundness `< 2^-128` for All 13 Deployed
    `RateHalfJohnson` Schedules (`16 ≤ logCells ≤ 28`, `Q ≤ 2^64`, Wire Tags 18–19):**
    Discharges `WhirScheduleCert` unconditionally via `deployedRateHalfScheduleCert` at true
    packed challenge width `rateHalfChallengeBits = 20240` bits. -/
theorem zkHemV2_rateHalf_succinct_qrom_soundness_128 {D : Type} [DecidableEq D]
    {cardX cardAnc Q : Nat} (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) (hQ : Q ≤ 2 ^ 64)
    (M : MerkleSetup D QuinticGoldilocks) (dfltRoot : D)
    (codec : FsCodec (SuccinctRoundMsg D (WhirPub QuinticGoldilocks))
      (deployedRateHalfSched logCells).numRounds cardX)
    (aux : Fin cardX → List (QuinticGoldilocks × List D))
    (claim : QuinticGoldilocks) (initRoots : Nat → D)
    (tblOf : Nat → D → Nat → QuinticGoldilocks)
    (hx : ¬ whirInLang (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
      ((whirSuccinctBridge (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
        rateHalfChallengeBits dfltRoot).liftStmt claim initRoots tblOf))
    (hRoots : ∀ (H : Fin cardX → BitVec rateHalfChallengeBits) (o : Fin cardX),
      succinctFsAccept
        (whirOracleIop (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
          rateHalfChallengeBits)
        (whirSuccinctBridge (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
          rateHalfChallengeBits dfltRoot)
        M codec aux claim initRoots H o = true →
      let str := fsTranscript codec H (codec.dec o)
      ∀ q ∈ (whirOracleIop (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
          rateHalfChallengeBits).queries claim (str.map (fun sc' => (sc'.1.pub, sc'.2))),
        M.root q.1 ((whirOracleIop (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
            rateHalfChallengeBits).depth q.1)
          (tblOf q.1 ((whirSuccinctBridge (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
            rateHalfChallengeBits dfltRoot).rootsOf initRoots (str.map Prod.fst) q.1)) =
          (whirSuccinctBridge (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
            rateHalfChallengeBits dfltRoot).rootsOf initRoots (str.map Prod.fst) q.1)
    (A : QuantumAdv cardX rateHalfChallengeBits cardAnc Q)
    (hMerkle : RatBound.le
      ⟨uniformOracleSum rateHalfChallengeBits cardX (fun H =>
          QVec.queryMassOn
            (succinctFsCollisionEvent
              (whirOracleIop (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
                rateHalfChallengeBits)
              (whirSuccinctBridge (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
                rateHalfChallengeBits dfltRoot)
              M codec aux claim initRoots tblOf H)
            (runQuantumAdv A H)),
        (2 ^ rateHalfChallengeBits) ^ cardX * (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
        Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos rateHalfChallengeBits))
          (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
      (merkle400QromBound Q)) :
    RatBound.lt
      ⟨uniformOracleSum rateHalfChallengeBits cardX (fun H =>
          QVec.queryMassOn
            (succinctFsAccept
              (whirOracleIop (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
                rateHalfChallengeBits)
              (whirSuccinctBridge (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
                rateHalfChallengeBits dfltRoot)
              M codec aux claim initRoots H)
            (runQuantumAdv A H)),
        (2 ^ rateHalfChallengeBits) ^ cardX * (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
        Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos rateHalfChallengeBits))
          (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
      (RatBound.invPow2 128) := by
  have hBoundsLen := (deployedRateHalfWitness logCells).roundBounds_length 18240
    (deployedRateHalfWitness_checkOk logCells hLo hHi)
  have hClosed := whir_succinct_closed_qrom_soundness_of_bounds
    (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells) M dfltRoot
    (deployedRateHalfWitness logCells).roundBounds hBoundsLen
    (deployedRateHalfScheduleCert logCells hLo hHi)
    codec aux claim initRoots tblOf hx hRoots A
  have hTotal := RatBound.le_trans hClosed (RatBound.add_le_add (RatBound.le_refl _) hMerkle)
  exact ratBound_lt_of_le_of_lt_packed hTotal
    (zkHemV2_rateHalf_all13_budget_lt_128 .turboShake400 logCells Q hLo hHi hQ)

/-- Inhabitedness witness across all 13 deployed `RateHalfJohnson` table sizes (`16 ≤ logCells ≤ 28`). -/
theorem inhabited_rateHalfCert_all13 :
    ∀ logCells : Nat, 16 ≤ logCells → logCells ≤ 28 →
      ∃ (_prof : WhirCommitmentProfile) (Q : Nat)
        (_ : WhirScheduleCert (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
          rateHalfChallengeBits (deployedRateHalfWitness logCells).roundBounds),
        Q ≤ 2 ^ 64 ∧ (deployedRateHalfWitness logCells).checkOk 18240 = true ∧
        (deployedRateHalfWitness logCells).totalCap ≤ 240 :=
  fun logCells hLo hHi =>
    ⟨.turboShake400, 2 ^ 64, deployedRateHalfScheduleCert logCells hLo hHi,
     Nat.le_refl _, deployedRateHalfWitness_checkOk logCells hLo hHi,
     (deployedRateHalfWitness_matches_profile logCells hLo hHi).1⟩

/-- Concrete existential witness for `#verify_inhabited` on `zkHemV2_rateHalf_all13_budget_lt_128`. -/
theorem inhabited_rateHalfCert_20 :
    ∃ (_prof : WhirCommitmentProfile) (logCells Q : Nat)
      (_ : WhirScheduleCert (deployedRateHalfEnv logCells) (deployedRateHalfSched logCells)
        rateHalfChallengeBits (deployedRateHalfWitness logCells).roundBounds),
      16 ≤ logCells ∧ logCells ≤ 28 ∧ Q ≤ 2 ^ 64 ∧
      (deployedRateHalfWitness logCells).checkOk 18240 = true :=
  ⟨.turboShake400, 20, 2 ^ 64, deployedRateHalfScheduleCert 20 (by decide) (by decide),
   by decide, by decide, Nat.le_refl _, deployedRateHalfWitness_checkOk 20 (by decide) (by decide)⟩

/-- `#tooth` Out-of-range table sizes (`15` and `29`) are rejected by `checkOk 18240`. -/
theorem tooth_rateHalf_out_of_range_rejected (logCells : Nat)
    (hOut : logCells = 15 ∨ logCells = 29) :
    (deployedRateHalfWitness logCells).checkOk 18240 = false := by
  rcases hOut with rfl | rfl <;> decide +kernel

/-- `#tooth` Legacy 256-bit Merkle digests violate `< 2^-128` QROM soundness at `Q = 2^64` even
    when combined with the certified whole-schedule `RateHalfJohnson` RBR budget. -/
theorem tooth_rateHalf_256bit_digest_violates_qrom_128 (logCells : Nat) :
    ¬ RatBound.lt
        (RatBound.add (rateHalfProdQromError logCells (2 ^ 64)) (merkle256QromBound (2 ^ 64)))
        (RatBound.invPow2 128) := by
  intro hLt
  have hMerLe : RatBound.le (merkle256QromBound (2 ^ 64))
      (RatBound.add (rateHalfProdQromError logCells (2 ^ 64)) (merkle256QromBound (2 ^ 64))) := by
    let s := rateHalfProdQromError logCells (2 ^ 64)
    let m := merkle256QromBound (2 ^ 64)
    show m.num * (s.den * m.den) ≤ (s.num * m.den + m.num * s.den) * m.den
    have h1 : m.num * (s.den * m.den) = (m.num * s.den) * m.den := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [h1]; exact Nat.mul_le_mul_right m.den (Nat.le_add_left _ _)
  have hMerLt := ratBound_lt_of_le_of_lt_packed hMerLe hLt
  revert hMerLt; unfold merkle256QromBound; decide +kernel

#verify_kernel deployedRateHalfScheduleCert

#verify_constructive
  Qsag.ZkHemV2RateHalfCert.deployedRateHalfWitness_checkOk
  Qsag.ZkHemV2RateHalfCert.deployedRateHalfWitness_matches_profile
  Qsag.ZkHemV2RateHalfCert.zkHemV2_rateHalf_all13_budget_lt_128
  Qsag.ZkHemV2RateHalfCert.zkHemV2_rateHalf_succinct_qrom_soundness_128
  Qsag.ZkHemV2RateHalfCert.inhabited_rateHalfCert_all13
  Qsag.ZkHemV2RateHalfCert.inhabited_rateHalfCert_20
  Qsag.ZkHemV2RateHalfCert.tooth_rateHalf_out_of_range_rejected
  Qsag.ZkHemV2RateHalfCert.tooth_rateHalf_256bit_digest_violates_qrom_128

#verify_inhabited
  Qsag.ZkHemV2RateHalfCert.zkHemV2_rateHalf_all13_budget_lt_128
  Qsag.ZkHemV2RateHalfCert.inhabited_rateHalfCert_20

#tooth_pair Qsag.ZkHemV2RateHalfCert.deployedRateHalfWitness_checkOk vs
  Qsag.ZkHemV2RateHalfCert.tooth_rateHalf_out_of_range_rejected
#tooth_pair Qsag.ZkHemV2RateHalfCert.zkHemV2_rateHalf_all13_budget_lt_128 vs
  Qsag.ZkHemV2RateHalfCert.tooth_rateHalf_256bit_digest_violates_qrom_128

end Qsag.ZkHemV2RateHalfCert
end
