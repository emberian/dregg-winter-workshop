module
/-
# Qsag.Protocol.Aggregation.ZkHemV2JohnsonCert — Unconditional `SeededScheduleCert` Inhabitants for All 13 Deployed `Johnson400` Schedules (`16 ≤ logCells ≤ 28`, Wire Tags 16–17)

Constructs concrete, axiom-clean `SeededScheduleCert` inhabitants at true packed round challenge
width `packedRoundChallengeBits = 2000 + 32 * 267 = 10544` bits for **all 13 deployed table
sizes** `16 ≤ logCells ≤ 28` (`zkHemV2ProdSched logCells`, wire tags 16–17):

1. **Concrete Multi-Stage Sliced-CWYZ26 Witnesses (`deployedJohnsonWitness`):**
   Every stage matches `zkHemV2ProdSched logCells` in `(foldK, logDomain, oodCount, queryCount)`
   and clears `checkOk 8544 = true` (`8544 + 2000 = 10544 = packedRoundChallengeBits`), with every
   round bounded pointwise by `packedSeededRoundBounds logCells` (total cap sum `≤ 2781 ≤ 3267` in
   units of `2^-270`).
2. **Concrete `SeededScheduleCert` Inhabitants (`deployedJohnsonScheduleCert`):**
   Transported directly onto `zkHemV2ProdSched logCells` via `buildPackedWhirCertForSched`,
   discharging the `SeededScheduleCert` obligation unconditionally across `16 ≤ logCells ≤ 28`.
3. **Unconditional Closed Succinct-Transcript QROM Soundness `< 2^-128`
   (`zkHemV2_deployed_johnson400_succinct_qrom_soundness_128`):**
   Eliminates the free `SeededScheduleCert` hypothesis for all `16 ≤ logCells ≤ 28` and `Q ≤ 2^64`.
-/

public import Qsag.Protocol.Aggregation.RateHalfWhirCertCore
public import Qsag.Protocol.Aggregation.ZkHemV2PackedFiberCerts
import Qsag.Tactic.AssuranceKit

public section
namespace Qsag.ZkHemV2JohnsonCert

open Qsag Qsag.ClosedFs Qsag.ClosedWhir Qsag.ZkHemV2Cert Qsag.ZkHemV2Packed Qsag.RateHalfCertCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 100000

/-- Concrete multi-stage sliced-CWYZ26 witness table for all 13 deployed `Johnson400` schedules
    (`16 ≤ logCells ≤ 28`, wire tags 16–17) at packed round challenge width
    `packedRoundChallengeBits = 8544 + 2000 = 10544` bits. -/
@[expose] def deployedJohnsonWitness : Nat → RateHalfSchedWitness
  | 16 => ⟨16, [
      ⟨4, 14, 2, 5, 267, 12, 8385, 507, 1, 1, [⟨8194, 18, 471, 1⟩, ⟨16387, 15, 505, 1⟩, ⟨32773, 13, 687, 1⟩, ⟨65545, 12, 905, 1⟩]⟩,
      ⟨3, 13, 4, 2, 136, 9, 2150, 8, 1, 1, [⟨2052, 23, 630, 1⟩, ⟨4101, 14, 579, 1⟩, ⟨8198, 11, 664, 1⟩]⟩,
      ⟨3, 12, 6, 2, 92, 6, 586, 7, 0, 0, [⟨520, 13, 322, 1⟩, ⟨1032, 7, 194, 1⟩, ⟨2057, 5, 182, 1⟩]⟩
    ]⟩
  | 17 => ⟨17, [
      ⟨5, 14, 2, 5, 267, 12, 8385, 507, 1, 1, [⟨8194, 18, 471, 1⟩, ⟨16387, 15, 505, 1⟩, ⟨32773, 13, 687, 1⟩, ⟨65545, 12, 905, 1⟩, ⟨131089, 12, 706, 1⟩]⟩,
      ⟨3, 13, 4, 2, 136, 9, 2150, 8, 1, 1, [⟨2052, 23, 630, 1⟩, ⟨4101, 14, 579, 1⟩, ⟨8198, 11, 664, 1⟩]⟩,
      ⟨4, 11, 6, 2, 92, 5, 313, 7, 0, 0, [⟨264, 8, 144, 1⟩, ⟨520, 4, 105, 1⟩, ⟨1033, 3, 95, 1⟩, ⟨2058, 3, 73, 1⟩]⟩
    ]⟩
  | 18 => ⟨18, [
      ⟨5, 15, 2, 5, 267, 13, 16619, 127, 1, 1, [⟨16387, 32, 1378, 1⟩, ⟨32772, 26, 1381, 1⟩, ⟨65542, 23, 1485, 1⟩, ⟨131083, 24, 1123, 1⟩, ⟨262164, 34, 866, 2⟩]⟩,
      ⟨3, 14, 4, 2, 136, 10, 4251, 8, 1, 1, [⟨4100, 26, 990, 1⟩, ⟨8197, 18, 849, 1⟩, ⟨16391, 14, 1164, 1⟩]⟩,
      ⟨4, 12, 6, 2, 92, 6, 586, 7, 0, 0, [⟨520, 13, 322, 1⟩, ⟨1032, 7, 194, 1⟩, ⟨2057, 5, 182, 1⟩, ⟨4106, 4, 224, 1⟩]⟩
    ]⟩
  | 19 => ⟨19, [
      ⟨5, 16, 2, 5, 267, 14, 33174, 128, 1, 1, [⟨32772, 33, 1711, 1⟩, ⟨65542, 42, 1220, 2⟩, ⟨131082, 37, 1191, 2⟩, ⟨262162, 39, 1159, 4⟩, ⟨524322, 39, 1148, 8⟩]⟩,
      ⟨3, 15, 4, 2, 136, 11, 8452, 8, 1, 1, [⟨8197, 24, 1400, 1⟩, ⟨16390, 19, 1225, 1⟩, ⟨32777, 16, 1443, 1⟩]⟩,
      ⟨4, 13, 6, 2, 92, 7, 1134, 8, 0, 0, [⟨1032, 14, 458, 1⟩, ⟨2057, 8, 363, 1⟩, ⟨4106, 7, 276, 1⟩, ⟨8204, 6, 279, 1⟩]⟩
    ]⟩
  | 20 => ⟨20, [
      ⟨5, 17, 2, 5, 267, 15, 66284, 128, 1, 1, [⟨65541, 45, 1453, 2⟩, ⟨131081, 44, 1392, 4⟩, ⟨262160, 43, 1364, 7⟩, ⟨524319, 39, 1367, 12⟩, ⟨1048637, 40, 1351, 24⟩]⟩,
      ⟨3, 16, 4, 2, 136, 12, 16856, 8, 1, 1, [⟨16390, 22, 1508, 1⟩, ⟨32776, 18, 1868, 1⟩, ⟨65549, 17, 1604, 1⟩]⟩,
      ⟨4, 14, 6, 2, 92, 8, 2230, 8, 0, 0, [⟨2056, 13, 496, 1⟩, ⟨4105, 9, 425, 1⟩, ⟨8203, 7, 495, 1⟩, ⟨16399, 6, 722, 1⟩]⟩
    ]⟩
  | 21 => ⟨21, [
      ⟨6, 17, 2, 5, 267, 15, 66284, 128, 1, 1, [⟨65541, 45, 1453, 2⟩, ⟨131081, 44, 1392, 4⟩, ⟨262160, 43, 1364, 7⟩, ⟨524319, 39, 1367, 12⟩, ⟨1048637, 40, 1351, 24⟩, ⟨2097273, 37, 1376, 46⟩]⟩,
      ⟨3, 16, 4, 2, 136, 12, 16856, 8, 1, 1, [⟨16390, 22, 1508, 1⟩, ⟨32776, 18, 1868, 1⟩, ⟨65549, 17, 1604, 1⟩]⟩,
      ⟨4, 14, 6, 2, 92, 8, 2230, 8, 0, 0, [⟨2056, 13, 496, 1⟩, ⟨4105, 9, 425, 1⟩, ⟨8203, 7, 495, 1⟩, ⟨16399, 6, 722, 1⟩]⟩
    ]⟩
  | 22 => ⟨22, [
      ⟨6, 18, 2, 5, 267, 16, 132504, 128, 1, 1, [⟨131081, 46, 1522, 5⟩, ⟨262160, 40, 1521, 8⟩, ⟨524318, 42, 1481, 16⟩, ⟨1048635, 38, 1517, 30⟩, ⟨2097268, 39, 1495, 60⟩, ⟨4194535, 38, 1507, 119⟩]⟩,
      ⟨4, 16, 4, 2, 136, 12, 16856, 8, 1, 1, [⟨16390, 22, 1508, 1⟩, ⟨32776, 18, 1868, 1⟩, ⟨65549, 17, 1604, 1⟩, ⟨131094, 18, 1249, 1⟩]⟩,
      ⟨4, 14, 6, 2, 92, 8, 2230, 8, 0, 0, [⟨2056, 13, 496, 1⟩, ⟨4105, 9, 425, 1⟩, ⟨8203, 7, 495, 1⟩, ⟨16399, 6, 722, 1⟩]⟩
    ]⟩
  | 23 => ⟨23, [
      ⟨6, 19, 2, 5, 267, 17, 266323, 512, 1, 1, [⟨262166, 22, 839, 1⟩, ⟨524331, 30, 700, 2⟩, ⟨1048661, 30, 698, 4⟩, ⟨2097321, 30, 698, 7⟩, ⟨4194640, 28, 702, 13⟩, ⟨8389278, 28, 702, 26⟩]⟩,
      ⟨4, 17, 4, 2, 136, 13, 33662, 8, 1, 1, [⟨32776, 20, 1736, 1⟩, ⟨65548, 19, 1542, 1⟩, ⟨131093, 27, 1105, 2⟩, ⟨262183, 27, 1092, 3⟩]⟩,
      ⟨3, 16, 6, 2, 92, 10, 8805, 8, 1, 1, [⟨8203, 9, 666, 1⟩, ⟨16398, 8, 650, 1⟩, ⟨32788, 7, 896, 1⟩]⟩,
      ⟨3, 15, 8, 2, 70, 7, 2360, 8, 0, 0, [⟨2065, 7, 406, 1⟩, ⟨4115, 5, 389, 1⟩, ⟨8214, 4, 522, 1⟩]⟩
    ]⟩
  | 24 => ⟨24, [
      ⟨6, 20, 2, 5, 266, 18, 531228, 512, 1, 1, [⟨524324, 34, 1016, 5⟩, ⟨1048647, 34, 1012, 10⟩, ⟨2097292, 31, 1040, 19⟩, ⟨4194583, 31, 1038, 38⟩, ⟨8389165, 32, 1024, 76⟩, ⟨16778328, 31, 1037, 151⟩]⟩,
      ⟨4, 18, 4, 2, 136, 14, 67276, 8, 1, 1, [⟨65548, 20, 1556, 1⟩, ⟨131093, 28, 1166, 2⟩, ⟨262182, 28, 1152, 3⟩, ⟨524361, 26, 1150, 5⟩]⟩,
      ⟨3, 17, 6, 2, 92, 11, 17571, 8, 1, 1, [⟨16397, 8, 826, 1⟩, ⟨32787, 8, 643, 1⟩, ⟨65567, 7, 937, 1⟩]⟩,
      ⟨3, 16, 8, 2, 70, 8, 4689, 8, 0, 0, [⟨4114, 6, 374, 1⟩, ⟨8213, 5, 364, 1⟩, ⟨16411, 4, 501, 1⟩]⟩
    ]⟩
  | 25 => ⟨25, [
      ⟨6, 21, 2, 5, 266, 19, 1062391, 512, 1, 1, [⟨1048647, 33, 1030, 10⟩, ⟨2097292, 33, 1027, 20⟩, ⟨4194582, 31, 1050, 39⟩, ⟨8389162, 32, 1035, 78⟩, ⟨16778323, 32, 1035, 156⟩, ⟨33556644, 31, 1049, 311⟩]⟩,
      ⟨4, 19, 4, 2, 136, 15, 134504, 8, 1, 1, [⟨131093, 29, 1198, 2⟩, ⟨262182, 28, 1184, 3⟩, ⟨524360, 28, 1177, 6⟩, ⟨1048717, 27, 1175, 11⟩]⟩,
      ⟨4, 17, 6, 2, 92, 11, 17571, 8, 1, 1, [⟨16397, 8, 826, 1⟩, ⟨32787, 8, 643, 1⟩, ⟨65567, 7, 937, 1⟩, ⟨131127, 7, 846, 1⟩]⟩,
      ⟨3, 16, 8, 2, 70, 8, 4689, 8, 0, 0, [⟨4114, 6, 374, 1⟩, ⟨8213, 5, 364, 1⟩, ⟨16411, 4, 501, 1⟩]⟩
    ]⟩
  | 26 => ⟨26, [
      ⟨6, 22, 2, 5, 266, 20, 2131373, 1177, 1, 1, [⟨2097325, 29, 667, 6⟩, ⟨4194648, 25, 690, 11⟩, ⟨8389294, 25, 690, 22⟩, ⟨16778586, 25, 690, 44⟩, ⟨33557171, 25, 690, 88⟩, ⟨67114341, 25, 690, 175⟩]⟩,
      ⟨5, 19, 4, 2, 136, 15, 134504, 8, 1, 1, [⟨131093, 29, 1198, 2⟩, ⟨262182, 28, 1184, 3⟩, ⟨524360, 28, 1177, 6⟩, ⟨1048717, 27, 1175, 11⟩, ⟨2097430, 25, 1189, 21⟩]⟩,
      ⟨4, 17, 6, 2, 92, 11, 17571, 8, 1, 1, [⟨16397, 8, 826, 1⟩, ⟨32787, 8, 643, 1⟩, ⟨65567, 7, 937, 1⟩, ⟨131127, 7, 846, 1⟩]⟩,
      ⟨3, 16, 8, 2, 70, 8, 4689, 8, 0, 0, [⟨4114, 6, 374, 1⟩, ⟨8213, 5, 364, 1⟩, ⟨16411, 4, 501, 1⟩]⟩
    ]⟩
  | 27 => ⟨27, [
      ⟨6, 23, 2, 5, 266, 21, 4262681, 1177, 1, 1, [⟨4194647, 25, 692, 11⟩, ⟨8389293, 25, 692, 22⟩, ⟨16778585, 25, 691, 44⟩, ⟨33557169, 25, 691, 88⟩, ⟨67114336, 25, 691, 176⟩, ⟨134228670, 25, 691, 351⟩]⟩,
      ⟨5, 20, 4, 2, 136, 16, 268959, 8, 1, 1, [⟨262182, 28, 1201, 3⟩, ⟨524360, 28, 1193, 6⟩, ⟨1048716, 26, 1199, 11⟩, ⟨2097428, 26, 1196, 22⟩, ⟨4194853, 25, 1207, 43⟩]⟩,
      ⟨4, 18, 6, 2, 92, 12, 35105, 8, 1, 1, [⟨32787, 8, 695, 1⟩, ⟨65567, 7, 1087, 1⟩, ⟨131126, 7, 946, 1⟩, ⟨262245, 7, 899, 1⟩]⟩,
      ⟨4, 16, 8, 2, 70, 8, 4689, 8, 0, 0, [⟨4114, 6, 374, 1⟩, ⟨8213, 5, 364, 1⟩, ⟨16411, 4, 501, 1⟩, ⟨32807, 4, 432, 1⟩]⟩
    ]⟩
  | 28 => ⟨28, [
      ⟨6, 24, 2, 5, 266, 22, 8525299, 1177, 1, 1, [⟨8389293, 27, 675, 23⟩, ⟨16778584, 26, 682, 45⟩, ⟨33557167, 26, 681, 89⟩, ⟨67114333, 25, 692, 177⟩, ⟨134228665, 25, 692, 353⟩, ⟨268457328, 25, 692, 705⟩]⟩,
      ⟨6, 20, 4, 2, 136, 16, 268959, 8, 1, 1, [⟨262182, 28, 1201, 3⟩, ⟨524360, 28, 1193, 6⟩, ⟨1048716, 26, 1199, 11⟩, ⟨2097428, 26, 1196, 22⟩, ⟨4194853, 25, 1207, 43⟩, ⟨8389702, 24, 1224, 85⟩]⟩,
      ⟨4, 18, 6, 2, 92, 12, 35105, 8, 1, 1, [⟨32787, 8, 695, 1⟩, ⟨65567, 7, 1087, 1⟩, ⟨131126, 7, 946, 1⟩, ⟨262245, 7, 899, 1⟩]⟩,
      ⟨4, 16, 8, 2, 70, 8, 4689, 8, 0, 0, [⟨4114, 6, 374, 1⟩, ⟨8213, 5, 364, 1⟩, ⟨16411, 4, 501, 1⟩, ⟨32807, 4, 432, 1⟩]⟩
    ]⟩
  | n => ⟨n, []⟩

/-- Concrete executable WHIR verifier environment for deployed `Johnson400` table size `logCells`. -/
def deployedJohnsonEnv (logCells : Nat) : WhirEnv QuinticGoldilocks :=
  rateHalfEnvOf (deployedJohnsonWitness logCells)

/-- Every deployed `Johnson400` witness (`16 ≤ logCells ≤ 28`) passes the sliced-CWYZ26, Johnson,
    OOD, combiner, and Lehmer distinct-fiber query verifier at `hiBits = 8544`. -/
theorem deployedJohnsonWitness_checkOk (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) :
    (deployedJohnsonWitness logCells).checkOk 8544 = true := by
  have hc : logCells = 16 ∨ logCells = 17 ∨ logCells = 18 ∨ logCells = 19 ∨ logCells = 20 ∨
      logCells = 21 ∨ logCells = 22 ∨ logCells = 23 ∨ logCells = 24 ∨ logCells = 25 ∨
      logCells = 26 ∨ logCells = 27 ∨ logCells = 28 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Every deployed `Johnson400` witness matches the exact stage geometry and Stage-0 language
    condition of `zkHemV2ProdSched logCells`. -/
theorem deployedJohnsonWitness_matches_prod (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) :
    schedMatchesWitness (zkHemV2ProdSched logCells) (deployedJohnsonWitness logCells) = true := by
  have hStages : (zkHemV2ProdSched logCells).stages = packedProdStages logCells := by
    simp only [zkHemV2ProdSched.public_eqs, packedProdStages_eq logCells hLo hHi]
  have hMatchPacked :
      schedMatchesWitness (packedProdSched logCells) (deployedJohnsonWitness logCells) = true := by
    have hc : logCells = 16 ∨ logCells = 17 ∨ logCells = 18 ∨ logCells = 19 ∨ logCells = 20 ∨
        logCells = 21 ∨ logCells = 22 ∨ logCells = 23 ∨ logCells = 24 ∨ logCells = 25 ∨
        logCells = 26 ∨ logCells = 27 ∨ logCells = 28 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hCon : ∀ (s₁ s₂ : WhirVerifierSchedule) (w : RateHalfSchedWitness),
      s₁.stages = s₂.stages → schedMatchesWitness s₁ w = schedMatchesWitness s₂ w := by
    intro s₁ s₂ w h; unfold schedMatchesWitness; rw [h]
  rw [hCon (zkHemV2ProdSched logCells) (packedProdSched logCells) _ hStages]
  exact hMatchPacked

private theorem list_zip_all_le_getD :
    ∀ (xs ys : List Nat) (r : Nat),
      (xs.zip ys).all (fun p => decide (p.1 ≤ p.2)) = true →
      r < xs.length → r < ys.length → xs.getD r 0 ≤ ys.getD r 0
  | [], _, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | _, [], _, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | x :: xs, y :: ys, 0, hAll, _, _ => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact of_decide_eq_true hAll.1
  | x :: xs, y :: ys, r + 1, hAll, hrx, hry => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact list_zip_all_le_getD xs ys r hAll.2 (Nat.lt_of_succ_lt_succ hrx) (Nat.lt_of_succ_lt_succ hry)

/-- Every per-round cap of `deployedJohnsonWitness logCells` is bounded pointwise by the
    certified `packedSeededCapsAux` envelope across all 13 deployed sizes `16 ≤ logCells ≤ 28`. -/
theorem deployedJohnsonWitness_caps_le_envelope (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) :
    ((roundCapsAux (deployedJohnsonWitness logCells).stages).zip
      (packedSeededCapsAux 0 (packedProdStages logCells))).all (fun p => decide (p.1 ≤ p.2)) = true := by
  have hc : logCells = 16 ∨ logCells = 17 ∨ logCells = 18 ∨ logCells = 19 ∨ logCells = 20 ∨
      logCells = 21 ∨ logCells = 22 ∨ logCells = 23 ∨ logCells = 24 ∨ logCells = 25 ∨
      logCells = 26 ∨ logCells = 27 ∨ logCells = 28 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- **Concrete `SeededScheduleCert` inhabitant for every deployed `Johnson400` table size
    `16 ≤ logCells ≤ 28` at full packed challenge width `packedRoundChallengeBits = 10544` bits.** -/
def deployedJohnsonScheduleCert (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) :
    SeededScheduleCert (deployedJohnsonEnv logCells) logCells :=
  let w := deployedJohnsonWitness logCells
  let hOk := deployedJohnsonWitness_checkOk logCells hLo hHi
  let hMatch := deployedJohnsonWitness_matches_prod logCells hLo hHi
  let hCaps := deployedJohnsonWitness_caps_le_envelope logCells hLo hHi
  buildPackedWhirCertForSched 8544 (zkHemV2ProdSched logCells) w hOk hMatch
    (packedSeededRoundBounds logCells) (fun r hr => by
      have hNumEq : (zkHemV2ProdSched logCells).numRounds = w.toSched.numRounds :=
        schedMatchesWitness_numRounds (zkHemV2ProdSched logCells) w hMatch
      have hLenCaps : (roundCapsAux w.stages).length = w.toSched.numRounds := by
        have hRL := w.roundBounds_length 8544 hOk
        rw [RateHalfSchedWitness.roundBounds.public_eq_1, List.length_map] at hRL
        exact hRL
      have hStages : (zkHemV2ProdSched logCells).stages = packedProdStages logCells := by
        simp only [zkHemV2ProdSched.public_eqs, packedProdStages_eq logCells hLo hHi]
      have hLenEnv : (packedSeededCapsAux 0 (packedProdStages logCells)).length = w.toSched.numRounds := by
        rw [packedSeededCapsAux_length _ 0, ← hStages]
        exact hNumEq
      have hrCaps : r < (roundCapsAux w.stages).length := by omega
      have hrEnv : r < (packedSeededCapsAux 0 (packedProdStages logCells)).length := by omega
      have hCapLe : (roundCapsAux w.stages).getD r 0 ≤
          (packedSeededCapsAux 0 (packedProdStages logCells)).getD r 0 :=
        list_zip_all_le_getD _ _ r hCaps hrCaps hrEnv
      have hLhs : w.roundBounds.getD r RatBound.one = rhBound ((roundCapsAux w.stages).getD r 0) := by
        rw [RateHalfSchedWitness.roundBounds.public_eq_1, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem hrCaps, Option.map_some, Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrCaps, Option.getD_some]
      have hRhs : (packedSeededRoundBounds logCells).getD r RatBound.one =
          ⟨(packedSeededCapsAux 0 (packedProdStages logCells)).getD r 0, 2 ^ 270, Nat.two_pow_pos 270⟩ := by
        unfold packedSeededRoundBounds
        rw [hStages, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hrEnv,
            Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hrEnv, Option.getD_some]
      rw [hLhs, hRhs]
      show (roundCapsAux w.stages).getD r 0 * 2 ^ 270 ≤
        (packedSeededCapsAux 0 (packedProdStages logCells)).getD r 0 * rhDen
      exact Nat.mul_le_mul_right (2 ^ 270) hCapLe)

/-- **Unconditional Closed Succinct-Transcript QROM Soundness `< 2^-128` for All 13 Deployed
    `Johnson400` Schedules (`16 ≤ logCells ≤ 28`, `Q ≤ 2^64`, Wire Tags 16–17):**
    Discharges `SeededScheduleCert` unconditionally via `deployedJohnsonScheduleCert` at true
    packed challenge width `packedRoundChallengeBits = 10544` bits. -/
theorem zkHemV2_deployed_johnson400_succinct_qrom_soundness_128 {D : Type} [DecidableEq D]
    {cardX cardAnc Q : Nat} (logCells : Nat)
    (hLo : 16 ≤ logCells) (hHi : logCells ≤ 28) (hQ : Q ≤ 2 ^ 64)
    (M : MerkleSetup D QuinticGoldilocks) (dfltRoot : D)
    (codec : FsCodec (SuccinctRoundMsg D (WhirPub QuinticGoldilocks))
      (zkHemV2ProdSched logCells).numRounds cardX)
    (aux : Fin cardX → List (QuinticGoldilocks × List D))
    (claim : QuinticGoldilocks) (initRoots : Nat → D)
    (tblOf : Nat → D → Nat → QuinticGoldilocks)
    (hx : ¬ whirInLang (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
      ((whirSuccinctBridge (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
        packedRoundChallengeBits dfltRoot).liftStmt claim initRoots tblOf))
    (hRoots : ∀ (H : Fin cardX → BitVec packedRoundChallengeBits) (o : Fin cardX),
      succinctFsAccept
        (whirOracleIop (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
          packedRoundChallengeBits)
        (whirSuccinctBridge (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
          packedRoundChallengeBits dfltRoot)
        M codec aux claim initRoots H o = true →
      let str := fsTranscript codec H (codec.dec o)
      ∀ q ∈ (whirOracleIop (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
          packedRoundChallengeBits).queries claim (str.map (fun sc' => (sc'.1.pub, sc'.2))),
        M.root q.1 ((whirOracleIop (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
            packedRoundChallengeBits).depth q.1)
          (tblOf q.1 ((whirSuccinctBridge (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
            packedRoundChallengeBits dfltRoot).rootsOf initRoots (str.map Prod.fst) q.1)) =
          (whirSuccinctBridge (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
            packedRoundChallengeBits dfltRoot).rootsOf initRoots (str.map Prod.fst) q.1)
    (A : QuantumAdv cardX packedRoundChallengeBits cardAnc Q)
    (hMerkle : RatBound.le
      ⟨uniformOracleSum packedRoundChallengeBits cardX (fun H =>
          QVec.queryMassOn
            (succinctFsCollisionEvent
              (whirOracleIop (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
                packedRoundChallengeBits)
              (whirSuccinctBridge (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
                packedRoundChallengeBits dfltRoot)
              M codec aux claim initRoots tblOf H)
            (runQuantumAdv A H)),
        (2 ^ packedRoundChallengeBits) ^ cardX * (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
        Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos packedRoundChallengeBits))
          (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
      (merkle400QromBound Q)) :
    RatBound.lt
      ⟨uniformOracleSum packedRoundChallengeBits cardX (fun H =>
          QVec.queryMassOn
            (succinctFsAccept
              (whirOracleIop (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
                packedRoundChallengeBits)
              (whirSuccinctBridge (deployedJohnsonEnv logCells) (zkHemV2ProdSched logCells)
                packedRoundChallengeBits dfltRoot)
              M codec aux claim initRoots H)
            (runQuantumAdv A H)),
        (2 ^ packedRoundChallengeBits) ^ cardX * (prefixScale A Q (Nat.le_refl Q) * QVec.stateNormSq A.init),
        Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos packedRoundChallengeBits))
          (Nat.mul_pos (prefixScale_pos A Q (Nat.le_refl Q)) A.h_init_pos)⟩
      (RatBound.invPow2 128) :=
  zkHemV2_deployed_succinct_qrom_soundness_128 logCells hLo hHi hQ
    (deployedJohnsonEnv logCells) M dfltRoot
    (deployedJohnsonScheduleCert logCells hLo hHi)
    codec aux claim initRoots tblOf hx hRoots A hMerkle

/-- Inhabitedness witness: `SeededScheduleCert` is constructively inhabited for every deployed
    table size `16 ≤ logCells ≤ 28`, and `deployedJohnsonWitness` rejects out-of-range sizes. -/
theorem inhabited_deployedJohnsonScheduleCert_all13 :
    ∀ logCells : Nat, 16 ≤ logCells → logCells ≤ 28 →
      ∃ (env : WhirEnv QuinticGoldilocks) (_ : SeededScheduleCert env logCells),
        (deployedJohnsonWitness logCells).checkOk 8544 = true ∧
        schedMatchesWitness (zkHemV2ProdSched logCells) (deployedJohnsonWitness logCells) = true :=
  fun logCells hLo hHi =>
    ⟨deployedJohnsonEnv logCells, deployedJohnsonScheduleCert logCells hLo hHi,
     deployedJohnsonWitness_checkOk logCells hLo hHi,
     deployedJohnsonWitness_matches_prod logCells hLo hHi⟩

/-- Concrete existential witness for `#verify_inhabited` on `deployedJohnsonWitness_checkOk`. -/
theorem inhabited_deployedJohnsonScheduleCert_20 :
    ∃ (logCells : Nat) (env : WhirEnv QuinticGoldilocks) (_ : SeededScheduleCert env logCells),
      16 ≤ logCells ∧ logCells ≤ 28 ∧
      (deployedJohnsonWitness logCells).checkOk 8544 = true :=
  ⟨20, deployedJohnsonEnv 20, deployedJohnsonScheduleCert 20 (by decide) (by decide),
   by decide, by decide, deployedJohnsonWitness_checkOk 20 (by decide) (by decide)⟩

/-- `#tooth` Out-of-range table sizes (`15` and `29`) are rejected by `checkOk 8544`. -/
theorem tooth_deployedJohnson_out_of_range_rejected (logCells : Nat)
    (hOut : logCells = 15 ∨ logCells = 29) :
    (deployedJohnsonWitness logCells).checkOk 8544 = false := by
  rcases hOut with rfl | rfl <;> decide +kernel

/-- `#tooth` A 400-bit challenge width collapses `deployedJohnsonEnv`'s distinct-fiber query
    sampler to leaf `0` and cannot reach leaf `1`. -/
theorem tooth_400bit_seed_cannot_drive_deployedJohnson_queries (logCells : Nat) :
    ¬ ∃ seed : BitVec 400, (deployedJohnsonEnv logCells).chalPos seed.toNat 0 2 = 1 := by
  rw [deployedJohnsonEnv, rateHalfEnvOf_chalPos]
  exact tooth_400bit_seed_collapses_whirDistinctPosition

#verify_kernel deployedJohnsonScheduleCert

#verify_constructive
  Qsag.ZkHemV2JohnsonCert.deployedJohnsonWitness_checkOk
  Qsag.ZkHemV2JohnsonCert.deployedJohnsonWitness_matches_prod
  Qsag.ZkHemV2JohnsonCert.deployedJohnsonWitness_caps_le_envelope
  Qsag.ZkHemV2JohnsonCert.zkHemV2_deployed_johnson400_succinct_qrom_soundness_128
  Qsag.ZkHemV2JohnsonCert.inhabited_deployedJohnsonScheduleCert_all13
  Qsag.ZkHemV2JohnsonCert.inhabited_deployedJohnsonScheduleCert_20
  Qsag.ZkHemV2JohnsonCert.tooth_deployedJohnson_out_of_range_rejected
  Qsag.ZkHemV2JohnsonCert.tooth_400bit_seed_cannot_drive_deployedJohnson_queries

#verify_inhabited
  Qsag.ZkHemV2JohnsonCert.deployedJohnsonWitness_checkOk
  Qsag.ZkHemV2JohnsonCert.inhabited_deployedJohnsonScheduleCert_20

#tooth_pair Qsag.ZkHemV2JohnsonCert.deployedJohnsonWitness_checkOk vs
  Qsag.ZkHemV2JohnsonCert.tooth_deployedJohnson_out_of_range_rejected
#tooth_pair Qsag.ZkHemV2JohnsonCert.zkHemV2_deployed_johnson400_succinct_qrom_soundness_128 vs
  Qsag.ZkHemV2JohnsonCert.tooth_400bit_seed_cannot_drive_deployedJohnson_queries

end Qsag.ZkHemV2JohnsonCert
end
