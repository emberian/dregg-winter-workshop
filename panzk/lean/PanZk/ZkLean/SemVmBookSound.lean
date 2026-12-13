import PanZk.ZkLean.SemVmBookLeafBounds
import PanZk.ZkLean.SemVmBookSoundBase
import PanZk.ZkLean.ZkLeanBookSound
import PanZk.ZkLean.ZkLeanKernelRefine
import PanZk.ZkLean.ZkHolBookSound

/-!
# `PanZk.ZkLean.SemVmBookSound` — Modular Trace-Scoped Whole-Book Soundness Umbrella

Re-exports the modularized, fast-elaborating (`< 20s`, `< 4 GB` RSS) soundness libraries for
`zkLeanSemBook` and `zkHolSemBook`, replacing the monolithic uncompiled draft and upgrading every
collision/preimage escape clause to trace-scoped finite-query predicates (`CollisionAmong H Q`,
`HolEmptyLeafPreimageAmong H (· ∈ traceBlocks)`):

* `PanZk.ZkLean.SemVmBookLeafBounds`: `R_6` leaf index bounds & `N-1`/`N-2` wrapping teeth.
* `PanZk.ZkLean.SemVmBookSoundBase`: `ScopedSemSponge`, `bookSem_extract_spongeQueries`,
  `merkleClimb_sound_on`, and `exprHash_inj_on`.
* `PanZk.ZkLean.ZkLeanBookSound` (`ZkLeanBuildTreeSound`, `ZkLeanStructuralSound`, `ZkLeanDefeqSound`)
  & `PanZk.ZkLean.ZkLeanKernelRefine`: region `evalSrc` contracts and substantive kernel refinement
  theorems (`zlCheckEqStructSrc_refines_kernel`, `zlCheckModusPonens_refines_hasType`,
  `zlCheckOpKeep_refines_kernel`, `zlCheckEtaLam_refines_defEq`, `zlRootSrc_refines_closed_hasType`).
* `PanZk.ZkLean.ZkHolBookSound` (`ZkHolBookSoundSem`, `ZkHolBookSoundContracts`, `ZkHolRegionsCore`,
  `ZkHolRegionsNode`, `ZkHolRegionsMemo`, `ZkHolRegionsStep`): trace-scoped 12-region whole-book
  soundness `zkHolSemBook_regions_sound` establishing `PanZk.HolMeta.Deriv`.
-/

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlBuildTableTreeSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlCheckStructuralSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlCheckNatMulSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlCheckDefeqSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndSwarLvlSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndExprPosSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndCheckCtorSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndCheckMinorRhsSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndCheckRecInstSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndMerkleFoldSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlCustomIndRootSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlCheckEqStructSrc_refines_kernel
  PanZk.ZkLean.SemVmBookSound.zlCheckModusPonens_refines_hasType
  PanZk.ZkLean.SemVmBookSound.zlCheckOpKeep_refines_kernel
  PanZk.ZkLean.SemVmBookSound.zlCheckEtaLam_refines_defEq
  PanZk.ZkLean.SemVmBookSound.zlRootSrc_refines_closed_hasType
  PanZk.ZkLean.SemVmBookSound.zkHolSemBook_regions_sound
