import PanZk.ZkLean.SemVmBookLeafBounds
import PanZk.ZkLean.SemVmBookSoundBase
import PanZk.ZkLean.ZkLeanBookSound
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
* `PanZk.ZkLean.ZkLeanBookSound`: the region contracts of `zkLeanSemBook`, their refinement of the typing
  judgment (`*_refines_kernel`), and the whole book: `zkLeanSemBook_regions_sound` (an accepted
  certificate without ports types its goal over the committed environment, or a hash event occurred
  among the blocks of the run and the statement), `zkLeanSemBook_reflect_built_sound` (the same for a goal
  that the receiver knows by the digests of its arguments) and `zkLeanSemBook_trace_typed` (from a committed trace).
* `PanZk.ZkLean.ZkHolBookSound` (`ZkHolBookSoundSem`, `ZkHolBookSoundContracts`, `ZkHolRegionsCore`,
  `ZkHolRegionsNode`, `ZkHolRegionsMemo`, `ZkHolRegionsStep`): trace-scoped 12-region whole-book
  soundness `zkHolSemBook_regions_sound` establishing `PanZk.HolMeta.Deriv`.
-/

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlBuildTableTreeSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlCheckStructuralSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlCheckNatMulSrc_row
  PanZk.ZkLean.SemVmBookSound.zlCheckDefeqSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndSwarLvlSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndExprPosSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndCheckCtorSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndCheckMinorRhsSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndCheckRecInstSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlIndMerkleFoldSrc_eval_sound
  PanZk.ZkLean.InductiveKernelCheck.zlCustomIndRootSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlCheckEqStructSrc_refines_kernel
  PanZk.ZkLean.SemVmBookSound.zlCheckCongSubstAppSrc_refines_kernel
  PanZk.ZkLean.SemVmBookSound.zlCheckBindIotaSrc_refines_kernel
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_regions_sound
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_reflect_sound
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_reflect_built_sound
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_trace_typed
  PanZk.ZkLean.SemVmBookSound.zkHolSemBook_regions_sound
