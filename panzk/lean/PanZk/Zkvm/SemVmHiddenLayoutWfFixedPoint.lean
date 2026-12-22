-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenLayoutWf

/-! # `PanZk.Zkvm.SemVmHiddenLayoutWfFixedPoint` — the fixed-point verifier's book has valid pointer layouts

`SemVmHiddenLayoutWf.bookFits` of `fixedPointSemVmVerifierBook`, region by region: every word a
lookup call port, an arena port or a lookup hash port reads is a word of its lane. Twelve regions
are evaluated whole by the kernel. `fp_child_plan_row` (1,325 operations, 151 arena ports) is read
in four passes: its three port lists fit `2^11` words, and its `fuel_out` word is past `2^10`
(`regionFits_of_bound`). `fixedPoint_layouts`: the exec, arena and hash links' layouts of any trace
of the book's regions are `RowValid`, `PartsValid` and `EntryValid`.

The file takes about a quarter of an hour of kernel evaluation, most of it the four passes.
-/

namespace PanZk.Zkvm.HiddenLayoutWf

set_option autoImplicit false
set_option maxRecDepth 8192

open PanZk.Zkvm.FixedPointSemVmVerifier PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg

theorem fp_0 : regionFits (compile fpEntrySrc) = true := by kernel_decide

theorem fp_1 : regionFits (compile fpDuplexRowSrc) = true := by kernel_decide

theorem fp_2 : regionFits (compile fpSponge17RowSrc) = true := by kernel_decide

theorem fpChildPlan_low : 2 ^ 10 < (compile fpChildPlanRowSrc).fuelOutWord + 2 := by kernel_decide

theorem fpChildPlan_exec : portsFit (10 + 1) (compile fpChildPlanRowSrc).lookupExecPorts = true := by kernel_decide

theorem fpChildPlan_arena : portsFit (10 + 1) (compile fpChildPlanRowSrc).arenaPorts = true := by kernel_decide

theorem fpChildPlan_hash : portsFit (10 + 1) (compile fpChildPlanRowSrc).lookupHashPorts = true := by kernel_decide

theorem fp_3 : regionFits (compile fpChildPlanRowSrc) = true :=
  regionFits_of_bound _ 10 fpChildPlan_low fpChildPlan_exec fpChildPlan_arena fpChildPlan_hash

theorem fp_4 : regionFits (compile fpCodePointRowSrc) = true := by kernel_decide

theorem fp_5 : regionFits (compile fpCoprocessorChainRowSrc) = true := by kernel_decide

theorem fp_6 : regionFits (compile fpRStarHashRowSrc) = true := by kernel_decide

theorem fp_7 : regionFits (compile fpVpTokenSinkSrc) = true := by kernel_decide

theorem fp_8 : regionFits (compile fpSumcheckRoundSrc) = true := by kernel_decide

theorem fp_9 : regionFits (compile fpGroupLoopSrc) = true := by kernel_decide

theorem fp_10 : regionFits (compile fpRlcClaimRowSrc) = true := by kernel_decide

theorem fp_11 : regionFits (compile fpEqCoordRowSrc) = true := by kernel_decide

theorem fp_12 : regionFits (compile fpClaimConstantsSrc) = true := by kernel_decide

/-- **The ports of every region of the fixed-point verifier's book read words of their lanes.** -/
theorem fixedPoint_fits : bookFits fixedPointSemVmVerifierBook = true := by
  show ([fpEntrySrc, fpDuplexRowSrc, fpSponge17RowSrc, fpChildPlanRowSrc, fpCodePointRowSrc,
    fpCoprocessorChainRowSrc, fpRStarHashRowSrc, fpVpTokenSinkSrc, fpSumcheckRoundSrc, fpGroupLoopSrc,
    fpRlcClaimRowSrc, fpEqCoordRowSrc, fpClaimConstantsSrc].all fun s => regionFits (compile s)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨fp_0, fp_1, fp_2, fp_3, fp_4, fp_5, fp_6, fp_7, fp_8, fp_9, fp_10, fp_11, fp_12⟩

/-- The fixed-point verifier's book. -/
theorem fixedPoint_layouts : BookLayoutsValid fixedPointSemVmVerifierBook := bookLayoutsValid _ fixedPoint_fits

#assert_std_axioms fixedPoint_fits fixedPoint_layouts

end PanZk.Zkvm.HiddenLayoutWf
