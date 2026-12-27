-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRelocA
import Dsig.Tactics.KernelDecide

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SbpfSparse (sparseEntrySrc)

set_option autoImplicit false
set_option Elab.async false

theorem repeatedSparse_head_ok : oneRegionCheck true sparseEntrySrc = true := by
  unfold sparseEntrySrc SP.region
  exact oneRegionCheck_sp true _ _ _ _ _ (by kernel_decide)

theorem reloc_alu_ok : oneRegionCheck false (SbpfChiplets.src SbpfChiplets.rAlu "sbpf_alu" SbpfChiplets.aluProg) = true := by
  dsimp only [SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_shift_ok : oneRegionCheck false (SbpfChiplets.src SbpfChiplets.rShift "sbpf_shift" SbpfChiplets.shiftProg) = true := by
  dsimp only [SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_mul_ok : oneRegionCheck false (SbpfChiplets.src SbpfChiplets.rMul "sbpf_mul" SbpfChiplets.mulProg) = true := by
  dsimp only [SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_touched_ok : oneRegionCheck false SbpfSparse.touchedSrc = true := by
  dsimp only [SbpfSparse.touchedSrc, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_tapeHash_ok : oneRegionCheck false SbpfSparse.tapeHashSrc = true := by
  dsimp only [SbpfSparse.tapeHashSrc, SbpfSparse.tapeHashAt, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_branch_ok : oneRegionCheck false (SbpfChiplets.src SbpfChiplets.rBranch "sbpf_branch" SbpfChiplets.branchProg) = true := by
  dsimp only [SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
