-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRelocA
import Dsig.Tactics.KernelDecide

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl

set_option autoImplicit false
set_option Elab.async false

theorem reloc_rec_ok : oneRegionCheck false (SemM.regionC SbpfSyscalls.rRec "sbpf_rec" 1 SbpfSyscalls.sysCarry SbpfCallRegions.recProg) = true := by
  dsimp only [SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_recChunk_ok : oneRegionCheck false (SemM.regionC SbpfCallRegions.rRecChunk "sbpf_rec_chunk" 1 SbpfSyscalls.sysCarry SbpfCallRegions.recChunkProg) = true := by
  dsimp only [SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_recBytes_ok : oneRegionCheck false (SemM.regionC SbpfCallRegions.rRecBytes "sbpf_rec_bytes" 1 SbpfSyscalls.sysCarry SbpfCallRegions.recBytesProg) = true := by
  dsimp only [SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_recEnd_ok : oneRegionCheck false (SemM.regionC SbpfCallRegions.rRecEnd "sbpf_rec_end" 1 SbpfSyscalls.sysCarry SbpfCallRegions.recEndProg) = true := by
  dsimp only [SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
