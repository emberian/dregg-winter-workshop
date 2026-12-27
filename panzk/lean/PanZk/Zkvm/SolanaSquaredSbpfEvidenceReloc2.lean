-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRelocA
import Dsig.Tactics.KernelDecide

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl

set_option autoImplicit false
set_option Elab.async false

theorem reloc_sparseCall_ok : oneRegionCheck false SbpfSparse.sparseCallSrc = true := by
  dsimp only [SbpfSparse.sparseCallSrc, SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_mem_ok : oneRegionCheck false (SbpfChiplets.src SbpfChiplets.rMem "sbpf_mem" SbpfChiplets.memProg) = true := by
  dsimp only [SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_decode_ok : oneRegionCheck false SbpfSparse.sparseDecodeSrc = true := by
  dsimp only [SbpfSparse.sparseDecodeSrc, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_open_ok : oneRegionCheck false SbpfSparse.openSrc = true := by
  dsimp only [SbpfSparse.openSrc, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
