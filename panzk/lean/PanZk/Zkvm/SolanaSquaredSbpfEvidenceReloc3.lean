-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRelocA
import Dsig.Tactics.KernelDecide

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl

set_option autoImplicit false
set_option Elab.async false

theorem reloc_div_ok : oneRegionCheck false (SbpfChiplets.src SbpfChiplets.rDiv "sbpf_div" SbpfChiplets.divProg) = true := by
  dsimp only [SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_endian_ok : oneRegionCheck false (SbpfChiplets.src SbpfChiplets.rEndian "sbpf_endian" SbpfChiplets.endianProg) = true := by
  dsimp only [SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_memSplit_ok : oneRegionCheck false (SbpfChiplets.src SbpfChiplets.rMemSplit "sbpf_mem_split" SbpfChiplets.memSplitProg) = true := by
  dsimp only [SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_rodata_ok : oneRegionCheck false (SbpfChiplets.src SbpfChiplets.rRodata "sbpf_rodata" SbpfChiplets.rodataProg) = true := by
  dsimp only [SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
