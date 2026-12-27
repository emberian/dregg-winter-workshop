-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRelocA
import Dsig.Tactics.KernelDecide

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl

set_option autoImplicit false
set_option Elab.async false

theorem reloc_sys_ok : oneRegionCheck false SbpfSyscalls.sysSrc = true := by
  dsimp only [SbpfSyscalls.sysSrc, SbpfChiplets.src, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_sysCopy_ok : oneRegionCheck false SbpfSyscalls.sysCopySrc = true := by
  dsimp only [SbpfSyscalls.sysCopySrc, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_sysCmp_ok : oneRegionCheck false SbpfSyscalls.sysCmpSrc = true := by
  dsimp only [SbpfSyscalls.sysCmpSrc, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

theorem reloc_sysRet_ok : oneRegionCheck false SbpfSyscalls.sysRetSrc = true := by
  dsimp only [SbpfSyscalls.sysRetSrc, SemM.regionC]; exact oneRegionCheck_sp false _ _ _ _ _ (by kernel_decide)

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
