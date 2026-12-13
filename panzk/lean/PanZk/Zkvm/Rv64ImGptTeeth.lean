import PanZk.Zkvm.Rv64ImGptMmap

/-!
# `PanZk.Zkvm.Rv64ImGptTeeth` — Additional Circuit-Level Capability Refuters for `rv64ImGptBook`

Modularizes the `evalSrc` circuit-level capability-trap refuters (`PROT_READ`-only `MmapVerifiedProofData`
write rejection and missing-`CAP_INVOKE` `PortalCall` rejection) so every individual Lean module in
`PanZk.Zkvm` compiles in strictly `< 25s`.
-/

namespace PanZk.Zkvm.Rv64ImGptMmap

open PanZk.Zkvm.SemVmRefine

set_option autoImplicit false
set_option maxRecDepth 32768

def portalMissingInvokeReplies : List Reply :=
  [ [0x0000_7F01_0000_0000#64, 0#64], [10#64, 0#64]
  , [0xFE0#64, 29#64], [3#64, 0x1F#64]
  , [20#64, 8#64], [0#64, 0#64]
  , [0#64, 20#64], [12#64, protExec ||| mapVerifiedData]
  , [1#64, 64#64], [32#64, 0#64] ]

/-- **Circuit Negative Tooth (`tooth_sem_readonly_mmap_store_traps`):**
Attempting `SD` (`instSd0`) into the `PROT_READ | MAP_VERIFIED_DATA` `MmapVerifiedProofData`
region (`0x0000_7F03_0004_2000`) **traps** (`status = 2#64`) in `rv64GptLoadStoreSrc`! -/
theorem tooth_sem_readonly_mmap_store_traps :
    (evalSrc rv64GptLoadStoreSrc instSd0 0#64 10#64 [] mmapLoadOkReplies).status = 2#64 := by
  decide +kernel

/-- **Circuit Negative Tooth (`tooth_sem_missing_invoke_portal_traps`):**
Attempting `rv64PortalCallSrc` (`R_6`) against `.text` (`0x0000_7F01_0000_0000`, which has
`PROT_EXEC` but lacks `CAP_INVOKE`) **traps** (`status = 2#64`)! -/
theorem tooth_sem_missing_invoke_portal_traps :
    (evalSrc rv64PortalCallSrc 0x0000_7F01_0000_0000#64 4#64 10#64 [] portalMissingInvokeReplies).status = 2#64 := by
  decide +kernel

end PanZk.Zkvm.Rv64ImGptMmap

#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.tooth_sem_readonly_mmap_store_traps
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.tooth_sem_missing_invoke_portal_traps
