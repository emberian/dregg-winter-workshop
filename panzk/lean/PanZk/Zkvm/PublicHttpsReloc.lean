-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsProgram
import PanZk.Zkvm.FpPcsLinkSound
import Dsig.Tactics.KernelDecide

namespace PanZk.Zkvm.SolanaSquared.PublicHttps

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.FpPcsLink
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The relocation checker ignores slot layouts. Check each raw region
before the slot allocator runs, then transfer the result to the emitted source. -/
theorem check_raw (off len rid : Nat) (name : String) (cost ncarry : Nat) (p : SP Nat)
    (h : checks off len (spRaw rid name cost ncarry p) (regionRaw off (spRaw rid name cost ncarry p)) = true) :
    checks off len (SP.regionC rid name cost ncarry p) (region off (SP.regionC rid name cost ncarry p)) = true := by
  unfold checks
  rw [checksD_region_eq, checksD_regionRaw_congr _ _ _ (sp_regionC_sameBody rid name cost ncarry p)]
  exact h

#assert_std_axioms check_raw

end PanZk.Zkvm.SolanaSquared.PublicHttps
