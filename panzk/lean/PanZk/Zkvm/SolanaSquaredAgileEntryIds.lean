-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileSound
import PanZk.Zkvm.TransparentMachineIs

/-! # Lookup by a region's 64-bit number in the Agile book -/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.TransparentMachine (Has ids lookup_of_ids)

set_option autoImplicit false

theorem agileBook_ids : agileBook.srcs.map (·.regionId) = List.range agileBook.srcs.length := by
  simp only [agileBook_region_count]
  simp only [agileBook, List.map_append, ids, List.map_cons, List.map_nil,
    climbSrc_id, sigSrc_id, bitsSrc_id, natSrc_id, astSrc_id, evalTmSrc_id, evalCodeSrc_id,
    auxLoopSrc_id, busPortSrc_id, checkDagSrc_id, entrySrc_id]
  rfl

/-- The indexed source is the unique possible callee, even though the record
carries only the low 64 bits of the source number. -/
theorem agile_lookup (k : Nat) (src : SemSrc) (hk : agileBook.srcs[k]? = some src) :
    Has agileBook k src :=
  (lookup_of_ids agileBook _ (by rw [agileBook_region_count]; decide) agileBook_ids k src hk).2

#assert_std_axioms agileBook_ids agile_lookup

end PanZk.Zkvm.SolanaSquared.Agile
