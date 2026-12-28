-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilQuorum
import PanZk.Zkvm.PublicHttpsQuorumReloc
import PanZk.Zkvm.PublicHttpsRecordReloc

/-! # The concrete verifier locations in the agent fulfilment book -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book (cellD)
open PanZk.Zkvm.FpPcsLink (shifted)

set_option autoImplicit false
variable {sp : SpongeRel}

theorem verifier_sources : PublicHttps.HasPublicHttps book cWordsDg :=
  agentFulfil_hasPublicHttps PublicHttps.quorum_moves PublicHttps.record_moves

open PanZk.WitnessedCall (leWords appStream realPrimitives)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall.RecordBook (Secret32 adviceWord RecordsAt)

/-- No assumption about a signed layout is needed to establish decryption
of the response in the heap of the entry. -/
theorem entry_response {H : Comp} {Q : Asked} (hs : IsComp H Q sp)
    {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let base := (cellD mem cFulfil).b
    let w := adviceWord (shifted mem base) (cellD mem cJsonArg).c
    ∃ s opened, Secret32 s ∧ (List.range 4).map w = leWords 4 s ∧
      RecordsAt mem (base + w 14) opened ∧
      appStream realPrimitives true s 0 opened =
        some (streamBytes mem (base + w 15) 0 (w 16).toNat) := by
  exact response_of_run hs verifier_sources run hr ok

#assert_std_axioms verifier_sources entry_response
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
