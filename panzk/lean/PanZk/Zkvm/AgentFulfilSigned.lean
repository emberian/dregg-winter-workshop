-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilFields
import PanZk.Zkvm.AgentFulfilQuorum
import PanZk.Zkvm.PublicHttpsQuorumReloc
import PanZk.WitnessedCall.QuorumSound

/-! # A signed statement in a successful agent entry

The seat, server and template fields of the request occur in the message
verified by a strict majority of the pinned seats. This does not establish
that the response records open the signed response commitment. -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.FpPcsLink (shifted relocate_entry)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp w64)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book (cellD)
open PanZk.Zkvm.MlDsaBook (IsPerm arrBytes)
open PanZk.WitnessedCall.Quorum (quorumContracts quorumBook_regions quorumBook_sound
  pkLen87 sha3_256 mldsa87Decoded keccak256 asciiBytes)

set_option autoImplicit false
set_option maxRecDepth 4096
variable {H : Comp} {Q : Asked} {sp : SpongeRel}

/-- The concrete quorum proofs used by the public HTTPS composition. -/
def verifiedQuorum (hp : IsPerm sp) (hs : IsComp H Q sp) :
    PublicHttps.QuorumProofs sp (quorumContracts H Q 0) :=
  ⟨quorumContracts H Q, rfl, rfl, quorumBook_regions hp hs⟩

theorem entry_majority (hp : IsPerm sp) (hs : IsComp H Q sp)
    {mem : Heap} {r : SRec} (run : BookSem book mem sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    let n := (cellD mem (cCall 0)).c.toNat
    let t := (cellD mem (cCall 0)).d.toNat
    let arena := shifted mem (cellD mem cFulfil).a
    let msg := arrBytes arena 128#64 408
    let seat := fun i => arrBytes arena (154#64 + w64 (2 * i)) 32
    1 ≤ t ∧ t ≤ n ∧ n ≤ 4 ∧ n < 2 * t ∧
    (∀ i, i < n → ∀ j, j < i → seat i ≠ seat j) ∧
    (∃ signers : List Nat, signers.Nodup ∧ t ≤ signers.length ∧
      ∀ i ∈ signers, i < n ∧ ∃ pk σ, pk.length = pkLen87 ∧
        sha3_256 pk = seat i ∧ mldsa87Decoded pk msg σ) ∧
    keccak256 (asciiBytes "pqtlsn/seat-keys" ++ ((List.range n).map seat).flatten) =
      blockBytes (cellD mem (cCall 1)) ∧
    (msg.drop 115).take 32 = blockBytes (cellD mem (cCall 2)) ∧
    (msg.drop 147).take 32 = blockBytes (cellD mem (cCall 3)) := by
  obtain ⟨even, ⟨ret, f, f', subrun⟩, _, _⟩ := verifierCalls_of_run run hr ok
  have inner := relocate_entry PanZk.WitnessedCall.Quorum.book book ridQuorum
    PublicHttps.quorum_moves quorum_locations (by decide) (by decide)
    mem sp (cellD mem (cCall 0)).c (cellD mem (cCall 0)).d f ret f' 0#64
    (cellD mem cFulfil).a subrun even
  obtain ⟨lo, le, hi, maj, _, unique, signers, pins, _⟩ := quorumBook_sound hp hs inner rfl rfl
  obtain ⟨server, template, keys⟩ := fields_of_run run hr ok
  exact ⟨lo, le, hi, maj, unique, signers, pins.trans keys, server, template⟩

#assert_std_axioms verifiedQuorum entry_majority
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
