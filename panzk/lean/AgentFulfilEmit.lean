-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilBook
import PanZk.Zkvm.FpPcsLinkSound

/-! `agent-fulfil-emit <dir>`: emits `solana_squared_agent_fulfil.semstate` and `.digest`,
the 30-region `StateAbi ⟨4, 17⟩` public-request uncooperative HTTPS `Move::Fulfil` book
for `ClosingBook` lane 18 (`shapes[1]`). -/

def main (args : List String) : IO Unit := do
  match args with
  | [dir] =>
    unless PanZk.Zkvm.FpPcsLink.relocatable 1 PanZk.WitnessedCall.Quorum.book do
      throw (IO.userError "the quorum book failed relocation at region 1")
    unless PanZk.Zkvm.FpPcsLink.relocatable 19 PanZk.WitnessedCall.RecordBook.recordBook do
      throw (IO.userError "the TLS record book failed relocation at region 19")
    PanZk.Zkvm.SolanaSquared.Fold.writeBook dir "solana_squared_agent_fulfil"
      PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook.book
      PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook.abi
  | _ =>
    IO.eprintln "usage: agent-fulfil-emit <out-dir>"
    IO.Process.exit 1
