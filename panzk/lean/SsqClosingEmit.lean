-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceBook
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairBook
import PanZk.Zkvm.SolanaSquaredClosing
import PanZk.Zkvm.SovereignBook.Program
import PanZk.Zkvm.SolanaSquaredStudioLeg
import PanZk.Zkvm.SolanaSquaredBook.SignedOrders
import PanZk.Zkvm.SolanaSquaredBook.SignedRights
import PanZk.Zkvm.WalletAuthorityBook

/-! `ssq-closing-emit <dir>`: `solana_squared_closing`, a batch and the proofs of its claims as one proof, and `solana_squared_orders`, the orders of a transaction on a market, and `solana_squared_rights`, the claims of a transaction that moves bearer rights. Studio emits both the guest request check and the bound child verifier. `--sbpf-evidence <dir>` emits the joined sBPF execution evidence book. The separate test book has its own selector, `--sbpf-evidence-pair <dir>`. -/

def main (args : List String) : IO Unit := do
  if let ["--sbpf-evidence-pair", dir] := args then
    return ← PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook.emit dir
  if let "--sbpf-evidence" :: rest := args then
    return ← PanZk.Zkvm.SolanaSquared.SbpfEvidence.main rest
  PanZk.Zkvm.SolanaSquared.Closing.main args
  if let [dir] := args then
    PanZk.Zkvm.SolanaSquared.Fold.writeBook dir "solana_squared_agent" PanZk.Zkvm.SolanaSquared.Sovereign.Book.agentBook PanZk.Zkvm.SolanaSquared.Sovereign.Book.agentAbi
    PanZk.Zkvm.SolanaSquared.Fold.writeBook dir "wallet_authority_port" PanZk.Zkvm.WalletAuthorityBook.book PanZk.Zkvm.WalletAuthorityBook.abi
    PanZk.Zkvm.SolanaSquared.Fold.writeBook dir "solana_squared_orders" PanZk.Zkvm.SolanaSquared.Book.ordersBook PanZk.Zkvm.SolanaSquared.Book.ordersAbi
    PanZk.Zkvm.SolanaSquared.Fold.writeBook dir "solana_squared_rights" PanZk.Zkvm.SolanaSquared.Book.rightsBook PanZk.Zkvm.SolanaSquared.Book.rightsAbi
    for mint in [true, false] do
      let book := PanZk.Zkvm.SolanaSquared.Studio.book mint
      PanZk.Zkvm.SolanaSquared.Fold.writeBook dir book.name book PanZk.Zkvm.SolanaSquared.Studio.abi
      let bound := PanZk.Zkvm.SolanaSquared.Studio.boundBook mint
      PanZk.Zkvm.SolanaSquared.Fold.writeBook dir bound.name bound ⟨4, 17⟩
