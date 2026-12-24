-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosing
import PanZk.Zkvm.SolanaSquaredBook.SignedOrders

/-! `ssq-closing-emit <dir>`: `solana_squared_closing`, a batch and the proofs of its claims as one proof, and `solana_squared_orders`, the orders of a transaction on a market.
`ssq-closing-emit <dir> <four words>`: the closing with the hash of its keys fixed (`PanZk.Zkvm.SolanaSquared.Closing.main`). -/

def main (args : List String) : IO Unit := do
  PanZk.Zkvm.SolanaSquared.Closing.main args
  if let [dir] := args then
    PanZk.Zkvm.SolanaSquared.Fold.writeBook dir "solana_squared_orders" PanZk.Zkvm.SolanaSquared.Book.ordersBook PanZk.Zkvm.SolanaSquared.Book.ordersAbi
