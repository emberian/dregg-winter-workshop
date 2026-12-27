-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosing
import PanZk.Zkvm.SolanaSquaredStudio
import PanZk.Zkvm.SolanaSquaredBook.SignedOrders

/-! `ssq-closing-emit <dir>`: `solana_squared_closing`, a batch and the proofs of its claims as one proof, and `solana_squared_orders`, the orders of a transaction on a market. The two Studio books check collection updates against guest statements. -/

def main (args : List String) : IO Unit := do
  PanZk.Zkvm.SolanaSquared.Closing.main args
  if let [dir] := args then
    PanZk.Zkvm.SolanaSquared.Fold.writeBook dir "solana_squared_orders" PanZk.Zkvm.SolanaSquared.Book.ordersBook PanZk.Zkvm.SolanaSquared.Book.ordersAbi
    for mint in [true, false] do
      let book := PanZk.Zkvm.SolanaSquared.Studio.book mint
      PanZk.Zkvm.SolanaSquared.Fold.writeBook dir book.name book PanZk.Zkvm.SolanaSquared.Studio.abi
