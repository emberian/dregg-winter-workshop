-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OrderReceipt
import PanZk.Zkvm.SolanaSquaredFold

open PanZk.Zkvm.SolanaSquared.Book

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: ssq-order-receipt-emit <dir>")
  let b := OrderReceipt.book
  PanZk.Zkvm.SolanaSquared.Fold.writeBook dir b.name b ordersAbi
