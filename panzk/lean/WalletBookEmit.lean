-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Program
import PanZk.Zkvm.SolanaSquaredFold

/-! `wallet-book-emit OUT_DIR` writes the state book of an ML-DSA wallet leg and its statement digest. -/

open PanZk.Zkvm

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: wallet-book-emit OUT_DIR")
  IO.FS.createDirAll dir
  SolanaSquared.Fold.writeBook dir "solana_squared_wallet" WalletBook.walletBook WalletBook.walletAbi
