-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold

/-! `ssq-fold-emit <dir> <children> [<keys>]`: `PanZk.Zkvm.SolanaSquared.Fold.main`, the fold of batches and folds, and with the hash of
its keys the root. -/

def main (args : List String) : IO Unit := PanZk.Zkvm.SolanaSquared.Fold.main args
