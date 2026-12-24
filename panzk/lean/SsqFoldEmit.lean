-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold

/-! `ssq-fold-emit <dir> <children>`: the fold. `ssq-fold-emit <dir> <four words>`: the root, a fold of one child with the hash of its keys fixed (`PanZk.Zkvm.SolanaSquared.Fold.main`). -/

def main (args : List String) : IO Unit := PanZk.Zkvm.SolanaSquared.Fold.main args
