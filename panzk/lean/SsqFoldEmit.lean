import PanZk.Zkvm.SolanaSquaredFold

/-! `ssq-fold-emit <dir>`: `PanZk.Zkvm.SolanaSquared.Fold.emit` on the shape of a batch. -/

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the directory of the batch's shape")
  PanZk.Zkvm.SolanaSquared.Fold.emit dir
