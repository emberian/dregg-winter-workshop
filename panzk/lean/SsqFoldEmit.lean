import PanZk.Zkvm.SolanaSquaredFold

/-! `ssq-fold-emit <dir> <k>`: `PanZk.Zkvm.SolanaSquared.Fold.emit`, the fold of `k` batches of the room whose shape is in `dir`. -/

def main (args : List String) : IO Unit := do
  let [dir, k] := args | throw (IO.userError "expected the directory of a room's shape and the number of children")
  let some k := k.toNat? | throw (IO.userError s!"{k} is not a number of children")
  PanZk.Zkvm.SolanaSquared.Fold.emit dir k
