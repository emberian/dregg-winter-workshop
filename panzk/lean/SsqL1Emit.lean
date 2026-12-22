import PanZk.Zkvm.SolanaSquaredL1

/-! `ssq-l1-emit <dir>`: `PanZk.Zkvm.SolanaSquared.L1.emit` on the shape of a batch. -/

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the directory of the batch's shape")
  PanZk.Zkvm.SolanaSquared.L1.emit dir
