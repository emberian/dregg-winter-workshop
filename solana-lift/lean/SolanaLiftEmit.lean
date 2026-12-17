import SolanaLift.Rows

/-! Write the bytes of `SolanaLift.Transfer.transferStep`. From solana-lift/lean:
`lake exe solana-lift-emit ../artifacts`. -/

open SolanaLift.Transfer PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: solana-lift-emit <artifact directory>")
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer.wprg" (encodeWordCircuitWprg transferStep)
