import SolanaLift.LatticeStep

/-! Write the bytes of `SolanaLift.Transfer.transferStep` and
`SolanaLift.Transfer.latticeStep`. From solana-lift/lean:
`lake exe solana-lift-emit ../artifacts`. -/

open SolanaLift.Transfer PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: solana-lift-emit <artifact directory>")
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer.wprg" (encodeWordCircuitWprg transferStep)
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer_lattice.wprg" (encodeWordCircuitWprg latticeStep)
