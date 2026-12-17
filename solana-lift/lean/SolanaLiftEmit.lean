import SolanaLift.LatticeStep
import SolanaLift.CheckedRows

/-! Write the bytes of `SolanaLift.Transfer.transferStep`,
`SolanaLift.Transfer.latticeStep` and `SolanaLift.Checked.checkedStep`. From solana-lift/lean:
`lake exe solana-lift-emit ../artifacts`. -/

open SolanaLift.Transfer PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: solana-lift-emit <artifact directory>")
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer.wprg" (encodeWordCircuitWprg transferStep)
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer_lattice.wprg" (encodeWordCircuitWprg latticeStep)
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer_checked.wprg"
    (encodeWordCircuitWprg SolanaLift.Checked.checkedStep)
