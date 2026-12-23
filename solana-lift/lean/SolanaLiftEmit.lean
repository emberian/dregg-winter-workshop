import SolanaLift.LatticeStepSlab
import SolanaLift.CheckedRows
import SolanaLift.CheckedElim
import SolanaLift.PartialConservation

/-! Write the bytes of `SolanaLift.Transfer.transferStep`,
`SolanaLift.Transfer.latticeStep` (in the slab form, `latticeSlab`) and `SolanaLift.Checked.checkedStep`, and `checkedStep` after
linear witness elimination (`SolanaLift.Checked.checkedElim`: its circuit and word map). From
solana-lift/lean:
`lake exe solana-lift-emit ../artifacts`. -/

open SolanaLift.Transfer PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: solana-lift-emit <artifact directory>")
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer.wprg" (encodeWordCircuitWprg transferStep)
  let some lattice := latticeSlab | throw (IO.userError "latticeStep has a row with no slab form")
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer_lattice.slbc" (Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc lattice)
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer_checked.wprg"
    (encodeWordCircuitWprg SolanaLift.Checked.checkedStep)
  IO.FS.writeBinFile s!"{dir}/solana_partial_token_conservation.wprg"
    (encodeWordCircuitWprg SolanaLift.PartialConservation.partialConservationStep)
  let some (slbc, keep) := SolanaLift.Checked.checkedElimBytes
    | throw (IO.userError "linear elimination of checkedStep did not apply")
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer_checked_elim.slbc" slbc
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer_checked_elim.keep" keep
  let some (lslbc, lkeep, lforms) := SolanaLift.Checked.checkedLanesBytes
    | throw (IO.userError "the lane form of checkedStep did not apply")
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer_checked_lanes.slbc" lslbc
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer_checked_lanes.keep" lkeep
  IO.FS.writeBinFile s!"{dir}/spl_token_transfer_checked_lanes.forms" lforms
