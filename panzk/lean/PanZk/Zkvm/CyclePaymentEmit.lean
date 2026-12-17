import PanZk.Zkvm.CycleMerge

/-! Write the bytes of `CyclePayment.paymentStep` and `CycleMerge.mergeJoin`. Run from panzk/lean:
`lake env lean -M 12000 --run PanZk/Zkvm/CyclePaymentEmit.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`. -/

open PanZk.Zkvm.CyclePayment PanZk.Zkvm.CycleMerge PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  IO.FS.writeBinFile s!"{dir}/cycle_payment.wprg" (encodeWordCircuitWprg paymentStep)
  IO.FS.writeBinFile s!"{dir}/cycle_merge.wprg" (encodeWordCircuitWprg mergeJoin)
