import PanZk.Zkvm.CyclePayment

/-! Write the bytes of `CyclePayment.paymentStep`. Run from panzk/lean:
`lake env lean -M 12000 --run PanZk/Zkvm/CyclePaymentEmit.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`. -/

open PanZk.Zkvm.CyclePayment PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected descriptor directory")
  IO.FS.writeBinFile s!"{dir}/cycle_payment.wprg" (encodeWordCircuitWprg paymentStep)
