import PanZk.Zkvm.BlindCombinatorialClearing

/-! Exercise the two-order, two-good verifier emitted by `private-defi-emit combinatorial 2 2`. -/

open PanZk.Zkvm.BlindCombinatorialClearing
open Dsig.Compiler.SlabCall

private def runnable : Bool := Id.run do
  let shape : Shape := ⟨2, 2⟩
  let some (c, ds) := shape.compile | return false
  return c.base.pubIoWords == List.range 70 && c.base.numWords > 172 &&
    !ds.isEmpty && c.runOkFast (fun _ => none) shape.inputs ds

#guard runnable
