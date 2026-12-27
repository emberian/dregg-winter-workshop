import PanZk.WitnessedCall.Notarized
import PanZk.WitnessedCall.RequestRegions
import PanZk.WitnessedCall.ValueCommit

/-! `witnessed-call-emit OUT_DIR`: write the witnessed call's text-layer books
(`witnessed_call_str_check.sembook`, `PanZk.WitnessedCall.Text.strCheckBook`; the request book
`witnessed_call_request.sembook`, `PanZk.WitnessedCall.Text.reqBook`, with the example request's
bytes and layout blocks; the value commitment `witnessed_call_value_commit.sembook`,
`PanZk.WitnessedCall.Text.commitBook`) into `OUT_DIR` and print each region's size. The response
check runs inside the call book (`panzk-zkvm-emit witnessed-call-artifacts`). -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [outDir] =>
    PanZk.WitnessedCall.Text.emitStrCheckBook outDir
    PanZk.WitnessedCall.Text.emitRequestBook outDir
    PanZk.WitnessedCall.Text.emitCommitBook outDir
    PanZk.WitnessedCall.Quorum.emit outDir
    PanZk.WitnessedCall.Notarized.emit outDir
    pure 0
  | _ =>
    IO.eprintln "usage: witnessed-call-emit OUT_DIR"
    pure 1
