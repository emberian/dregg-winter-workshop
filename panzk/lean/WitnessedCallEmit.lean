import PanZk.WitnessedCall.RequestRegions

/-! `witnessed-call-emit OUT_DIR`: write the witnessed call's text-layer books
(`witnessed_call_str_check.sembook`, `PanZk.WitnessedCall.Text.strCheckBook`; the request book
`witnessed_call_request.sembook`, `PanZk.WitnessedCall.Text.reqBook`, with the example request's
bytes and layout blocks) into `OUT_DIR` and print each region's size. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [outDir] =>
    PanZk.WitnessedCall.Text.emitStrCheckBook outDir
    PanZk.WitnessedCall.Text.emitRequestBook outDir
    pure 0
  | _ =>
    IO.eprintln "usage: witnessed-call-emit OUT_DIR"
    pure 1
