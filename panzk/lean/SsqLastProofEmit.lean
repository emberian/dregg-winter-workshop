import PanZk.Zkvm.LastProofHashing
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanProgram

/-! `ssq-lastproof-emit <dir> [custody|custody-span]` writes the rows of a recorded room.
Before recording the span, `--span-book <dir> <four registry words>` emits its state book. -/

def main (args : List String) : IO Unit :=
  match args with
  | "--span-book" :: rest => PanZk.Zkvm.SolanaSquared.Book.spanEmitMain rest
  | _ => PanZk.Zkvm.LastProofSteps.main args
