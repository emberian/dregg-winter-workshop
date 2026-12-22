import PanZk.Zkvm.SolanaSquaredL1

/-! `ssq-l1-emit <dir> [192|320]`: `PanZk.Zkvm.SolanaSquared.L1.main` on the shape of a batch over the field of that many
bits. -/

def main (args : List String) : IO Unit := PanZk.Zkvm.SolanaSquared.L1.main args
