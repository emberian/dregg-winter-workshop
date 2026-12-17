import ChargedLease
import Statement

/-- A process boundary for the same pure decision used in the proofs. -/
def main (args : List String) : IO UInt32 := do
  let verdict := match args with
    | "charged" :: rest => ChargedLease.command rest
    | "statement" :: rest => Statement.command rest
    | _ => Conditional.command args
  match verdict with
  | some decision => IO.println decision; return 0
  | none => return 2
