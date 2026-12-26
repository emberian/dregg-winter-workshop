import PolicyHistory

def main (args : List String) : IO UInt32 := do
  match PolicyHistory.command args with
  | .ok s => IO.println s; return 0
  | .error e => IO.eprintln e; return 2
