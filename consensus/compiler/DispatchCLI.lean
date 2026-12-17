import Dispatch

def main (args : List String) : IO UInt32 := do
  match Dispatch.parse args with
  | .error msg => IO.eprintln msg; return 2
  | .ok result => IO.println result.render; return if result.accepted then 0 else 1
