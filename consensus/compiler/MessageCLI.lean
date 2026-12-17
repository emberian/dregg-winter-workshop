import Message

def main (args : List String) : IO UInt32 := do
  match Message.run args with
  | .error why => IO.eprintln why; return 2
  | .ok (code, result) => IO.println result; return code
