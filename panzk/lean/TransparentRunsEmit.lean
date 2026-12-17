import PanZk.Zkvm.TransparentEmit

/-! `panzk-transparent-emit <dir>`: `PanZk.Zkvm.TransparentEmit.emit` on a child-shape directory. -/

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the directory holding header.txt, cursors.txt and calls.txt")
  PanZk.Zkvm.TransparentEmit.emit dir
