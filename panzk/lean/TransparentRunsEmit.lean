import PanZk.Zkvm.TransparentMachineEmit

/-! `panzk-transparent-emit <dir>`: on a child-shape directory, the book for that shape (`PanZk.Zkvm.TransparentEmit.emit`),
and the verifier for every shape with this one's descriptor (`PanZk.Zkvm.TransparentMachine.emit`). -/

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the directory holding header.txt, cursors.txt and calls.txt")
  PanZk.Zkvm.TransparentEmit.emit dir
  PanZk.Zkvm.TransparentMachine.emit dir
