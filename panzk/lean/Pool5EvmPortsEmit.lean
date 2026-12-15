import PanZk.Authmesh.Pool5JoinSplitEvmPorts

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a .jsp output path")
  IO.FS.writeBinFile path (← PanZk.Authmesh.Pool5JoinSplitEvm.Ports.encode)
