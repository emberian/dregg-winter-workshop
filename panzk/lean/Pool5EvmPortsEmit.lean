import PanZk.Authmesh.Pool5JoinSplitEvmPorts

open PanZk.Authmesh.Pool5JoinSplitEvm.Ports

def main (args : List String) : IO Unit := do
  match args with
  | ["--jsp2", path] => IO.FS.writeBinFile path (← encodeQuarter)
  | ["--jsp2"] => throw (IO.userError "missing JSP2 output path")
  | [path] => IO.FS.writeBinFile path (← encode)
  | _ => throw (IO.userError "usage: Pool5EvmPortsEmit.lean [--jsp2] OUTPUT.jsp")
