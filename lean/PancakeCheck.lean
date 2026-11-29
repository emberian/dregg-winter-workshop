import PanZk.Pancake.Check

open PanZk.Pancake

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: panzk-pancake FILE..."
    return 2
  let mut failed := false
  for path in args do
    try
      let text ← IO.FS.readFile path
      match checkText text with
      | .error message =>
          failed := true
          IO.eprintln s!"FAIL {path}: {message}"
      | .ok names =>
          for name in names do
            IO.println s!"OK {name}"
    catch error =>
      failed := true
      IO.eprintln s!"FAIL {path}: {error}"
  return if failed then 1 else 0
