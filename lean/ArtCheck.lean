import PanZk.OpenTheory.Check

open PanZk.OpenTheory

/-- Replay OpenTheory articles and print the theorems they export. -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: panzk-art FILE..."
    return 2
  let mut failed := false
  for path in args do
    let text ← IO.FS.readFile path
    match checkText text with
    | .error e =>
      failed := true
      IO.eprintln s!"FAIL {path}: {e}"
    | .ok r =>
      IO.println s!"OK {path} version={r.version} cmds={r.commands} exports={r.exports.length} stack={r.stackSize} terms={r.termCount} types={r.typeCount} covered={articleCovered text}"
      let n := min 8 r.exports.length
      for i in List.range n do
        match r.exports[i]? with
        | some th => IO.println s!"  [{i}] {ppThm th}"
        | none => pure ()
      if r.exports.length > 8 then
        IO.println s!"  … {r.exports.length - 8} more"
  return if failed then 1 else 0
