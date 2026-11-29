import PanZk.OpenTheory.Check
import PanZk.OpenTheory.Link

open PanZk.OpenTheory

/-- Replay OpenTheory articles and print the theorems they export. With
`--link`, also link them in the order given (see `PanZk.OpenTheory.Link`)
and list every axiom no earlier article exports. Exit status: 0 when
everything checks (and, with `--link`, no axiom is open), 1 on a checker or
link failure, 2 on bad usage, 3 when everything links but axioms stay
open. -/
def main (args : List String) : IO UInt32 := do
  let link := args.contains "--link"
  let files := args.filter (· != "--link")
  if files.isEmpty then
    IO.eprintln "usage: panzk-art [--link] FILE..."
    return 2
  let mut failed := false
  let mut reports : Array (String × Report) := #[]
  for path in files do
    let text ← IO.FS.readFile path
    match checkText text with
    | .error e =>
      failed := true
      IO.eprintln s!"FAIL {path}: {e}"
    | .ok r =>
      IO.println s!"OK {path} version={r.version} cmds={r.commands} exports={r.exports.length} stack={r.stackSize} terms={r.termCount} types={r.typeCount}"
      if link then
        reports := reports.push (path, r)
      else
        let n := min 8 r.exports.length
        for i in List.range n do
          match r.exports[i]? with
          | some th => IO.println s!"  [{i}] {ppThm th}"
          | none => pure ()
        if r.exports.length > 8 then
          IO.println s!"  … {r.exports.length - 8} more"
  if link then
    if failed then
      IO.eprintln "LINK not attempted: an article failed to check"
      return 1
    match Link.linkReports reports.toList with
    | .error e =>
      IO.eprintln s!"LINK FAIL {e}"
      return 1
    | .ok ls =>
      let mut total := 0
      for a in ls do
        IO.println s!"LINK {a.name} exports={a.exports} axioms={a.axioms} resolved={a.resolved} open={a.open_.length}"
        total := total + a.open_.length
        for ax in a.open_ do
          IO.println s!"  open: {ppThm { hyps := ax.hyps, concl := ax.concl, axioms := [], defs := [] }}"
      IO.println s!"LINK total open axioms: {total}"
      -- 3: every article checked and linked, but some axioms stay open
      if total > 0 then return 3
  return if failed then 1 else 0
