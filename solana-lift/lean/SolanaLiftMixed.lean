import SolanaLift.Path.RunDump

/-!
`solana-lift-mixed <dir>...` reads the run records `svm-test dump-tx` wrote
(`run-<i>.bin`, in order of entry), replays every run on trjitt's machine with the
recorded syscall effects (`SolanaLift.Path.RunDump.replay`) and checks each replay's end
against the record. A `<dir>` is one transaction's records, or a block's (`txns.tsv` and
`tx<k>/`). For each transaction directory given alone it prints the three cuts of
`RunDump` for that transaction; for a block, one line per transaction, the reasons any
replay stopped or differed, and the cuts over the whole block (templates shared across its
transactions): templates, activations, instructions per template, the fraction of
instructions in templates activated more than once, hand-off words, table reads and
writes and input reads per instruction, and multiplies per instruction.
-/

open SolanaLift.Path.RunDump

def ratio (a b : Nat) : String :=
  if b == 0 then "-" else
  let x := (a * 10000 + b / 2) / b
  s!"{x / 10000}.{toString (x % 10000 + 10000) |>.drop 1}"

/-- `writes`: the table writes of each cut, when summed over transactions apart. -/
def report (label : String) (r : Replay) (writes : Option (Nat × Nat × Nat) := none) : IO Unit := do
  let w := writes.getD (r.whole.tableWrites, r.fn.tableWrites, r.seg.tableWrites)
  IO.println s!"{label}: {r.steps} instructions, {r.muls} multiplies/divides ({ratio r.muls r.steps} per instruction), {r.syscalls} syscalls writing {r.syscallBytes} bytes"
  for (c, cw) in [(r.whole, w.1), (r.fn, w.2.1), (r.seg, w.2.2)] do
    let tpl := c.templates.size
    let tplInsns := c.templates.fold (init := 0) fun s _ (_, n) => s + n
    let repeated := c.templates.fold (init := 0) fun s _ (k, n) => if k > 1 then s + k * n else s
    IO.println s!"  {c.name}: {tpl} templates holding {tplInsns} instructions ({ratio r.steps (max tplInsns 1)}x), {c.activations} activations ({ratio c.activations r.steps} per instruction), instructions in templates activated more than once {ratio repeated r.steps}; per instruction: hand-off words {ratio c.handoff r.steps}, table reads {ratio c.tableReads r.steps}, table writes {ratio cw r.steps}, input reads {ratio c.inputReads r.steps}"

/-- A transaction's cuts start from the templates counted so far, with no memory. -/
def fresh (r : Replay) : Replay :=
  let f (c : Cut) : Cut := { c with cells := {}, crossed := {} }
  { r with whole := f r.whole, fn := f r.fn, seg := f r.seg }

/-- Replay one transaction's runs from `acc`. Returns the new counts, and per run either
`none` (the replay ends where the runtime did) or what went wrong. -/
def replayTx (dir : System.FilePath) (acc : Replay) (verbose : Bool) :
    IO (Replay × Nat × Array String × Nat × Nat × Nat) := do
  let mut r := fresh acc
  let mut runs := 0
  let mut bad : Array String := #[]
  let mut i := 0
  while ← (dir / s!"run-{i}.bin").pathExists do
    let f := dir / s!"run-{i}.bin"
    i := i + 1
    runs := runs + 1
    let d ← IO.ofExcept (Run.parse (← IO.FS.readBinFile f))
    match program d with
    | .error e => bad := bad.push e
    | .ok (image, prog) =>
      let before := r.steps
      match replay image prog d r with
      | .error e => bad := bad.push s!"replay stopped: {e}"
      | .ok (st, c, r') =>
        let diffs := check d st c
        if verbose then
          IO.println s!"{f}: depth {d.depth}, {d.input.size} input regions, {r'.steps - before} instructions, {d.sys.size} syscalls, exit {reprStr c}: {if diffs.isEmpty then "replay agrees with the runtime" else "DIFFERS"}"
        for x in diffs do bad := bad.push s!"run {d.index}: {x}"
        r := r'
  return (r, runs, bad, r.whole.tableWrites, r.fn.tableWrites, r.seg.tableWrites)

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.println "usage: solana-lift-mixed <dir>..."; return 2
  let mut ok := true
  for a in args do
    let dir : System.FilePath := a
    if ← (dir / "txns.tsv").pathExists then
      let lines := (← IO.FS.lines (dir / "txns.tsv")).toList.drop 1
      let mut acc : Replay := {}
      let mut writes := (0, 0, 0)
      let mut txs := 0
      let mut exact := 0
      let mut runs := 0
      let mut badRuns := 0
      for l in lines do
        let k := (l.splitOn "\t").head!
        let (r, n, bad, w1, w2, w3) ← replayTx (dir / s!"tx{k}") acc false
        txs := txs + 1
        runs := runs + n
        writes := (writes.1 + w1, writes.2.1 + w2, writes.2.2 + w3)
        if bad.isEmpty then exact := exact + 1 else
          badRuns := badRuns + bad.size
          for x in bad do IO.println s!"tx {k}: {x}"
        acc := r
      IO.println s!"{dir}: {txs} transactions, {runs} runs; {exact} transactions replay exactly on trjitt's machine, {badRuns} runs stop or differ"
      report s!"{dir} (all transactions)" acc (some writes)
      if exact != txs then ok := false
    else
      let (r, _, bad, _, _, _) ← replayTx dir {} true
      for x in bad do IO.println s!"  {x}"
      report s!"{dir}" r
      if !bad.isEmpty then ok := false
  return if ok then 0 else 1
