import SolanaLift.Path.RunDump

/-!
`solana-lift-mixed <dump-dir>...` reads each transaction's run records written by
`svm-test dump-tx` (`run-<i>.bin`, in order of entry), replays every run on trjitt's
machine with the recorded syscall effects (`SolanaLift.Path.RunDump.replay`), checks each
replay's end against the record, and prints, per transaction and for all of them, the three
cuts of `RunDump`: templates, activations, instructions per template, the fraction of
instructions in templates activated more than once, hand-off words, table reads and writes
and input reads per instruction, and multiplies per instruction.
-/

open SolanaLift.Path.RunDump

def ratio (a b : Nat) : String :=
  if b == 0 then "-" else
  let x := (a * 10000 + b / 2) / b
  s!"{x / 10000}.{toString (x % 10000 + 10000) |>.drop 1}"

def report (label : String) (r : Replay) : IO Unit := do
  IO.println s!"{label}: {r.steps} instructions, {r.muls} multiplies/divides ({ratio r.muls r.steps} per instruction), {r.syscalls} syscalls writing {r.syscallBytes} bytes"
  for c in [r.whole, r.fn, r.seg] do
    let tpl := c.templates.size
    let tplInsns := c.templates.fold (init := 0) fun s _ (_, n) => s + n
    let repeated := c.templates.fold (init := 0) fun s _ (k, n) => if k > 1 then s + k * n else s
    IO.println s!"  {c.name}: {tpl} templates holding {tplInsns} instructions ({ratio r.steps (max tplInsns 1)}x), {c.activations} activations ({ratio c.activations r.steps} per instruction), instructions in templates activated more than once {ratio repeated r.steps}; per instruction: hand-off words {ratio c.handoff r.steps}, table reads {ratio c.tableReads r.steps}, table writes {ratio c.tableWrites r.steps}, input reads {ratio c.inputReads r.steps}"

def runDir (dir : System.FilePath) (acc : Replay) : IO (Replay × Bool) := do
  let mut files := #[]
  let mut i := 0
  while ← (dir / s!"run-{i}.bin").pathExists do
    files := files.push (dir / s!"run-{i}.bin")
    i := i + 1
  -- this transaction's cuts start from the accumulated templates, with fresh memory
  let fresh (c : Cut) : Cut := { c with cells := {}, crossed := {} }
  let mut r : Replay := { acc with whole := fresh acc.whole, fn := fresh acc.fn, seg := fresh acc.seg }
  let mut tx : Replay := {}
  let mut ok := true
  for f in files do
    let d ← IO.ofExcept (Run.parse (← IO.FS.readBinFile f))
    let (image, prog) ← IO.ofExcept (program d)
    let before := r
    match replay image prog d r with
    | .error e => IO.println s!"{f}: replay stopped: {e}"; ok := false
    | .ok (st, c, r') =>
      let diffs := check d st c
      IO.println s!"{f}: depth {d.depth}, {d.input.size} input regions, {r'.steps - before.steps} instructions, {d.sys.size} syscalls, exit {reprStr c}: {if diffs.isEmpty then "replay agrees with the runtime" else "DIFFERS"}"
      for x in diffs do IO.println s!"    {x}"
      if !diffs.isEmpty then ok := false
      r := r'
  -- this transaction alone: the same counts with only its own runs
  let mut one : Replay := {}
  for f in files do
    let d ← IO.ofExcept (Run.parse (← IO.FS.readBinFile f))
    let (image, prog) ← IO.ofExcept (program d)
    if let .ok (_, _, r') := replay image prog d one then one := r'
  tx := one
  report s!"{dir}" tx
  return ({ r with whole := r.whole, fn := r.fn, seg := r.seg }, ok)

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.println "usage: solana-lift-mixed <dump-dir>..."; return 2
  let mut acc : Replay := {}
  let mut ok := true
  for d in args do
    let (r, o) ← runDir d acc
    acc := r
    ok := ok && o
  if args.length > 1 then report "all" acc
  return if ok then 0 else 1
