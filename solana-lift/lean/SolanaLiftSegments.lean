import SolanaLift.Path.SegCensus

/-!
`solana-lift-segments [--calls] <run.bin>...` cuts each recorded run into segments at its
syscalls and loop heads (and, with `--calls`, after every call and return), lifts each segment
with trjitt's executor from an abstract entry state, and prints one line per segment and one
`SYS` line per call record (`SolanaLift.Path.SegCensus`).
-/

open SolanaLift.Path

def main (args : List String) : IO UInt32 := do
  let calls := args.contains "--calls"
  let files := args.filter (· != "--calls")
  let mut bad := 0
  for f in files do
    let d ← IO.ofExcept (RunDump.Run.parse (← IO.FS.readBinFile f))
    match SegCensus.census d calls with
    | .ok lines => for l in lines do IO.println l
    | .error e => IO.eprintln s!"{f}: {e}"; bad := bad + 1
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1
