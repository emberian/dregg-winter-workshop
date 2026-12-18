import SolanaLift.Path.SliceCensus

/-!
`solana-lift-slices <run.bin>...` prints, for each recorded run, one line per syscall slice and a
`RUN` line (`SolanaLift.Path.SliceCensus.census`): tab-separated tx, run, syscall, kind, r/w,
address, length, region, read-only source, adjacent to the previous written slice, address and
length mod 8, literal address, literal length, literal bytes, later loads of a written slice's
bytes, whether a later syscall read it.
-/

open SolanaLift.Path

def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  for f in args do
    let d ← IO.ofExcept (RunDump.Run.parse (← IO.FS.readBinFile f))
    match SliceCensus.census d with
    | .ok lines => for l in lines do IO.println l
    | .error e => IO.eprintln s!"{f}: {e}"; bad := bad + 1
  return if bad == 0 then 0 else 1
