import RvLift.Arx.Free

/-!
`rv-wit PROGRAM.elf PLANDIR INPUT OUTDIR`: what a prover needs of one private input under a guest's key.
It reads the ELF, `PLANDIR/plan.txt` and the input bytes `INPUT` (`-` for none), runs the plan's programs
(`RvLift.Arx.freeWords`), and writes `OUTDIR/free.bin`, the values of the free words that `guest.slrn` takes
as inputs, eight little-endian bytes each, and `OUTDIR/output.bin`, the bytes the run writes: the key's
public words. An input whose run leaves the plan's path is refused.
-/

open RvLift RvLift.Arx RvLift.Arx.PlanFile

def wit (elfPath planDir input outDir : String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile elfPath
  let elf ← match Elf.parse bytes with
    | .ok e => pure e
    | .error e => IO.eprintln s!"{elfPath}: {e}"; return 2
  let h ← match parsePlan (← IO.FS.readFile (planDir ++ "/plan.txt")) with
    | .ok h => pure h
    | .error e => IO.eprintln e; return 2
  unless Sha256.hex (Sha256.hash bytes) == h.elf do IO.eprintln s!"the plan is for the ELF {h.elf}"; return 1
  let input ← if input == "-" then pure .empty else IO.FS.readBinFile input
  let t0 ← IO.monoMsNow
  match freeWords elf h.plan input with
  | .error m => IO.eprintln m; return 1
  | .ok f =>
    IO.FS.createDirAll outDir
    let mut b := ByteArray.emptyWithCapacity (8 * f.words.size)
    for w in f.words do
      let v := w.toNat.toUInt64
      for i in [0:8] do b := b.push (v >>> (8 * i).toUInt64).toUInt8
    IO.FS.writeBinFile (outDir ++ "/free.bin") b
    IO.FS.writeBinFile (outDir ++ "/output.bin") f.out
    IO.println s!"witness: {f.words.size} free words, {f.out.size} public bytes, {(← IO.monoMsNow) - t0} ms"
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [elf, planDir, input, outDir] => wit elf planDir input outDir
  | _ => IO.eprintln "usage: rv-wit PROGRAM.elf PLANDIR INPUT|- OUTDIR"; return 2
