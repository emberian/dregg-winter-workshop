import RvLift.Arx.KeyFile

/-!
`rv-key PROGRAM.elf PLANDIR OUTDIR`: derive a guest's key, once per program. It reads the ELF and
`PLANDIR/plan.txt` (hash, public output, segments), computes `RvLift.Arx.Guest.key` (the key of
`rvCanon`) and writes `OUTDIR/guest.slcl`, the key's bytes, whose digest a node records, and
`OUTDIR/guest.slrn`, the definitions from which a prover computes the witness.
`dsig-slab`'s `tests/rv_key.rs` proves and verifies under them.
-/

open RvLift RvLift.Arx RvLift.Arx.PlanFile

def derive (elfPath planDir outDir : String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let bytes ← IO.FS.readBinFile elfPath
  let elf ← match Elf.parse bytes with
    | .ok e => pure e
    | .error e => IO.eprintln s!"{elfPath}: {e}"; return 2
  let h ← match parsePlan (← IO.FS.readFile (planDir ++ "/plan.txt")) with
    | .ok h => pure h
    | .error e => IO.eprintln e; return 2
  let sha := Sha256.hex (Sha256.hash bytes)
  unless sha == h.elf do IO.eprintln s!"the plan is for the ELF {h.elf}, this ELF is {sha}"; return 1
  unless elf.is64 do IO.eprintln s!"{elfPath}: an ELF32 file; this machine is RV64IM"; return 1
  let g : Guest := ⟨elf, h.pub, h.segs⟩
  let some (_, yss, K₀) := g.rawKey
    | IO.eprintln "the guest has no key: the plan does not expand (rv-recv says where) or does not end at the exit call"; return 1
  let t1 ← IO.monoMsNow
  let m := mergeConsts K₀
  let some K := squash emptyArx (fun i => m.1.getD i 0) m.2 K₀
    | IO.eprintln "the key has uniform rows or lookups"; return 1
  let t2 ← IO.monoMsNow
  let slcl := keyBytes K
  let slrn := Dsig.Compiler.SlabCall.encodeRun (keyCircuit K) [] (witnessDefs K yss)
  IO.FS.createDirAll outDir
  IO.FS.writeBinFile (outDir ++ "/guest.slcl") slcl
  IO.FS.writeBinFile (outDir ++ "/guest.slrn") slrn
  let t3 ← IO.monoMsNow
  let instrs := h.segs.foldl (fun n g => n + g.n * g.reps) 1
  let fams := K.calls.foldl (fun n b => n + b.families.length) 0
  IO.println s!"key: {instrs} instructions, {h.segs.length} segments, {yss.foldl (· + ·.length) 0} instances; {K₀.base.numWords} words and {K₀.base.andRows.length} rows before renaming, {K.base.numWords} words, {K.base.andRows.length} rows, {K.calls.length} programs, {fams} families after; {slcl.size} bytes (witness definitions {slrn.size})"
  IO.println s!"key ms: expand and key {t1 - t0}, rename {t2 - t1}, encode and write {t3 - t2}, total {t3 - t0}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [elf, planDir, outDir] => derive elf planDir outDir
  | _ => IO.eprintln "usage: rv-key PROGRAM.elf PLANDIR OUTDIR"; return 2
