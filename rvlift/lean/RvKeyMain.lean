import RvLift.Arx.KeyFile

/-!
`rv-key PROGRAM.elf PLANDIR OUTDIR`: derive a guest's key, once per program. It reads the ELF and
`PLANDIR/plan.txt` (hash and regions), computes `RvLift.Arx.Guest.key` (the key of `rvCanon`) and writes
`OUTDIR/guest.slcl`, the key's bytes, whose digest a node records, and `OUTDIR/guest.slrn`, the
definitions from which a prover computes the witness: its inputs are the free words `rv-wit` computes.
`dsig-slab`'s `tests/rv_key.rs` proves and verifies under them.
-/

open RvLift RvLift.Arx RvLift.Arx.PlanFile

def committed (ts : Array (Dsig.Compiler.Arx.Prog 64 × Nat)) (insts : List (Dsig.Compiler.SlabPlan.Inst Nat)) : Nat :=
  let c := ts.map fun t => t.1.inputs + t.1.adviceWords + t.1.outputs.length
  insts.foldl (fun n x => n + c.getD x.tmpl 0) 0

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
  let g : Guest := ⟨elf, h.plan⟩
  let some x := g.expand
    | IO.eprintln "the guest has no key: the plan does not expand (rv-recv says where) or does not end at the exit call"; return 1
  let t1 ← IO.monoMsNow
  let some K₀ := x.key elf | IO.eprintln "the expansion has no key"; return 1
  let t2 ← IO.monoMsNow
  let m := mergeConsts K₀
  let σ := fun i => m.1.getD i 0
  let some K := squash idle σ m.2 K₀ | IO.eprintln "the key has uniform rows or lookups"; return 1
  let t3 ← IO.monoMsNow
  let slcl := keyBytes K
  let (frees, defs) := witnessRun x K₀ K σ
  let slrn := Dsig.Compiler.SlabCall.encodeRun (keyCircuit K) frees defs
  IO.FS.createDirAll outDir
  IO.FS.writeBinFile (outDir ++ "/guest.slcl") slcl
  IO.FS.writeBinFile (outDir ++ "/guest.slrn") slrn
  let t4 ← IO.monoMsNow
  let instrs := h.plan.foldl (fun n g => match g with | .seg g => n + g.n * g.reps | .read _ => n + 1) 1
  let fams := K.calls.foldl (fun n b => n + b.families.length) 0
  IO.println s!"key: {instrs} instructions, {h.plan.length} regions, {x.insts.length} instances; {K.base.numWords} words ({K₀.base.numWords} before renaming), {K.base.andRows.length} rows, {K.calls.length} calls, {fams} families, {K.base.pubIoWords.length} public words, {frees.length} free words; {slcl.size} bytes (witness definitions {slrn.size})"
  IO.println s!"committed by the programs: {committed x.ts x.insts} words, {committed (segTmpls x.yss) (bySeg x.yss)} as lifted; {x.acc.length} port accesses"
  for (t, (u, i)) in x.ts.zip ((segTmpls x.yss).zipIdx) do
    let c := fun (p : Dsig.Compiler.Arx.Prog 64) => s!"{p.inputs}+{p.adviceWords}+{p.outputs.length}={p.inputs + p.adviceWords + p.outputs.length}"
    IO.println s!"  program {i} x {(x.yss.getD i []).length}: inputs+advice+outputs {c u.1} as lifted, {c t.1} proved"
  IO.println s!"key ms: expand and rewrite {t1 - t0}, key {t2 - t1}, rename {t3 - t2}, encode and write {t4 - t3}, total {t4 - t0}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [elf, planDir, outDir] => derive elf planDir outDir
  | _ => IO.eprintln "usage: rv-key PROGRAM.elf PLANDIR OUTDIR"; return 2
