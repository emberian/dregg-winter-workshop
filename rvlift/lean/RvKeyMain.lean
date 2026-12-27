import RvLift.Arx.KeyCertFile
import RvLift.Arx.WordRows

/-!
`rv-key [words] PROGRAM.elf PLANDIR OUTDIR`: derive a guest's key, once per program. It reads the ELF and
`PLANDIR/plan.txt` (hash and regions), computes `RvLift.Arx.Guest.key` (the key of `rvCanon`) and writes
`OUTDIR/guest.slcl`, the key's bytes, whose digest a node records, and `OUTDIR/guest.slrn`, the
definitions from which a prover computes the witness: its inputs are the free words `rv-wit` computes.
It also writes `OUTDIR/guest.cert`, the certificate `RvLift.Arx.verifyKeyCert` checks the key with, and runs that check
on the three files before it reports success.

`words` also emits `guest.words.slbc` and `guest.words.slrn`. The second
order expands the original private witness. Its output constraints check
the original call outputs. The ELF certificate still names the SLCL.

`rv-key check PROGRAM.elf PLANDIR KEYDIR`: check that `KEYDIR/guest.slcl` is a key of the ELF, from the plan and
`KEYDIR/guest.cert`, without deriving it (`RvLift.Arx.KeyBinding.check`; `RvLift.Arx.vk_proof_halts_elf_of_binding_proof`
is what the pair of digests it accepts means). Exits with 1 when it is not.

`dsig-slab`'s `tests/rv_key.rs` proves and verifies under them.
-/

open RvLift RvLift.Arx RvLift.Arx.PlanFile
open Dsig.Compiler.SlabKey (keyCircuit keyBytes decodeKey)

def committed (ts : Array (Dsig.Compiler.Arx.Prog 64 × Nat)) (insts : List (Dsig.Compiler.SlabPlan.Inst Nat)) : Nat :=
  let c := ts.map fun t => t.1.inputs + t.1.adviceWords + t.1.outputs.length
  insts.foldl (fun n x => n + c.getD x.tmpl 0) 0

/-- The bytes `slcl` are a key's, and that key is checked against the ELF file `file`. The hashes are the
identity: the digests are of these very bytes. -/
def checked (file : ByteArray) (plan : List Piece) (slcl cert : ByteArray) : Except String Unit := do
  let some K := decodeKey slcl | throw "guest.slcl is not a key"
  let some c := decodeCert cert | throw "guest.cert is not a certificate"
  unless (KeyBinding.mk file plan c K).check id id file slcl do throw "the certificate does not show that the key is of this ELF"

def check (elfPath planDir keyDir : String) : IO UInt32 := do
  let file ← IO.FS.readBinFile elfPath
  let h ← match parsePlan (← IO.FS.readFile (planDir ++ "/plan.txt")) with
    | .ok h => pure h
    | .error e => IO.eprintln e; return 2
  let slcl ← IO.FS.readBinFile (keyDir ++ "/guest.slcl")
  let cert ← IO.FS.readBinFile (keyDir ++ "/guest.cert")
  let t0 ← IO.monoMsNow
  match checked file h.plan slcl cert with
  | .error e => IO.eprintln e; return 1
  | .ok () =>
    IO.println s!"the key of {slcl.size} bytes is of the ELF {Sha256.hex (Sha256.hash file)}: certificate {cert.size} bytes, checked in {(← IO.monoMsNow) - t0} ms"
    return 0

def derive (elfPath planDir outDir : String) (words := false) : IO UInt32 := do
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
  let some lifted := g.lifted
    | IO.eprintln "the guest has no key: the plan does not expand (rv-recv says where) or does not end at the exit call"; return 1
  let os := searchOpts lifted
  let some x := expandWith os lifted | IO.eprintln "the optimizer's rewriting does not check"; return 1
  let t1 ← IO.monoMsNow
  let some K₀ := x.key elf | IO.eprintln "the expansion has no key"; return 1
  let t2 ← IO.monoMsNow
  let dups := constDups K₀
  let m := mergeDups K₀.base.numWords dups
  let σ := fun i => m.1.getD i 0
  let some K := squash idle σ m.2 K₀ | IO.eprintln "the key has uniform rows or lookups"; return 1
  let t3 ← IO.monoMsNow
  let slcl := keyBytes K
  let (frees, defs) := witnessRun x K₀ K σ
  let slrn := Dsig.Compiler.SlabCall.encodeRun (keyCircuit K) frees defs
  let cert := encodeCert ⟨os, dups⟩
  let t4 ← IO.monoMsNow
  if let .error e := checked bytes h.plan slcl cert then IO.eprintln e; return 1
  let t5 ← IO.monoMsNow
  IO.FS.createDirAll outDir
  IO.FS.writeBinFile (outDir ++ "/guest.slcl") slcl
  IO.FS.writeBinFile (outDir ++ "/guest.slrn") slrn
  IO.FS.writeBinFile (outDir ++ "/guest.cert") cert
  if words then
    let (c, order) ← match WordRows.lower K x.ts with
      | .error e => IO.eprintln e; return 1
      | .ok result => pure result
    let flat := Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc c
    IO.FS.writeBinFile (outDir ++ "/guest.words.slbc") flat
    IO.FS.writeBinFile (outDir ++ "/guest.words.slrn") order
    let n := c.blocks.foldl (fun s b => s + b.count*b.templateAndRows.length) c.andRows.length
    IO.println s!"word key: {c.numWords} words, {n} rows, {c.blocks.length} blocks, {flat.size} bytes, {order.size} order bytes"
  let instrs := h.plan.foldl (fun n g => match g with | .seg g => n + g.n * g.reps | .read _ => n + 1) 1
  let fams := K.calls.foldl (fun n b => n + b.families.length) 0
  IO.println s!"key: {instrs} instructions, {h.plan.length} regions, {x.insts.length} instances; {K.base.numWords} words ({K₀.base.numWords} before renaming), {K.base.andRows.length} rows, {K.calls.length} calls, {fams} families, {K.base.pubIoWords.length} public words, {frees.length} free words; {slcl.size} bytes (witness definitions {slrn.size}, certificate {cert.size})"
  IO.println s!"committed by the programs: {committed x.ts x.insts} words, {committed (segTmpls x.yss) (bySeg x.yss)} as lifted; {x.acc.length} port accesses"
  for (t, (u, i)) in x.ts.zip ((segTmpls x.yss).zipIdx) do
    let c := fun (p : Dsig.Compiler.Arx.Prog 64) => s!"{p.inputs}+{p.adviceWords}+{p.outputs.length}={p.inputs + p.adviceWords + p.outputs.length}"
    IO.println s!"  program {i} x {(x.yss.getD i []).length}: inputs+advice+outputs {c u.1} as lifted, {c t.1} proved"
  IO.println s!"key ms: expand and rewrite {t1 - t0}, key {t2 - t1}, rename {t3 - t2}, encode {t4 - t3}, total {t4 - t0}; certificate checked in {t5 - t4}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", elf, planDir, keyDir] => check elf planDir keyDir
  | ["words", elf, planDir, outDir] => derive elf planDir outDir true
  | [elf, planDir, outDir] => derive elf planDir outDir false
  | _ => IO.eprintln "usage: rv-key [words] PROGRAM.elf PLANDIR OUTDIR | rv-key check PROGRAM.elf PLANDIR KEYDIR"; return 2
