import RvLift.Arx.PlanFile

/-!
`rv-recv PROGRAM.elf PLANDIR OUTDIR [--profile]`: the receiver of a whole-guest proof, up to the proof check.
It reads the ELF and the plan's hints `PLANDIR/plan.txt` (the ELF's SHA-256, the public output, the
segments: `RvLift.Arx.PlanFile.parsePlan`) and nothing else of the prover's: no instance, no program.
It checks the ELF's hash and class (its image is checked by `Elf.parse`: `Elf.parse_imageOk`), computes the expansion from the ELF's entry
state (`RvLift.Arx.PlanFile.expandBy`, which is `Tier.expand` of the segment tier by
`expandBy_expand`: hypothesis `hx` of `RvLift.Arx.whole_received`), checks that the final abstract
state is the exit call with code `0` and the whole public output (`AState.exits`: hypothesis `hex`),
and writes the expansion the proof check reads: `OUTDIR/insts.txt` and `OUTDIR/seg<i>.arxp`, each
segment's program lifted here from the ELF and the segment. When the plan does not expand it says
at which segment and instance, and why. `--profile` then times each segment's lift and its instances.
-/

open RvLift RvLift.Isa RvLift.Arx
open Dsig.Compiler.Arx (Prog)
open Dsig.Compiler.SlabPlan (AVal Inst)
open RvLift.Arx.PlanFile

/-- Why segment `i` does not expand from `A` (instance number `k`): the first check that fails. -/
def whyNot (e : Elf) (pub : List (BitVec 8)) (A : AState) (k i : Nat) (g : Seg) : String := Id.run do
  let cfg := segCfg e A g
  let some L := lift cfg g.pc g.n g.dirs
    | return s!"segment {i} (pc {g.pc.toHex}, {g.n} instructions): the region does not lift with the plan's constants, sources and directions at the state where it starts"
  let L := L.flat
  let mut A := A
  for r in [0:g.reps] do
    let at_ := s!"segment {i}, instance {k + r} ({r} of {g.reps})"
    if A.pc != g.pc then return s!"{at_}: the abstract pc {A.pc.toHex} is not the segment's {g.pc.toHex}"
    if let some (x, v) := cfg.known.find? fun p => A.reg p.1 != .const p.2 then
      return s!"{at_}: register {x.val} is not the plan's constant {v.toHex}"
    unless A.check e cfg L g.pc do
      return s!"{at_}: a byte the program took as a constant is not the state's, or a store covers the region's code"
    let some _ := A.links e g.srcs | return s!"{at_}: an input word has no source"
    let some _ := A.pins L pub | return s!"{at_}: an output byte is not the public output's"
    let some A' := A.next L (k + r) | return s!"{at_}: a value of the final state is not known to the receiver"
    A := A'
  return s!"segment {i}: expands (the failure is elsewhere)"

/-- The first segment at which the plan does not expand, with its reason. -/
def diagnose (e : Elf) (pub : List (BitVec 8)) (segs : List Seg) : String := Id.run do
  let mut A := AState.init e
  let mut k := 0
  for (g, i) in segs.zipIdx do
    match segNext e pub A k g with
    | some (A', xs) =>
      A := A'
      k := k + xs.length
    | none => return whyNot e pub A k i g
  return "every segment expands"

/-- Where the expansion's time goes: per segment, the lift (once) and its instances (`expandReps`),
in nanoseconds, over the same calls `segNext` makes. A measurement only; the result is `expandBy`'s. -/
def profile (e : Elf) (pub : List (BitVec 8)) (segs : List Seg) : IO Unit := do
  let mut A := AState.init e
  let mut k := 0
  let mut tl := 0
  let mut tr := 0
  for (g, i) in segs.zipIdx do
    let t0 ← IO.monoNanosNow
    let cfg := segCfg e A g
    let some L := lift cfg g.pc g.n g.dirs | return
    let L := L.flat
    let t1 ← IO.monoNanosNow
    let some (A', xs) := expandReps e pub g cfg L g.reps k A | return
    let t2 ← IO.monoNanosNow
    IO.println s!"segment {i}: {g.n} instructions x {g.reps}; lift {(t1 - t0) / 1000} us ({L.prog.ops.length} operations), instances {(t2 - t1) / 1000} us ({if g.reps == 0 then 0 else (t2 - t1) / g.reps / 1000} us each; stores in the state {A'.log.length}, read-only bytes {L.fin.roms.size})"
    tl := tl + (t1 - t0)
    tr := tr + (t2 - t1)
    A := A'
    k := k + xs.length
  IO.println s!"profile ms: lift {tl / 1000000}, instances {tr / 1000000}"

def recv (elfPath planDir outDir : String) (prof : Bool) : IO UInt32 := do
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
  let t1 ← IO.monoMsNow
  let some (Af, yss) := expandBy elf h.pub (AState.init elf) 0 h.segs
    | IO.eprintln s!"the plan does not expand: {diagnose elf h.pub h.segs}"; return 1
  let t2 ← IO.monoMsNow
  unless Af.exits elf h.pub do
    IO.eprintln "the plan's final state is not the exit call with code 0 and the whole public output"; return 1
  writeExpansion outDir h.segs yss Af
  let t3 ← IO.monoMsNow
  let insts := yss.foldl (· + ·.length) 0
  let instrs := h.segs.foldl (fun n g => n + g.n * g.reps) 1
  IO.println s!"received: {instrs} instructions with the exit call, {h.segs.length} segments, {insts} instances, {Af.acc.length} port accesses; output {h.pub.length} bytes"
  IO.println s!"receiver ms: read and hash {t1 - t0}, expand {t2 - t1}, exits and write {t3 - t2}, total {t3 - t0}"
  if prof then profile elf h.pub h.segs
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [elf, planDir, outDir] => recv elf planDir outDir false
  | [elf, planDir, outDir, "--profile"] => recv elf planDir outDir true
  | _ => IO.eprintln "usage: rv-recv PROGRAM.elf PLANDIR OUTDIR [--profile]"; return 2
