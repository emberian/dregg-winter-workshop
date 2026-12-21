import SolanaLift.Path.SegCensus
import SolanaLift.Path.PlanLinks
import SolanaLift.Path.LaneFiles

/-!
`solana-lift-segments [--calls] [--diag] <run.bin>...` cuts each recorded run into segments at its
syscalls and loop heads (and, with `--calls`, after every call and return), builds each segment
as a `Path.Plan` instance, and prints one line per segment, one `SYS` line per syscall and one
`PLAN` line per run (`SolanaLift.Path.SegCensus`); `--diag` adds `DIFF` lines where the
symbolic state under its environment and the recorded machine differ, and `CFAIL` lines for the
false conditions of a refused instance.

`solana-lift-segments plan <run.bin> <Module.Name> <out.lean>` writes a recorded run that is a
plan (no call record, no refused instance, every instance lowered, every rule in
`liftSymKeys`) as a Lean module: its descriptions (`Path.Desc`: where each instance stops, its
fuel, branch directions and address values) and budget, and the theorem that `Svm.bpfExecute`
of every instruction of the run's shape on which the plan's conditions hold returns what its
last instance gives (`Path.PlanExecutes`, by `bpfExecute_of_mappedChain`). Before writing it
checks, by computation, what the theorem leaves to the receiver on the recorded input: the chain
of the descriptions under `liftCtx` computes, every instance's conditions hold in the environment
`planOf` gives it (the recorded space, the run's sysvar words), the last instance's register 0
and units are the record's, every instance's spec (`planSpecs`) lowers (`pathCircuit?`), and the
instances' public words on the recorded input agree as `planLinks` lists (`LinksHold`).

`solana-lift-segments plan-lanes <run.bin> --out DIR` makes the same checks and writes the plan's
proof inputs, with `S = DIR/tx<t>_run<i>`: per instance `k` the lane files of its circuit
(`writeLane`) at `S_inst<k>`; `S.links`, the link file (`linkFile`: which words each instance's
atoms and the run's result must equal); `S.input`, what the receiver reads the other links in: a
`u64` byte count, the input space's bytes, then the sysvar words. `bpfExecute_of_planLanes` is what
the receiver of the instances' proofs has when the listed words agree.
-/

open SolanaLift.Path Trjitt Trjitt.Decompile.Sym

def boolsLean (l : List Bool) : String := "[" ++ ", ".intercalate (l.map fun b => if b then "true" else "false") ++ "]"
def natsLean (l : List Nat) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"
def wordsLean (l : List UInt64) : String := "[" ++ ", ".intercalate (l.map fun w => s!"{w}") ++ "]"

/-- A recorded run as a plan, checked on the recorded input. -/
structure PlanRun where
  F : SegCensus.Fixed
  descs : List Desc
  segs : List Seg
  insts : List Inst
  last : Inst
  specs : List PathSpec
  circs : List Dsig.Compiler.SlabCircuit.SlabCircuit
  links : List (List Link)
  finals : List Link

def loadPlan (file : String) : ExceptT String IO PlanRun := do
  let d ← liftExcept (RunDump.Run.parse (← IO.FS.readBinFile file))
  let (F, c) ← liftExcept (SegCensus.runCensus d false)
  unless c.breaks == 0 && c.unlowered == 0 && c.outside == 0 do
    throw s!"not a plan under liftCtx: {c.breaks} breaks, {c.unlowered} instances that do not lower, {c.outside} rules outside liftSymKeys"
  let (image, prog) ← liftExcept (RunDump.program d)
  let cxL := liftCtx image prog F.sh F.cx.known
  let descs := c.descs.toList
  let b := F.pre.length
  let segs ← liftExcept (chain cxL d.cu b (runSt prog F.sh []) descs)
  let ρ0 := spaceEnv prog F.space F.pre
  let insts := planOf F.pre ρ0 segs c.xs.toList
  let some last := insts.getLast? | throw "empty plan"
  unless insts.all (fun J => J.conds.all (condHolds J.ρ)) do
    throw "a condition does not hold on the recorded input"
  unless (last.out.st.regs[0]!).eval last.ρ == d.r0 && (d.cu : Int) - last.out.st.used == d.cuLeft do
    throw "the last instance's register 0 or units differ from the record"
  let specs := planSpecs b prog.version segs
  let some circs := allSome pathCircuit? specs | throw "an instance's circuit does not lower"
  let some (links, finals) := planLinks b prog.version [] [] (segs.zip specs) | throw "planLinks refuses the plan's circuits"
  -- the comparison on the recorded input
  let pubs := (specs.zip insts).toArray.map fun (P, J) => pathPub P J.ρ
  let pub := fun k => pubs.getD k []
  for (L, k) in links.zipIdx do
    for (l, p) in L.zipIdx do
      unless (pub k).getD p 0#64 == l.val F.pre ρ0 pub (ownWord L (pub k)) do
        throw s!"public word {p} of instance {k} is not the word {repr l} names"
  unless finals.map (Link.val F.pre ρ0 pub fun _ => 0#64) == (finalExprs last.out.st).map (fun e => (e.eval last.ρ).toBitVec) do
    throw "the result words are not the run's result"
  return { F, descs, segs, insts, last, specs, circs, links, finals }

/-- The links of an instance that name another instance's words. -/
def handOffs (L : List Link) : Nat := L.countP fun | .out .. => true | _ => false

def planLanesMain (file dir : String) : IO UInt32 := do
  let r ← ExceptT.run do
    let R ← loadPlan file
    let d := R.F.d
    let some links := linkFile R.F.pre.length R.last.out.st R.links R.finals | throw "a link has no encoding"
    IO.FS.createDirAll dir
    let stem := s!"{dir}/tx{d.tx}_run{d.index}"
    for ((P, c), (J, L), k) in ((R.specs.zip R.circs).zip (R.insts.zip R.links)).zipIdx.map (fun ((a, b), k) => (a, b, k)) do
      IO.println s!"instance {k}: {J.out.st.steps - J.σ.steps} instructions from pc {J.σ.pc}, {P.conds.length} conditions, {P.atoms.length} atoms ({handOffs L} of earlier instances), {(published P.outs).length} outputs"
      writeLane c P.atoms.length [P.atoms.map (·.eval J.ρ)] (some s!"{stem}_inst{k}")
    IO.FS.writeBinFile s!"{stem}.links" (u64Bytes links)
    IO.FS.writeBinFile s!"{stem}.input" (u64Bytes [R.F.space.size.toUInt64] ++ R.F.space ++ u64Bytes R.F.pre)
    IO.println s!"wrote {stem}.links ({(R.links.map handOffs).sum} hand-off words, {R.finals.length} result values, {handOffs R.finals} of them public words) and .input ({R.F.space.size} bytes, {R.F.pre.length} sysvar words)"
  match r with
  | .ok () => return 0
  | .error e => IO.eprintln s!"{file}: {e}"; return 1

def planMain (file modName out : String) : IO UInt32 := do
  let R ← match ← (loadPlan file).run with
    | .ok R => pure R
    | .error e => IO.eprintln s!"{file}: {e}"; return 1
  let d := R.F.d
  let ds := R.descs
  let insts := R.insts
  let last := R.last
  let mut rows : Array String := #[]
  let mut totAnd := 0
  let mut totMul := 0
  for ((P, circ), (J, L), k) in ((R.specs.zip R.circs).zip (insts.zip R.links)).zipIdx.map (fun ((a, b), k) => (a, b, k)) do
    totAnd := totAnd + circ.andRows.length
    totMul := totMul + circ.mulRows.length
    rows := rows.push s!"| {k} | {J.σ.pc} | {J.out.st.steps - J.σ.steps} | {J.conds.length} | {P.conds.length} | {handOffs L} | {(published P.outs).length} | {circ.numWords} | {circ.andRows.length} | {circ.mulRows.length} |"
  let descsText := ",\n    ".intercalate (ds.map fun x =>
    s!"⟨{natsLean x.stops}, {x.n}, {boolsLean x.hints}, {wordsLean x.gs}⟩")
  let text := s!"import SolanaLift.Path.TxnOk

/-!
# Run {d.index} of transaction {d.tx} of slot 482,658,242 as a plan

Generated by `solana-lift-segments plan` from the run's record; regenerate rather than edit.

The run: {d.steps} instructions, {insts.length} instances, register 0 = {d.r0}, {last.out.st.used}
units. `descs` and `budget` are its template: where each instance stops, its fuel, its branch
directions and its address values. `plan_bpfExecute` is `bpfExecute_of_mappedChain` of them: on
every instruction of the run's shape (mainnet's mapped layout) whose program is the run's and on
which every instance's conditions hold, `Svm.bpfExecute` returns what the last instance gives.

The emitter checked, by computation, what the theorem leaves to the receiver on this run's recorded
input: the chain of `descs` under `liftCtx` computes (`hchain`), every instance's conditions hold
in the environment `planOf` gives it (`hconds`: the recorded space, the run's sysvar words, the link
words `linkValsC` of the instance before), and the last instance's register 0 and units are the
record's. On another input of the shape `hconds` is what the instances' circuits check:
`pathCircuit_sound` of each instance's spec below, its atoms the input bytes, the sysvar words and
its link words, which are public words of earlier instances (`planLinks`; `bpfExecute_of_planLanes`
is the statement with the instances' proofs and the comparison of those words). The rest of the
theorem's hypotheses are the bank's, the program's and the instruction's, as in
`bpfExecute_of_mappedChain`; `executeTxn_of_chain` carries it to `Svm.executeTxn`.

Per instance: entry pc, instructions, conditions, conditions after `pruneConds`, words read from
earlier instances, outputs (what later instances and the run's result take, `planSpecs`), and its
circuit (`pathCircuit?`): words, AND rows, multiplication rows. Totals: {totAnd}
AND rows, {totMul} multiplication rows.

| instance | entry | insns | conds | pruned | links in | outputs | words | AND rows | mul rows |
|---|---|---|---|---|---|---|---|---|---|
{"\n".intercalate rows.toList}
-/

namespace {modName}
open SolanaLift.Path

/-- Where each instance stops, its fuel, its branch directions and its address values. -/
def descs : List Desc :=
  [{descsText}]

/-- The units the run starts with. -/
def budget : Nat := {d.cu}

theorem plan_bpfExecute : PlanExecutes descs budget := bpfExecute_of_mappedChain

end {modName}
"
  IO.FS.writeFile out text
  IO.println s!"wrote {out}: {insts.length} instances, {totAnd} AND rows, {totMul} multiplication rows"
  return 0

def main (args : List String) : IO UInt32 := do
  if args.head? == some "plan" then
    match args with
    | [_, f, m, o] => return (← planMain f m o)
    | _ => IO.eprintln "usage: solana-lift-segments plan <run.bin> <Module.Name> <out.lean>"; return 2
  if args.head? == some "plan-lanes" then
    match args with
    | [_, f, "--out", dir] => return (← planLanesMain f dir)
    | _ => IO.eprintln "usage: solana-lift-segments plan-lanes <run.bin> --out DIR"; return 2
  let calls := args.contains "--calls"
  let diag := args.contains "--diag"
  let files := args.filter fun a => a != "--calls" && a != "--diag"
  let mut bad := 0
  for f in files do
    let d ← IO.ofExcept (RunDump.Run.parse (← IO.FS.readBinFile f))
    match SegCensus.census d calls diag with
    | .ok lines => for l in lines do IO.println l
    | .error e => IO.eprintln s!"{f}: {e}"; bad := bad + 1
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1
