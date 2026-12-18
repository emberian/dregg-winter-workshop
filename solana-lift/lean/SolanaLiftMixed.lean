import SolanaLift.Path.RunDump
import SolanaLift.Path.RunLift
import SolanaLift.Path.Bridge
import SolanaLift.Path.Shape
import PanZk.Zkvm.LaneBytes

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

`solana-lift-mixed lift <run.bin>... [--out DIR]` lifts recorded runs as paths
(`SolanaLift.Path.RunLift`): for each, the program verified as the runtime runs it, the run's
shape and input space, the layout's known bytes (`Path.Shape.known`, checked against the
record), the executor's run from `runSt` with the branch directions and address values an
oracle run took, checked against the record (steps, register 0, units left); then, for runs
that all take one path of one shape, the conditions, the atoms, `exitSpec`'s circuit
(`pathCircuit?`), its eliminated lane and its lane form (`laneForm`), with their sizes. These
are the computations `run_lane` takes as hypotheses (`slots`, `hok`, `ran`, `hc`, `hL`).
With `--out DIR` it writes, as `DIR/tx<k>_run<i>`: the lane form (`.slbc`, `.keep`, `.forms`,
`PanZk.Zkvm.LaneBytes.lanesBytes`), `withOne` of the circuit and its definitions from the atom
words (`_plain.slbc`, `.slrn`, `laneBytes`), and `.lanes`: little-endian `u64`s, the atom
count, the run count, then each run's atom values.
`solana-lift-mixed lift-diff <run.bin>` steps the executor and trjitt's machine side by side
and prints where they first differ.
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

/-! ## `lift`: a recorded run as a path lane -/

open Trjitt Trjitt.Sbpf Trjitt.Decompile.Sym SolanaLift.Path

def u64At (b : ByteArray) (o : Nat) : Nat :=
  (List.range 8).foldl (fun x i => x + (b.get! (o + i)).toNat <<< (8 * i)) 0

/-- The layout shape of a run's input space: the aligned serialization, read across the
address space (each account's data in its own region at the offset the layout gives it). -/
def layoutOf (space : ByteArray) : Except String SolanaLift.Path.Shape := do
  let n := u64At space 0
  let mut pos := 8
  let mut accts : Array Pos := #[]
  for _ in [0:n] do
    let m := space.get! pos
    let p : Pos := if m == 255 then
        .acct (space.get! (pos + 1) != 0) (space.get! (pos + 2) != 0) (space.get! (pos + 3) != 0)
          (u64At space (pos + 80))
      else .dup m.toNat
    accts := accts.push p
    pos := pos + p.size
  let base : SolanaLift.Path.Shape := { accounts := accts.toList, ixLen := u64At space pos, pointers := false }
  let ptrs := { base with pointers := true }
  if space.size == ptrs.size then return ptrs
  if space.size == base.size then return base
  throw s!"the space has {space.size} bytes; the layout gives {base.size}, or {ptrs.size} with account pointers"

/-- The direction a branch condition records; a call record is not a branch. -/
def taken : Cond → Option Bool
  | .jcc _ _ _ _ t => some t
  | .call _ => none

def eStr : E → String
  | .k v => s!"{v}"
  | .rd w o => s!"rd{w.bytes * 8} {o}"
  | .byte j => s!"byte {j}"
  | .var i => s!"var {i}"
  | .bsel i v => s!"bsel {i} ({eStr v})"
  | .alu w32 imm op a b =>
    s!"{reprStr op}{if w32 then "32" else ""}{if imm then "i" else ""} ({eStr a}) ({eStr b})"
  | .endian k a => s!"{reprStr k} ({eStr a})"
  | .cat w .. => s!"cat{w.bytes * 8} …"

def condStr : Cond → String
  | .jcc w32 c a b t =>
    s!"{if w32 then "jmp32" else "jmp64"} {reprStr c} ({eStr a}) ({eStr b}) taken={t}"
  | .call c => s!"call record: {c.msg.length} message bytes, results from var {c.out}"

def condHolds (ρ : Env) : Cond → Bool
  | .jcc w32 jc a b t => evalJcc w32 jc (a.eval ρ) (b.eval ρ) == t
  | .call c => (ρ.crypto.sha256 (c.msgBytes ρ)).data == (c.digest ρ).data &&
      c.curve.eval ρ == (if ρ.crypto.onCurve (c.digest ρ) then 1 else 0)

/-- The multiplications and divisions of an expression tree, each node once per occurrence. -/
partial def mulsOf : E → Nat
  | .alu _ _ op a b =>
    (if op == .mul || op == .div || op == .mod || op == .sdiv || op == .smod || op == .uhmul ||
      op == .shmul then 1 else 0) + mulsOf a + mulsOf b
  | .bsel _ v | .endian _ v => mulsOf v
  | .cat _ b0 b1 b2 b3 b4 b5 b6 b7 => [b0, b1, b2, b3, b4, b5, b6, b7].foldl (· + mulsOf ·) 0
  | _ => 0

/-- What the lift of one run computes: its shape, space, known bytes, path and circuit. -/
structure Lifted where
  d : RunDump.Run
  sh : RunShape
  space : ByteArray
  known : List (Nat × UInt8)
  hints : List Bool
  gs : List UInt64
  final : St
  conds : List Cond
  P : PathSpec
  env : Env

def u64Bytes (ws : List UInt64) : ByteArray :=
  ws.foldl (fun b v => Dsig.Compiler.SlabCircuit.pushU64LE b v.toBitVec) ByteArray.empty

/-- Lift run `d`: evaluate what `run_lane` takes as computations (`slots`, `hok`, `ran`) on it,
and that its record is the run the path describes (steps, register 0, units left). -/
def liftOne (d : RunDump.Run) : ExceptT String IO Lifted := do
  let (image, prog) ← liftExcept (RunDump.program d)
  unless prog.insns.size == prog.numSlots do throw "slot table size differs from the slot count"
  unless d.entryPc == prog.entryPc do throw s!"recorded entry {d.entryPc}, program entry {prog.entryPc}"
  let sh := d.shape image prog
  let space := d.space
  unless sh.ok space.size do throw "the shape is not ok (registers, first region, sizes)"
  for r in d.input, i in [0:d.input.size] do
    unless (regionOf space (sh.regions[i]!)).data == r.data do throw s!"region {i} overlaps another"
  let lay ← liftExcept (layoutOf space)
  let known := lay.known
  for (j, v) in known do
    unless space.get! j == v do throw s!"known byte {j} is {space.get! j}, the layout gives {v}"
  -- The template facts `executeTxn_of_failLane` takes, on the record the runtime made: its
  -- regions are `Shape.mapped` of the layout with the record's writability of each data region,
  -- their reserved ranges are consecutive from 0 (`serialize_mapped`), and its registers are
  -- the runtime's entry registers with r2 the instruction data's address or 0 (`r2Of`).
  let W : Nat → Bool := fun k =>
    ((sh.regions.find? (·.off == lay.recStart k + 88)).map (·.writable)).getD false
  unless sh.regions == lay.mapped W do
    throw s!"the regions are not the layout's mapped regions: {reprStr (sh.regions.toList.take 4)} against {reprStr ((lay.mapped W).toList.take 4)}"
  unless sh.ok lay.size do throw "the shape is not ok on the layout's size"
  for i in [0:d.input.size] do
    let r := d.input[i]!
    if i == 0 then
      unless r.off == 0 do throw "the first region is not at offset 0"
    else
      let p := d.input[i - 1]!
      unless r.off == p.off + p.reserved do throw s!"region {i} does not start where region {i - 1}'s reserved range ends"
    unless r.data.size ≤ r.reserved do throw s!"region {i} holds more than its reserved range"
  let r2 := UInt64.ofNat (Svm.inputRegionStart.toNat + lay.ixOff)
  unless sh.regs == entryRegs r2 || sh.regs == entryRegs 0 do
    throw s!"the entry registers {sh.regs} are not the runtime's"
  unless sh.stack ≤ Svm.stackMax do throw "the stack is larger than the runtime's"
  let cx := runCtx image prog sh known slotSysvars
  let env0 := spaceEnv prog space (slotVars (← liftExcept (RunDump.sysvarReads prog image d)))
  let σ0 := runSt prog sh []
  let budget := d.cu
  let fuel := d.steps + 16
  -- The oracle run, one step at a time: the directions of its branches (the conditions a
  -- branch records) and the address values it took.
  let isJcc : Option Insn → Bool
    | some (.jcc64Imm ..) | some (.jcc64Reg ..) | some (.jcc32Imm ..) | some (.jcc32Reg ..) => true
    | _ => false
  -- A call record's results (a derivation's digest and curve decision) join the environment.
  let oracle : Except String (List Bool × List UInt64 × Env) := Id.run do
    let mut σ := σ0
    let mut env := env0
    let mut hs : Array Bool := #[]
    for _ in [0:fuel] do
      match step cx (some env) σ [] with
      | .error e => return .error e
      | .ok (.exit f, _, cs) => return .ok (hs.toList, f.guessed.reverse, withCalls cx.crypto env cs)
      | .ok (.next σ', _, cs) =>
        if isJcc (cx.code.fetch σ.pc) then hs := hs ++ cs.filterMap taken
        env := withCalls cx.crypto env cs
        σ := σ'
    return .error "symbolic fuel exhausted"
  let env := match oracle with
    | .ok (_, _, e) => e
    | .error _ => env0
  let (hints, gs) ← match oracle with
    | .ok (h, g, _) => pure (h, g)
    | .error e =>
      -- the state where it refused: the run to the last instruction it reached
      let pcOf (s : String) : Option Nat := ((s.splitOn " at ").getLast?).bind String.toNat?
      let detail := match pcOf e with
        | some pc =>
          match run cx (some env) (fun p => p == pc) budget fuel σ0 [] [] with
          | .ok (.next σ, _, _) =>
            let regs := (List.range 11).map fun r => s!"r{r} = {eStr (σ.regs[r]!)}"
            s!" after {σ.steps} steps; instruction {reprStr (cx.code.fetch pc)}; " ++ ", ".intercalate regs
          | _ => ""
        | none => ""
      throw s!"the executor refuses the run: {e}{detail}"
  match run cx none (fun _ => false) budget fuel (runSt prog sh gs) hints [] with
  | .ok (.exit final, _, conds) =>
    unless final.steps == d.steps do throw s!"path of {final.steps} steps, the record {d.steps}"
    unless (final.regs[0]!).eval env == d.r0 do throw "register 0 differs from the record"
    unless (d.cu : Int) - final.used == d.cuLeft do throw "units left differ from the record"
    unless conds.all (condHolds env) do throw "the run does not take its own path"
    -- a run that returns an error code keeps nothing but the code; one that succeeds, its writes
    let P := if d.r0 == 0 then writeSpec cx final conds else exitSpec prog.version final conds
    return { d, sh, space, known, hints, gs, final, conds, P, env }
  | .ok (.next σ, _, _) => throw s!"the run from the hints stopped at pc {σ.pc}"
  | .error e => throw s!"the run from the hints: {e}"

def liftMain (files : List String) (outDir : Option String) : IO UInt32 := do
  let mut lifted : Array Lifted := #[]
  for f in files do
    let d ← IO.ofExcept (RunDump.Run.parse (← IO.FS.readBinFile f))
    match ← (liftOne d).run with
    | .error e => IO.println s!"{f}: {e}"; return 1
    | .ok L =>
      let P := L.P
      IO.println s!"{f}: sBPF v{d.version}, {d.input.size} input regions, {L.known.length} known bytes, {L.final.steps} instructions, {L.conds.length} conditions, units {L.final.used}, register 0 = {eStr (L.final.regs[0]!)} ({d.r0})"
      IO.println s!"  template facts of executeTxn_of_failLane hold on the record: regions = Shape.mapped of the layout ({L.sh.regions.size} regions, {L.space.size} bytes), reserved ranges consecutive from 0, entry registers r2 = {L.sh.regs[2]!}"
      lifted := lifted.push L
  let some L := lifted[0]? | IO.println "no runs"; return 1
  let P := L.P
  for M in lifted do
    unless M.sh == L.sh && M.known == L.known && M.conds == L.conds && M.gs == L.gs &&
        M.final.regs[0]! == L.final.regs[0]! do
      IO.println s!"run {M.d.index} of tx {M.d.tx} takes another path or shape than the first"; return 1
  IO.println s!"{lifted.size} runs take one path of one shape"
  IO.println s!"address values the path takes: {L.gs}"
  IO.println s!"stores: {(writes L.final).length} into the first region, {(extWrites L.final).length} into further regions; outputs {P.outs.length}"
  for x in L.conds.reverse do IO.println s!"  condition {condStr x}"
  let muls := L.conds.foldl (fun n c => match c with
    | .jcc _ _ a b _ => n + mulsOf a + mulsOf b
    | .call _ => n) 0
  IO.println s!"conditions the circuit asserts (no other implies them, `pruneConds`): {P.conds.length} of {L.conds.length}"
  IO.println s!"atoms ({P.atoms.length}): {P.atoms.map eStr}"
  IO.println s!"multiplications or divisions in the conditions: {muls}"
  for x in P.conds do
    unless CondSupported P.atoms x do IO.println s!"  condition not lowered: {condStr x}"
  for e in P.outs do
    unless Supported P.atoms e do IO.println s!"  output not lowered: {eStr e}"
  IO.println s!"Ok {P.Ok}"
  let some c := pathCircuit? P | IO.println "the lowering built no circuit"; return 1
  IO.println s!"circuit: {c.numWords} words, {c.pubIoWords.length} public, {c.andRows.length} AND rows, {c.mulRows.length} multiplication rows"
  let A := P.atoms.length
  let plain := withOne c
  let some (elim, _) := laneElim c | IO.println "linear witness elimination refused the lane"; return 1
  IO.println s!"eliminated lane: {elim.numWords} words, {elim.pubIoWords.length} public, {elim.andRows.length} AND rows"
  let some (c3, forms, kept) := laneForm c | IO.println "the lane form was refused"; return 1
  let nw := forms.countP fun | .word _ => true | _ => false
  let nc := forms.countP fun | .const _ => true | _ => false
  IO.println s!"lane form: {c3.base.numWords} words, {c3.base.andRows.length} AND rows, {c3.base.mulRows.length} multiplication rows; {forms.length} port positions: {nw} words, {nc} constants, {forms.length - nw - nc} free values"
  unless c3.base.mulRows.all (fun r => [r.lhs, r.rhs, r.lo, r.hi].all fun l =>
      (Dsig.Compiler.SlabCall.bareWord? l).isSome) do
    IO.println "a multiplication row of the lane form is not on four words"; return 1
  unless laneOk plain A do IO.println "laneOk fails on the plain lane"; return 1
  let vals := lifted.toList.map fun M => P.atoms.map fun e => e.eval M.env
  IO.println s!"register 0 output: {(P.outputs []).getD 0 0#64} (constant outputs have no public word)"
  if let some dir := outDir then
    IO.FS.createDirAll dir
    let (slbc, keep, fbytes) := PanZk.Zkvm.LaneBytes.lanesBytes c3 forms kept
    let stem := s!"{dir}/tx{L.d.tx}_run{L.d.index}"
    IO.FS.writeBinFile s!"{stem}.slbc" slbc
    IO.FS.writeBinFile s!"{stem}.keep" keep
    IO.FS.writeBinFile s!"{stem}.forms" fbytes
    let (plainSlbc, slrn) := laneBytes plain A
    IO.FS.writeBinFile s!"{stem}_plain.slbc" plainSlbc
    IO.FS.writeBinFile s!"{stem}.slrn" slrn
    IO.FS.writeBinFile s!"{stem}.lanes"
      (u64Bytes ([A, lifted.size].map Nat.toUInt64 ++ vals.flatten))
    IO.println s!"wrote {stem}.slbc, .keep, .forms (the lane form), _plain.slbc, .slrn (withOne of the circuit and its definitions) and .lanes"
  return 0

/-- Step the executor (with the oracle) and trjitt's machine side by side from a run's entry and
print where their program counters first differ. -/
def liftDiff (f : String) : IO UInt32 := do
  let d ← IO.ofExcept (RunDump.Run.parse (← IO.FS.readBinFile f))
  let (image, prog) ← IO.ofExcept (RunDump.program d)
  let sh := d.shape image prog
  let space := d.space
  let known := (← IO.ofExcept (layoutOf space)).known
  let cx := runCtx image prog sh known slotSysvars
  let mut ρ := spaceEnv prog space (slotVars (← IO.ofExcept (RunDump.sysvarReads prog image d)))
  let mut σ := runSt prog sh []
  let mut st := RunDump.entryVm image prog d
  for i in [0:d.steps + 2] do
    if σ.pc != st.pc then
      IO.println s!"step {i}: executor at pc {σ.pc}, machine at pc {st.pc}"; return 1
    let insn := cx.code.fetch σ.pc
    match step cx (some ρ) σ [] with
    | .error e => IO.println s!"step {i} pc {σ.pc}: executor: {e}"; return 1
    | .ok (.exit _, _, _) => IO.println s!"step {i} pc {σ.pc}: executor exits ({reprStr insn}), frames {σ.frames.size}, machine frames {st.frames.size}"; return 0
    | .ok (.next σ', _, cs) =>
      ρ := withCalls cx.crypto ρ cs
      match stepInsn prog (fun _ s => .halt .syscallAbort s) st with
      | .halt c _ => IO.println s!"step {i} pc {st.pc}: machine halts {reprStr c} ({reprStr insn})"; return 0
      | .cont st' =>
        for r in [0:11] do
          if (σ'.regs[r]!).eval ρ != st'.getReg r.toUInt8 then
            IO.println s!"step {i} pc {σ.pc} ({reprStr insn}): r{r} executor {(σ'.regs[r]!).eval ρ}, machine {st'.getReg r.toUInt8}"; return 1
        σ := σ'; st := st'
  return 0

def main (args : List String) : IO UInt32 := do
  if args.head? == some "lift-diff" then
    return (← liftDiff (args.getD 1 ""))
  if args.head? == some "lift" then
    let rest := args.drop 1
    let (files, out) := match rest.reverse with
      | d :: "--out" :: fs => (fs.reverse, some d)
      | _ => (rest, none)
    return (← liftMain files out)
  if args.isEmpty then
    IO.println "usage: solana-lift-mixed <dir>... | solana-lift-mixed lift <run.bin>... [--out DIR]"; return 2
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
