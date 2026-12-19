import SolanaLift.Path.Plan
import SolanaLift.Path.SliceCensus

/-!
# Segment census: how much of a recorded run is a plan of lifted segment instances

A run is cut at every syscall, at loop heads (a pc that a backward transfer reaches twice or more
in the run, as rvlift's `cutRegions`), and, in `calls` mode, after every call and return. Every
segment is an instance of `Path.Plan` (trjitt's `Sym.Inst`), built the way the receiver builds it:

* its entry is `runSt` for the run's first segment and `nextSt` of where the instance before it
  stopped for every later one (`absStC`: the store logs compacted, every value that is not a
  constant or an input byte a link word), under `nextEnv`: the slot's sysvar words (`slotVars`
  of what the run read, in the layout of `slotSysvars`), then the link words (`linkValsC`);
* the census walks the recorded run beside the executor to find the segment's branch directions
  and address values, and the instance is `Inst.ofRun` of them: `segRun` itself, under
  `runCtx` with `slotSysvars`, its conditions decided under the environment with the words of
  its call records. `Inst.ofRun_ok` gives `Inst.Ok` of every instance it returns, and
  `same_next` the link to the next.

A syscall the executor has a rule for in this context is the first step of the segment that
follows it; one it has no rule for is a call record: the recorded effect, every byte it wrote
and its `r0`, after which the next segment starts from `nextSt` of the state with those bytes and
`r0` as data, and the chain of instances is broken there. A segment the executor refuses is
skipped on the recorded run in the same way.

Per segment the census prints one tab-separated line: tx, run, segment, entry pc, instructions,
`lift` or why not, `low` when the instance's spec (its conditions, `pruneConds`, and its outputs:
the non-constant registers at its end and the non-constant values it stored) lowers
(`pathCircuit?`) or why not, link words it reads from registers and frames, link words it reads
from stored values, non-constant outputs, conditions, address values taken (`addrOf`: table
accesses at computed addresses), a template key (program, entry pc, branch directions), sysvar
words it reads, call-record words it reads. Per syscall one `SYS` line: tx, run, key, `rule`,
`record` or `end`, bytes written, the executor's reason for a record, and for a rule whether its
key is among `liftSymKeys` (`lift`) or not. Per run one `PLAN` line: tx, run, the run's status,
instances, breaks in the chain (records and refused segments), instances that do not lower, rules
outside `liftSymKeys`. A run with no break is a plan of `Inst`s from `runSt` under `runCtx`; with
no rule outside `liftSymKeys` too, its instances run under `liftCtx`'s rules, and only the
receiver's facts remain between it and `bpfExecute_of_liftPlan`.
-/

namespace SolanaLift.Path.SegCensus
open Trjitt Trjitt.Sbpf Trjitt.Decompile.Sym SolanaLift.Path.RunDump

/-- A byte of data the census treats as a link word: not a constant to the receiver. -/
def dataByte (b : UInt8) : E := .alu false false .or (.k 0) (.k b.toUInt64)

def dataWord (v : UInt64) : E := .alu false false .or (.k 0) (.k v)

/-- Whether an expression has more than `cap` nodes (counting shared nodes once per use). -/
def bigE (cap : Nat) (e : E) : Bool := Id.run do
  let mut todo : List E := [e]
  for _ in [0:cap] do
    match todo with
    | [] => return false
    | x :: rest =>
      todo := match x with
        | .bsel _ v | .endian _ v => v :: rest
        | .alu _ _ _ a b => a :: b :: rest
        | .cat _ b0 b1 b2 b3 b4 b5 b6 b7 => b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest
        | _ => rest
  return !todo.isEmpty

/-- The register an instruction writes. -/
def dst : Insn → Option Reg
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _ | .endian _ d
  | .lddw d _ | .ldx _ d _ _ => some d
  | _ => none

/-- The branch directions and address values the recorded step from `st` to `st'` takes, for the
executor's step from `σ`: a hint for a branch whose condition is not a constant, a guess for each
address (or syscall argument) register that is not a constant. -/
def drive (σ : St) (st st' : VmState) (i : Insn) : List Bool × List UInt64 :=
  let sym (r : Reg) : Bool := match σ.reg r with
    | .k _ => false
    | _ => true
  let g (r : Reg) : List UInt64 := if sym r then [st.getReg r] else []
  match i with
  | .ldx _ _ s _ => ([], g s)
  | .stx _ d _ _ | .stImm _ d _ _ => ([], g d)
  | .callReg r => ([], g r)
  | .callSyscall h => ([], (sysArgs h).flatMap g)
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    ([st'.pc == jumpTargetPc st.pc off], [])
  | _ => ([], [])

/-- Loop heads of a trace: pcs a backward transfer reaches twice or more. -/
def loopHeads (pcs : Array Nat) : Std.HashSet Nat := Id.run do
  let mut back : Std.HashMap Nat Nat := {}
  for t in [0:pcs.size - 1] do
    let a := pcs[t]!
    let b := pcs[t + 1]!
    if b ≤ a then back := back.insert b (back.getD b 0 + 1)
  let mut hs : Std.HashSet Nat := {}
  for (x, n) in back.toList do
    if n ≥ 2 then hs := hs.insert x
  return hs

/-- The recorded run on trjitt's machine with the recorded syscall effects, one step: the next
state, or how the run ended. -/
def cstep (prog : VerifiedProgram) (d : Run) (st : VmState) (si : Nat) :
    Except String (Option (VmState × Nat)) := do
  let some (some i) := prog.insns[st.pc]? | throw s!"no instruction at pc {st.pc}"
  match i with
  | .callSyscall key =>
    let some e := d.sys[si]? | throw s!"syscall {key} at pc {st.pc} was not recorded"
    unless e.key == key do throw s!"syscall {key} at pc {st.pc}, recorded {e.key}"
    let mut m ← resize st.mem e.sizes
    for (va, b) in e.changes do m ← applyChange m va b
    if e.status != 0 then return none
    return some ({ (st.setReg 0 e.r0) with mem := m, cu := Int64.ofNat e.cuAfter, pc := st.pc + 1 },
      si + 1)
  | _ =>
    match stepInsn prog (fun _ s => .halt .syscallAbort s) st with
    | .halt _ _ => return none
    | .cont st' => return some (st', si)

/-- The pcs of the recorded run, in order. -/
def trace (prog : VerifiedProgram) (d : Run) (st0 : VmState) : Except String (Array Nat) := do
  let mut acc : Array Nat := #[]
  let mut st := st0
  let mut si := 0
  for _ in [0:d.steps + 2] do
    acc := acc.push st.pc
    match ← cstep prog d st si with
    | none => return acc
    | some (st', si') => st := st'; si := si'
  throw "the recorded run did not end"

/-- Register numbers whose values a syscall's `r0` carries as data (not fixed by the call's
arguments and the shape). -/
def r0IsData (key : UInt32) : Bool :=
  SliceCensus.name key == "create_program_address" ||
    key == SvmSyscalls.SYS_SOL_GET_RETURN_DATA || key == SvmSyscalls.SYS_SOL_GET_STACK_HEIGHT

/-- The first construct of an expression the lowering does not accept (`Supported`), by name. -/
partial def whyE : E → Option String
  | .alu w32 _ op a b =>
    if !aluLowered w32 op then some s!"{reprStr op}{if w32 then "32" else "64"}"
    else (whyE a).orElse fun _ => whyE b
  | .endian _ a => whyE a
  | .bsel i v => if i < 8 then whyE v else some "byte select past 8"
  | .cat _ b0 b1 b2 b3 b4 b5 b6 b7 =>
    [b0, b1, b2, b3, b4, b5, b6, b7].foldl (fun r x => r.orElse fun _ => whyE x) none
  | _ => none

/-- Why a segment's spec does not lower: the first construct of its conditions or outputs. -/
def whyP (P : PathSpec) : String :=
  let r := P.conds.foldl (fun r c => r.orElse fun _ => match c with
    | .jcc _ _ a b _ => (whyE a).orElse fun _ => whyE b
    | .call _ => some "call record") none
  let r := P.outs.foldl (fun r e => r.orElse fun _ => whyE e) r
  r.getD "unsupported atom"

/-- What one segment did. -/
structure SegOut where
  entry : Nat
  insns : Nat := 0
  refusal : Option String := none
  lowered : String := "-"
  sysIn : Nat := 0
  regIn : Nat := 0
  memIn : Nat := 0
  callIn : Nat := 0
  outs : Nat := 0
  conds : Nat := 0
  guessed : Nat := 0
  dirs : UInt64 := 0xcbf29ce484222325

/-- Census state between segments: the state the next entry abstracts and the environment its
values evaluate in (the run's entry while `first`), the machine, the next syscall record, and the
run's counts. -/
structure CS where
  τ : St
  env : Env
  first : Bool := true
  st : VmState
  si : Nat
  lines : Array String := #[]
  insts : Nat := 0
  breaks : Nat := 0
  unlowered : Nat := 0
  outside : Nat := 0
  /-- The descriptions of the instances since the last break, for a run with none its plan. -/
  descs : Array Desc := #[]
  /-- Each instance's call-record words, after its entry's words (`planOf`'s `xs`). -/
  xs : Array (List UInt64) := #[]
  /-- `DIFF` lines printed so far (`Fixed.diag`). -/
  ndiff : Nat := 0

/-- What stays fixed over one run's census. -/
structure Fixed where
  d : Run
  prog : VerifiedProgram
  sh : RunShape
  cx : Ctx
  space : ByteArray
  pre : List UInt64
  heads : Std.HashSet Nat
  calls : Bool
  /-- Print where the walk's symbolic state, under its environment, and the recorded machine
  differ (`DIFF` lines), and which conditions of a refused instance are false (`CFAIL`). -/
  diag : Bool := false

def Fixed.insnAt (F : Fixed) (pc : Nat) : Option Insn := (F.prog.insns[pc]?).join

def Fixed.isSys (F : Fixed) (pc : Nat) : Bool := match F.insnAt pc with
  | some (.callSyscall _) => true
  | _ => false

def isCall : Option Insn → Bool
  | some (.callImm _) | some (.callReg _) | some .exit => true
  | _ => false

def isJcc : Option Insn → Bool
  | some (.jcc64Imm ..) | some (.jcc64Reg ..) | some (.jcc32Imm ..) | some (.jcc32Reg ..) => true
  | _ => false

/-- The entry state and environment of the instance that starts at `c`: `runSt` on the space and
the sysvar words for the run's first, `nextSt` / `nextEnv` of `c.τ` for every later one. -/
def Fixed.entry (F : Fixed) (c : CS) : St × Env :=
  if c.first then (runSt F.prog F.sh [], spaceEnv F.prog F.space F.pre)
  else (nextSt F.pre.length c.τ [], nextEnv F.pre c.env c.τ)

/-- The variables a spec reads, by where the entry's words come from: sysvar words (below
`F.pre.length`), registers and saved registers, stored values (below the entry's `nvar`), and
call-record words. -/
def varKinds (F : Fixed) (σ0 : St) (first : Bool) (P : PathSpec) : Nat × Nat × Nat × Nat :=
  let b := F.pre.length
  let r := if first then b else b + 11 + 5 * σ0.frames.size
  let m := if first then b else σ0.nvar
  P.atoms.foldl (fun (s, rg, mm, cl) e => match e with
    | .var i =>
      if i < b then (s + 1, rg, mm, cl) else if i < r then (s, rg + 1, mm, cl)
      else if i < m then (s, rg, mm + 1, cl) else (s, rg, mm, cl + 1)
    | _ => (s, rg, mm, cl)) (0, 0, 0, 0)

/-- Stores a segment made: the entries its logs gained. -/
def newStores (σ0 σ : St) : List E :=
  (σ.stack.take (σ.stack.length - σ0.stack.length) ++ σ.heap.take (σ.heap.length - σ0.heap.length) ++
    σ.input.take (σ.input.length - σ0.input.length)).map (·.2.2) ++
  (σ.ext.take (σ.ext.length - σ0.ext.length)).map (·.2.2.2)

/-- The symbolic state rebuilt from the machine after a skipped or recorded stretch: registers
and frames as link words, the bytes `stores` names (address, length) as data on top of `σ`. -/
def resync (cx : Ctx) (σ : St) (st : VmState) (stores : Array (UInt64 × Nat)) (used : Nat) : St := Id.run do
  let mut τ := σ
  for (va, n) in stores do
    for i in [0:n] do
      let a := va + i.toUInt64
      match storeRegion cx a 1 with
      | some (r, o) =>
        let b := match st.mem.loadWithCfg cx.cfg .b1 a with
          | some v => v.toUInt8
          | none => 0
        τ := τ.write r o .b1 (dataByte b)
      | none => pure ()
  let regs := (List.range 11).toArray.map fun r => dataWord (st.getReg r.toUInt8)
  let frames := st.frames.map fun f =>
    ({ r6 := dataWord f.savedR6, r7 := dataWord f.savedR7, r8 := dataWord f.savedR8,
       r9 := dataWord f.savedR9, r10 := dataWord f.savedR10, ret := f.returnPc } : Frame)
  return { τ with pc := st.pc, regs := regs, frames := frames, used := used }

/-- Where an access the executor refused lands on the machine: the address, its width, the
runtime region its top bits name, and the context's region that holds it or the nearest below,
so a census line says which region the executor's context does not cover. Empty for an
instruction that does not access memory. -/
def faultWhere (cx : Ctx) (i : Option Insn) (st : VmState) : String :=
  match i.bind fun i => memAccess i st with
  | none => ""
  | some (_, va, n) =>
    let rg := match va >>> 32 with | 1 => "program" | 2 => "stack" | 3 => "heap" | _ => "input"
    let regions : List (String × UInt64 × Nat) :=
      [("stack", cx.stack.vaddr, cx.stack.size), ("heap", cx.heap.vaddr, cx.heap.size),
       ("input", cx.input.vaddr, cx.input.size), ("rodata", cx.rodata.vaddr, cx.rodata.size)] ++
      (cx.ext.toList.zipIdx.map fun (r, k) => (s!"ext{k}", r.vaddr, r.size))
    let below := regions.filter fun (_, b, _) => b ≤ va
    let near := below.foldl (fun (best : Option (String × UInt64 × Nat)) r =>
      match best with
      | some b => if r.2.1 > b.2.1 then some r else some b
      | none => some r) none
    let ctx := match near with
      | some (nm, b, sz) => s!"{nm} 0x{String.ofList (Nat.toDigits 16 b.toNat)}+{sz}, access at +{(va - b).toNat}"
      | none => "no context region below"
    s!" ({rg} address 0x{String.ofList (Nat.toDigits 16 va.toNat)}, {n} bytes; {ctx})"

/-! ### Where the symbolic state leaves the machine (`Fixed.diag`)

`Rel` (trjitt's machine relation) says the registers, frames and region bytes of the machine are
the symbolic state's values under the environment. The walk beside the recorded run checks it on
the registers and frames after every step and on the bytes of every store the step logged, and on
every byte of the compacted logs at each instance's entry: the first line printed is where the
symbolic state stopped describing the recorded machine. -/

def rgnName : Rgn → String
  | .stack => "stack" | .heap => "heap" | .input => "input" | .rodata => "rodata"
  | .ext i => s!"ext{i}"

/-- Registers and frames of `σ` under `ρ` that differ from the machine's. -/
def diffRegs (σ : St) (ρ : Env) (st : VmState) : List String :=
  let rs := (List.range 11).filterMap fun i =>
    let a := (σ.regs[i]!).eval ρ
    let b := st.regs[i]!
    if a == b then none else some s!"r{i} sym {a} machine {b}"
  let fs := if σ.frames.size != st.frames.size then
      [s!"frames sym {σ.frames.size} machine {st.frames.size}"]
    else (List.range σ.frames.size).filterMap fun i =>
      let f := σ.frames[i]!
      let g := st.frames[i]!
      let a := [f.r6.eval ρ, f.r7.eval ρ, f.r8.eval ρ, f.r9.eval ρ, f.r10.eval ρ]
      let b := [g.savedR6, g.savedR7, g.savedR8, g.savedR9, g.savedR10]
      if a == b && f.ret == g.returnPc then none else s!"frame {i} sym {a} ret {f.ret} machine {b} ret {g.returnPc}"
  rs ++ fs

/-- The bytes of the store entries `l` (newest first; a byte an earlier entry of `l` gave is not
read again) whose values under `ρ` differ from region `r`'s bytes on the machine. -/
def diffLog (r : Rgn) (l : Log) (ρ : Env) (st : VmState) : List String := Id.run do
  let data := rgnData st.mem r
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array String := #[]
  for (o, w, v) in l do
    for i in [0:w.bytes.toNat] do
      let j := o + i
      unless seen.contains j do
        seen := seen.insert j
        let a := ((mkBsel i v).eval ρ).toUInt8
        let b := if j < data.size then data.get! j else 0
        if a != b && out.size < 8 then
          out := out.push s!"{rgnName r}+{j} sym {a} machine {b} (store at +{o}, {w.bytes} bytes)"
  return out.toList

def diffExt (l : List (Nat × Nat × MemWidth × E)) (ρ : Env) (st : VmState) : List String := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut out : Array String := #[]
  for (r, o, w, v) in l do
    let data := rgnData st.mem (.ext r)
    for i in [0:w.bytes.toNat] do
      let j := o + i
      unless seen.contains (r, j) do
        seen := seen.insert (r, j)
        let a := ((mkBsel i v).eval ρ).toUInt8
        let b := if j < data.size then data.get! j else 0
        if a != b && out.size < 8 then
          out := out.push s!"ext{r}+{j} sym {a} machine {b} (store at +{o}, {w.bytes} bytes)"
  return out.toList

/-- Where `σ` under `ρ` and the machine differ: registers, frames, and the stores of `σ`'s logs
past the first `n` entries of each (the older ones are not read again). -/
def diffSt (σ : St) (ρ : Env) (st : VmState) (n : St) : List String :=
  let new {α : Type} (l l0 : List α) : List α := l.take (l.length - l0.length)
  diffRegs σ ρ st ++ diffLog .stack (new σ.stack n.stack) ρ st ++ diffLog .heap (new σ.heap n.heap) ρ st ++
    diffLog .input (new σ.input n.input) ρ st ++ diffExt (new σ.ext n.ext) ρ st

/-- The conditions of a segment's run that are false under `ρ`, with their operands' values. -/
def condFails (ρ : Env) (cs : List Cond) : List String :=
  (cs.zipIdx.filter fun (c, _) => !condHolds ρ c).map fun (c, k) => match c with
    | .jcc w32 jc a b t =>
      let sa := (reprStr a).take 400
      let sb := (reprStr b).take 200
      s!"cond {k} of {cs.length}: {reprStr jc}{if w32 then "32" else ""} {a.eval ρ} {b.eval ρ} taken {t}: {sa} | {sb}"
    | .call _ => s!"cond {k} of {cs.length}: call record"

/-- One segment from `c`: the walk beside the recorded run finds its branch directions and
address values, and the instance is `Inst.ofRun` of them from `F.entry c`. -/
def segment (F : Fixed) (c : CS) : Except String (CS × Bool) := do
  let (σ0, ρ0) := F.entry c
  let mut σ := σ0
  let mut ρ := ρ0
  let mut st := c.st
  let mut si := c.si
  let mut o : SegOut := { entry := st.pc }
  let mut hints : Array Bool := #[]
  let mut gs : Array UInt64 := #[]
  let mut ended := false
  let mut stores : Array (UInt64 × Nat) := #[]
  let mut cut := false
  let mut diffs : Array String := #[]
  let tag := s!"DIFF\t{F.d.tx}\t{F.d.index}\t{c.insts}"
  if F.diag then
    let empty : St := { σ0 with stack := [], heap := [], input := [], ext := [] }
    diffs := diffs ++ ((diffSt σ0 ρ0 c.st empty).map fun s => s!"{tag}\tentry pc {st.pc}\t{s}").toArray
  for _ in [0:F.d.steps + 2] do
    if o.insns > 0 && (F.isSys st.pc || F.heads.contains st.pc) then break
    let i := F.insnAt st.pc
    if let some (isStore, va, n) := memAccess (i.getD .exit) st then
      if isStore then stores := stores.push (va, n)
    o := { o with insns := o.insns + 1 }
    let next ← cstep F.prog F.d st si
    if o.refusal.isNone then
      let (hs, g) := match next, i with
        | some (st', _), some i => drive σ st st' i
        | _, _ => ([], [])
      match step F.cx (some ρ) { σ with guesses := g } hs with
      | .error e => o := { o with refusal := some (e ++ faultWhere F.cx i st) }
      | .ok (out, h, cs) =>
        let σ' := out.st
        let ng := σ'.guessed.length - σ.guessed.length
        hints := hints ++ (hs.take (hs.length - h.length)).toArray
        gs := gs ++ (σ'.guessed.take ng).reverse.toArray
        if isJcc i then
          o := { o with dirs := mix o.dirs (match hs with
            | [t] => if cs.isEmpty then 2 else if t then 1 else 0
            | _ => 3) }
        o := { o with guessed := o.guessed + ng }
        let σp := σ
        σ := σ'; ρ := withCalls F.cx.crypto ρ cs
        if F.diag && diffs.size < 24 then
          if let some (st', _) := next then
            let insn := (i.map reprStr).getD "none"
            diffs := diffs ++ ((diffSt σ ρ st' σp).map fun s =>
              s!"{tag}\tafter pc {st.pc} ({insn})\t{s}").toArray
        if let some d := i.bind dst then
          if bigE 4096 (σ.reg d) then cut := true
    match next with
    | none => ended := true; break
    | some (st', si') => st := st'; si := si'
    if o.refusal.isNone && σ.pc != st.pc then
      o := { o with refusal := some s!"executor at pc {σ.pc}, machine at {st.pc}" }
    if F.calls && isCall i then break
    if cut then break
  -- the instance: `segRun` from the entry with the directions and address values the walk took,
  -- stopping at the next syscall or loop head, or where the walk stopped after a call, a return
  -- or a large expression
  let stopPc := st.pc
  let dyn := !ended && !(F.isSys stopPc || F.heads.contains stopPc)
  let stop : Nat → Bool := fun pc => F.isSys pc || F.heads.contains pc || (dyn && pc == stopPc)
  let mut inst : Option Inst := none
  if o.refusal.isNone then
    match Inst.ofRun F.cx F.d.cu { σ0 with guesses := gs.toList } ρ0 stop (o.insns + 2) hints.toList with
    | .error e =>
      o := { o with refusal := some s!"instance: {e}" }
      if F.diag then
        if let .ok (_, _, cs) := segRun F.cx stop F.d.cu (o.insns + 2) { σ0 with guesses := gs.toList } hints.toList then
          diffs := diffs ++ ((condFails (withCalls F.cx.crypto ρ0 cs) cs).take 6).toArray.map fun s =>
            s!"CFAIL\t{F.d.tx}\t{F.d.index}\t{c.insts}\t{s}"
    | .ok I =>
      let okEnd := match I.out with
        | .next t => !ended && t.pc == stopPc && t.regs.size == 11
        | .exit _ => ended
      if okEnd then inst := some I
      else o := { o with refusal := some s!"instance stops at pc {I.out.st.pc}, the run at {stopPc}" }
  if let some I := inst then
    let t := I.out.st
    let regsOut := t.regs.toList.filter fun e => !keepE e
    let outs := regsOut ++ (newStores σ0 t).filter fun e => !keepE e
    let P : PathSpec := { ver := F.cx.ver, conds := pruneConds I.conds, outs }
    let (sv, ri, mi, ci) := varKinds F σ0 c.first P
    let low := if !P.Ok then whyP P else if (pathCircuit? P).isSome then "low" else "no circuit"
    o := { o with lowered := low, sysIn := sv, regIn := ri, memIn := mi, callIn := ci,
                  outs := (published outs).length, conds := P.conds.length }
  let line := s!"{F.d.tx}\t{F.d.index}\t{c.insts}\t{o.entry}\t{o.insns}\t{o.refusal.getD "lift"}\t{o.lowered}\t{o.regIn}\t{o.memIn}\t{o.outs}\t{o.conds}\t{o.guessed}\t{F.d.textHash}:{o.entry}:{o.dirs}\t{o.sysIn}\t{o.callIn}"
  let shown := diffs.extract 0 (60 - min 60 c.ndiff)
  let c := { c with lines := c.lines ++ shown, ndiff := c.ndiff + shown.size }
  let c' : CS := match inst with
    | some I =>
      { c with τ := I.out.st, env := I.ρ, first := false, st, si, lines := c.lines.push line,
               insts := c.insts + 1, unlowered := c.unlowered + (if o.lowered == "low" then 0 else 1),
               descs := c.descs.push ⟨if ended then [] else [stopPc], o.insns + 2, hints.toList, gs.toList⟩,
               xs := c.xs.push (I.ρ.vars.drop ρ0.vars.length) }
    | none =>
      { c with τ := resync F.cx c.τ st stores (F.d.cu - st.cu.toInt.toNat), first := false, st, si,
               lines := c.lines.push line, insts := c.insts + 1, breaks := c.breaks + 1 }
  return (c', ended)

/-- At a syscall: when the executor has a rule for the call, the call is the first step of the
segment that follows; else a call record, the recorded effect. -/
def atSys (F : Fixed) (c : CS) : Except String (CS × Bool) := do
  let some e := F.d.sys[c.si]? | throw s!"syscall at pc {c.st.pc} was not recorded"
  let bytes := e.changes.foldl (fun n x => n + x.2.size) 0
  match ← cstep F.prog F.d c.st c.si with
  | none =>
    let line := s!"SYS\t{F.d.tx}\t{F.d.index}\t{e.key}\tend\t{bytes}"
    return ({ c with lines := c.lines.push line }, true)
  | some (st', si') =>
    let (σ0, ρ0) := F.entry c
    let gs := (drive σ0 c.st st' (.callSyscall e.key)).2
    let why : Option String := match step F.cx (some ρ0) { σ0 with guesses := gs } [] with
      | .ok (.next σ', _, _) => if σ'.pc == c.st.pc + 1 then none else some s!"executor at pc {σ'.pc}"
      | .ok (.exit _, _, _) => some "executor exits"
      | .error m => some m
    match why with
    | none =>
      let inLift := SolanaLift.Refine.liftSymKeys.contains e.key
      let line := s!"SYS\t{F.d.tx}\t{F.d.index}\t{e.key}\trule\t{bytes}\t\t{if inLift then "lift" else "not-lift"}"
      segment F { c with lines := c.lines.push line, outside := c.outside + (if inLift then 0 else 1) }
    | some why =>
      let line := s!"SYS\t{F.d.tx}\t{F.d.index}\t{e.key}\trecord\t{bytes}\t{why}"
      let τ := resync F.cx c.τ st' (e.changes.map fun (va, b) => (va, b.size)) (F.d.cu - e.cuAfter)
      let r0 := if r0IsData e.key then dataWord e.r0 else E.k e.r0
      return ({ c with τ := { τ with regs := c.τ.regs.set! 0 r0, frames := c.τ.frames }, first := false,
                       st := st', si := si', lines := c.lines.push line, breaks := c.breaks + 1 }, false)

/-- The census of one recorded run: what stays fixed and the state at its end. `calls`: cut after
every call and return too; `diag`: print where the symbolic state and the machine differ. -/
def runCensus (d : Run) (calls : Bool) (diag : Bool := false) : Except String (Fixed × CS) := do
  let (image, prog) ← program d
  let sh := d.shape image prog
  let space := d.space
  let lay ← SliceCensus.layoutOf space
  let pre := slotVars (← sysvarReads prog image d)
  let cx := runCtx image prog sh lay.known slotSysvars
  let st0 := entryVm image prog d
  let pcs ← trace prog d st0
  let F : Fixed := { d, prog, sh, cx, space, pre, heads := loopHeads pcs, calls, diag }
  let mut c : CS := { τ := runSt prog sh [], env := spaceEnv prog space pre, st := st0, si := 0 }
  for _ in [0:pcs.size + 1] do
    let (c', ended) ← if F.isSys c.st.pc then atSys F c else segment F c
    c := c'
    if ended then break
  return (F, c)

/-- Census of one recorded run: its lines and its `PLAN` line. -/
def census (d : Run) (calls : Bool) (diag : Bool := false) : Except String (Array String) := do
  let (_, c) ← runCensus d calls diag
  let plan := s!"PLAN\t{d.tx}\t{d.index}\t{d.status}\t{c.insts}\t{c.breaks}\t{c.unlowered}\t{c.outside}"
  return c.lines.push plan

end SolanaLift.Path.SegCensus
