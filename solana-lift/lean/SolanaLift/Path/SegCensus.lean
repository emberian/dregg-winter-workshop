import SolanaLift.Path.RunLift
import SolanaLift.Path.SliceCensus

/-!
# Segment census: how much of a recorded run lifts when it is cut into segments

A run is cut at every syscall, at loop heads (a pc that a backward transfer reaches twice or more
in the run, as rvlift's `cutRegions`), and, in `calls` mode, after every call and return. Each
segment is lifted by trjitt's executor (`Sym.step`, following the recorded run as its oracle)
from an abstract entry state in the manner of rvlift's `AState`: a register, saved register or
stored value that is a constant, an input byte or an input read stays what it is, and any other
value becomes a link word (`E.var`, its value the one the run had). A syscall between segments is
a call record: the executor's own rule when it has one (its slices then stay symbolic copies),
else the recorded effect, every byte it wrote and its `r0` link words. A segment the executor
refuses is skipped on the recorded run, and the next segment starts from the machine's state with
its registers, frames and the bytes the skipped segment stored as link words.

Per segment the census prints one tab-separated line: tx, run, segment, entry pc, instructions,
`lift` or the executor's refusal, `low` when the segment's spec (its conditions, `pruneConds`,
and its outputs: the non-constant registers at its end and the non-constant values it stored)
lowers (`pathCircuit?`) or why not, link words read from registers, link words read from memory,
non-constant outputs, conditions, address values taken (`addrOf`: table accesses at computed
addresses), and a template key (program, entry pc, branch directions). Per call record one
`SYS` line: tx, run, key, `rule` or `record`, bytes written, and for a record the executor's reason. Nothing here is a proof: it measures
what a plan of segments would cover.
-/

namespace SolanaLift.Path.SegCensus
open Trjitt Trjitt.Sbpf Trjitt.Decompile.Sym SolanaLift.Path.RunDump

/-- Values a segment's entry keeps as they are: constants and the run's input. -/
def keepE : E → Bool
  | .k _ | .byte _ | .rd _ _ => true
  | _ => false

/-- The link words of a segment's entry: their values, and whether each came from memory. -/
structure Abs where
  vals : Array UInt64 := #[]
  fromMem : Array Bool := #[]
  deriving Inhabited

def Abs.link (a : Abs) (e : E) (mem : Bool) (val : Unit → UInt64) : E × Abs :=
  if keepE e then (e, a)
  else (.var a.vals.size, { vals := a.vals.push (val ()), fromMem := a.fromMem.push mem })

/-- A byte of data the census treats as a link word: not a constant to the receiver. -/
def dataByte (b : UInt8) : E := .alu false false .or (.k 0) (.k b.toUInt64)

def dataWord (v : UInt64) : E := .alu false false .or (.k 0) (.k v)

/-- The entries of a store log that some byte of is still the newest, newest first. -/
def compact (l : Log) : Log := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array (Nat × MemWidth × E) := #[]
  for (o, w, v) in l do
    let n := w.bytes.toNat
    if (List.range n).any (fun i => !seen.contains (o + i)) then
      out := out.push (o, w, v)
      for i in [0:n] do seen := seen.insert (o + i)
  return out.toList

def compactExt (l : List (Nat × Nat × MemWidth × E)) : List (Nat × Nat × MemWidth × E) := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut out : Array (Nat × Nat × MemWidth × E) := #[]
  for (r, o, w, v) in l do
    let n := w.bytes.toNat
    if (List.range n).any (fun i => !seen.contains (r, o + i)) then
      out := out.push (r, o, w, v)
      for i in [0:n] do seen := seen.insert (r, o + i)
  return out.toList

/-- The abstract entry state of a segment: every value the receiver would not know as a constant
or an input byte becomes a link word whose value is the recorded run's, read from the machine
`st` at the cut (a store's bytes from its region: a byte a newer store covers is never read
through the older one). -/
def absSt (σ : St) (st : VmState) : St × Abs := Id.run do
  let mut a : Abs := {}
  let mut regs : Array E := #[]
  for r in [0:σ.regs.size] do
    let (e', a') := a.link σ.regs[r]! false fun _ => st.getReg r.toUInt8
    regs := regs.push e'; a := a'
  let mut frames : Array Frame := #[]
  for fi in [0:σ.frames.size] do
    let f := σ.frames[fi]!
    let cf := st.frames[fi]!
    let (r6, a1) := a.link f.r6 false fun _ => cf.savedR6
    let (r7, a2) := a1.link f.r7 false fun _ => cf.savedR7
    let (r8, a3) := a2.link f.r8 false fun _ => cf.savedR8
    let (r9, a4) := a3.link f.r9 false fun _ => cf.savedR9
    let (r10, a5) := a4.link f.r10 false fun _ => cf.savedR10
    frames := frames.push { r6, r7, r8, r9, r10, ret := f.ret }; a := a5
  let mut logs : Array Log := #[]
  for (l, d) in [(σ.stack, st.mem.stack.data), (σ.heap, st.mem.heap.data), (σ.input, st.mem.input.data)] do
    let mut out : Array (Nat × MemWidth × E) := #[]
    for (o, w, v) in compact l do
      let (v', a') := a.link v true fun _ => Trjitt.Decompile.readInput d w o
      out := out.push (o, w, v'); a := a'
    logs := logs.push out.toList
  let mut ext : Array (Nat × Nat × MemWidth × E) := #[]
  for (r, o, w, v) in compactExt σ.ext do
    let d := (st.mem.extRegions[r]?.map (·.data)).getD ByteArray.empty
    let (v', a') := a.link v true fun _ => Trjitt.Decompile.readInput d w o
    ext := ext.push (r, o, w, v'); a := a'
  let lsStack := logs[0]!
  let lsHeap := logs[1]!
  let lsInput := logs[2]!
  let σ' : St :=
    { σ with regs := regs, frames := frames, stack := lsStack, heap := lsHeap, input := lsInput,
             ext := ext.toList, guesses := [], guessed := [], nvar := a.vals.size }
  return (σ', a)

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

/-- A segment's environment: the run's input, its link words as variables. -/
def segEnv (prog : VerifiedProgram) (space : ByteArray) (a : Abs) : Env :=
  { ver := prog.version, input := space, vars := a.vals.toList }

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
  regIn : Nat := 0
  memIn : Nat := 0
  outs : Nat := 0
  conds : Nat := 0
  guessed : Nat := 0
  dirs : UInt64 := 0xcbf29ce484222325

/-- Census state between segments: the symbolic state, the environment its link words evaluate
in, the machine, the next syscall record. -/
structure CS where
  σ : St
  env : Env
  st : VmState
  si : Nat
  lines : Array String := #[]

/-- What stays fixed over one run's census. -/
structure Fixed where
  d : Run
  prog : VerifiedProgram
  cx : Ctx
  space : ByteArray
  heads : Std.HashSet Nat
  calls : Bool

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

def varsOf (P : PathSpec) (a : Abs) : Nat × Nat :=
  P.atoms.foldl (fun (r, m) e => match e with
    | .var i => if a.fromMem.getD i false then (r, m + 1) else (r + 1, m)
    | _ => (r, m)) (0, 0)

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

/-- One segment from `c` (at a cut that is not a syscall). -/
def segment (F : Fixed) (c : CS) (k : Nat) : Except String (CS × Bool) := do
  let (σa, a) := absSt c.σ c.st
  let mut ρ := segEnv F.prog F.space a
  let mut σ := σa
  let mut st := c.st
  let mut si := c.si
  let mut o : SegOut := { entry := st.pc }
  let mut conds : List Cond := []
  let mut ended := false
  let mut stores : Array (UInt64 × Nat) := #[]
  let mut cut := false
  for _ in [0:F.d.steps + 2] do
    if o.insns > 0 && (F.isSys st.pc || F.heads.contains st.pc) then break
    let i := F.insnAt st.pc
    if let some (isStore, va, n) := memAccess (i.getD .exit) st then
      if isStore then stores := stores.push (va, n)
    o := { o with insns := o.insns + 1 }
    let next ← cstep F.prog F.d st si
    if o.refusal.isNone then
      let (hs, gs) := match next, i with
        | some (st', _), some i => drive σ st st' i
        | _, _ => ([], [])
      match step F.cx (some ρ) { σ with guesses := gs } hs with
      | .error e => o := { o with refusal := some (e ++ faultWhere F.cx i st) }
      | .ok (.exit σ', _, cs) => conds := cs ++ conds; σ := σ'; ρ := withCalls F.cx.crypto ρ cs
      | .ok (.next σ', _, cs) =>
        if isJcc i then
          o := { o with dirs := mix o.dirs (match hs with
            | [t] => if cs.isEmpty then 2 else if t then 1 else 0
            | _ => 3) }
        o := { o with guessed := o.guessed + (σ'.guessed.length - σ.guessed.length) }
        conds := cs ++ conds; σ := σ'; ρ := withCalls F.cx.crypto ρ cs
        if let some d := i.bind dst then
          if bigE 4096 (σ.reg d) then cut := true
    match next with
    | none => ended := true; break
    | some (st', si') => st := st'; si := si'
    if o.refusal.isNone && σ.pc != st.pc then
      o := { o with refusal := some s!"executor at pc {σ.pc}, machine at {st.pc}" }
    if F.calls && isCall i then break
    if cut then break
  if o.refusal.isNone then
    let regsOut := σ.regs.toList.filter fun e => !keepE e
    let outs := regsOut ++ (newStores σa σ).filter fun e => !keepE e
    let P : PathSpec := { ver := F.cx.ver, conds := pruneConds conds, outs }
    let (ri, mi) := varsOf P a
    let low := if !P.Ok then whyP P else if (pathCircuit? P).isSome then "low" else "no circuit"
    o := { o with lowered := low, regIn := ri, memIn := mi, outs := (published outs).length,
                  conds := P.conds.length }
  let line := s!"{F.d.tx}\t{F.d.index}\t{k}\t{o.entry}\t{o.insns}\t{o.refusal.getD "lift"}\t{o.lowered}\t{o.regIn}\t{o.memIn}\t{o.outs}\t{o.conds}\t{o.guessed}\t{F.d.textHash}:{o.entry}:{o.dirs}"
  let c' : CS := if o.refusal.isNone then
      { σ, env := ρ, st, si, lines := c.lines.push line }
    else
      { σ := resync F.cx c.σ st stores (F.d.cu - st.cu.toInt.toNat), env := c.env, st, si,
        lines := c.lines.push line }
  return (c', ended)

/-- One call record at a syscall: the executor's rule when it has one for the call, else the
recorded effect. -/
def record (F : Fixed) (c : CS) : Except String (CS × Bool) := do
  let some e := F.d.sys[c.si]? | throw s!"syscall at pc {c.st.pc} was not recorded"
  let (σa, a) := absSt c.σ c.st
  let ρ := segEnv F.prog F.space a
  let bytes := e.changes.foldl (fun n x => n + x.2.size) 0
  match ← cstep F.prog F.d c.st c.si with
  | none =>
    let line := s!"SYS\t{F.d.tx}\t{F.d.index}\t{e.key}\tend\t{bytes}"
    return ({ c with lines := c.lines.push line }, true)
  | some (st', si') =>
    let gs := (drive σa c.st st' (.callSyscall e.key)).2
    let (ruled, why, ρ) := match step F.cx (some ρ) { σa with guesses := gs } [] with
      | .ok (.next σ', _, cs) =>
        if σ'.pc == c.st.pc + 1 then (some σ', "", withCalls F.cx.crypto ρ cs)
        else (none, s!"executor at pc {σ'.pc}", ρ)
      | .ok (.exit _, _, _) => (none, "executor exits", ρ)
      | .error m => (none, m, ρ)
    let line := s!"SYS\t{F.d.tx}\t{F.d.index}\t{e.key}\t{if ruled.isSome then "rule" else "record"}\t{bytes}\t{why}"
    let c' : CS := match ruled with
      | some σ' => { σ := σ', env := ρ, st := st', si := si', lines := c.lines.push line }
      | none =>
        let τ := resync F.cx c.σ st' (e.changes.map fun (va, b) => (va, b.size)) (F.d.cu - e.cuAfter)
        let r0 := if r0IsData e.key then dataWord e.r0 else E.k e.r0
        { σ := { τ with regs := c.σ.regs.set! 0 r0, frames := c.σ.frames }, env := c.env,
          st := st', si := si', lines := c.lines.push line }
    return (c', false)

/-- Census of one recorded run. `calls`: cut after every call and return too. -/
def census (d : Run) (calls : Bool) : Except String (Array String) := do
  let (image, prog) ← program d
  let sh := d.shape image prog
  let space := d.space
  let lay ← SliceCensus.layoutOf space
  let cx := runCtx image prog sh lay.known
  let st0 := entryVm image prog d
  let pcs ← trace prog d st0
  let F : Fixed := { d, prog, cx, space, heads := loopHeads pcs, calls }
  let mut c : CS := { σ := runSt prog sh [], env := segEnv prog space {}, st := st0, si := 0 }
  let mut k := 0
  for _ in [0:pcs.size + 1] do
    let (c', ended) ← if F.isSys c.st.pc then record F c else segment F c k
    if !F.isSys c.st.pc then k := k + 1
    c := c'
    if ended then break
  return c.lines

end SolanaLift.Path.SegCensus
