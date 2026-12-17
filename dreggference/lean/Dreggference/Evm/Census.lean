-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Recording
import Dreggference.Evm.Sym

/-!
# `evm-census`: what the lifter lifts on a real block, and where it stops

`lake exe evm-census <recording dir> <contracts dir>` reads a block recorded by
`consensus/ethcap` (`consensus/ethcap/mainnet/<N>/`) and the named contracts recorded beside it
(`consensus/ethcap/mainnet/contracts/*.json`), and reports how much of the block's execution the
lifter lifts, weighted by gas.

**The block.** The block is replayed by Jaune (`Recording.replay`, through `FastRun`). For every
frame that runs code the census keeps the running frame before each instruction, and the gas each
child frame consumed; an instruction's gas is the drop in gas left to the next instruction less
what a child it opened consumed. It lifts each frame along its own execution with `Sym.trace`,
with `ev e = (e.eval env).toNat` for the frame's environment `env` (its call, the recipient's
storage, the words its observing instructions pushed). Where `trace` stops at an instruction, the
census starts again from the concrete state after that instruction (`restartState`: the stack and
memory as literals, the storage as it is then), so one `CALL` does not hide the rest of the frame;
a stretch longer than `stepCap` instructions is cut there and the next starts from the concrete
state. A stretch that lifts to the frame's end is run as a tree (`Tree.run`) from the state it
started at and compared with Jaune's run of the frame from the same state (outcome, output, gas
left).

It prints per transaction the gas its instructions spent and the part spent in lifted stretches;
the totals by count and by gas (transactions whose every frame lifts whole, plain value transfers,
the gas-weighted lifted fraction of the block); the stop classes (instruction and reason) by the
gas of the instructions they stop, with the frames and transactions they stop and the
transactions they first stop; the codes that carry the block's gas (code hash, address, the
name of a recorded contract with that code, gas, lifted share, frames, top selectors); the
precompile calls by address; the creations.

**Entry points.** For each named contract, each selector its dispatcher compares the call data
against (a `PUSH4` followed within two instructions by `EQ`), and each call data size with which
the recorded block calls that selector on that code (or, when the block does not, the size left
open), whether `Sym.exec` lifts the entry point from the first instruction (every execution,
both sides of every branch) under the block's fork's instruction set, and if not, the program
counter, instruction and reason (`Sym.Stuck`) where it stops.
-/

namespace Dreggference.Evm.Census

open Jaune Recording Sym Lean

/-! ## Names -/

def opName : Op → String
  | .next n => n.toOpString
  | .jump j => j.toString
  | .halt h => h.toString

/-- A frame is lifted along at most this many instructions at a time (the lifter recurses once per
instruction). A longer stretch stops at `fuel` and the next one starts from the concrete state
there. -/
def stepCap : Nat := 10000

def whyName : Stuck.Why → String
  | .fuel => s!"fuel (frames are lifted for at most {stepCap} instructions)"
  | .outside => "outside the lifter"
  | .literal p => s!"operand {p} not a literal"
  | .stack => "stack"
  | .fork f => s!"needs {repr f}"
  | .jumpdest _ => "jump target"

/-- The histogram key of a stop: the instruction and the reason. -/
def stopKey (s : Stuck) : String :=
  s!"{(s.op.map opName).getD "undecodable"}: {whyName s.why}"

def stopText (s : Stuck) : String :=
  s!"pc {s.pc} {(s.op.map opName).getD "undecodable"} ({repr s.why})"

/-- The class of an instruction whose operand the census could not evaluate within `evalBudget`. -/
def heavyKey : String := "operand evaluation over the census budget"

def hexOf (n : Nat) (width : Nat) : String :=
  let d := String.ofList (Nat.toDigits 16 n)
  "0x" ++ String.ofList (List.replicate (width - d.length) '0') ++ d

def addrHex (a : Address) : String := "0x" ++ a.toHex

def pct (a b : Nat) : String :=
  if b = 0 then "-" else
    let t := a * 1000 / b
    s!"{t / 10}.{t % 10}%"

/-! ## Code -/

/-- The lifter's instruction-set features defined at `fork`. -/
def features (fork : Fork) : List Feature :=
  [.shifts, .push0, .clz, .chainId, .baseFee, .blobBaseFee, .blobHash, .slotnum, .mcopy].filter
    (·.get (Fork.ruleSet fork).opcodes)

/-- The decoding table of a code. -/
def table (code : ByteArray) : Code := Code.ofBytes (Nat.log2 code.size + 1) code.toList

/-- The selectors a dispatcher compares the call data against: every `PUSH4` immediate followed
within two instructions by `EQ`, in order of first appearance. -/
def selectors (c : Code) (size : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut pc := 0
  let mut last : Option Nat := none
  let mut since := 0
  for _ in [0:size] do
    if pc ≥ size then break
    since := since + 1
    match c.getOp pc with
    | some (.next (.push bs _)) =>
      if bs.length == 4 then
        last := some (Bytes.toNat bs)
        since := 0
      pc := pc + 1 + bs.length
    | some (.next (.plain .eq)) =>
      if let some s := last then
        if since ≤ 2 && !out.contains s then out := out.push s
      pc := pc + 1
    | _ => pc := pc + 1
  return out

/-! ## The frames of a transaction -/

/-- One frame as the trace saw it. -/
structure FrameRec where
  frame : Nat
  depth : Nat
  message : Jaune.Message
  /-- The parent frame's number and the index of the instruction that opened this frame. -/
  parent : Option (Nat × Nat)
  /-- The opcode that opened the frame (`none` for the transaction's own frame). -/
  opener : Option UInt8
  /-- Whether the frame ran code (entry `run`) or finished at entry (a precompile, no code, a
  failed transfer). -/
  ranCode : Bool
  /-- The running frame before each of its instructions, in order. -/
  runs : Array Frame.Running := #[]
  /-- The gas each child opened at instruction `i` consumed. -/
  childGas : Array (Nat × Nat) := #[]
  /-- The gas left when the frame's run stopped (zero after an exceptional halt). -/
  exitGas : Nat := 0
  /-- The gas the frame consumed, as its settlement says. -/
  consumed : Nat := 0

def FrameRec.ctx (fr : FrameRec) : CallContext := fr.message.context

/-- The address whose code the frame runs. -/
def FrameRec.codeAddress (fr : FrameRec) : Address := fr.message.codeAddress.getD fr.ctx.recipient

structure Acc where
  frames : Array FrameRec := #[]
  index : Std.HashMap Nat Nat := {}
  /-- The frame and instruction index of the latest instruction event. -/
  last : Option (Nat × Nat) := none

def gasOfResult : Except Fault Frame.Result → Nat
  | .ok (.success _ g _ _ _ _) => g
  | .ok (.revert _ g _ _) => g
  | _ => 0

def gasOfExit : Option (Except Fault Frame.Exit) → Nat
  | some (.ok (.finished _ s)) => s.machine.gasLeft
  | some (.ok (.reverted _ s)) => s.machine.gasLeft
  | _ => 0

def Acc.modifyFrame (a : Acc) (f : Nat) (g : FrameRec → FrameRec) : Acc :=
  match a.index[f]? with
  | some i => { a with frames := a.frames.modify i g }
  | none => a

def Acc.note (a : Acc) : Trace.Event → Acc
  | .entered c f e =>
    let opener := a.last.bind fun (pf, pi) =>
      (a.index[pf]?).bind fun i => (a.frames[i]?).bind fun fr => (fr.runs[pi]?).map fun r =>
        if r.pc < r.context.code.size then r.context.code.get! r.pc else 0
    let fr : FrameRec :=
      { frame := c.frame, depth := c.depth, message := f.message,
        parent := if c.depth > 1 then a.last else none, opener,
        ranCode := match e with | .run _ => true | .done _ => false }
    { a with frames := a.frames.push fr, index := a.index.insert c.frame a.frames.size }
  | .instruction c _ before _ =>
    match a.index[c.frame]? with
    | none => a
    | some i =>
      let n := (a.frames[i]?.map (·.runs.size)).getD 0
      { a with frames := a.frames.modify i (fun fr => { fr with runs := fr.runs.push before }),
               last := some (c.frame, n) }
  | .exited c outcome => a.modifyFrame c.frame fun fr => { fr with exitGas := gasOfExit outcome }
  | .settled c f result =>
    -- A frame that ran code consumed what its instructions spent (gas at entry less gas left at
    -- its exit); what settlement charges after that (a creation's code deposit) stays with the
    -- instruction that opened it. A frame that finished at entry consumed what it settled with.
    let me := (a.index[c.frame]?).bind (a.frames[·]?)
    let used := match me with
      | some fr => if fr.ranCode then f.message.gas - fr.exitGas else f.message.gas - gasOfResult result
      | none => f.message.gas - gasOfResult result
    let a := a.modifyFrame c.frame fun fr => { fr with consumed := used }
    match (a.index[c.frame]?).bind (a.frames[·]?) |>.bind (·.parent) with
    | some (pf, pi) => a.modifyFrame pf fun fr => { fr with childGas := fr.childGas.push (pi, used) }
    | none => a
  | _ => a

/-- The gas each instruction of the frame spent itself: the drop in gas left to the next
instruction (or to the frame's end), less what a child it opened consumed. -/
def FrameRec.instrGas (fr : FrameRec) : Array Nat := Id.run do
  let mut child : Std.HashMap Nat Nat := {}
  for (i, g) in fr.childGas do
    child := child.insert i (child.getD i 0 + g)
  let n := fr.runs.size
  let mut out := Array.mkEmpty n
  for i in [0:n] do
    let before := (fr.runs[i]?.map (·.state.machine.gasLeft)).getD 0
    let after := (fr.runs[i + 1]?.map (·.state.machine.gasLeft)).getD fr.exitGas
    out := out.push (before - after - child.getD i 0)
  return out

/-! ## Evaluating shared expressions -/

/-- Values of evaluated subterms, by the address of the subterm; each entry holds its subterm, so
no other term takes that address while the cache lives. With it, the subterms one call evaluated. -/
abbrev EvalCache := Std.HashMap USize (Sym.Expr × U256) × Nat

/-- The subterms one question to `ev` may evaluate. Past it the census gives up on the stretch's
instruction (`evStop`) instead of waiting. -/
def evalBudget : Nat := 1000000

/-- `Expr.eval` through a cache of subterm values: an expression the lifter built by duplicating
stack entries is a DAG, and evaluating it as a tree takes time exponential in its depth of sharing,
and a stretch asks for many expressions that share most of their subterms. Past `evalBudget` new
subterms it answers zero, and the caller discards the answer. -/
unsafe def evalCached (env : Env) (e : Sym.Expr) : StateM EvalCache U256 :=
  goE e
where
  goE (e : Sym.Expr) : StateM EvalCache U256 := do
    let k := ptrAddrUnsafe e
    let (m, n) ← get
    if let some (_, v) := m[k]? then return v
    if n > evalBudget then return 0
    set (m, n + 1)
    let v ← match e with
      | .lit n => pure n.toU256
      | .arg off => pure (Bytes.toU256 (env.ctx.calldata.sliceD off 32 0))
      | .env o => pure (o.read env.ctx)
      | .obs i => pure (env.obs i)
      | .op1 o a => return o.fn env.ctx (← goE a)
      | .op2 o a b => return o.fn (← goE a) (← goE b)
      | .op3 o a b c => return o.fn (← goE a) (← goE b) (← goE c)
      | .keccak ws => return (← goD ws).keccak
      | .load h k => do goS h (← goE k)
      | .word d => return Bytes.toU256 (← goD d)
      | .rdsize j => pure (env.rd j).length.toU256
    modify fun (m, n) => (m.insert k (e, v), n)
    return v
  goD : Data → StateM EvalCache Bytes
    | .nil => pure []
    | .cons w ws => return (← goE w).toBytes ++ (← goD ws)
    | .part e s l ws => return (← goE e).toBytes.sliceD s l 0 ++ (← goD ws)
    | .cd o l ws => return env.ctx.calldata.sliceD o l 0 ++ (← goD ws)
    | .lit bs ws => return bs ++ (← goD ws)
    | .rd j o l ws => return (env.rd j).sliceD o l 0 ++ (← goD ws)
    | .zeros l ws => return List.replicate l 0 ++ (← goD ws)
  goS : Store → U256 → StateM EvalCache U256
    | .init, x => pure (env.store x)
    | .write h k v, x => do if x = (← goE k) then goE v else goS h x

/-- A stretch's `ev` and what it has cost: whether a question ran past `evalBudget`, and the
subterms evaluated so far. -/
structure Ev where
  ev : Sym.Expr → Nat
  /-- Whether a question since the last `reset` ran past the budget. The argument is a value
  computed from the lifter's result, so that the lifter has run when this is asked. -/
  over : Nat → IO Bool
  reset : IO Unit
  work : IO Nat

unsafe def evOfImpl (env : Env) : IO Ev := do
  let ref ← IO.mkRef (({} : Std.HashMap USize (Sym.Expr × U256)), (0 : Nat))
  let over ← IO.mkRef false
  return {
    ev := fun e => unsafeBaseIO do
      let (m, total) ← ref.modifyGet fun s => (s, ({}, 0))
      let (v, (m, n)) := (evalCached env e).run (m, 0)
      if n > evalBudget then over.set true
      ref.set (m, total + n)
      return v.toNat
    over := fun _ => over.get
    reset := over.set false
    work := do return (← ref.get).2 }

/-- What each expression is in `env`: `(e.eval env).toNat`, compiled as `evOfImpl`, which keeps
one cache of subterm values for every expression its `ev` is asked about. -/
@[implemented_by evOfImpl]
def evOf (env : Env) : IO Ev :=
  pure { ev := fun e => (e.eval env).toNat, over := fun _ => pure false, reset := pure (),
         work := pure 0 }

/-- The tree runs a child frame (`Tree.call`). Its `Tree.run` then runs Jaune's `Frame.run`, which
runs the table-driven driver only where `SymCall` is compiled with `FastRun` in scope; until then
the census does not run such a tree for the comparison. -/
def hasCall : Tree → Bool
  | .call .. => true
  | .charge _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k | .eff _ _ _ k => hasCall k
  | .branch _ nz z => hasCall nz || hasCall z
  | _ => false

/-- A number that depends on the lifter's whole result. -/
def tag : Except Stuck Tree → Nat
  | .ok _ => 0
  | .error st => st.pc + 1

/-- A stretch whose evaluation took more subterms than this is not run as a tree for the
comparison with Jaune: `Tree.run` evaluates without sharing. -/
def compareBudget : Nat := 100000


/-! ## Lifting a frame in stretches -/

/-- The plain instructions whose pushed word the lifter reads as an observation (`Sym.effSpec`):
`BALANCE`, `EXTCODESIZE`, `EXTCODEHASH`, `TLOAD`, `SELFBALANCE`, `GAS`, `RETURNDATASIZE`. -/
def observes (b : UInt8) : Bool :=
  b == 0x31 || b == 0x3b || b == 0x3f || b == 0x5c || b == 0x47 || b == 0x5a || b == 0x3d

/-- The symbolic state of a concrete running frame: its stack and memory words as literals, the
recipient's storage as it is then (`Store.init`, read through the environment). The memory is
one literal byte string. -/
def restartState (r : Frame.Running) : SymState :=
  let m := r.state.machine.memory
  let bytes := (List.range m.size).map fun i => m.data.getD i 0
  let words : List (Nat × Data) := if m.size = 0 then [] else [(0, .lit bytes .nil)]
  { pc := r.pc, stack := r.state.machine.stack.map (Sym.Expr.lit ·.toNat), mem := words,
    msize := m.size, store := .init, obs := 0 }

/-- The words a frame's observing instructions pushed, in order, and for each instruction index
the number of observing instructions before it. -/
def observations (fr : FrameRec) : Array U256 × Array Nat := Id.run do
  let mut words := #[]
  let mut before := Array.mkEmpty (fr.runs.size + 1)
  for i in [0:fr.runs.size] do
    before := before.push words.size
    let b := match fr.runs[i]? with
      | some ri => if ri.pc < ri.context.code.size then ri.context.code.get! ri.pc else 0
      | none => 0
    if observes b then
      words := words.push ((fr.runs[i + 1]?.bind (·.state.machine.stack.head?)).getD 0)
  return (words, before.push words.size)

/-- The environment of a stretch that starts at instruction `start`: the frame's call, the
recipient's storage then, and the words the observing instructions from there push. -/
def stretchEnv (fr : FrameRec) (obs : Array U256 × Array Nat) (start : Nat) (r : Frame.Running) :
    Env :=
  let first := obs.2.getD start 0
  { ctx := fr.ctx, store := fun k => (r.state.world.state.get fr.ctx.recipient).storage.get k,
    obs := fun i => obs.1.getD (first + i) 0 }

/-- A frame's outcome as `Res`, compared by kind, output and gas left. -/
def resKey : Res → String
  | .finished out s => s!"finished {out.length} {(Bytes.keccak out).toNat} gas {s.machine.gasLeft}"
  | .reverted out s => s!"reverted {out.length} {(Bytes.keccak out).toNat} gas {s.machine.gasLeft}"
  | .halted => "halted"
  | .fault => "fault"
  | .off => "off"

/-- What lifting one stretch gave. -/
inductive Stretch where
  /-- Instructions `[start, stop)` lift and the frame ends there; whether the tree's run from the
  stretch's state equals Jaune's. -/
  | toEnd (start : Nat) (agrees : Option Bool)
  /-- Instructions `[start, j)` lift and instruction `j` stops the lifter. -/
  | stop (start j : Nat) (st : Stuck)
  /-- Instructions `[start, j)` lift and the stretch reached the census's step cap. -/
  | cap (start j : Nat)
  /-- Instructions `[start, j)` lift and instruction `j` asked for an operand whose evaluation ran
  past `evalBudget`. -/
  | heavy (start j : Nat)

/-- The frame's stretches: lift from the frame's first instruction along its execution; where the
lifter stops at instruction `j`, start again from the concrete state after `j`; at the step cap,
from the concrete state at the cap. -/
def stretches (cfg : Cfg) (c : Code) (fr : FrameRec) : IO (Array Stretch) := do
  let n := fr.runs.size
  let obs := observations fr
  let verbose := (← IO.getEnv "EVM_CENSUS_VERBOSE").isSome
  let mut out : Array Stretch := #[]
  let mut start := 0
  for _ in [0:n + 1] do
    let some s0 := fr.runs[start]? | break
    let σ := if start == 0 then SymState.entry else restartState s0
    let env := stretchEnv fr obs start s0
    let e ← evOf env
    let fuel := min (n - start + 16) stepCap
    let t0 ← IO.monoMsNow
    if verbose then IO.eprint s!"frame {fr.frame} at {start} of {n}: "
    let r := trace cfg c.getOp c.jumpOk e.ev fuel σ
    if ← e.over (tag r) then
      -- An operand cost more than the budget: the least fuel at which that happens is one more
      -- than the instructions before the instruction that asked.
      let mut lo := 1
      let mut hi := fuel
      for _ in [0:64] do
        if lo ≥ hi then break
        let mid := (lo + hi) / 2
        e.reset
        if ← e.over (tag (trace cfg c.getOp c.jumpOk e.ev mid σ)) then hi := mid else lo := mid + 1
      let j := start + lo - 1
      out := out.push (.heavy start j)
      if verbose then IO.eprintln s!"an operand at {j} is over the evaluation budget, {(← IO.monoMsNow) - t0} ms"
      start := j + 1
      continue
    match r with
    | .ok t =>
      let agrees ← if (← e.work) ≤ compareBudget && !hasCall t then
          let mine := t.run env (strip s0.state)
          let real := Res.of (FastRun.runFrame (m := Id) (fun _ => pure ()) fr.message s0 ⟨"", 0, 1⟩ 1).value
          pure (some (resKey mine == resKey real))
        else pure none
      out := out.push (.toEnd start agrees)
      if verbose then IO.eprintln s!"lifts to the end, {(← IO.monoMsNow) - t0} ms"
      break
    | .error st =>
      if st.why == .fuel then
        out := out.push (.cap start (start + fuel))
        start := start + fuel
      else
        -- The instruction the lifter stopped at: the least fuel with which `trace` stops other
        -- than for fuel is one more than the instructions it lifted (fuel counts instructions).
        let mut lo := 1
        let mut hi := fuel
        for _ in [0:64] do
          if lo ≥ hi then break
          let mid := (lo + hi) / 2
          match trace cfg c.getOp c.jumpOk e.ev mid σ with
          | .error st' => if st'.why == .fuel then lo := mid + 1 else hi := mid
          | .ok _ => hi := mid
        let j := start + lo - 1
        out := out.push (.stop start j st)
        if verbose then IO.eprintln s!"stops at {j} {stopText st}, {(← IO.monoMsNow) - t0} ms"
        start := j + 1
  return out

/-! ## Tables -/

def precompileName (a : Address) : Option String :=
  match a.toU256.toNat with
  | 0x01 => some "ecrecover" | 0x02 => some "sha256" | 0x03 => some "ripemd160"
  | 0x04 => some "identity" | 0x05 => some "modexp" | 0x06 => some "bn254 add"
  | 0x07 => some "bn254 mul" | 0x08 => some "bn254 pairing" | 0x09 => some "blake2f"
  | 0x0a => some "KZG point evaluation" | 0x0b => some "BLS12-381 G1 add"
  | 0x0c => some "BLS12-381 G1 MSM" | 0x0d => some "BLS12-381 G2 add"
  | 0x0e => some "BLS12-381 G2 MSM" | 0x0f => some "BLS12-381 pairing"
  | 0x10 => some "BLS12-381 map to G1" | 0x11 => some "BLS12-381 map to G2"
  | 0x100 => some "P-256 verify"
  | _ => none

/-- Per code: where it lives, the gas its frames spent, how often it ran, by selector. -/
structure CodeRow where
  address : Address
  initcode : Bool
  gas : Nat := 0
  lifted : Nat := 0
  frames : Nat := 0
  selectors : Std.HashMap Nat Nat := {}

/-- Per stop class: the transactions it is the first stop of, the transactions and frames it
stops, and the gas of the instructions it stops. -/
structure StopRow where
  first : Nat := 0
  txs : Nat := 0
  frames : Nat := 0
  gas : Nat := 0
  firstGas : Nat := 0

/-- One transaction's census. -/
structure TxCensus where
  index : Nat
  gas : Nat
  kind : String := ""
  /-- The gas the transaction's instructions spent, and the part in lifted stretches. -/
  execGas : Nat := 0
  liftedGas : Nat := 0
  codeFrames : Nat := 0
  wholeFrames : Nat := 0
  /-- The gas of the frames that lift whole from their entry. -/
  wholeGas : Nat := 0
  agreeing : Nat := 0
  ends : Nat := 0
  /-- Each stop: frame, class, place, gas of the stopped instruction. -/
  stops : Array (Nat × String × String × Nat) := #[]
  heavy : Nat := 0
  compared : Nat := 0
  caps : Nat := 0

structure Totals where
  codes : Std.HashMap Nat CodeRow := {}
  precompiles : Std.HashMap Nat (Nat × Nat) := {}
  creates : Std.HashMap String Nat := {}
  stops : Std.HashMap String StopRow := {}
  sizes : Std.HashMap (Address × Nat) (Array Nat) := {}
  tables : Std.HashMap Nat Code := {}
  txs : Array TxCensus := #[]

/-- Lift every frame of one transaction and add it to the totals. -/
def censusTx (cfg : Cfg) (receipts : Array RecReceipt) (tot : Totals) (t : TxRun) (acc : Acc) :
    IO (Totals × TxCensus) := do
  let cum := (receipts[t.index]?.map (·.cumulativeGasUsed)).getD 0
  let prev := if t.index = 0 then 0 else (receipts[t.index - 1]?.map (·.cumulativeGasUsed)).getD 0
  let mut tc : TxCensus := { index := t.index, gas := cum - prev }
  let mut tot := tot
  if let some e := t.rejected then
    return (tot, { tc with kind := s!"rejected by Jaune: {e}" })
  for fr in acc.frames do
    if fr.message.kind == .create then
      let k := match fr.opener with
        | some 0xf0 => "CREATE" | some 0xf5 => "CREATE2" | _ => "creation transaction"
      tot := { tot with creates := tot.creates.insert k (tot.creates.getD k 0 + 1) }
    if !fr.ranCode || fr.ctx.code.size == 0 then
      if let some _ := precompileName fr.codeAddress then
        let k := fr.codeAddress.toU256.toNat
        let (c, g) := tot.precompiles.getD k (0, 0)
        tot := { tot with precompiles := tot.precompiles.insert k (c + 1, g + fr.consumed) }
      continue
    tc := { tc with codeFrames := tc.codeFrames + 1 }
    let code := fr.ctx.code
    let h := keccakNat code
    let c ← match tot.tables[h]? with
      | some c => pure c
      | none =>
        let c := table code
        tot := { tot with tables := tot.tables.insert h c }
        pure c
    if fr.ctx.calldata.length ≥ 4 then
      let key := (fr.codeAddress, Bytes.toNat (fr.ctx.calldata.take 4))
      let have_ := (tot.sizes[key]?).getD #[]
      if !have_.contains fr.ctx.calldata.length then
        tot := { tot with sizes := tot.sizes.insert key (have_.push fr.ctx.calldata.length) }
    let gas := fr.instrGas
    let frameGas := gas.foldl (· + ·) 0
    let parts ← stretches cfg c fr
    let mut lifted := 0
    for p in parts do
      match p with
      | .toEnd s ok =>
        lifted := lifted + (gas.extract s gas.size).foldl (· + ·) 0
        let agree := if ok == some true then 1 else 0
        let cmp := if ok.isSome then 1 else 0
        tc := { tc with ends := tc.ends + 1, agreeing := tc.agreeing + agree, compared := tc.compared + cmp }
      | .stop s j st =>
        lifted := lifted + (gas.extract s j).foldl (· + ·) 0
        tc := { tc with stops := tc.stops.push (fr.frame, stopKey st, stopText st, gas.getD j 0) }
      | .heavy s j =>
        lifted := lifted + (gas.extract s j).foldl (· + ·) 0
        let pc := (fr.runs[j]?.map (·.pc)).getD 0
        let entry := (fr.frame, heavyKey, s!"pc {pc} ({heavyKey})", gas.getD j 0)
        tc := { tc with heavy := tc.heavy + 1, stops := tc.stops.push entry }
      | .cap s j =>
        lifted := lifted + (gas.extract s j).foldl (· + ·) 0
        tc := { tc with caps := tc.caps + 1 }
    if parts.size == 1 && (match parts[0]? with | some (Stretch.toEnd 0 _) => true | _ => false) then
      tc := { tc with wholeFrames := tc.wholeFrames + 1, wholeGas := tc.wholeGas + frameGas }
    tc := { tc with execGas := tc.execGas + frameGas, liftedGas := tc.liftedGas + lifted }
    let sel := if fr.ctx.calldata.length ≥ 4 then Bytes.toNat (fr.ctx.calldata.take 4) else 0
    let row := (tot.codes[h]?).getD { address := fr.codeAddress, initcode := fr.message.kind == .create }
    let row : CodeRow := { row with
      gas := row.gas + frameGas
      lifted := row.lifted + lifted
      frames := row.frames + 1
      selectors := row.selectors.insert sel (row.selectors.getD sel 0 + 1) }
    tot := { tot with codes := tot.codes.insert h row }
  let top := acc.frames[0]?
  let kind :=
    if tc.codeFrames == 0 then
      match top with
      | some fr => if fr.ctx.calldata.isEmpty then "value transfer" else "no code run"
      | none => "no frame"
    else if tc.stops.isEmpty && tc.caps == 0 then "lifts" else "stops"
  tc := { tc with kind }
  -- The stop classes of this transaction.
  let mut seen : Std.HashSet String := {}
  for (_, k, _, g) in tc.stops do
    let row := (tot.stops[k]?).getD {}
    let row := { row with frames := row.frames + 1, gas := row.gas + g,
                          txs := row.txs + if seen.contains k then 0 else 1 }
    seen := seen.insert k
    tot := { tot with stops := tot.stops.insert k row }
  if let some (_, k, _, _) := tc.stops[0]? then
    let row := (tot.stops[k]?).getD {}
    let row : StopRow := { row with first := row.first + 1, firstGas := row.firstGas + tc.gas }
    tot := { tot with stops := tot.stops.insert k row }
  return ({ tot with txs := tot.txs.push tc }, tc)

/-! ## Entry points of the named contracts -/

structure Named where
  name : String
  address : Address
  code : ByteArray

def readNamed (p : System.FilePath) : IO Named := do
  let j ← liftE p.toString (Json.parse (← IO.FS.readFile p))
  let code ← liftE "code" (do hexBytes (← jstr j "code"))
  let a ← liftE "address" (do hexBytes (← jstr j "address"))
  let some address := Bytes.toAddress? a | throw (IO.userError s!"{p}: address not 20 bytes")
  return ⟨← liftE "name" (jstr j "name"), address, ⟨⟨code⟩⟩⟩

/-- How long the census waits for `exec` on one entry point. -/
def execMillis : Nat := 5000

def entryPoints (feats : List Feature) (n : Named) (sizes : Std.HashMap (Address × Nat) (Array Nat)) :
    IO Unit := do
  let c := table n.code
  let sels := (selectors c n.code.size).qsort (· < ·)
  IO.println s!"\n{n.name} {addrHex n.address}: {n.code.size} bytes, {sels.size} selectors"
  let mut lifted := 0
  let mut tried := 0
  let mut unanswered := 0
  for sel in sels do
    let seen := (sizes[(n.address, sel)]?).getD #[]
    let cases : Array (Option Nat) := if seen.isEmpty then #[none] else seen.map some
    for size in cases do
      tried := tried + 1
      let cfg : Cfg := { features := feats, selector := some sel, cdsize := size }
      let sizeText := match size with
        | some s => s!"{s} bytes (in block)"
        | none => "size open"
      -- `exec` follows both sides of every branch, so its tree can grow exponentially; an entry
      -- point it has not answered within `execMillis` is reported as such and left running.
      let task ← IO.asTask (prio := .dedicated) (IO.lazyPure fun _ =>
        match exec cfg c.getOp c.jumpOk 3000 SymState.entry with
        | .ok t => (true, s!"lifts, {t.paths} paths, {t.census.effs} observing instructions\
            {if t.closed then ", closed" else ""}")
        | .error st => (false, s!"stops at {stopText st}"))
      let mut waited := 0
      while !(← IO.hasFinished task) && waited < execMillis do
        IO.sleep 20
        waited := waited + 20
      if ← IO.hasFinished task then
        match task.get with
        | .ok (ok, text) =>
          if ok then lifted := lifted + 1
          IO.println s!"  {hexOf sel 8} {sizeText}: {text}"
        | .error e => IO.println s!"  {hexOf sel 8} {sizeText}: {e}"
      else
        unanswered := unanswered + 1
        IO.println s!"  {hexOf sel 8} {sizeText}: no answer within {execMillis} ms"
      (← IO.getStdout).flush
  IO.println s!"  {lifted} of {tried} entry points lift; {unanswered} not answered within {execMillis} ms"

/-! ## The census -/

def sumBy {α : Type} (xs : Array α) (f : α → Nat) : Nat := xs.foldl (fun a x => a + f x) 0

def run (dir contracts : System.FilePath) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  let cfg : Cfg := { features := feats }
  IO.println s!"block {r.number}, fork {repr r.fork}, lifter features {repr feats}"
  -- Named contracts by code hash, for the code table.
  let mut files := (← System.FilePath.readDir contracts).map (·.path)
  files := (files.filter (·.extension == some "json")).qsort (·.toString < ·.toString)
  let mut named : Array Named := #[]
  for p in files do named := named.push (← readNamed p)
  let names : Std.HashMap Nat String :=
    named.foldl (fun m n => m.insert (keccakNat n.code) n.name) {}
  -- The block, every frame lifted in stretches along its own execution.
  IO.println "\n== the block: every frame lifted along its own execution (Sym.trace), restarting \
    from the concrete state after each instruction where lifting stops =="
  let totRef ← IO.mkRef ({} : Totals)
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc)) fun (t : TxRun) (acc : Acc) => do
    let (tot, tc) ← censusTx cfg r.receipts (← totRef.get) t acc
    totRef.set tot
    let first := tc.stops[0]?.map fun (f, _, txt, _) => s!"; first stop: frame {f} {txt}"
    IO.println s!"tx {tc.index}: {tc.kind}, gas {tc.gas}, instructions' gas {tc.execGas}, \
      lifted {tc.liftedGas} ({pct tc.liftedGas tc.execGas}); code frames {tc.codeFrames}, \
      lifting whole {tc.wholeFrames}; {tc.stops.size} stops{first.getD ""}"
    (← IO.getStdout).flush
  let tot ← totRef.get
  let txs := tot.txs
  -- Totals.
  let n := txs.size
  let blockGas := sumBy txs (·.gas)
  let execGas := sumBy txs (·.execGas)
  let liftedGas := sumBy txs (·.liftedGas)
  let isK (k : String) (tc : TxCensus) := tc.kind == k
  let cnt (k : String) := (txs.filter (isK k)).size
  let gasK (k : String) := sumBy (txs.filter (isK k)) (·.gas)
  let frames := sumBy txs (·.codeFrames)
  let whole := sumBy txs (·.wholeFrames)
  let ends := sumBy txs (·.ends)
  let agreeing := sumBy txs (·.agreeing)
  let compared := sumBy txs (·.compared)
  let heavy := sumBy txs (·.heavy)
  IO.println s!"\n== totals: {n} transactions, block gas {blockGas} =="
  IO.println s!"gas spent by instructions: {execGas} ({pct execGas blockGas} of the block's gas; \
    the rest is intrinsic gas, less refunds)"
  IO.println s!"gas-weighted: instructions in lifted stretches spent {liftedGas}, \
    {pct liftedGas execGas} of the instructions' gas"
  IO.println s!"gas of frames that lift whole from their entry (no restart): {sumBy txs (·.wholeGas)}, \
    {pct (sumBy txs (·.wholeGas)) execGas} of the instructions' gas"
  IO.println s!"transactions whose every frame lifts whole: {cnt "lifts"} ({pct (cnt "lifts") n}), \
    {gasK "lifts"} gas ({pct (gasK "lifts") blockGas} of the block's gas)"
  IO.println s!"plain value transfers (no code at the target): {cnt "value transfer"} \
    ({pct (cnt "value transfer") n}), {gasK "value transfer"} gas ({pct (gasK "value transfer") blockGas})"
  IO.println s!"transactions with a stop: {cnt "stops"} ({pct (cnt "stops") n}), {gasK "stops"} gas \
    ({pct (gasK "stops") blockGas}); other: {n - cnt "lifts" - cnt "value transfer" - cnt "stops"}"
  IO.println s!"code-running frames: {frames}; lifting whole from entry: {whole} ({pct whole frames}); \
    stretches lifted to the frame's end: {ends}; of the {compared} run as a tree from the \
    stretch's state, {agreeing} equal Jaune's run (outcome, output, gas left); instructions whose \
    operand the census could not evaluate within its budget: {heavy}"
  -- Stops.
  let rows := tot.stops.toArray.qsort fun a b => a.2.gas > b.2.gas || (a.2.gas == b.2.gas && a.1 < b.1)
  IO.println "\n== where lifting stops, by the gas of the instructions it stops \
    (gas | frames | transactions | first stop of a transaction | gas of those transactions) =="
  for (k, v) in rows do
    IO.println s!"{v.gas}\t{v.frames}\t{v.txs}\t{v.first}\t{v.firstGas}\t{k}"
  -- Code.
  let codes := tot.codes.toArray.qsort fun a b => a.2.gas > b.2.gas
  IO.println s!"\n== code by the gas its frames spent ({codes.size} codes): gas | lifted | frames | \
    address | name | top selectors =="
  for (h, row) in codes.extract 0 40 do
    let sels := (row.selectors.toArray.qsort fun a b => a.2 > b.2).extract 0 3
    let selText := sels.toList.map fun (s, c) => s!"{hexOf s 8}×{c}"
    IO.println s!"{row.gas}\t{pct row.lifted row.gas}\t{row.frames}\t{addrHex row.address}\t\
      {(names[h]?).getD (if row.initcode then "(initcode)" else "-")}\t{selText}"
  -- Precompiles and creations.
  IO.println "\n== precompile calls: address | name | calls | gas =="
  for (a, (c, g)) in tot.precompiles.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"{hexOf a 4}\t{(precompileName (a.toU256.toAddress)).getD "?"}\t{c}\t{g}"
  IO.println s!"creations: {tot.creates.toList}"
  -- Entry points of the named contracts, with the call data sizes the block uses; last, because
  -- an `exec` not answered in time keeps running until the process exits.
  IO.println "\n== entry points of the named contracts (Sym.exec from the first instruction) =="
  for n in named do entryPoints feats n tot.sizes
  (← IO.getStdout).flush
  IO.Process.exit 0
  return 0

end Dreggference.Evm.Census

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir, contracts] => Dreggference.Evm.Census.run dir contracts
  | _ => IO.eprintln "usage: evm-census <consensus/ethcap/mainnet/N> <consensus/ethcap/mainnet/contracts>"; return 2
