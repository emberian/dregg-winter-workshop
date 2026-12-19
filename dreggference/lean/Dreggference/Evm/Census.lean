-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Recording
import Dreggference.Evm.SymCallLink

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
given the run's stack words (`Steps.ofRuns`), with the frame's own code for `CODECOPY`; the lifter
evaluates nothing. A long stretch is lifted in chunks of `chunk` instructions, each continuing from
the symbolic state where the last stopped (`Stuck.state`, `lift_stuck`), so a stretch is one tree
however long. Where `trace` stops at an instruction, the census starts again from the concrete
state after that instruction (`restartState`: the stack and memory as literals, the storage as it
is then), so one stop does not hide the rest of the frame. A stretch that lifts to the frame's
end is run as a tree (`Tree.run`, a child's run inside its `call` node by Jaune) in the run's
environment (`Env.ofRuns`) from the state it started at and compared with Jaune's run of the frame
from the same state (outcome, output, gas left); the census also checks that every guard of the
tree holds in that environment (`Tree.holds`). A frame that lifts whole and whose children that
run code lift whole is run once more with its children's trees in place of their runs
(`Tree.runWith`, `calleeSub`: the statement `compose` makes) and compared with Jaune's run.

It prints per transaction the gas its instructions spent, the part spent in lifted stretches and
the part in frames that lift whole; the totals by count and by gas (transactions whose every frame
lifts whole, those whose frames also compose with their children's trees, plain value transfers,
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

/-- A stretch is lifted this many instructions at a time (the lifter recurses once per
instruction); the next chunk continues from the symbolic state where the last ran out of fuel. -/
def chunk : Nat := 4096

def whyName : Stuck.Why → String
  | .fuel => "fuel"
  | .outside => "outside the lifter"
  | .literal p => s!"operand {p} not a literal"
  | .stack => "stack"
  | .fork f => s!"needs {repr f}"
  | .jumpdest _ => "jump target"
  | .size => "memory size not a literal"

/-- The histogram key of a stop: the instruction and the reason. -/
def stopKey (s : Stuck) : String :=
  s!"{(s.op.map opName).getD "undecodable"}: {whyName s.why}"

def stopText (s : Stuck) : String :=
  s!"pc {s.pc} {(s.op.map opName).getD "undecodable"} ({repr s.why})"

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

/-! ## Lifting a frame in stretches -/

/-- The symbolic state of a concrete running frame: its stack and memory words as literals, the
recipient's storage as it is then (`Store.init`, read through the environment). The memory is
one literal byte string. -/
def restartState (r : Frame.Running) : SymState :=
  let m := r.state.machine.memory
  let bytes := (List.range m.size).map fun i => m.data.getD i 0
  let words : Mem := if m.size = 0 then .zero else .write .zero (.lit 0) 0 (.lit bytes .nil)
  { pc := r.pc, stack := r.state.machine.stack.map (Sym.Expr.lit ·.toNat), mem := words,
    msize := .lit m.size, store := .init, obs := 0 }

/-- The environment of a stretch that starts at instruction `start`: the frame's call, the
recipient's storage then, and the run's words and return data numbered from `start`. -/
def stretchEnv (fr : FrameRec) (start : Nat) (r : Frame.Running) : Env :=
  Env.ofRuns fr.ctx (fun k => (r.state.world.state.get fr.ctx.recipient).storage.get k) fr.runs start

/-- A frame's outcome as `Res`, compared by kind, output and gas left. -/
def resKey : Res → String
  | .finished out s => s!"finished {out.length} {(Bytes.keccak out).toNat} gas {s.machine.gasLeft}"
  | .reverted out s => s!"reverted {out.length} {(Bytes.keccak out).toNat} gas {s.machine.gasLeft}"
  | .halted .. => "halted"
  | .fault => "fault"
  | .off => "off"

/-- Jaune's run of the frame from its running state before instruction `start`. -/
def realFrom (fr : FrameRec) (s0 : Frame.Running) : Res :=
  Res.of (FastRun.runFrame (m := Id) (fun _ => pure ()) fr.message s0 ⟨"", 0, 1⟩ 1).value

/-- What lifting one stretch gave. -/
inductive Stretch where
  /-- Instructions `[start, end)` lift to the frame's end as `t`, which runs in the stretch's
  environment from the stretch's state as Jaune does (`agrees`) and whose guards all hold there
  (`holds`). -/
  | toEnd (start : Nat) (t : Tree) (agrees holds : Bool)
  /-- Instructions `[start, j)` lift and instruction `j` stops the lifter; `st.pre` is the tree of
  the instructions before it. -/
  | stop (start j : Nat) (st : Stuck)

/-- Lift from `σ` along the stretch's run in chunks of `chunk` instructions, each continuing from
the symbolic state where the last ran out of fuel; at most `limit` chunks. -/
def liftChunks (cfg : Cfg) (c : Code) (ev : Steps) (σ : SymState) (limit : Nat) :
    Except Stuck Tree := Id.run do
  let mut σ := σ
  let mut pres : Array (Tree → Tree) := #[]
  for _ in [0:limit] do
    match trace cfg c.getOp c.jumpOk ev chunk σ with
    | .ok t => return .ok (pres.foldr (fun p acc => p acc) t)
    | .error st =>
      if st.why == .fuel then
        pres := pres.push st.pre
        σ := st.state
      else
        return .error { st with pre := fun k => pres.foldr (fun p acc => p acc) (st.pre k) }
  return .error (σ.stuck (c.getOp σ.pc) .fuel)

/-- The frame's stretches: lift from the frame's first instruction along its execution; where the
lifter stops at instruction `j`, start again from the concrete state after `j`. In `trace` the
stop's observation index is the number of instructions lifted before it. -/
def stretches (cfg : Cfg) (c : Code) (fr : FrameRec) : IO (Array Stretch) := do
  let n := fr.runs.size
  let verbose := (← IO.getEnv "EVM_CENSUS_VERBOSE").isSome
  let mut out : Array Stretch := #[]
  let mut start := 0
  for _ in [0:n + 1] do
    let some s0 := fr.runs[start]? | break
    let σ := if start == 0 then SymState.entry else restartState s0
    let env := stretchEnv fr start s0
    let t0 ← IO.monoMsNow
    if verbose then IO.eprint s!"frame {fr.frame} at {start} of {n}: "
    match liftChunks cfg c (Steps.ofRuns fr.runs start) σ ((n - start) / chunk + 2) with
    | .ok t =>
      let mine := t.run env (strip s0.state)
      let agrees := resKey mine == resKey (realFrom fr s0)
      out := out.push (.toEnd start t agrees (t.holds env))
      if verbose then IO.eprintln s!"lifts to the end, {(← IO.monoMsNow) - t0} ms"
      break
    | .error st =>
      let j := start + st.state.obs
      out := out.push (.stop start j st)
      if verbose then IO.eprintln s!"stops at {j} {stopText st}, {(← IO.monoMsNow) - t0} ms"
      start := j + 1
  return out

/-! ## Path templates -/

/-- A hash of a copy's source. -/
def srcKey : Sym.Src → UInt64
  | .cd => 1
  | .code => 2
  | .rd j => mixHash 3 (hash j)
  | .out j => mixHash 4 (hash j)
  | .mem => 5

mutual
/-- A hash of an expression; with `erase`, every literal hashes alike. -/
def exprKey (erase : Bool) : Sym.Expr → UInt64
  | .lit n => if erase then 11 else mixHash 11 (hash n)
  | .arg b o => if b == .lit 0 then mixHash 12 (hash o) else mixHash (mixHash 22 (exprKey erase b)) (hash o)
  | .env e => mixHash 13 (hash e.ctorIdx)
  | .obs i => mixHash 14 (hash i)
  | .op1 o a => mixHash (mixHash 15 (hash o.ctorIdx)) (exprKey erase a)
  | .op2 o a b => mixHash (mixHash (mixHash 16 (hash o.ctorIdx)) (exprKey erase a)) (exprKey erase b)
  | .op3 o a b c =>
    mixHash (mixHash (mixHash (mixHash 17 (hash o.ctorIdx)) (exprKey erase a)) (exprKey erase b))
      (exprKey erase c)
  | .keccak ws => mixHash 18 (dataKey erase ws)
  | .load h k => mixHash (mixHash 19 (storeKey erase h)) (exprKey erase k)
  | .word d => mixHash 20 (dataKey erase d)
  | .rdsize j => mixHash 21 (hash j)
  | .keccakR h x l => mixHash (mixHash (mixHash 23 (memKey erase h)) (exprKey erase x)) (exprKey erase l)
/-- A hash of a byte string; with `erase`, literal bytes hash by their number. -/
def dataKey (erase : Bool) : Sym.Data → UInt64
  | .nil => 31
  | .cons w ws => mixHash (mixHash 32 (exprKey erase w)) (dataKey erase ws)
  | .part e s l ws => mixHash (mixHash (mixHash 33 (exprKey erase e)) (hash (s, l))) (dataKey erase ws)
  | .cd b o l ws =>
    mixHash (mixHash (if b == .lit 0 then 34 else mixHash 38 (exprKey erase b)) (hash (o, l))) (dataKey erase ws)
  | .lit bs ws => mixHash (mixHash 35 (if erase then hash bs.length else hash bs)) (dataKey erase ws)
  | .rd j o l ws => mixHash (mixHash 36 (hash (j, o, l))) (dataKey erase ws)
  | .zeros l ws => mixHash (mixHash 37 (hash l)) (dataKey erase ws)
  | .mem h c o l ws =>
    mixHash (mixHash (mixHash 39 (memKey erase h)) (mixHash (exprKey erase c) (hash (o, l)))) (dataKey erase ws)
/-- A hash of a store. -/
def storeKey (erase : Bool) : Sym.Store → UInt64
  | .init => 41
  | .write h k v => mixHash (mixHash (mixHash 42 (storeKey erase h)) (exprKey erase k)) (exprKey erase v)
/-- A hash of a memory. -/
def memKey (erase : Bool) : Sym.Mem → UInt64
  | .zero => 71
  | .entry b => mixHash 72 (hash b)
  | .write h c o d =>
    mixHash (mixHash (mixHash 73 (memKey erase h)) (mixHash (exprKey erase c) (hash o))) (dataKey erase d)
  | .copy h c src o l =>
    mixHash (mixHash (mixHash (mixHash (mixHash 74 (memKey erase h)) (exprKey erase c)) (srcKey src))
      (exprKey erase o)) (exprKey erase l)
end

/-- A hash of a memory size; with `erase`, a literal size hashes alike. -/
def sizeKey (erase : Bool) : Size → UInt64
  | .lit n => if erase then 81 else mixHash 81 (hash n)
  | .entry b => mixHash 82 (hash b)
  | .after s x l => mixHash (mixHash (mixHash 83 (sizeKey erase s)) (exprKey erase x)) (hash l)
  | .afterR s x l => mixHash (mixHash (mixHash 84 (sizeKey erase s)) (exprKey erase x)) (exprKey erase l)

/-! The hashes above walk an expression as the tree it denotes. The lifter's expressions are graphs
that share subterms (a `DUP` copies a pointer), and those of a Uniswap `mulDiv` block are
exponential as trees: one basic block of gas-08 with 148 distinct nodes took 13 s to key.
`treeKey` runs `treeKeyImpl`: the same hashes, each node's remembered by its address (one table
per type, since nodes without fields of two types can share a boxed scalar), so a shared node is
hashed once. Memories and sizes are memoised too: a frame's memory is one chain of writes that every
later read, range and call of the block names, so hashing it afresh at each was quadratic in the
writes and, through their unmemoised expressions, exponential in shared subterms (mainnet block
26664657 spent over twenty minutes in `memKey`). -/

structure KeyMemo where
  expr : Std.HashMap USize UInt64 := {}
  data : Std.HashMap USize UInt64 := {}
  store : Std.HashMap USize UInt64 := {}
  mem : Std.HashMap USize UInt64 := {}
  size : Std.HashMap USize UInt64 := {}

mutual
unsafe def exprKeyM (erase : Bool) (e : Sym.Expr) : StateM KeyMemo UInt64 := do
  let p := ptrAddrUnsafe e
  if let some h := (← get).expr[p]? then return h
  let h ← match e with
    | .lit n => pure (if erase then 11 else mixHash 11 (hash n))
    | .arg b o =>
      if b == .lit 0 then pure (mixHash 12 (hash o)) else do
        let kb ← exprKeyM erase b
        pure (mixHash (mixHash 22 kb) (hash o))
    | .env e => pure (mixHash 13 (hash e.ctorIdx))
    | .obs i => pure (mixHash 14 (hash i))
    | .op1 o a => do
      let ka ← exprKeyM erase a
      pure (mixHash (mixHash 15 (hash o.ctorIdx)) ka)
    | .op2 o a b => do
      let ka ← exprKeyM erase a
      let kb ← exprKeyM erase b
      pure (mixHash (mixHash (mixHash 16 (hash o.ctorIdx)) ka) kb)
    | .op3 o a b c => do
      let ka ← exprKeyM erase a
      let kb ← exprKeyM erase b
      let kc ← exprKeyM erase c
      pure (mixHash (mixHash (mixHash (mixHash 17 (hash o.ctorIdx)) ka) kb) kc)
    | .keccak ws => do
      let kd ← dataKeyM erase ws
      pure (mixHash 18 kd)
    | .load h k => do
      let kh ← storeKeyM erase h
      let kk ← exprKeyM erase k
      pure (mixHash (mixHash 19 kh) kk)
    | .word d => do
      let kd ← dataKeyM erase d
      pure (mixHash 20 kd)
    | .rdsize j => pure (mixHash 21 (hash j))
    | .keccakR h x l => do
      let kx ← exprKeyM erase x
      let kl ← exprKeyM erase l
      pure (mixHash (mixHash (mixHash 23 (← memKeyM erase h)) kx) kl)
  modify fun m => { m with expr := m.expr.insert p h }
  return h
unsafe def dataKeyM (erase : Bool) (d : Sym.Data) : StateM KeyMemo UInt64 := do
  let p := ptrAddrUnsafe d
  if let some h := (← get).data[p]? then return h
  let h ← match d with
    | .nil => pure 31
    | .cons w ws => do
      let kw ← exprKeyM erase w
      let ks ← dataKeyM erase ws
      pure (mixHash (mixHash 32 kw) ks)
    | .part e s l ws => do
      let ke ← exprKeyM erase e
      let ks ← dataKeyM erase ws
      pure (mixHash (mixHash (mixHash 33 ke) (hash (s, l))) ks)
    | .cd b o l ws => do
      let kb ← if b == .lit 0 then pure 34 else do
        let k ← exprKeyM erase b
        pure (mixHash 38 k)
      let ks ← dataKeyM erase ws
      pure (mixHash (mixHash kb (hash (o, l))) ks)
    | .lit bs ws => do
      let ks ← dataKeyM erase ws
      pure (mixHash (mixHash 35 (if erase then hash bs.length else hash bs)) ks)
    | .rd j o l ws => do
      let ks ← dataKeyM erase ws
      pure (mixHash (mixHash 36 (hash (j, o, l))) ks)
    | .zeros l ws => do
      let ks ← dataKeyM erase ws
      pure (mixHash (mixHash 37 (hash l)) ks)
    | .mem h c o l ws => do
      let kc ← exprKeyM erase c
      let ks ← dataKeyM erase ws
      pure (mixHash (mixHash (mixHash 39 (← memKeyM erase h)) (mixHash kc (hash (o, l)))) ks)
  modify fun m => { m with data := m.data.insert p h }
  return h
unsafe def storeKeyM (erase : Bool) (s : Sym.Store) : StateM KeyMemo UInt64 := do
  let p := ptrAddrUnsafe s
  if let some h := (← get).store[p]? then return h
  let h ← match s with
    | .init => pure 41
    | .write h k v => do
      let kh ← storeKeyM erase h
      let kk ← exprKeyM erase k
      let kv ← exprKeyM erase v
      pure (mixHash (mixHash (mixHash 42 kh) kk) kv)
  modify fun m => { m with store := m.store.insert p h }
  return h
unsafe def memKeyM (erase : Bool) (m : Sym.Mem) : StateM KeyMemo UInt64 := do
  let p := ptrAddrUnsafe m
  if let some h := (← get).mem[p]? then return h
  let h ← match m with
    | .zero => pure 71
    | .entry b => pure (mixHash 72 (hash b))
    | .write h c o d => do
      let kh ← memKeyM erase h
      let kc ← exprKeyM erase c
      let kd ← dataKeyM erase d
      pure (mixHash (mixHash (mixHash 73 kh) (mixHash kc (hash o))) kd)
    | .copy h c src o l => do
      let kh ← memKeyM erase h
      let kc ← exprKeyM erase c
      let ko ← exprKeyM erase o
      let kl ← exprKeyM erase l
      pure (mixHash (mixHash (mixHash (mixHash (mixHash 74 kh) kc) (srcKey src)) ko) kl)
  modify fun t => { t with mem := t.mem.insert p h }
  return h
unsafe def sizeKeyM (erase : Bool) (s : Size) : StateM KeyMemo UInt64 := do
  let p := ptrAddrUnsafe s
  if let some h := (← get).size[p]? then return h
  let h ← match s with
    | .lit n => pure (if erase then 81 else mixHash 81 (hash n))
    | .entry b => pure (mixHash 82 (hash b))
    | .after s x l => do
      let ks ← sizeKeyM erase s
      let kx ← exprKeyM erase x
      pure (mixHash (mixHash (mixHash 83 ks) kx) (hash l))
    | .afterR s x l => do
      let ks ← sizeKeyM erase s
      let kx ← exprKeyM erase x
      let kl ← exprKeyM erase l
      pure (mixHash (mixHash (mixHash 84 ks) kx) kl)
  modify fun t => { t with size := t.size.insert p h }
  return h
end

unsafe def exprsKeyM (erase : Bool) (acc : UInt64) (es : List Sym.Expr) : StateM KeyMemo UInt64 :=
  es.foldlM (fun a e => do let k ← exprKeyM erase e; pure (mixHash a k)) acc

unsafe def treeKeyM (erase : Bool) (acc : UInt64) : Tree → StateM KeyMemo UInt64
  | .charge n k => treeKeyM erase (mixHash (mixHash acc 51) (if erase then 0 else hash n)) k
  | .grow n sz rs k => do
    let a ← rs.foldlM (fun a r => do let k ← exprKeyM erase r.1; pure (mixHash (mixHash a k) (hash r.2)))
      (mixHash (mixHash (mixHash acc 65) (if erase then 0 else hash n)) (← sizeKeyM erase sz))
    treeKeyM erase a k
  | .sload key k => do
    let kk ← exprKeyM erase key
    treeKeyM erase (mixHash (mixHash acc 52) kk) k
  | .sstore key v k => do
    let kk ← exprKeyM erase key
    let kv ← exprKeyM erase v
    treeKeyM erase (mixHash (mixHash (mixHash acc 53) kk) kv) k
  | .log ts d k => do
    let kd ← dataKeyM erase d
    let a ← exprsKeyM erase (mixHash (mixHash acc 54) kd) ts
    treeKeyM erase a k
  | .branch c nz z => do
    let kc ← exprKeyM erase c
    let a ← treeKeyM erase (mixHash (mixHash acc 55) kc) nz
    treeKeyM erase a z
  | .guard c d k => do
    let kc ← exprKeyM erase c
    treeKeyM erase (mixHash (mixHash (mixHash acc 56) kc) (hash d)) k
  | .eff op args out k => do
    let a ← exprsKeyM erase (mixHash (mixHash (mixHash acc 57) (hash (opName (.next (.plain op))))) (hash out)) args
    treeKeyM erase a k
  | .extcopy args msize j k => do
    let a ← exprsKeyM erase (mixHash (mixHash (mixHash acc 63) (hash j)) (← sizeKeyM erase msize)) args
    treeKeyM erase a k
  | .call op args msize input i n k => do
    let ki ← dataKeyM erase input
    let a ← exprsKeyM erase (mixHash (mixHash (mixHash (mixHash acc 58) (hash (opName (.next (.message op)))))
        ki) (mixHash (hash (if erase then (i, 0) else (i, n))) (← sizeKeyM erase msize))) args
    treeKeyM erase a k
  | .ret d l => do
    let kd ← dataKeyM erase d
    pure (mixHash (mixHash (mixHash acc 59) kd) (hash l))
  | .revert d l => do
    let kd ← dataKeyM erase d
    pure (mixHash (mixHash (mixHash acc 60) kd) (hash l))
  | .stop => pure (mixHash acc 61)
  | .selfdestruct x msize => do
    let kx ← exprKeyM erase x
    pure (mixHash (mixHash (mixHash acc 64) kx) (← sizeKeyM erase msize))
  | .invalid => pure (mixHash acc 62)
  | .growR n w b len sz rs k => do
    let kl ← exprKeyM erase len
    let a ← rs.foldlM (fun a r => do
        let k1 ← exprKeyM erase r.1
        let k2 ← exprKeyM erase r.2
        pure (mixHash (mixHash a k1) k2))
      (mixHash (mixHash (mixHash (mixHash acc 91) (if erase then 0 else hash (n, w, b))) (← sizeKeyM erase sz)) kl)
    treeKeyM erase a k
  | .logR ts h x l k => do
    let kx ← exprKeyM erase x
    let kl ← exprKeyM erase l
    let a ← exprsKeyM erase (mixHash (mixHash (mixHash (mixHash acc 92) (← memKeyM erase h)) kx) kl) ts
    treeKeyM erase a k
  | .callR op args msize h i k => do
    let a ← exprsKeyM erase (mixHash (mixHash (mixHash (mixHash acc 93) (hash (opName (.next (.message op)))))
        (← memKeyM erase h)) (mixHash (hash i) (← sizeKeyM erase msize))) args
    treeKeyM erase a k
  | .retR h x l => do
    let kx ← exprKeyM erase x
    let kl ← exprKeyM erase l
    pure (mixHash (mixHash (mixHash (mixHash acc 94) (← memKeyM erase h)) kx) kl)
  | .revertR h x l => do
    let kx ← exprKeyM erase x
    let kl ← exprKeyM erase l
    pure (mixHash (mixHash (mixHash (mixHash acc 95) (← memKeyM erase h)) kx) kl)

unsafe def treeKeyImpl (erase : Bool) (acc : UInt64) (t : Tree) : UInt64 :=
  (treeKeyM erase acc t).run' {}

/-- A hash of a tree, from `acc`. With `erase` (the tree's shape), every literal and every gas
charge hashes alike: the words a trace guards to literals (offsets, lengths, jump targets,
exponent sizes) and what they cost are data, while the nodes, the branch conditions and their
sides, the expressions' operations and the byte strings' layout are kept. -/
@[implemented_by treeKeyImpl]
def treeKey (erase : Bool) (acc : UInt64) : Tree → UInt64
  | .charge n k => treeKey erase (mixHash (mixHash acc 51) (if erase then 0 else hash n)) k
  | .grow n sz rs k =>
    treeKey erase (rs.foldl (fun a r => mixHash (mixHash a (exprKey erase r.1)) (hash r.2))
      (mixHash (mixHash (mixHash acc 65) (if erase then 0 else hash n)) (sizeKey erase sz))) k
  | .sload key k => treeKey erase (mixHash (mixHash acc 52) (exprKey erase key)) k
  | .sstore key v k =>
    treeKey erase (mixHash (mixHash (mixHash acc 53) (exprKey erase key)) (exprKey erase v)) k
  | .log ts d k =>
    treeKey erase (ts.foldl (fun a t => mixHash a (exprKey erase t)) (mixHash (mixHash acc 54) (dataKey erase d))) k
  | .branch c nz z => treeKey erase (treeKey erase (mixHash (mixHash acc 55) (exprKey erase c)) nz) z
  | .guard c d k => treeKey erase (mixHash (mixHash (mixHash acc 56) (exprKey erase c)) (hash d)) k
  | .eff op args out k =>
    treeKey erase (args.foldl (fun a e => mixHash a (exprKey erase e))
      (mixHash (mixHash (mixHash acc 57) (hash (opName (.next (.plain op))))) (hash out))) k
  | .extcopy args msize j k =>
    treeKey erase (args.foldl (fun a e => mixHash a (exprKey erase e))
      (mixHash (mixHash (mixHash acc 63) (hash j)) (sizeKey erase msize))) k
  | .call op args msize input i n k =>
    treeKey erase (args.foldl (fun a e => mixHash a (exprKey erase e))
      (mixHash (mixHash (mixHash (mixHash acc 58) (hash (opName (.next (.message op)))))
        (dataKey erase input)) (mixHash (hash (if erase then (i, 0) else (i, n))) (sizeKey erase msize)))) k
  | .ret d l => mixHash (mixHash (mixHash acc 59) (dataKey erase d)) (hash l)
  | .revert d l => mixHash (mixHash (mixHash acc 60) (dataKey erase d)) (hash l)
  | .stop => mixHash acc 61
  | .selfdestruct x msize => mixHash (mixHash (mixHash acc 64) (exprKey erase x)) (sizeKey erase msize)
  | .invalid => mixHash acc 62
  | .growR n w b len sz rs k =>
    treeKey erase (rs.foldl (fun a r => mixHash (mixHash a (exprKey erase r.1)) (exprKey erase r.2))
      (mixHash (mixHash (mixHash (mixHash acc 91) (if erase then 0 else hash (n, w, b))) (sizeKey erase sz))
        (exprKey erase len))) k
  | .logR ts h x l k =>
    treeKey erase (ts.foldl (fun a t => mixHash a (exprKey erase t))
      (mixHash (mixHash (mixHash (mixHash acc 92) (memKey erase h)) (exprKey erase x)) (exprKey erase l))) k
  | .callR op args msize h i k =>
    treeKey erase (args.foldl (fun a e => mixHash a (exprKey erase e))
      (mixHash (mixHash (mixHash (mixHash acc 93) (hash (opName (.next (.message op))))) (memKey erase h))
        (mixHash (hash i) (sizeKey erase msize)))) k
  | .retR h x l => mixHash (mixHash (mixHash (mixHash acc 94) (memKey erase h)) (exprKey erase x)) (exprKey erase l)
  | .revertR h x l =>
    mixHash (mixHash (mixHash (mixHash acc 95) (memKey erase h)) (exprKey erase x)) (exprKey erase l)

/-- A frame that lifts whole, for the templates: its code's hash, its selector, its tree's hash
and its shape's hash, and the gas its instructions spent. -/
structure Whole where
  code : Nat
  selector : Nat
  exact : UInt64
  shape : UInt64
  gas : Nat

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
  /-- Stretches lifted to the frame's end; of them, those whose run equals Jaune's, and those
  whose guards all hold in the run's environment. -/
  ends : Nat := 0
  agreeing : Nat := 0
  holding : Nat := 0
  /-- Frames lifting whole whose children that run code lift whole, run with their children's
  trees (`Tree.runWith`); of them, those whose run equals Jaune's. -/
  composed : Nat := 0
  composedAgree : Nat := 0
  /-- Each stop: frame, class, place, gas of the stopped instruction. -/
  stops : Array (Nat × String × String × Nat) := #[]

structure Totals where
  codes : Std.HashMap Nat CodeRow := {}
  precompiles : Std.HashMap Nat (Nat × Nat) := {}
  creates : Std.HashMap String Nat := {}
  stops : Std.HashMap String StopRow := {}
  sizes : Std.HashMap (Address × Nat) (Array Nat) := {}
  tables : Std.HashMap Nat Code := {}
  txs : Array TxCensus := #[]
  wholes : Array Whole := #[]

/-- Lift every frame of one transaction and add it to the totals. -/
def censusTx (cfg : Cfg) (receipts : Array RecReceipt) (tot : Totals) (t : TxRun) (acc : Acc) :
    IO (Totals × TxCensus) := do
  let cum := (receipts[t.index]?.map (·.cumulativeGasUsed)).getD 0
  let prev := if t.index = 0 then 0 else (receipts[t.index - 1]?.map (·.cumulativeGasUsed)).getD 0
  let mut tc : TxCensus := { index := t.index, gas := cum - prev }
  let mut tot := tot
  -- The trees of the frames that lift whole from their entry, with their environments.
  let mut wholes : Std.HashMap Nat (Tree × Env) := {}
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
    -- `CODECOPY` copies the frame's own code: the lifter reads its bytes from the code's table.
    let parts ← stretches { cfg with code := some c } c fr
    let mut lifted := 0
    for p in parts do
      match p with
      | .toEnd s _ ok holds =>
        lifted := lifted + (gas.extract s gas.size).foldl (· + ·) 0
        tc := { tc with ends := tc.ends + 1, agreeing := tc.agreeing + (if ok then 1 else 0),
                        holding := tc.holding + (if holds then 1 else 0) }
      | .stop s j st =>
        lifted := lifted + (gas.extract s j).foldl (· + ·) 0
        tc := { tc with stops := tc.stops.push (fr.frame, stopKey st, stopText st, gas.getD j 0) }
    if let some (Stretch.toEnd 0 t _ _) := parts[0]? then
      tc := { tc with wholeFrames := tc.wholeFrames + 1, wholeGas := tc.wholeGas + frameGas }
      if let some s0 := fr.runs[0]? then
        wholes := wholes.insert fr.frame (t, stretchEnv fr 0 s0)
      let sel := if fr.ctx.calldata.length ≥ 4 then Bytes.toNat (fr.ctx.calldata.take 4) else 0
      let w : Whole := ⟨h, sel, treeKey false 7 t, treeKey true 7 t, frameGas⟩
      tot := { tot with wholes := tot.wholes.push w }
    tc := { tc with execGas := tc.execGas + frameGas, liftedGas := tc.liftedGas + lifted }
    let sel := if fr.ctx.calldata.length ≥ 4 then Bytes.toNat (fr.ctx.calldata.take 4) else 0
    let row := (tot.codes[h]?).getD { address := fr.codeAddress, initcode := fr.message.kind == .create }
    let row : CodeRow := { row with
      gas := row.gas + frameGas
      lifted := row.lifted + lifted
      frames := row.frames + 1
      selectors := row.selectors.insert sel (row.selectors.getD sel 0 + 1) }
    tot := { tot with codes := tot.codes.insert h row }
  -- Each frame that lifts whole and whose children that run code lift whole, run with its
  -- children's trees in place of their runs (`compose`), against Jaune's run of the frame.
  for fr in acc.frames do
    let some (t, env) := wholes[fr.frame]? | continue
    let kids := acc.frames.filter fun k =>
      (k.parent.map (·.1)) == some fr.frame && k.ranCode && k.ctx.code.size != 0
    if kids.isEmpty || !(kids.all fun k => wholes.contains k.frame) then continue
    let some s0 := fr.runs[0]? | continue
    let callee : Callees := fun child cr =>
      (kids.find? fun k => k.message.gas == child.message.gas &&
          k.ctx.calldata == child.message.context.calldata &&
          k.ctx.recipient == child.message.context.recipient).bind fun k =>
        (wholes[k.frame]?).map fun (kt, kenv) => kt.run (entryEnv cr kenv.obs kenv.rd) (strip cr.state)
    let ok := resKey (t.runWith (fun _ => calleeSub callee) env (strip s0.state)) == resKey (realFrom fr s0)
    tc := { tc with composed := tc.composed + 1, composedAgree := tc.composedAgree + (if ok then 1 else 0) }
  let top := acc.frames[0]?
  let kind :=
    if tc.codeFrames == 0 then
      match top with
      | some fr => if fr.ctx.calldata.isEmpty then "value transfer" else "no code run"
      | none => "no frame"
    else if tc.stops.isEmpty then "lifts" else "stops"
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
      let cfg : Cfg := { features := feats, selector := some sel, cdsize := size, code := some c }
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
      lifted {tc.liftedGas} ({pct tc.liftedGas tc.execGas}), in frames lifting whole {tc.wholeGas} \
      ({pct tc.wholeGas tc.execGas}); code frames {tc.codeFrames}, lifting whole {tc.wholeFrames}, \
      composed {tc.composedAgree}/{tc.composed}; {tc.stops.size} stops{first.getD ""}"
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
  let holding := sumBy txs (·.holding)
  let composed := sumBy txs (·.composed)
  let composedAgree := sumBy txs (·.composedAgree)
  let composes (tc : TxCensus) := tc.kind == "lifts" && tc.composedAgree == tc.composed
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
    stretches lifted to the frame's end: {ends}, of which {agreeing} run as a tree from the \
    stretch's state equal Jaune's run (outcome, output, gas left) and {holding} have every guard \
    holding in the run's environment"
  IO.println s!"frames lifting whole with children that lift whole, run with the children's \
    trees in place of their runs (compose): {composed}, of which {composedAgree} equal Jaune's run; \
    transactions whose every frame lifts whole and composes: {(txs.filter composes).size}, \
    {sumBy (txs.filter composes) (·.gas)} gas ({pct (sumBy (txs.filter composes) (·.gas)) blockGas} \
    of the block's gas)"
  -- Per transaction: the share of its instructions' gas in frames that lift whole.
  let buckets : List (String × (TxCensus → Bool)) :=
    [("100%", fun tc => tc.execGas > 0 && tc.wholeGas == tc.execGas),
     ("90-99%", fun tc => tc.execGas > 0 && tc.wholeGas < tc.execGas && tc.wholeGas * 10 ≥ tc.execGas * 9),
     ("50-89%", fun tc => tc.wholeGas * 10 < tc.execGas * 9 && tc.wholeGas * 2 ≥ tc.execGas),
     ("1-49%", fun tc => tc.wholeGas * 2 < tc.execGas && tc.wholeGas > 0),
     ("0%", fun tc => tc.execGas > 0 && tc.wholeGas == 0)]
  IO.println "transactions that run code, by the share of their instructions' gas in frames that \
    lift whole: share | transactions | their gas"
  for (name, f) in buckets do
    let xs := txs.filter f
    IO.println s!"  {name}\t{xs.size}\t{sumBy xs (·.gas)}"
  -- Stops.
  let rows := tot.stops.toArray.qsort fun a b => a.2.gas > b.2.gas || (a.2.gas == b.2.gas && a.1 < b.1)
  IO.println "\n== where lifting stops, by the gas of the instructions it stops \
    (gas | frames | transactions | first stop of a transaction | gas of those transactions) =="
  for (k, v) in rows do
    IO.println s!"{v.gas}\t{v.frames}\t{v.txs}\t{v.first}\t{v.firstGas}\t{k}"
  -- Code.
  let codes := tot.codes.toArray.qsort fun a b => a.2.gas > b.2.gas
  IO.println s!"\n== code by the gas its frames spent ({codes.size} codes): gas | lifted gas | \
    lifted | frames | code hash | address | name | top selectors =="
  for (h, row) in codes.extract 0 40 do
    let sels := (row.selectors.toArray.qsort fun a b => a.2 > b.2).extract 0 3
    let selText := sels.toList.map fun (s, c) => s!"{hexOf s 8}×{c}"
    IO.println s!"{row.gas}\t{row.lifted}\t{pct row.lifted row.gas}\t{row.frames}\t\
      {(hexOf h 64).take 14}\t{addrHex row.address}\t\
      {(names[h]?).getD (if row.initcode then "(initcode)" else "-")}\t{selText}"
  let liftedAll := sumBy codes (·.2.lifted)
  IO.println s!"all {codes.size} codes: {liftedAll} of {sumBy codes (·.2.gas)} gas lifted"
  -- Path templates.
  let ws := tot.wholes
  let wgas := sumBy ws (·.gas)
  IO.println s!"\n== path templates: the {ws.size} frames that lift whole ({wgas} gas), keyed by \
    (code hash, selector, tree) =="
  let group (f : Whole → UInt64) : Array ((Nat × Nat × UInt64) × Nat × Nat) :=
    let m : Std.HashMap (Nat × Nat × UInt64) (Nat × Nat) := ws.foldl (fun m w =>
      let k := (w.code, w.selector, f w)
      let (c, g) := m.getD k (0, 0)
      m.insert k (c + 1, g + w.gas)) {}
    m.toArray.qsort fun a b => a.2.2 > b.2.2
  for (name, f) in [("trees", fun (w : Whole) => w.exact), ("shapes (literal words and charges erased)",
      fun (w : Whole) => w.shape)] do
    let gs := group f
    let reused := gs.filter (·.2.1 ≥ 2)
    let mut need : List Nat := []
    for q in [50, 90, 99, 100] do
      let mut acc := 0
      let mut k := 0
      for (_, _, g) in gs do
        if acc * 100 ≥ wgas * q then break
        acc := acc + g
        k := k + 1
      need := need ++ [k]
    IO.println s!"{name}: {gs.size} distinct; {reused.size} seen in two or more frames, covering \
      {sumBy reused (·.2.2)} gas ({pct (sumBy reused (·.2.2)) wgas}) in {sumBy reused (·.2.1)} frames; \
      the largest by gas cover 50%, 90%, 99% and 100% of the gas with {need} of them"
  IO.println "the largest shapes by gas: gas | frames | address | name | selector"
  for ((h, sel, _), c, g) in (group (·.shape)).extract 0 20 do
    let row := tot.codes[h]?
    IO.println s!"{g}\t{c}\t{(row.map (addrHex ·.address)).getD "?"}\t\
      {(names[h]?).getD "-"}\t{hexOf sel 8}"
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
