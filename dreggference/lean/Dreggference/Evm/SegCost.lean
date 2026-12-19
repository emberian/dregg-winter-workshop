-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegRanges
import Dreggference.Evm.LowerCost
import Dreggference.Evm.SegKey
import Dsig.Cost.Circuit
import PanZk.Keccak.KeccakCall
import Dreggference.Evm.PathKey

/-!
# Segment templates: what a cut costs, measured on recorded blocks

A segment template is a piece of a contract's code lifted once, as a function of the code alone,
from a symbolic entry. Executions are then chains of segment instances, and what a whole-path
template kept internal crosses every cut: stack words and memory. This module walks every
code-running frame of a recorded block instruction by instruction (`Census.Acc`, Jaune's replay)
and, for each cut rule, measures each segment execution's hand-off.

**Cut rules.**
* `bb` (rule A), basic blocks as executed: a segment starts at the frame's first instruction, at
  every `JUMPDEST` and after every `JUMP` or `JUMPI` (the rule of `evm-block-cost --code`). Its key
  is (code hash, start pc): a basic block's instructions are fixed by its start.
* `loop` (rule B), loop bodies: a segment runs until the next instruction's pc already occurs in
  this segment (only a jump can return to a pc, so every later segment starts at a `JUMPDEST`
  that is a loop head or a revisited internal function), or the frame ends. Its key is
  (code hash, start pc, the segment's pc sequence), i.e. the start and the directions of every
  branch and the target of every jump inside.
* `loop+call` (rule B'): rule B, and a segment also ends after every `CALL`, `CALLCODE`,
  `DELEGATECALL`, `STATICCALL`, `CREATE` and `CREATE2`.
* `frame`: one segment per frame, keyed as rule B (`evm-plan-census` asks for it; `rules` does not
  list it).

**Stack hand-off.** Each segment execution runs an abstract stack whose entries are `inp j` (the
word at depth `j` of the stack the segment started with), `const` (a word the segment computed
from its code alone: a push, `PC`, `CODESIZE`, arithmetic on constants) or `data` (any other word
the segment made). `DUP`, `SWAP` and `POP` move entries and do not read them.
* in ports: the distinct entry depths whose word an instruction other than a move reads (an
  operand of an operation, an offset, a jump target). Words a segment only moves are routed by the
  linker: the permutation is a function of the code, so they are not ports.
* out ports: the `data` and `const` entries left on the stack at the cut.
* window: the naive hand-off, the entry words the segment consumed (low-water mark below its
  entry) and the words it leaves above that mark.
* links: the distinct earlier segment executions that produced the words of the in ports (a
  frame-wide producer map follows moved words to the segment that made them).

**Memory hand-off.** Byte ranges each instruction reads and writes, from the concrete operands:
`MLOAD`, `MSTORE`, `MSTORE8`, `KECCAK256`, `CALLDATACOPY`, `CODECOPY`, `RETURNDATACOPY`,
`EXTCODECOPY`, `MCOPY`, `LOG*`, `RETURN`, `REVERT`, the calls' input and output (the output
length as returned), the creations' init code. Table reads are the bytes read that this segment
has not written before; writes are every byte written. Words are the 32-byte aligned words those
bytes touch. An access whose offset is not a `const` entry is counted (its address is data: a
template without a table could not fix it).

**Form C** (the root's structured key, `~/.dww-xbus/root/idea-structured-keys.md`): one lane per
executed instruction, rows from a fixed per-opcode gadget, stack moves as wiring by stack height,
memory at every address through the read/write table. Each executed word operation is priced by
`Sym.nodeCost` (`compileE` on that one node over fresh operand limbs): C0 with every operand a
variable; C1 with an operand that a `PUSH` of the same basic block put there as a literal (the
gadget a decoder can select from the listing). `EXP` is priced at its run's exponent (a lower
bound: form C has no variable-exponent gadget). Every memory instruction's 32-byte words are
table entries. Lanes are the value-producing instructions other than `PUSH`, `PC`, `CODESIZE`
and moves; committed words are each word operation's gadget words and four words for every other
lane. What the per-opcode gadgets leave out is counted and priced with the lowering's own
gadgets (`FormC.extra`): `JUMPI` condition checks (`condCheckCost`); the memory-size gadget of
every memory instruction (`expansionCost`: the new size as a select over a handed size word, its
square, the charge difference, the gas), with the instructions that do expand; alignment, split
by a literal offset of the basic block or a computed one (a computed aligned offset needs its
alignment check, an unaligned read assembles each word from two table words, a partial write
merges its boundary words into the old ones, `MSTORE8` places a byte); and the Keccak input
words with the rows of laying them into the sponge. Lanes are also counted by committed stride
(`Hist`), with the members (distinct gadgets, distinct segment keys) and linked member pairs,
and the lanes' commitment, the opening of the batch's one table and the links are priced per linked lane, per port
and by the links' share of the opening, at the cost model's prices (`Hist.prover`).

**Segment templates, lifted** (`--lift`): every executed basic block is lifted as its template
(`Seg.segLift` from `Seg.segEntry` at the block's start and the depth the block reaches,
`Seg.segDepth`; no execution read; one template per (code, start), serving every execution whose
stack has at least that depth and room for the block) and each distinct template is lowered
(`lowerPath` of `specOf`, the path circuit; its leaf `Seg.cutLeaf` publishes the computed stack
words and the memory writes). Per block:
executions whose block has a code-only template (it reaches its cut or ends the frame) and those
that stop before the cut (by instruction and reason), distinct (code, start), distinct
(code, start, entry memory size), distinct templates, the rows the executions' instances sum to
(sharing lost at cuts), the receiver's key work (rows, multiplication rows and linear terms of the
distinct templates) and the share an earlier block already had. Then each named contract's whole
library: every static block start, lifted at its depth, lowered; with
its native derivation time (`--lift - <recordings...>` skips the libraries). Where the
templates' rows go (`breakdown`: each node's own rows by kind, each published word's equality
rows by what the word is), beside form C on the same executed instructions, and the block as one
flat batch of templates (`flatBatch`). `--libtime <contracts dir> <recording> [names...]` times
each library block's lift, key, spec, lowering and term count apart.

**State.** Storage (`SLOAD`, `SSTORE`, `TLOAD`, `TSTORE`), other state reads (`BALANCE`,
`EXTCODESIZE`, `EXTCODECOPY`, `EXTCODEHASH`, `BLOCKHASH`, `SELFBALANCE`), logs and calls.
-/

namespace Dreggference.Evm.SegCost

open Jaune Recording Census SegRanges
export SegRanges (arity fmt quant)

/-- Instructions whose result is a function of their operands alone (arithmetic, comparison,
bitwise, shifts): constant operands give a constant. -/
def pure_ (b : Nat) : Bool := b ≥ 0x01 && b ≤ 0x1e && b != 0x0c && b != 0x0d && b != 0x0e && b != 0x0f

/-- Instructions whose result is a function of the code alone. -/
def codeConst (b : Nat) : Bool := (b ≥ 0x5f && b ≤ 0x7f) || b == 0x58 || b == 0x38

def isCall (b : Nat) : Bool := b == 0xf0 || b == 0xf1 || b == 0xf2 || b == 0xf4 || b == 0xf5 || b == 0xfa
def isStor (b : Nat) : Bool := b == 0x54 || b == 0x55 || b == 0x5c || b == 0x5d
def isOther (b : Nat) : Bool := b == 0x31 || b == 0x3b || b == 0x3c || b == 0x3f || b == 0x40 || b == 0x47

/-- The memory an instruction touches, from its operands `s` (top first) and the return data
length after it `rd`: byte ranges read and written, each with the stack position of its offset. -/
def memAccess (b : Nat) (s : Array Nat) (rd : Nat) : List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  let g (i : Nat) := s.getD i 0
  if b == 0x51 then ([(g 0, 32, 0)], [])
  else if b == 0x52 then ([], [(g 0, 32, 0)])
  else if b == 0x53 then ([], [(g 0, 1, 0)])
  else if b == 0x20 then ([(g 0, g 1, 0)], [])
  else if b == 0x37 || b == 0x39 || b == 0x3e then ([], [(g 0, g 2, 0)])
  else if b == 0x3c then ([], [(g 1, g 3, 1)])
  else if b == 0x5e then ([(g 1, g 2, 1)], [(g 0, g 2, 0)])
  else if (b ≥ 0xa0 && b ≤ 0xa4) || b == 0xf3 || b == 0xfd then ([(g 0, g 1, 0)], [])
  else if b == 0xf1 || b == 0xf2 then ([(g 3, g 4, 3)], [(g 5, min (g 6) rd, 5)])
  else if b == 0xf4 || b == 0xfa then ([(g 2, g 3, 2)], [(g 4, min (g 5) rd, 4)])
  else if b == 0xf0 || b == 0xf5 then ([(g 1, g 2, 1)], [])
  else ([], [])

/-! ## The walk -/

inductive Slot where
  | inp (j : Nat)
  | const
  | data
deriving BEq, Inhabited

inductive Rule where
  | bb
  | loop
  | loopCall
  /-- One segment per frame (the whole path), keyed by the code and the frame's pc sequence;
  not among `rules` (the census tools that want it ask for it). -/
  | frame
deriving BEq, Inhabited

def Rule.name : Rule → String
  | .bb => "bb (A)"
  | .loop => "loop (B)"
  | .loopCall => "loop+call (B')"
  | .frame => "whole frame"

def rules : List Rule := [.bb, .loop, .loopCall]

/-- One segment execution's hand-off. -/
structure Exec where
  key : UInt64
  instrs : Nat := 0
  gas : Nat := 0
  inPorts : Nat := 0
  outData : Nat := 0
  outConst : Nat := 0
  winIn : Nat := 0
  winOut : Nat := 0
  links : Nat := 0
  rdBytes : Nat := 0
  rdWords : Nat := 0
  wrBytes : Nat := 0
  wrWords : Nat := 0
  memData : Nat := 0
  stor : Nat := 0
  other : Nat := 0
  logs : Nat := 0
  calls : Nat := 0
  /-- The segment ends at a `JUMP`/`JUMPI` whose target is not a constant of the segment, and of
  those, whose target is an entry word. -/
  jumpData : Bool := false
  jumpInp : Bool := false
  /-- Form C's gadget words of the segment's instructions (outputs included, operands not). -/
  words : Nat := 0
  /-- The keys of the segment executions that produced its in-port words. -/
  linkKeys : Array UInt64 := #[]
deriving Inhabited

/-- Words a segment lane commits: its instructions' gadget words and four per handed-in word. -/
def Exec.laneWords (e : Exec) : Nat := e.words + 4 * e.inPorts

/-- Bytes beyond which an access is not followed (an instruction that faulted on its memory
expansion carries operands no run reached). -/
def memCap : Nat := 1 <<< 26

/-- An open segment's state. -/
structure Open where
  start : Nat
  pcs : UInt64
  stk : List Slot := []
  below : Nat := 0
  reads : Std.HashSet Nat := {}
  visited : Std.HashSet Nat := {}
  written : Std.HashSet Nat := {}
  rdW : Std.HashSet Nat := {}
  wrW : Std.HashSet Nat := {}
  e : Exec

def ensure (stk : List Slot) (below n : Nat) : List Slot × Nat :=
  let l := stk.length
  if l ≥ n then (stk, below) else
    (stk ++ (List.range (n - l)).map (fun i => Slot.inp (below + i)), below + (n - l))

def Open.new (h : Nat) (pc : Nat) : Open :=
  { start := pc, pcs := mixHash (hash h) (hash pc), e := { key := 0 } }

/-- Close a segment: its key, ports, links; and the frame's producer map (bottom first) after
it. `id` numbers the segment execution within the frame. -/
def Open.close (o : Open) (rule : Rule) (h : Nat) (prod : Array Nat) (id : Nat) (keys : Array UInt64) :
    Exec × Array Nat :=
  let key := match rule with
    | .bb => mixHash (hash h) (hash o.start)
    | _ => mixHash (mixHash (hash h) (hash o.start)) o.pcs
  let n := prod.size
  let producer (j : Nat) : Option Nat := if j < n then prod[n - 1 - j]? else none
  let ps := o.reads.fold (fun (s : Std.HashSet Nat) j =>
    match producer j with | some p => s.insert p | none => s) {}
  let links := ps.size
  let linkKeys := ps.fold (fun (a : Array UInt64) p => match keys[p]? with | some k => a.push k | none => a) #[]
  let outData := (o.stk.filter (· == .data)).length
  let outConst := (o.stk.filter (· == .const)).length
  let base := prod.extract 0 (n - min n o.below)
  let prod' := o.stk.reverse.foldl (fun (a : Array Nat) s =>
    match s with
    | .inp j => a.push ((producer j).getD id)
    | _ => a.push id) base
  let e : Exec := { o.e with key := key, inPorts := o.reads.size, outData := outData }
  let e := { e with outConst := outConst, winIn := o.below, winOut := o.stk.length }
  let e := { e with links := links, rdWords := o.rdW.size, wrWords := o.wrW.size, linkKeys := linkKeys }
  (e, prod')

/-- One instruction on the open segment: `b` its byte, `s` the concrete stack before it (top
first, as numbers), `rd` the return data length after it, `g` its gas, `w` its form C gadget
words. -/
def Open.step (o : Open) (pc b : Nat) (s : Array Nat) (rd g w : Nat) : Open := Id.run do
  let mut o := { o with pcs := mixHash o.pcs (hash pc), visited := o.visited.insert pc,
                        e := { o.e with instrs := o.e.instrs + 1, gas := o.e.gas + g, words := o.e.words + w } }
  if b ≥ 0x80 && b ≤ 0x8f then
    let n := b - 0x7f
    let (stk, below) := ensure o.stk o.below n
    return { o with stk := stk[n - 1]! :: stk, below }
  if b ≥ 0x90 && b ≤ 0x9f then
    let n := b - 0x8f
    let (stk, below) := ensure o.stk o.below (n + 1)
    let a := stk.toArray
    let a := (a.set! 0 a[n]!).set! n a[0]!
    return { o with stk := a.toList, below }
  if b == 0x50 then
    let (stk, below) := ensure o.stk o.below 1
    return { o with stk := stk.drop 1, below }
  if b == 0x5b then return o
  let (a, p) := (arity b).getD (0, 0)
  let (stk, below) := ensure o.stk o.below a
  let ops := stk.take a
  let mut reads := o.reads
  for x in ops do
    if let .inp j := x then reads := reads.insert j
  let allConst := ops.all (· == .const)
  let out : Slot := if codeConst b || (pure_ b && allConst) then .const else .data
  o := { o with stk := (List.replicate p out) ++ stk.drop a, below, reads }
  -- Jumps: the target's provenance.
  if b == 0x56 || b == 0x57 then
    let t := ops.headD .data
    o := { o with e := { o.e with jumpData := t != .const, jumpInp := (match t with | .inp _ => true | _ => false) } }
  -- Memory.
  let (rds, wrs) := memAccess b s rd
  let mut e := o.e
  let mut written := o.written
  let mut rdW := o.rdW
  let mut wrW := o.wrW
  for (off, len, pos) in rds do
    if len == 0 || off + len > memCap then continue
    if ops.getD pos .data != .const then e := { e with memData := e.memData + 1 }
    for i in [off:off + len] do
      if !written.contains i then
        e := { e with rdBytes := e.rdBytes + 1 }
        rdW := rdW.insert (i / 32)
  for (off, len, pos) in wrs do
    if len == 0 || off + len > memCap then continue
    if ops.getD pos .data != .const then e := { e with memData := e.memData + 1 }
    for i in [off:off + len] do
      written := written.insert i
      wrW := wrW.insert (i / 32)
    e := { e with wrBytes := e.wrBytes + len }
  if isStor b then e := { e with stor := e.stor + 1 }
  if isOther b then e := { e with other := e.other + 1 }
  if b ≥ 0xa0 && b ≤ 0xa4 then e := { e with logs := e.logs + 1 }
  if isCall b then e := { e with calls := e.calls + 1 }
  return { o with e, written, rdW, wrW }

/-- Every segment execution of one frame under `rule`. -/
def frameSegs (rule : Rule) (h : Nat) (fr : FrameRec) (iw : Array Nat) : Array Exec := Id.run do
  let gas := fr.instrGas
  let code := fr.ctx.code
  let mut out : Array Exec := #[]
  let mut prod : Array Nat := #[]
  let mut cur : Option Open := none
  let mut prevJump := true
  let mut prevCall := false
  for r in fr.runs, i in [0:fr.runs.size] do
    let b := if r.pc < code.size then (code.get! r.pc).toNat else 0
    let cut := match cur with
      | none => true
      | some o => match rule with
        | .bb => prevJump || b == 0x5b
        | .loop => o.visited.contains r.pc
        | .loopCall => o.visited.contains r.pc || prevCall
        | .frame => false
    if cut then
      if let some o := cur then
        let (e, p) := o.close rule h prod out.size (out.map (·.key))
        out := out.push e
        prod := p
      cur := some (Open.new h r.pc)
    let s := (r.state.machine.stack.take 8).toArray.map (·.toNat)
    let rd := (fr.runs[i + 1]?.map (·.state.machine.returnData.length)).getD 0
    cur := cur.map (·.step r.pc b s rd (gas.getD i 0) (iw.getD i 0))
    prevJump := b == 0x56 || b == 0x57
    prevCall := isCall b
  if let some o := cur then
    out := out.push (o.close rule h prod out.size (out.map (·.key))).1
  return out

/-! ## Lanes: committed stride, links and members -/

/-- Lanes by the log₂ of their committed stride: lanes, lanes with a link, linked ports, words. -/
abbrev Hist := Std.HashMap Nat (Nat × Nat × Nat × Nat)

def Hist.note (h : Hist) (words ports : Nat) (linked : Bool) : Hist :=
  let k := Nat.log2 (Dsig.Cost.Circuit.stride (max words 1))
  let (a, b, c, d) := h.getD k (0, 0, 0, 0)
  h.insert k (a + 1, b + (if linked then 1 else 0), c + ports, d + words)

def Hist.merge (a b : Hist) : Hist :=
  b.fold (fun h k (x, y, z, w) => let (p, q, r, s) := h.getD k (0, 0, 0, 0); h.insert k (p + x, q + y, r + z, s + w)) a

/-- What a batch of these lanes pays beyond its rows, at the cost model's prices
(`Dsig.Cost.Circuit.circuitIr`, as `proverPs` prices one member, here over the whole batch's one
table), in picoseconds: the stride commitment, the opening of the whole committed table with its
price per lane, and the links: a price per linked lane and per port, and the links' share of the
opening when any lane is linked. -/
def Hist.prover (h : Hist) (P : Dsig.Cost.Circuit.Prices := Dsig.Cost.Circuit.circuitIr) : Nat × Nat × Nat :=
  let (lanes, linked, ports, sw) := h.fold (fun (a, b, c, d) k (n, l, p, _) =>
    (a + n, b + l, c + p, d + n * 2 ^ k)) (0, 0, 0, 0)
  let opening := Dsig.Cost.Timing.openPs (Nat.log2 (Dsig.Cost.Circuit.stride (64 * sw))) P.openRate 0
    + lanes * P.openPerLane
  let links := if linked = 0 then 0 else
    opening * P.linkOpenPercent / 100 + linked * P.perLinkLane + ports * P.perLinkPort
  (sw * P.commitPerStrideWord, opening, links)

def secs (ps : Nat) : Float := ps.toFloat / 1e12

/-- The read/write table's `n` entries at the per-access estimate of seat `memtable` (3 AND rows
and 2 committed words each; its leaves not priced), in picoseconds. -/
def tablePs (P : Dsig.Cost.Circuit.Prices) (n : Nat) : Nat := n * (3 * P.perRow + 2 * P.commitPerStrideWord)

def Hist.print (indent : String) (h : Hist) : IO Unit := do
  let ks := (h.toArray.qsort fun x y => x.1 < y.1)
  for (k, (n, l, p, w)) in ks do
    IO.println s!"{indent}stride 2^{k}: {n} lanes, {l} linked, {p} linked ports, {w} words"
  let (c, o, l) := h.prover
  IO.println s!"{indent}cost model ({Dsig.Cost.Circuit.circuitIr.calibration}): commitment {secs c} s, opening of the one table {secs o} s, links {secs l} s"

/-! ## Form C: one gadget per executed instruction -/

/-- Form C's counts. -/
structure FormC where
  instrs : Nat := 0
  free : Nat := 0
  envReads : Nat := 0
  wordOps : Nat := 0
  litOps : Nat := 0
  c0 : Sym.Cost := {}
  c1 : Sym.Cost := {}
  exps : Nat := 0
  expCost : Sym.Cost := {}
  memInstrs : Nat := 0
  memRd : Nat := 0
  memWr : Nat := 0
  perms : Nat := 0
  stor : Nat := 0
  other : Nat := 0
  calls : Nat := 0
  lanes : Nat := 0
  words : Nat := 0
  gas : Nat := 0
  /-- `JUMPI` condition checks. -/
  jumpis : Nat := 0
  /-- `JUMP` and `JUMPI` whose target is not a literal of the basic block (a lookup in the code's
  table of jump destinations each). -/
  jumpData : Nat := 0
  /-- Memory instructions whose access ends past the memory size before them (expansion). -/
  expands : Nat := 0
  /-- Memory accesses at a computed offset that is a multiple of 32 (an alignment check each). -/
  alignedData : Nat := 0
  /-- Words read at an offset that is not a multiple of 32: each assembled from two table words;
  by a literal offset of the basic block (`C`) or a computed one (`D`). -/
  asmRdC : Nat := 0
  asmRdD : Nat := 0
  /-- Boundary words of a write that does not cover whole aligned words: each the old table word
  under a mask merged with the new bytes. -/
  asmWrC : Nat := 0
  asmWrD : Nat := 0
  /-- `MSTORE8`: one byte placed into a table word. -/
  byteC : Nat := 0
  byteD : Nat := 0
  /-- Table reads the partial writes need (the old word under the new bytes), beyond `memRd`. -/
  rmwRd : Nat := 0
  /-- `KECCAK256` instructions, their input words (32-byte, rounded up), and the rows of laying
  them into the sponge (`compileE`'s Keccak lowering without the permutations' own rows). -/
  kecCalls : Nat := 0
  kecWords : Nat := 0
  kecLay : Sym.Cost := {}
  /-- Form C's lanes (one per instruction with rows or a result) by stride; a lane's words are its
  gadget's words and four per operand that is not a literal (its ports). -/
  hist : Hist := {}
  /-- Members: distinct gadgets (instruction byte and which operands are literals); linked member
  pairs: (producing gadget, consuming gadget) of every port. -/
  members : Std.HashSet UInt64 := {}
  pairs : Std.HashSet (UInt64 × UInt64) := {}
  /-- C1 rows of the word operations (and EXP) by operation. -/
  byOp : Std.HashMap String Sym.Cost := {}
deriving Inhabited

def addCost (a b : Sym.Cost) : Sym.Cost := ⟨a.words + b.words, a.ands + b.ands, a.muls + b.muls, a.pubs + b.pubs⟩

/-- Rows, multiplication rows and words by source. -/
abbrev Brk := Std.HashMap String Sym.Cost

def Brk.bump (b : Brk) (k : String) (c : Sym.Cost) : Brk := b.insert k (addCost (b.getD k {}) c)
def Brk.merge (a b : Brk) : Brk := b.fold (fun a k c => a.bump k c) a
def Brk.total (b : Brk) : Sym.Cost := b.fold (fun a _ c => addCost a c) {}

def lastName (s : String) : String := (s.splitOn ".").getLast!

/-- The source a node's own rows are counted under. -/
def nodeClass : Sym.Expr → String
  | .op1 o _ => "op " ++ lastName (reprStr o)
  | .op2 o _ _ => "op " ++ lastName (reprStr o)
  | .op3 o _ _ _ => "op " ++ lastName (reprStr o)
  | .word _ => "memory word from byte pieces (.word)"
  | .keccak _ => "Keccak input layout and digest"
  | .load .init _ => "storage read at entry"
  | .load _ _ => "storage read through writes"
  | .arg (.lit _) _ => "atom"
  | .arg _ _ => "call data read at a computed offset (record base check)"
  | _ => "atom"

def FormC.add (a b : FormC) : FormC :=
  { instrs := a.instrs + b.instrs, free := a.free + b.free, envReads := a.envReads + b.envReads,
    wordOps := a.wordOps + b.wordOps, litOps := a.litOps + b.litOps, c0 := addCost a.c0 b.c0,
    c1 := addCost a.c1 b.c1, exps := a.exps + b.exps, expCost := addCost a.expCost b.expCost,
    memInstrs := a.memInstrs + b.memInstrs, memRd := a.memRd + b.memRd, memWr := a.memWr + b.memWr,
    perms := a.perms + b.perms, stor := a.stor + b.stor, other := a.other + b.other,
    calls := a.calls + b.calls, lanes := a.lanes + b.lanes, words := a.words + b.words,
    gas := a.gas + b.gas, jumpis := a.jumpis + b.jumpis, jumpData := a.jumpData + b.jumpData,
    expands := a.expands + b.expands, alignedData := a.alignedData + b.alignedData,
    asmRdC := a.asmRdC + b.asmRdC, asmRdD := a.asmRdD + b.asmRdD, asmWrC := a.asmWrC + b.asmWrC,
    asmWrD := a.asmWrD + b.asmWrD, byteC := a.byteC + b.byteC, byteD := a.byteD + b.byteD,
    rmwRd := a.rmwRd + b.rmwRd, kecCalls := a.kecCalls + b.kecCalls,
    kecWords := a.kecWords + b.kecWords, kecLay := addCost a.kecLay b.kecLay,
    hist := a.hist.merge b.hist, members := b.members.fold (·.insert ·) a.members,
    pairs := b.pairs.fold (·.insert ·) a.pairs, byOp := Brk.merge a.byOp b.byOp }

/-! ### Prices of what the per-opcode gadgets leave out

Each is the lowering's own gadgets run on fresh words: `exprCost` is `compileE` over placeholder
atoms (the same lowering `Sym.nodeCost` uses for one node), with one memo for several roots. -/

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl PanZk.Zkvm.Word256 in
/-- `compileE`'s rows for `roots` over the placeholder atoms `Sym.holeExpr i`, `i < n`, given as
fresh limbs. -/
def exprCost (n : Nat) (roots : List Sym.Expr) : Sym.Cost :=
  let m : SlabM Sym.Memo := do
    let ins ← (List.range n).mapM fun i => do
      let v ← allocPrivVec 4
      pure (Sym.holeExpr i, v.words.map WWord.lin)
    roots.foldlM (fun memo e => do let r ← Sym.compileE {} memo e; pure r.2) { ins := ins }
  Sym.Cost.delta { nextWord := 4 * n } (m.run SlabSt.empty).2

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl PanZk.Zkvm.Word256 in
/-- **The memory-size gadget of one memory instruction**, on one-limb words (sizes stay below
`2^26` bytes): from the handed size `s` in words, the access's offset and length, the handed
charge of the size and the gas: the end `off + len + 31` (its word count `>> 5` is wiring), the
comparison with `s`, the new size as a select, its square (one multiplication row), the charge
`3 n + n² / 512` (shifts wiring, two additions), the difference from the old charge, and the gas
after it. -/
def expansionCost : Sym.Cost :=
  let m : SlabM Unit := do
    let v ← allocPrivVec 5
    let l := v.words.map WWord.lin
    let w (i : Nat) : List SlabLin := [l.getD i SlabLin.zero]
    let e ← addW (w 1) (w 2)
    let e ← addW e [SlabLin.const 31#64]
    let r ← subW (w 0) e
    let n ← Sym.selectW r.2 e (w 0)
    let sq ← mulLoW n 1 n
    let c ← addW n n
    let c ← addW c sq
    let d ← subW c (w 3)
    let _ ← subW (w 4) d.1
    pure ()
  Sym.Cost.delta { nextWord := 5 } (m.run SlabSt.empty).2

/-- `x` placed `k` bytes down a word and the next `32 - k` bytes of `y`: an unaligned read's
word from the two table words it spans, at the literal misalignment 4. -/
def asmRdConstCost : Sym.Cost :=
  exprCost 2 [.op2 .xor (.op2 .shl (.lit 32) (Sym.holeExpr 0)) (.op2 .shr (.lit 224) (Sym.holeExpr 1))]

/-- The misalignment `8 (off mod 32)` of a computed offset (`holeExpr 2`). -/
def misalign : Sym.Expr := .op2 .mul (.op2 .mod (Sym.holeExpr 2) (.lit 32)) (.lit 8)

/-- The same read at a computed offset: the shift amounts are data. -/
def asmRdDataCost : Sym.Cost :=
  exprCost 3 [.op2 .xor (.op2 .shl misalign (Sym.holeExpr 0))
    (.op2 .shr (.op2 .sub (.lit 256) misalign) (Sym.holeExpr 1))]

/-- An unaligned 32-byte write's two boundary words (misalignment 4): each old word masked and
the new word's bytes shifted in. Priced per boundary word: half of this. -/
def asmWrConstCost : Sym.Cost :=
  exprCost 3 [.op2 .xor (.op2 .and (Sym.holeExpr 0) (.lit (((2 ^ 32 - 1) <<< 224))))
      (.op2 .shr (.lit 32) (Sym.holeExpr 3)),
    .op2 .xor (.op2 .and (Sym.holeExpr 1) (.lit (2 ^ 224 - 1))) (.op2 .shl (.lit 224) (Sym.holeExpr 3))]

def asmWrDataCost : Sym.Cost :=
  let ones : Sym.Expr := .lit (2 ^ 256 - 1)
  exprCost 4 [.op2 .xor (.op2 .and (Sym.holeExpr 0) (.op1 .not (.op2 .shr misalign ones)))
      (.op2 .shr misalign (Sym.holeExpr 3)),
    .op2 .xor (.op2 .and (Sym.holeExpr 1) (.op2 .shr misalign ones))
      (.op2 .shl (.op2 .sub (.lit 256) misalign) (Sym.holeExpr 3))]

/-- `MSTORE8` at byte 4 of a word: the old word masked, the low byte of the value shifted in. -/
def byteConstCost : Sym.Cost :=
  exprCost 2 [.op2 .xor (.op2 .and (Sym.holeExpr 0) (.lit ((2 ^ 256 - 1) ^^^ (0xff <<< 216))))
    (.op2 .shl (.lit 216) (.op2 .and (Sym.holeExpr 1) (.lit 0xff)))]

def byteDataCost : Sym.Cost :=
  let amt : Sym.Expr := .op2 .mul (.op2 .sub (.lit 31) (.op2 .mod (Sym.holeExpr 2) (.lit 32))) (.lit 8)
  exprCost 3 [.op2 .xor (.op2 .and (Sym.holeExpr 0) (.op1 .not (.op2 .shl amt (.lit 0xff))))
    (.op2 .shl amt (.op2 .and (Sym.holeExpr 1) (.lit 0xff)))]

/-- The check that a computed offset is a multiple of 32. -/
def alignCheckCost : Sym.Cost := exprCost 1 [.op1 .iszero (.op2 .mod (Sym.holeExpr 0) (.lit 32))]

/-- Laying `n` input words into the sponge: `compileE` of the Keccak-256 of `n` words, less the
permutations' own rows and words (Keccak-f is priced as a coprocessor call). -/
def kecLayCost (n : Nat) : Sym.Cost :=
  let d := (List.range n).foldr (fun i d => Sym.Data.cons (Sym.holeExpr i) d) .nil
  let c := exprCost n [.keccak d]
  let p := PanZk.Keccak.Keccak256Slab.k256Blocks (32 * n)
  { c with ands := c.ands - 600 * p, words := c.words - 625 * p }

/-- The rows the four counts add, as (AND, multiplication, words): `JUMPI` checks, the size
gadget on every memory instruction (`expandsOnly`: on the expanding ones alone), alignment
checks and byte assembly, the Keccak layout. -/
def FormC.extra (fc : FormC) (expandsOnly : Bool) : Sym.Cost :=
  let sc (n : Nat) (c : Sym.Cost) := Sym.Cost.scale n c
  let half (c : Sym.Cost) : Sym.Cost := ⟨c.words / 2, c.ands / 2, c.muls / 2, 0⟩
  [sc fc.jumpis Sym.condCheckCost,
   sc (if expandsOnly then fc.expands else fc.memInstrs) expansionCost,
   sc fc.alignedData alignCheckCost,
   sc fc.asmRdC asmRdConstCost, sc fc.asmRdD asmRdDataCost,
   sc fc.asmWrC (half asmWrConstCost), sc fc.asmWrD (half asmWrDataCost),
   sc fc.byteC byteConstCost, sc fc.byteD byteDataCost, fc.kecLay].foldl addCost {}

/-- The node of a word operation, its operands literal where `lits` says (top first). -/
def wordNode (op : Op) (lits : List (Option Nat)) : Option Sym.Expr :=
  let arg (i : Nat) : Sym.Expr := match lits.getD i none with
    | some n => .lit n
    | none => Sym.holeExpr i
  match op with
  | .next (.plain p) =>
    match Sym.Op2.ofPlain p, Sym.Op3.ofPlain p with
    | some o, _ => some (.op2 o (arg 0) (arg 1))
    | _, some o => some (.op3 o (arg 0) (arg 1) (arg 2))
    | _, _ => match p with
      | .iszero => some (.op1 .iszero (arg 0))
      | .not => some (.op1 .not (arg 0))
      | .clz => some (.op1 .clz (arg 0))
      | _ => none
  | _ => none

abbrev CostCache := Std.HashMap (Nat × List (Option Nat)) Sym.Cost

def cachedCost (cache : CostCache) (b : Nat) (lits : List (Option Nat)) (e : Sym.Expr) :
    Sym.Cost × CostCache :=
  match cache[(b, lits)]? with
  | some c => (c, cache)
  | none => let c := Sym.nodeCost e; (c, cache.insert (b, lits) c)

def wordsTouched (off len : Nat) : Nat :=
  if len == 0 || off + len > memCap then 0 else (off + len + 31) / 32 - off / 32

/-- The memory part of the four counts for one memory instruction: whether an access ends past
the memory size before it (expansion), and for each byte range read (`rds`) and written (`wrs`)
its alignment, by whether its offset is a literal of the basic block (`opLits`, by stack
position). A read at an offset that is not a multiple of 32 assembles each of its words from two
table words; a write that does not cover whole aligned words merges its partial boundary words
into the old table words (read first), and at an unaligned offset assembles its inner words from
two source words; `MSTORE8` places one byte. A computed offset that is aligned needs the check
that it is. -/
def memExtra (fc : FormC) (b size : Nat) (opLits : List (Option Nat))
    (rds wrs : List (Nat × Nat × Nat)) : FormC := Id.run do
  let mut fc := fc
  let live (o l : Nat) : Bool := l != 0 && o + l ≤ memCap
  if (rds ++ wrs).any (fun (o, l, _) => live o l && (o + l + 31) / 32 * 32 > size) then
    fc := { fc with expands := fc.expands + 1 }
  for (o, l, pos) in rds do
    if !live o l then continue
    let lit := (opLits.getD pos none).isSome
    if o % 32 != 0 then
      let n := (l + 31) / 32
      fc := if lit then { fc with asmRdC := fc.asmRdC + n } else { fc with asmRdD := fc.asmRdD + n }
    else if !lit then fc := { fc with alignedData := fc.alignedData + 1 }
  for (o, l, pos) in wrs do
    if !live o l then continue
    let lit := (opLits.getD pos none).isSome
    if b == 0x53 then
      fc := if lit then { fc with byteC := fc.byteC + 1 } else { fc with byteD := fc.byteD + 1 }
      fc := { fc with rmwRd := fc.rmwRd + 1 }
      continue
    let e := o + l
    let first := o % 32 != 0
    let last := e % 32 != 0 && (!first || o / 32 != (e - 1) / 32)
    let bw := (if first then 1 else 0) + (if last then 1 else 0)
    fc := { fc with rmwRd := fc.rmwRd + bw }
    fc := if lit then { fc with asmWrC := fc.asmWrC + bw } else { fc with asmWrD := fc.asmWrD + bw }
    if first then
      let inner := wordsTouched o l - bw
      fc := if lit then { fc with asmRdC := fc.asmRdC + inner } else { fc with asmRdD := fc.asmRdD + inner }
    else if !lit then fc := { fc with alignedData := fc.alignedData + 1 }
  return fc

/-- A gadget's identity as a member: its instruction byte and which operands are literals. -/
def gadgetId (b : Nat) (opLits : List (Option Nat)) : UInt64 :=
  opLits.foldl (fun a l => mixHash a (if l.isSome then 1 else 2)) (hash b)

/-- Form C over the instructions `[lo, hi)` of a frame (literal provenance is followed inside a
basic block only), and each instruction's gadget words (outputs included, operands not), the
words a segment of those instructions commits beside its handed-in words. A lane is an
instruction with rows or a result; its ports are its operands that are not literals, each linked
to the gadget that produced it (`none` for a word the frame was entered with). -/
def formCRange (cache : CostCache) (fr : FrameRec) (lo hi : Nat) : FormC × CostCache × Array Nat :=
  Id.run do
  let gas := fr.instrGas
  let code := fr.ctx.code
  let mut fc : FormC := {}
  let mut cache := cache
  let mut lits : List (Option Nat) := []
  let mut prods : List (Option UInt64) := []
  let mut iw : Array Nat := #[]
  let mut prevJump := true
  for i in [lo:hi] do
    let some r := fr.runs[i]? | continue
    let b := if r.pc < code.size then (code.get! r.pc).toNat else 0
    if prevJump || b == 0x5b then lits := []
    prevJump := b == 0x56 || b == 0x57
    let op := r.getOp
    let st := r.state.machine.stack
    let s := (st.take 8).toArray.map (·.toNat)
    fc := { fc with instrs := fc.instrs + 1, gas := fc.gas + gas.getD i 0 }
    let pop (n : Nat) (l : List (Option Nat)) := l.drop n
    -- Moves and pushes: wiring.
    if b ≥ 0x5f && b ≤ 0x7f then
      let v := match op with | some (.next (.push bs _)) => some (Jaune.Bytes.toNat bs) | _ => none
      lits := v :: lits
      prods := none :: prods
      fc := { fc with free := fc.free + 1 }
      iw := iw.push 0
      continue
    if b ≥ 0x80 && b ≤ 0x8f then
      lits := lits.getD (b - 0x80) none :: lits
      prods := prods.getD (b - 0x80) none :: prods
      fc := { fc with free := fc.free + 1 }
      iw := iw.push 0
      continue
    if b ≥ 0x90 && b ≤ 0x9f then
      let n := b - 0x8f
      let a := (lits ++ List.replicate (n + 1 - min (n + 1) lits.length) none).toArray
      lits := ((a.set! 0 a[n]!).set! n a[0]!).toList
      let q := (prods ++ List.replicate (n + 1 - min (n + 1) prods.length) none).toArray
      prods := ((q.set! 0 q[n]!).set! n q[0]!).toList
      fc := { fc with free := fc.free + 1 }
      iw := iw.push 0
      continue
    let (a, p) := (arity b).getD (0, 0)
    let opLits := (List.range a).map fun j => lits.getD j none
    let gid := gadgetId b opLits
    -- The lane's ports: operands that are not literals, with their producers.
    let ports := (List.range a).filter fun j => (opLits.getD j none).isNone
    let lane (w : Nat) (fc : FormC) : FormC :=
      { fc with hist := fc.hist.note (w + 4 * ports.length) ports.length (!ports.isEmpty),
                members := fc.members.insert gid,
                pairs := ports.foldl (fun ps j => match prods.getD j none with
                  | some g => ps.insert (g, gid) | none => ps) fc.pairs }
    if b == 0x50 || b == 0x5b || b == 0x56 || b == 0x57 || b == 0x00 then
      if b == 0x56 || b == 0x57 then
        fc := { fc with jumpis := fc.jumpis + (if b == 0x57 then 1 else 0),
                        jumpData := fc.jumpData + (if (lits.headD none).isSome then 0 else 1) }
      if b == 0x57 then fc := lane Sym.condCheckCost.words fc
      let k := if b == 0x50 || b == 0x56 then 1 else if b == 0x57 then 2 else 0
      lits := pop k lits
      prods := prods.drop k
      fc := { fc with free := fc.free + 1 }
      iw := iw.push (if b == 0x57 then Sym.condCheckCost.words else 0)
      continue
    lits := List.replicate p none ++ pop a lits
    prods := List.replicate p (if codeConst b then none else some gid) ++ prods.drop a
    if p == 1 && !codeConst b then fc := { fc with lanes := fc.lanes + 1 }
    if b == 0x0a then
      -- EXP at the run's exponent.
      let e := Sym.Expr.op2 .exp (match opLits.headD none with | some n => .lit n | none => Sym.holeExpr 0) (.lit (s.getD 1 0))
      let (c, cache') := cachedCost cache b [opLits.headD none, some (s.getD 1 0)] e
      cache := cache'
      fc := { fc with exps := fc.exps + 1, expCost := addCost fc.expCost c, words := fc.words + c.words,
                      byOp := Brk.bump fc.byOp "op exp" c }
      fc := lane c.words fc
      iw := iw.push c.words
      continue
    if let some op := op then
      if let some e0 := wordNode op [] then
        let (c0, cache') := cachedCost cache b [] e0
        cache := cache'
        let lit := opLits.any (·.isSome)
        let (c1, cache') := if lit then
            match wordNode op opLits with
            | some e1 => cachedCost cache b opLits e1
            | none => (c0, cache)
          else (c0, cache)
        cache := cache'
        fc := { fc with wordOps := fc.wordOps + 1, litOps := fc.litOps + (if lit then 1 else 0),
                        c0 := addCost fc.c0 c0, c1 := addCost fc.c1 c1, words := fc.words + c0.words,
                        byOp := Brk.bump fc.byOp (nodeClass e0) c1 }
        fc := lane c1.words fc
        iw := iw.push c1.words
        continue
    let w := if p == 1 && !codeConst b then 4 else 0
    fc := { fc with words := fc.words + w }
    if !codeConst b then fc := lane w fc
    iw := iw.push w
    let rd := (fr.runs[i + 1]?.map (·.state.machine.returnData.length)).getD 0
    let (rds, wrs) := memAccess b s rd
    if !rds.isEmpty || !wrs.isEmpty then
      let mr := (rds.map fun (o, l, _) => wordsTouched o l).sum
      let mw := (wrs.map fun (o, l, _) => wordsTouched o l).sum
      fc := { fc with memInstrs := fc.memInstrs + 1, memRd := fc.memRd + mr, memWr := fc.memWr + mw }
      fc := memExtra fc b r.state.machine.memory.size opLits rds wrs
    if b == 0x20 then
      let n := (s.getD 1 0 + 31) / 32
      let c := match cache[(b, [some n])]? with
        | some c => c
        | none => kecLayCost n
      cache := cache.insert (b, [some n]) c
      fc := { fc with perms := fc.perms + (s.getD 1 0 + 136) / 136, kecCalls := fc.kecCalls + 1,
                      kecWords := fc.kecWords + n, kecLay := addCost fc.kecLay c }
    if isStor b then fc := { fc with stor := fc.stor + 1 }
    if isOther b then fc := { fc with other := fc.other + 1 }
    if isCall b then fc := { fc with calls := fc.calls + 1 }
    if (b ≥ 0x30 && b ≤ 0x4b && b != 0x31 && b != 0x3b && b != 0x3c && b != 0x3f && b != 0x40) || b == 0x58 || b == 0x59 || b == 0x5a then
      fc := { fc with envReads := fc.envReads + 1 }
  return (fc, cache, iw)

/-- Form C over one frame. -/
def formCFrame (cache : CostCache) (fr : FrameRec) : FormC × CostCache × Array Nat :=
  formCRange cache fr 0 fr.runs.size

/-! ## Tables -/

/-- The whole-path proxy key of a frame: code hash and its pc sequence. -/
def pathKey (h : Nat) (fr : FrameRec) : UInt64 :=
  fr.runs.foldl (fun a r => mixHash a (hash r.pc)) (hash h)

/-- Per rule and block: every execution, and the distinct keys with the instructions of one
execution. -/
structure Book where
  execs : Array Exec := #[]
  distinct : Std.HashMap UInt64 Nat := {}
  /-- Instructions executed per key in this block. -/
  perKey : Std.HashMap UInt64 Nat := {}
  /-- Segment lanes by stride (`Exec.laneWords`), and the linked member pairs (producing key,
  consuming key). -/
  hist : Hist := {}
  pairs : Std.HashSet (UInt64 × UInt64) := {}
deriving Inhabited

def Book.add (bk : Book) (es : Array Exec) : Book :=
  es.foldl (fun bk e =>
    { execs := bk.execs.push e,
      distinct := bk.distinct.insert e.key (max e.instrs (bk.distinct.getD e.key 0)),
      perKey := bk.perKey.insert e.key (bk.perKey.getD e.key 0 + e.instrs),
      hist := bk.hist.note e.laneWords e.inPorts (e.links > 0),
      pairs := e.linkKeys.foldl (fun s k => s.insert (k, e.key)) bk.pairs }) bk

/-- A frame the walk reports by itself. -/
structure Heavy where
  addr : String
  id : String
  instrs : Nat
  perRule : List (Rule × Array Exec)
  fc : FormC
deriving Inhabited

structure Block where
  number : Nat
  books : List (Rule × Book)
  paths : Book
  heavy : Array Heavy
  instrs : Nat
  gas : Nat
  formC : FormC
  /-- Form C per code hash, with the code's address. -/
  formCByCode : Std.HashMap Nat (String × FormC)
deriving Inhabited

def metrics : List (String × (Exec → Nat)) :=
  [("instructions", (·.instrs)), ("in ports", (·.inPorts)), ("out ports (data)", (·.outData)),
   ("out ports (const)", (·.outConst)), ("window in", (·.winIn)), ("window out", (·.winOut)),
   ("links", (·.links)), ("mem table read words", (·.rdWords)), ("mem table read bytes", (·.rdBytes)),
   ("mem written words", (·.wrWords)), ("mem written bytes", (·.wrBytes)),
   ("mem accesses at data offsets", (·.memData)), ("storage", (·.stor)), ("other state", (·.other)),
   ("logs", (·.logs)), ("calls", (·.calls))]

def printExecs (indent : String) (es : Array Exec) : IO Unit := do
  for (name, f) in metrics do
    IO.println s!"{indent}{name}: {quant (es.map f)}"
  let jd := (es.filter (·.jumpData)).size
  let ji := (es.filter (·.jumpInp)).size
  IO.println s!"{indent}segments ending at a jump whose target is not a segment constant: {fmt jd} (target an entry word: {fmt ji})"

def walkBlock (dir : System.FilePath) (heavyAddrs : List String) : IO Block := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let ref ← IO.mkRef ((rules.map fun ru => (ru, ({} : Book))), ({} : Book), (#[] : Array Heavy), 0, 0)
  let cref ← IO.mkRef (({} : FormC), ({} : Std.HashMap Nat (String × FormC)), ({} : CostCache))
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (t : TxRun) (acc : Acc) => do
      for fr in acc.frames do
        if !fr.ranCode || fr.ctx.code.size == 0 then continue
        let h := keccakNat fr.ctx.code
        let a := addrHex fr.codeAddress
        let (tot, byCode, cache) ← cref.get
        let (fc, cache, iw) := formCFrame cache fr
        let (ca, cfc) := byCode.getD h (a, {})
        cref.set (tot.add fc, byCode.insert h (ca, cfc.add { fc with hist := {}, members := {}, pairs := {} }), cache)
        let (books, paths, heavy, n, g) ← ref.get
        let segs := rules.map fun ru => (ru, frameSegs ru h fr iw)
        let books := books.map fun (ru, bk) => (ru, bk.add ((segs.lookup ru).getD #[]))
        let pk : Exec := { key := pathKey h fr, instrs := fr.runs.size }
        let paths := paths.add #[pk]
        let heavy := if fr.runs.size ≥ 20000 || heavyAddrs.any (a.startsWith ·) then
            heavy.push ⟨a, s!"{t.index}:{fr.frame}", fr.runs.size, segs, fc⟩ else heavy
        ref.set (books, paths, heavy, n + fr.runs.size, g + fr.instrGas.foldl (· + ·) 0)
  let (books, paths, heavy, n, g) ← ref.get
  let (tot, byCode, _) ← cref.get
  return ⟨r.number, books, paths, heavy, n, g, tot, byCode⟩

def printFormC (indent : String) (fc : FormC) : IO Unit := do
  IO.println s!"{indent}instructions {fmt fc.instrs}: moves/pushes/control (no rows) {fmt fc.free}, context reads {fmt fc.envReads}, word operations {fmt fc.wordOps} (with a literal operand from a PUSH of the same basic block {fmt fc.litOps}), EXP {fmt fc.exps}, memory instructions {fmt fc.memInstrs}, storage {fmt fc.stor}, other state {fmt fc.other}, calls {fmt fc.calls}"
  IO.println s!"{indent}C0 (operands variables): {fmt fc.c0.ands} AND rows, {fmt fc.c0.muls} mul rows; C1 (PUSH literals): {fmt fc.c1.ands} AND, {fmt fc.c1.muls} mul; EXP at its exponent: {fmt fc.expCost.ands} AND, {fmt fc.expCost.muls} mul"
  IO.println s!"{indent}memory table entries (32-byte words): read {fmt fc.memRd}, written {fmt fc.memWr}; Keccak-f {fmt fc.perms}; lanes {fmt fc.lanes}; committed words {fmt fc.words}"
  let row (c : Sym.Cost) : String := s!"{fmt c.ands} AND + {fmt c.muls} mul, {fmt c.words} words"
  IO.println s!"{indent}left out before: JUMPI checks {fmt fc.jumpis} ({row (Sym.Cost.scale fc.jumpis Sym.condCheckCost)}); jumps to a computed target {fmt fc.jumpData} (a jump-destination lookup each, not priced)"
  IO.println s!"{indent}   memory size: {fmt fc.expands} of {fmt fc.memInstrs} memory instructions expand; size gadget {row expansionCost} each: on every memory instruction {row (Sym.Cost.scale fc.memInstrs expansionCost)}, on the expanding ones alone {row (Sym.Cost.scale fc.expands expansionCost)}"
  IO.println s!"{indent}   alignment: computed offsets aligned {fmt fc.alignedData} (check {row alignCheckCost}); unaligned read words literal/computed offset {fmt fc.asmRdC}/{fmt fc.asmRdD} ({row asmRdConstCost} / {row asmRdDataCost} each); partial write boundary words {fmt fc.asmWrC}/{fmt fc.asmWrD} (per pair {row asmWrConstCost} / {row asmWrDataCost}); MSTORE8 {fmt fc.byteC}/{fmt fc.byteD} ({row byteConstCost} / {row byteDataCost}); extra table reads under partial writes {fmt fc.rmwRd}"
  IO.println s!"{indent}   Keccak: {fmt fc.kecCalls} instructions, {fmt fc.kecWords} input words, layout {row fc.kecLay}"
  let base := addCost fc.c1 fc.expCost
  let tot (eo : Bool) := addCost base (fc.extra eo)
  IO.println s!"{indent}CORRECTED C1 (C1 + EXP + the four): size gadget on every memory instruction {row (tot false)}; on expanding ones alone {row (tot true)}; table entries {fmt (fc.memRd + fc.memWr + fc.rmwRd)} words; committed words {fmt (fc.words + (fc.extra false).words)}"

def distinctInstrs (bk : Book) : Nat := bk.distinct.fold (fun a _ v => a + v) 0

def run (dirs : List String) (heavyAddrs : List String) : IO UInt32 := do
  let mut blocks : Array Block := #[]
  for d in dirs do
    let t0 ← IO.monoMsNow
    let b ← walkBlock d heavyAddrs
    IO.println s!"\n=== block {b.number}: {fmt b.instrs} instructions, {fmt b.gas} gas in instructions; walked in {(← IO.monoMsNow) - t0} ms ==="
    IO.println s!"whole paths (code hash, pc sequence): {fmt b.paths.execs.size} frames, {fmt b.paths.distinct.size} distinct, distinct-template instructions {fmt (distinctInstrs b.paths)}"
    for (ru, bk) in b.books do
      IO.println s!"-- {ru.name}: {fmt bk.execs.size} segment executions, {fmt bk.distinct.size} distinct keys, distinct-template instructions {fmt (distinctInstrs bk)} (median/p90/max/total per execution:)"
      printExecs "   " bk.execs
    for hv in b.heavy do
      IO.println s!"heavy frame {hv.addr} tx:frame {hv.id}, {fmt hv.instrs} instructions:"
      for (ru, es) in hv.perRule do
        let keys := (es.foldl (fun (s : Std.HashSet UInt64) e => s.insert e.key) {}).size
        let tot (f : Exec → Nat) := fmt (es.foldl (fun a e => a + f e) 0)
        IO.println s!"   {ru.name}: {fmt es.size} executions, {keys} distinct keys; in ports {tot (·.inPorts)}, out ports {tot (·.outData)}+{tot (·.outConst)} const, links {tot (·.links)}, window {tot (·.winIn)} in/{tot (·.winOut)} out, mem table read words {tot (·.rdWords)}, written words {tot (·.wrWords)}, storage {tot (·.stor)}, calls {tot (·.calls)}"
      printFormC "   form C: " hv.fc
    IO.println "-- form C, the block:"
    printFormC "   " b.formC
    IO.println "   form C by code (top 15 by gas): gas | address | C0 AND+mul | C1 AND+mul | rows per 1000 gas (C1) | memory words"
    let codes := b.formCByCode.toArray.qsort fun x y => x.2.2.gas > y.2.2.gas
    for (_, (a, fc)) in codes.extract 0 15 do
      IO.println s!"   {fmt fc.gas}\t{a}\t{fmt fc.c0.ands}+{fmt fc.c0.muls}\t{fmt fc.c1.ands}+{fmt fc.c1.muls}\t{(fc.c1.ands + fc.c1.muls + fc.expCost.ands + fc.expCost.muls) * 1000 / max fc.gas 1}\t{fmt (fc.memRd + fc.memWr)}"
    (← IO.getStdout).flush
    blocks := blocks.push b
  -- Recurrence: the share of a later block's instructions in keys an earlier block has.
  IO.println "\n=== recurrence: instructions of a later block in keys seen in an earlier block ==="
  for i in [1:blocks.size] do
    let b := blocks[i]!
    let earlier := blocks.extract 0 i
    let line (name : String) (bk : Book) (prev : Array Book) : String :=
      let hit := bk.perKey.fold (fun a k v => if prev.any (·.perKey.contains k) then a + v else a) 0
      s!"{name} {fmt hit}/{fmt b.instrs} ({pct hit b.instrs})"
    IO.println s!"block {b.number}: {line "whole paths" b.paths (earlier.map (·.paths))}"
    for (ru, bk) in b.books do
      IO.println s!"   {line ru.name bk (earlier.map fun e => ((e.books.lookup ru).getD {}))}"
  -- Cost for the first block at the cost model's prices (an estimate where labelled).
  if let some b := blocks[0]? then
    let P := Dsig.Cost.Circuit.circuitIr
    IO.println s!"\n=== cost, block {b.number}, cost model {P.calibration}; whole paths as lowered: 3.93M AND + 41,668 mul rows, 33.1M distinct-template terms ==="
    let ratio : Float := 33.1e6 / (distinctInstrs b.paths).toFloat
    IO.println s!"verifier terms per distinct-template instruction (whole paths 33.1M / {fmt (distinctInstrs b.paths)}): {ratio}"
    for (ru, bk) in b.books do
      let s (f : Exec → Nat) := bk.execs.foldl (fun a e => a + f e) 0
      let mem := s (·.rdWords) + s (·.wrWords)
      let terms := (distinctInstrs bk).toFloat * ratio
      IO.println s!"{ru.name}: links {fmt (s (·.links))} ({fmt (s (·.inPorts))} linked words); memory table entries {fmt mem} words {secs (tablePs P mem)} s (3 AND rows + 2 committed words each); verifier terms (estimate) {terms / 1e6}M = {terms * P.verifierPerTerm.toFloat / 1e12} s"
      IO.println s!"   members (distinct keys) {fmt bk.distinct.size}, linked member pairs {fmt bk.pairs.size} (at the verifier's {P.verifierPerLink.toFloat / 1e9} ms a link if a link is a pair: {(bk.pairs.size * P.verifierPerLink).toFloat / 1e12} s); lanes by stride (lane words: form C gadget words of the segment + 4 per in port):"
      bk.hist.print "      "
    let fc := b.formC
    IO.println s!"form C: members (distinct gadgets: byte and literal operands) {fmt fc.members.size}, linked member pairs {fmt fc.pairs.size}; lanes by stride (gadget words + 4 per port):"
    fc.hist.print "   "
    let (cm, op, lk) := fc.hist.prover
    for eo in [false, true] do
      let x := fc.extra eo
      let ands := fc.c1.ands + fc.expCost.ands + x.ands
      let muls := fc.c1.muls + fc.expCost.muls + x.muls
      let memE := fc.memRd + fc.memWr + fc.rmwRd
      let ps := ands * P.perRow + muls * P.perMulRow + tablePs P memE + cm + op + lk
      IO.println s!"CORRECTED form C1 ({if eo then "size gadget on expanding instructions alone" else "size gadget on every memory instruction"}): {fmt ands} AND {secs (ands * P.perRow)} s + {fmt muls} mul rows {secs (muls * P.perMulRow)} s, {fmt memE} table entries {secs (tablePs P memE)} s, lanes' commitment, opening and links {secs (cm + op + lk)} s (linear terms not counted); {secs ps} s. Whole paths over it: AND {3.93e6 / ands.toFloat}, mul {41668.0 / muls.toFloat}"
  return 0

/-! ## Segment templates, lifted and lowered -/

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl Dsig.Compiler.SlabGadgets PanZk.Zkvm.Word256

/-! ### Where a template's rows go

`breakdown P` replays `lowerPath P` (`pathBodyH`'s steps in its order, one memo) one node at a
time: every distinct node of the definitions, conditions, outputs and storage records is lowered
after its operands (`postOrder`), so its own rows are the difference `compileE` makes when its
operands are already in the memo, and are counted under its kind (`nodeClass`); then each
condition's check and each published word's equality rows, the latter by what the word is
(`outClass`) and where it goes (a storage write, a handed-out stack word, a written memory word,
the ending's data). The parts sum to the circuit `lowerPath P` builds (`TStat` counts it
separately; the run reports any difference). -/

/-- The operands of a node: its arguments, a storage read's keys and values written before it,
a byte string's words. -/
def exprKids : Sym.Expr → List Sym.Expr
  | .op1 _ a => [a]
  | .op2 _ a b => [a, b]
  | .op3 _ a b c => [a, b, c]
  | .load h x => h.kvs ++ [x]
  | .keccak d => d.exprs
  | .word d => d.exprs
  | _ => []

unsafe def postOrderImpl (roots : List Sym.Expr) : Array Sym.Expr := Id.run do
  let mut seen : Std.HashSet USize := {}
  let mut out : Array Sym.Expr := #[]
  for r in roots do
    let mut stack : List (Sym.Expr × Bool) := [(r, false)]
    for _ in [0:100000000] do
      match stack with
      | [] => break
      | (e, done) :: rest =>
        stack := rest
        let k := ptrAddrUnsafe e
        if seen.contains k then continue
        if done then
          seen := seen.insert k
          out := out.push e
        else
          stack := (exprKids e).map (·, false) ++ (e, true) :: stack
  return out

/-- The distinct nodes (by pointer) of `roots`, each after its operands. -/
@[implemented_by postOrderImpl]
opaque postOrder (roots : List Sym.Expr) : Array Sym.Expr

/-- Lower the nodes of `roots` one at a time, counting each node's own rows by its kind (a Keccak
term's permutation rows apart). -/
def lowerNodes (L : Sym.Loads) (roots : List Sym.Expr) (memo : Sym.Memo) (s : SlabSt) (b : Brk) :
    Sym.Memo × SlabSt × Brk :=
  (postOrder roots).foldl (fun (memo, s, b) e =>
    -- atoms are left to the node that reads them (a byte string's call data base is not one of
    -- the operands `compileData` lowers)
    let isAtom : Bool := match e with
      | .op1 .. | .op2 .. | .op3 .. | .keccak _ | .word _ | .load .. => false
      | .arg (.lit _) _ => true
      | .arg .. => false
      | _ => true
    if isAtom
    then (memo, s, b) else
    let ((_, memo'), s') := (Sym.compileE L memo e).run s
    let c := Sym.Cost.delta s s'
    let b := match e with
      | .keccak d =>
        -- a Keccak term equal to one lowered before is found in the memo and costs nothing
        let p := if c.ands = 0 then 0 else PanZk.Keccak.Keccak256Slab.k256Blocks d.size
        -- the key lifts each permutation to a call (`KeccakCall.liftKeccak`): its 600 rows and 575
        -- interior words leave the circuit, its 25 input and 25 output words stay as the call's ports
        let kf : Sym.Cost := ⟨625 * p, 600 * p, 0, 0⟩
        (b.bump "Keccak-f call ports (25 input and 25 output words each)" ⟨50 * p, 0, 0, 0⟩).bump (nodeClass e)
          ⟨c.words - kf.words, c.ands - kf.ands, c.muls, c.pubs⟩
      | _ => b.bump (nodeClass e) c
    (memo', s', b)) (memo, s, b)

/-- What a published word is. -/
def outClass : Sym.Expr → String
  | .obs i => if i < Seg.ownBase then "an entry stack word" else "computed"
  | .word (.mem ..) => "a memory read"
  | .lit _ => "a literal"
  | .arg .. | .env _ | .rdsize _ => "a call data or context atom"
  | _ => "computed"

/-- Lower `e` through the memo node by node and assert it equal to the chunk `ch`, counting the
assertion under `what`. -/
def checkOut (L : Sym.Loads) (what : String) (e : Sym.Expr) (ch : List SlabLin)
    (st : Sym.Memo × SlabSt × Brk) : Sym.Memo × SlabSt × Brk :=
  let (m, s1, b) := lowerNodes L [e] st.1 st.2.1 st.2.2
  let ((ls, m), s1') := (Sym.compileE L m e).run s1
  let b := b.bump "an atom without a published word (not lowered)" (Sym.Cost.delta s1 s1')
  let (_, s2) := (Sym.assertLins ls ch).run s1'
  (m, s2, b.bump what (Sym.Cost.delta s1' s2))

/-- **Where a path circuit's rows go.** `nW`: the outputs that are storage writes (key and value);
`nHand`: the handed-out stack words of a cut (`none` where the template ends the frame). -/
def breakdown (P : Sym.PathSpec) (nW : Nat) (nHand : Option Nat) : Brk := Id.run do
  let (pub, s0) := (allocPubVec P.size).run SlabSt.empty
  let L := P.loadsOf pub.words
  let mut st : Sym.Memo × SlabSt × Brk :=
    ({ ins := Sym.mkIns pub.words 0 P.plan.base }, s0, ({} : Brk).bump "public words" (Sym.Cost.ofSt s0))
  for (i, e) in P.defs do
    let (m, s, b) := lowerNodes L [e] st.1 st.2.1 st.2.2
    let ((ls, m), s') := (Sym.compileE L m e).run s
    st := (m.add (.obs i) ls [], s', b.bump "an atom without a published word (not lowered)" (Sym.Cost.delta s s'))
  for (c, d) in P.conds do
    let (m, s1, b) := lowerNodes L [c] st.1 st.2.1 st.2.2
    let ((ls, m), s1') := (Sym.compileE L m c).run s1
    let b := b.bump "an atom without a published word (not lowered)" (Sym.Cost.delta s1 s1')
    let s1 := s1'
    let (_, s2) := (do
      let f ← isZeroW ls
      emitRow (SlabAndRow.eqLin f (SlabLin.const (if d then 0#64 else 1#64))) : SlabM Unit).run s1
    st := (m, s2, b.bump "condition checks" (Sym.Cost.delta s1 s2))
  let mut j := 0
  for (e, ch) in Sym.mkIns pub.words (P.nb + 2 * P.nl) P.outs do
    let place := if j < nW then "a storage write" else match nHand with
      | some h => if j - nW < h then "a handed-out stack word" else "a written memory word"
      | none => "the ending's data"
    st := checkOut L s!"publish {place}: {outClass e}" e ch st
    j := j + 1
  for (k, kc, _) in L.st do
    st := checkOut L "storage record keys" k kc st
  for (e, ch) in Sym.mkIns pub.words P.nf P.fins do
    st := checkOut L "storage record writes" e ch st
  return st.2.2

/-- A lowered template's size, and where its rows go when asked. -/
structure TStat where
  ands : Nat := 0
  muls : Nat := 0
  terms : Nat := 0
  words : Nat := 0
  brk : Brk := {}
  /-- Rows no witness satisfies (`Sym.failRow`: an operation the lowering does not take). -/
  fails : Nat := 0
  /-- Keccak-f calls of the lifted circuit (`KeccakCall.liftKeccak`). -/
  calls : Nat := 0
  /-- Circuits the lift refused (kept with their permutations as rows). -/
  refused : Nat := 0
  /-- Memory table records: reads (`PathSpec.nm`) and writes (`Seg.memRecs`). -/
  mreads : Nat := 0
  mwrites : Nat := 0
  /-- The key's terms that read each entry stack word, by entry depth (`entryTerms`). -/
  portTerms : Array Nat := #[]
  /-- Keys whose public words are not as many as their circuit's (their `portTerms` are unknown). -/
  portsUnknown : Nat := 0
  /-- Range requests (`PathSpec.nr`: Keccak-256 of a memory range of a length word). -/
  reqs : Nat := 0
deriving Inhabited

def addArr (a b : Array Nat) : Array Nat :=
  (Array.range (max a.size b.size)).map fun i => a.getD i 0 + b.getD i 0

def TStat.add (a b : TStat) : TStat :=
  ⟨a.ands + b.ands, a.muls + b.muls, a.terms + b.terms, a.words + b.words, Brk.merge a.brk b.brk,
    a.fails + b.fails, a.calls + b.calls, a.refused + b.refused, a.mreads + b.mreads, a.mwrites + b.mwrites,
    addArr a.portTerms b.portTerms, a.portsUnknown + b.portsUnknown, a.reqs + b.reqs⟩

/-- The terms of the key `k` (the circuit `c` of the spec `P`, eliminated) that read each entry
stack word, by entry depth: an entry word is a chunk `j` of the spec's base that is `obs i` with
`i < Seg.ownBase` (depth `i`), its four public words `4 j .. 4 j + 3` in `c` and the same positions
of `k`'s public words; and 1 where `k` has not as many public words as `c` (no terms counted). -/
def entryTerms (P : Sym.PathSpec) (c k : SlabCircuit) : Array Nat × Nat := Id.run do
  let pw := k.pubIoWords.toArray
  if pw.size != c.pubIoWords.length then return (#[], 1)
  let mut depthOf : Std.HashMap Nat Nat := {}
  let mut d := 0
  for e in P.plan.base, j in [0:P.plan.base.length] do
    if let .obs i := e then
      if i < Seg.ownBase then
        d := max d (i + 1)
        for q in [0:4] do
          if let some w := pw[4 * j + q]? then depthOf := depthOf.insert w i
  let mut out := Array.replicate d 0
  for r in k.andRows do
    for l in [r.a, r.b, r.c] do
      for (w, _) in l.terms do
        if let some i := depthOf[w]? then out := out.modify i (· + 1)
  return (out, 0)

/-- The key of a branch-free template tree (`Sym.keyOf` of its path circuit: Keccak-f permutations
as calls, then linear elimination, as `segKey` is) and the key's terms on each entry word
(`entryTerms`); with `brk`, the `breakdown` of its path circuit before elimination; and `f` of the
spec, its path circuit and the key's base (the path circuit where the Keccak lift refuses). -/
def lowerTmplWith {α : Type} (f : Sym.PathSpec → SlabCircuit → SlabCircuit → α) (t : Sym.Tree)
    (nHand : Option Nat) (cut : Option (Sym.Stuck × Nat)) (nw : Nat) (brk : Bool) (sp : Sym.MemShape := []) :
    TStat × Option α :=
  match t.walk t.lanes with
  | some (cs, t') =>
    let P := match cut with
      | some (st, depth) => Seg.cutSpec sp cs t' st depth
      | none => Sym.specOf cs t' [] false [] [] sp
    let cc := ((Sym.lowerPath P).run SlabSt.empty).2.toCircuit
    let fails := (cc.andRows.filter (· == Sym.failRow)).length
    let bk := if brk then breakdown P (2 * t'.allWrites.length) nHand else {}
    let terms (c : SlabCircuit) := c.andRows.foldl (fun a r => a + r.a.terms.length + r.b.terms.length + r.c.terms.length) 0
    match PanZk.Keccak.KeccakCall.liftKeccak cc with
    | some _ =>
      let c1 := Sym.keyOf cc
      let (pt, pu) := entryTerms P cc c1.base
      (⟨c1.base.andRows.length, c1.base.mulRows.length, terms c1.base, c1.base.numWords, bk, fails,
        (c1.calls.map (·.instances)).sum, 0, P.nm, nw, pt, pu, P.nr⟩, some (f P cc c1.base))
    | none =>
      let (pt, pu) := entryTerms P cc cc
      (⟨cc.andRows.length, cc.mulRows.length, terms cc, cc.numWords, bk, fails, 0, 1, P.nm, nw, pt, pu, P.nr⟩,
        some (f P cc cc))
  | none => ({}, none)

/-- `lowerTmplWith` without the extra value. -/
def lowerTmpl (t : Sym.Tree) (nHand : Option Nat) (cut : Option (Sym.Stuck × Nat)) (nw : Nat) (brk : Bool)
    (sp : Sym.MemShape := []) : TStat :=
  (lowerTmplWith (fun _ _ _ => ()) t nHand cut nw brk sp).1

/-- The first branch along a tree's spine: its condition's shape and which side is `invalid`. -/
def firstBranch : Sym.Tree → String
  | .charge _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k | .eff _ _ _ k
  | .extcopy _ _ _ k | .call _ _ _ _ _ _ k | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k
  | .callR _ _ _ _ _ k => firstBranch k
  | .branch c nz z =>
    let cond := match c with
      | .op2 .lt (.rdsize _) (.lit _) => "RETURNDATACOPY bounds"
      | .lit _ => "a literal" | .obs _ => "an entry or observed word" | .op2 o _ _ => s!"{repr o}"
      | .op1 o _ => s!"{repr o}" | _ => "another expression"
    let side := match nz, z with | .invalid, _ => ", nonzero side invalid" | _, .invalid => ", zero side invalid" | _, _ => ""
    s!"branch on {cond}{side}"
  | _ => "none"

/-- The leaf at the end of a branch-free tree's spine. -/
def leafKind : Sym.Tree → String
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k | .eff _ _ _ k
  | .extcopy _ _ _ k | .call _ _ _ _ _ _ k => leafKind k
  | .ret .. => "ret" | .revert .. => "revert" | .stop => "stop" | .selfdestruct .. => "selfdestruct"
  | .invalid => "invalid" | .branch .. => "branch"
  | .growR .. => "a range node (charge over a length word)" | .logR .. => "a range node (LOG)"
  | .callR .. => "a range node (call)" | .retR .. => "a range node (RETURN)"
  | .revertR .. => "a range node (REVERT)"

/-- Why a template tree has no key: `Seg.planTree`'s checks in its order (a walk without
directions, an ending, at a cut the ending's data, `cutOk`, `recsOk`; where the block ends the frame
`snapOk`), then a lowered row no witness satisfies; `none` where the template has a key a witness
can satisfy (`fails` is the circuit's count of `Sym.failRow`). -/
def keyWhy (t : Sym.Tree) (cut : Option (Sym.Stuck × Nat)) (fails : Nat) (sp : Sym.MemShape := []) : Option String :=
  match t.walk t.lanes with
  | none => some s!"no walk: {firstBranch t}"
  | some (cs, t') => match t'.ends with
    | none => some s!"no ending: {leafKind t'}"
    | some (_, d, _) =>
      let refused := match cut with
        | none => if Seg.snapOk (Sym.specOf cs t' [] false [] [] sp) then none else some "snapOk: a record or request not of the entry memory"
        | some (st, depth) =>
          if !(decide (d = Seg.cutData sp st.state depth)) then some "the ending's data is not the cut's"
          else if !(decide (Seg.memRoot st.state.mem = .entry 0)) then some "cutOk: the cut memory is not over the entry memory"
          else if !Seg.cutOk sp st.state.mem then some "cutOk: a record displacement not below 2^127"
          else if !Seg.recsOk (Seg.cutSpec sp cs t' st depth) st.state.mem then
            some "recsOk: a record or request not of a prefix of the cut memory"
          else none
      match refused with
      | some r => some r
      | none => if fails = 0 then none else some "a row no witness satisfies"

/-- A segment template: its tree and the number of stack words it hands out at its cut (`none`
where it ends the frame), or why the block has none. -/
inductive Tmpl where
  | tree (key : UInt64) (t : Sym.Tree) (nHand : Option Nat) (ms : List Sym.Expr) (nw : Nat)
      (cut : Option (Sym.Stuck × Nat))
  | stop (why : String) (pc : Nat) (pos : Option Nat)

def tmplOf (cfg : Sym.Cfg) (c : Sym.Code) (start : Nat) : Tmpl :=
  let depth := Seg.segDepth c.getOp start
  match Seg.segLift cfg c.getOp c.jumpOk start depth with
  | .ok t => .tree (treeKey false 7 t) t none [] 0 none
  | .error st =>
    if st.why == .fuel then
      let t := st.pre (Seg.cutLeaf [] st.state depth)
      .tree (treeKey false 7 t) t (some (Seg.pubWords 0 depth st.state.stack).length) (Seg.memBases st.state.mem) (Seg.memRecs [] st.state.mem).length (some (st, depth))
    else .stop (stopKey st) st.pc (match st.why with | .literal p => some p | _ => none)

/-- The block's own observations as the lifter numbers them, lifting the block at `start` one
instruction at a time from the segment entry at base 0 (as `TxSegs.instWords` numbers an
instance's): each observation's number and the instruction of the block, counted from its first,
that returned it. The block's closing `JUMP` or `JUMPI` observes nothing and is not lifted. -/
def ownObs (cfg : Sym.Cfg) (c : Sym.Code) (start : Nat) : List (Nat × Nat) := Id.run do
  let mut σ := Seg.segEntry start (Seg.segDepth c.getOp start)
  let mut out : Array (Nat × Nat) := #[]
  for q in [0:Seg.blockLen c.getOp start] do
    match Sym.lift cfg c.getOp c.jumpOk none 1 σ with
    | .ok _ => break
    | .error s =>
      if s.why != .fuel then break
      for k in [σ.obs:s.state.obs] do out := out.push (k, q)
      σ := s.state
  return out.toList

/-- An execution's environment at its block's entry, as a template instance at base 0 reads it: its
stack words as the handed-in words, its memory as the snapshot, its return data; each of the
block's own observations (`ownObs`, `own`) the word the run's instruction left on the stack and
the return data it made (the block's entry `r` is instruction `i` of the frame's run `runs`). -/
def execEnv (ctx : CallContext) (r : Frame.Running) (runs : Array Frame.Running) (i : Nat)
    (own : List (Nat × Nat)) : Sym.Env :=
  let st := r.state.machine.stack
  let stepOf (n : Nat) : Option (Frame.Running × Frame.Running) :=
    (own.lookup n).bind fun q => match runs[i + q]?, runs[i + q + 1]? with
      | some r0, some r1 => some (r0, r1)
      | _, _ => none
  { ctx, store := fun _ => 0,
    obs := fun n => if n < Seg.ownBase then st.getD n 0 else ((stepOf n).bind fun (_, r1) => r1.state.machine.stack.head?).getD 0,
    rd := fun n => if n < Seg.ownBase then r.state.machine.returnData else ((stepOf n).map fun (r0, r1) => Sym.runBytes r0 r1).getD [],
    mem := fun _ k => mb r.state.machine.memory k, msize := fun _ => r.state.machine.memory.size }

/-- The template tree of a shape: at a cut, the tree before the cut followed by the shape's cut leaf. -/
def shapeTree (t : Sym.Tree) (cut : Option (Sym.Stuck × Nat)) (sp : Sym.MemShape) : Sym.Tree :=
  match cut with
  | some (st, depth) => st.pre (Seg.cutLeaf sp st.state depth)
  | none => t

/-- Per distinct template: instances, instances with a link, linked ports. -/
structure TUse where
  n : Nat := 0
  linked : Nat := 0
  ports : Nat := 0
deriving Inhabited

structure LiftBook where
  execs : Nat := 0
  instrs : Nat := 0
  covered : Nat := 0
  coveredInstrs : Nat := 0
  stops : Std.HashMap String Nat := {}
  starts : Std.HashSet (Nat × Nat) := {}
  shapes : Std.HashSet (Nat × Nat × Nat) := {}
  /-- Distinct templates of this block with their size. -/
  tmpls : Std.HashMap UInt64 TStat := {}
  /-- Per (code, start) the template key, or none. -/
  lifted : Std.HashMap (Nat × Nat × Nat × Nat) (Option UInt64) := {}
  /-- Per (code, start) its block's own observations (`ownObs`). -/
  own : Std.HashMap (Nat × Nat × Nat × Nat) (List (Nat × Nat)) := {}
  /-- Rows of the executions' instances. -/
  inst : TStat := {}
  /-- Executions whose stack is shallower than the block's depth or leaves no room for it. -/
  shallow : Nat := 0
  /-- Form C over the covered executions' instructions, and over one execution of each distinct
  template. -/
  fcCov : FormC := {}
  fcTmpl : FormC := {}
  cache : CostCache := {}
  use : Std.HashMap UInt64 TUse := {}
  /-- Memory table words (read and written) of the covered executions. -/
  table : Nat := 0
  /-- Linked member pairs (producing (code, start), consuming (code, start)) of every execution. -/
  pairs : Std.HashSet (UInt64 × UInt64) := {}
  /-- Templates with no key (`keyWhy`), and the covered executions and their instructions of each
  reason. -/
  noKey : Std.HashMap UInt64 String := {}
  noKeyLanes : Std.HashMap String (Nat × Nat) := {}
  /-- Covered executions whose template has no word (nothing to check), by block length, last
  instruction and stack depth change. -/
  emptyLanes : Std.HashMap String Nat := {}
  /-- Per (code, start) whose template stops at an operand that must be a literal: the stop, its
  pc and the operand's position. -/
  stopAt : Std.HashMap (Nat × Nat × Nat × Nat) (String × Nat × Nat) := {}
  /-- The words the executions have at those operands: per (stop, code, start), each value's count. -/
  stopVals : Std.HashMap (String × Nat × Nat) (Std.HashMap Nat Nat) := {}
  /-- Per template (code, start) key: its tree and cut, and its computed memory bases with the words
  its shape names (`Seg.shapeWordsOf`). The distinct templates (`tmpls`) are keyed by template and
  the offsets of its shape words. -/
  tdefs : Std.HashMap UInt64 (Sym.Tree × Option Nat × Nat × Option (Sym.Stuck × Nat) × List Sym.Expr × List Sym.Expr) := {}
  /-- The shapes each template takes. -/
  shapesOf : Std.HashMap UInt64 (Std.HashSet UInt64) := {}
  /-- Executed computed memory bases (each distinct base of an executed template once per
  execution), those whose offset in its word is not zero at run time, and the offsets' histogram. -/
  baseAcc : Nat := 0
  baseNZ : Nat := 0
  offHist : Std.HashMap Nat Nat := {}
deriving Inhabited

/-- Lift and lower every executed basic block of a frame; `segs` are the frame's rule-A segment
executions (`frameSegs .bb`), in the same order as its executed blocks. -/
def liftFrame (feats : List Sym.Feature) (tables : Std.HashMap Nat Sym.Code) (lb : LiftBook) (h : Nat)
    (fr : FrameRec) (segs : Array Exec) : LiftBook × Std.HashMap Nat Sym.Code := Id.run do
  let code := fr.ctx.code
  let (c, tables) := match tables[h]? with
    | some c => (c, tables)
    | none => let c := table code; (c, tables.insert h c)
  let cfg : Sym.Cfg := { features := feats, code := some c }
  let mut lb := lb
  let mut i := 0
  let mut x := 0
  let runs := fr.runs
  let opAt (j : Nat) : Option Jaune.Op := (runs[j]?).bind (·.getOp)
  while i < runs.size do
    -- the executed basic block from instruction i
    let some r := runs[i]? | break
    let start := r.pc
    let mut j := i + 1
    let mut pj := match r.getOp with | some (.jump .jump) | some (.jump .jumpi) => true | _ => false
    while j < runs.size && !pj && !(match opAt j with | some (.jump .jumpdest) => true | _ => false) do
      pj := match opAt j with | some (.jump .jump) | some (.jump .jumpi) => true | _ => false
      j := j + 1
    let n := j - i
    let d := r.state.machine.stack.length
    let m := r.state.machine.memory.size
    lb := { lb with execs := lb.execs + 1, instrs := lb.instrs + n, starts := lb.starts.insert (h, start),
                    shapes := lb.shapes.insert (h, start, m) }
    let k := (h, start, 0, 0)
    let (fc, cache, _) := formCRange lb.cache fr i j
    lb := { lb with cache }
    let key ← match lb.lifted[k]? with
      | some key => pure key
      | none =>
        match tmplOf cfg c start with
        | .tree key t nHand _ nw cut =>
          if !lb.tdefs.contains key then
            let (bs, ws) := Seg.shapeWordsOf (Seg.segDepth c.getOp start) t (cut.map (·.1))
            lb := { lb with tdefs := lb.tdefs.insert key (t, nHand, nw, cut, bs, ws), fcTmpl := lb.fcTmpl.add fc }
          lb := { lb with lifted := lb.lifted.insert k (some key), own := lb.own.insert k (ownObs cfg c start) }
          pure (some key)
        | .stop why pc pos =>
          if let some p := pos then lb := { lb with stopAt := lb.stopAt.insert k (why, pc, p) }
          lb := { lb with lifted := lb.lifted.insert k none, stops := lb.stops.insert why (lb.stops.getD why 0 + 1) }
          pure none
    let fits := Seg.segDepth c.getOp start ≤ d && d + Seg.blockLen c.getOp start ≤ 1024
    if !fits then lb := { lb with shallow := lb.shallow + 1 }
    if key.isNone then
      if let some (why, pc, p) := lb.stopAt[k]? then
        -- the execution's word at the operand the template needed as a literal
        let mut q := i
        while q < j && (runs[q]?.map (·.pc)) != some pc do q := q + 1
        if let some w := (runs[q]?).bind (·.state.machine.stack[p]?) then
          let kk := (why, h, start)
          let m := lb.stopVals.getD kk {}
          lb := { lb with stopVals := lb.stopVals.insert kk (m.insert w.toNat (m.getD w.toNat 0 + 1)) }
    -- the instance's shape: its template's shape words with their offsets in its run
    let mut skey : Option UInt64 := none
    if let some tk := key then
      if let some (t, nHand, nw, cut, bs, ws) := lb.tdefs[tk]? then
        let env := execEnv fr.ctx r runs i (lb.own.getD k [])
        let sp := Seg.shapeIn ws env
        let sk := mixHash tk (hash (sp.map (·.2)))
        if !lb.tmpls.contains sk then
          let tsp := shapeTree t cut sp
          lb := { lb with tmpls := lb.tmpls.insert sk (lowerTmpl tsp nHand cut nw true sp) }
          if let some why := keyWhy tsp cut ((lb.tmpls[sk]?).map (·.fails) |>.getD 0) sp then
            lb := { lb with noKey := lb.noKey.insert sk why }
        if fits then
          let mut hist := lb.offHist
          let mut nz := 0
          for bv in Seg.evals env bs do
            let v := bv.toNat % 32
            hist := hist.insert v (hist.getD v 0 + 1)
            if v != 0 then nz := nz + 1
          lb := { lb with shapesOf := lb.shapesOf.insert tk ((lb.shapesOf.getD tk {}).insert sk),
                          baseAcc := lb.baseAcc + bs.length, baseNZ := lb.baseNZ + nz, offHist := hist }
        skey := some sk
    let key := skey
    if let some key := (if fits then key else none) then
      let e := segs.getD x { key := 0 }
      let u := lb.use.getD key {}
      lb := { lb with covered := lb.covered + 1, coveredInstrs := lb.coveredInstrs + n,
                      inst := lb.inst.add ((lb.tmpls[key]?).getD {}), fcCov := lb.fcCov.add fc,
                      use := lb.use.insert key { n := u.n + 1, linked := u.linked + (if e.links > 0 then 1 else 0),
                                                 ports := u.ports + e.inPorts },
                      table := lb.table + e.rdWords + e.wrWords }
      if let some why := lb.noKey[key]? then
        let (e, ins) := lb.noKeyLanes.getD why (0, 0)
        lb := { lb with noKeyLanes := lb.noKeyLanes.insert why (e + 1, ins + n) }
      if ((lb.tmpls[key]?).map (·.words)).getD 1 == 0 then
        let last := match opAt (j - 1) with
          | some (.jump .jump) => "JUMP" | some (.jump .jumpi) => "JUMPI" | some (.jump .jumpdest) => "JUMPDEST"
          | some (.halt _) => "a halt" | _ => "another instruction"
        let why := s!"{n} instructions, the last {last}, stack {d} -> {((runs[j]?).map (·.state.machine.stack.length)).getD 0}"
        lb := { lb with emptyLanes := lb.emptyLanes.insert why (lb.emptyLanes.getD why 0 + 1) }
    i := j
    x := x + 1
  return (lb, tables)

def walkLift (dir : System.FilePath) : IO (Nat × LiftBook) := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  let ref ← IO.mkRef (({} : LiftBook), ({} : Std.HashMap Nat Sym.Code))
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (_ : TxRun) (acc : Acc) => do
      for fr in acc.frames do
        if !fr.ranCode || fr.ctx.code.size == 0 then continue
        let (lb, tables) ← ref.get
        let h := keccakNat fr.ctx.code
        let (_, cache, iw) := formCFrame lb.cache fr
        let segs := frameSegs .bb h fr iw
        let lb := { lb with cache, pairs := segs.foldl (fun s e => e.linkKeys.foldl (fun s k => s.insert (k, e.key)) s) lb.pairs }
        ref.set (liftFrame feats tables lb h fr segs)
  return (r.number, (← ref.get).1)

/-- A whole contract's library: every static block, lifted at its depth, lowered. Blocks counted, templates, stops, rows, terms. -/
def library (feats : List Sym.Feature) (code : ByteArray) : Nat × Nat × Nat × TStat × Std.HashMap String Nat :=
  let c := table code
  let cfg : Sym.Cfg := { features := feats, code := some c }
  let starts := Seg.blockStarts c.getOp code.size
  starts.foldl (fun (nb, nt, instrs, st, stops) start =>
    let n := Seg.blockLen c.getOp start
    match tmplOf cfg c start with
    | .tree _ t nHand _ nw cut => (nb + 1, nt + 1, instrs + n, st.add (lowerTmpl t nHand cut nw false), stops)
    | .stop why _ _ => (nb + 1, nt, instrs, st, stops.insert why (stops.getD why 0 + 1))) (0, 0, 0, {}, {})

def printBrk (rows : List (String × Sym.Cost × Sym.Cost)) : IO Unit := do
  IO.println "   source | templates' instances: AND, mul, words | form C on the same instructions: AND, mul, words"
  let rows := rows.toArray.qsort fun a b => a.2.1.ands + 23 * a.2.1.muls > b.2.1.ands + 23 * b.2.1.muls
  for (k, a, c) in rows do
    IO.println s!"   {k}\t{fmt a.ands}\t{fmt a.muls}\t{fmt a.words}\t|\t{fmt c.ands}\t{fmt c.muls}\t{fmt c.words}"

/-- The rule-A block as one flat batch: each distinct template a member whose instances are its
lanes (`Dsig.Cost.Circuit.circuitIr`), links at the measured price, the memory table at its
per-access estimate, the verifier at 37 ns per distinct-template term. -/
def flatBatch (lb : LiftBook) (prev : Array (Std.HashMap UInt64 TStat)) (pairs : Nat) : IO Unit := do
  let P := Dsig.Cost.Circuit.circuitIr
  let mut rowsPs : Nat := 0
  let mut hist : Hist := {}
  for (k, t) in lb.tmpls.toList do
    let u := lb.use.getD k {}
    rowsPs := rowsPs + u.n * (t.ands * P.perRow + t.terms * P.perTerm + t.muls * P.perMulRow)
    let kk := Nat.log2 (Dsig.Cost.Circuit.stride (max t.words 1))
    let (a, b, c, d) := hist.getD kk (0, 0, 0, 0)
    hist := hist.insert kk (a + u.n, b + u.linked, c + u.ports, d + u.n * t.words)
  let (cm, op, lk) := hist.prover
  let terms := lb.tmpls.fold (fun a _ t => a + t.terms) 0
  let held (n : Nat) : Nat := lb.tmpls.fold (fun a k t =>
    if (prev.extract (prev.size - min n prev.size) prev.size).any (·.contains k) then a + t.terms else a) 0
  let tab := tablePs P lb.table
  let total := rowsPs + cm + op + lk + tab
  let scale := lb.instrs.toFloat / (max lb.coveredInstrs 1).toFloat
  IO.println s!"flat batch, rule A ({fmt lb.tmpls.size} members, {fmt lb.covered} lanes covering {pct lb.coveredInstrs lb.instrs} of the instructions), cost model {P.calibration}: rows, terms and mul rows {secs rowsPs} s; commitment {secs cm} s; opening of the one table {secs op} s; links {secs lk} s; memory table {fmt lb.table} words {secs tab} s; total {secs total} s, scaled to every instruction x{scale}: {secs total * scale} s"
  IO.println s!"   verifier: {fmt terms} distinct-template terms, {terms * P.verifierPerTerm |> secs} s; linked member pairs (code, start) {fmt pairs}, at {P.verifierPerLink.toFloat / 1e9} ms a link if a link is a pair: {secs (pairs * P.verifierPerLink)} s; held by a cache of the previous block {fmt (held 1)} terms, of the previous two {fmt (held 2)} (blocks run before this one in this invocation)"
  IO.println "   template lanes by stride (instances' template words):"
  hist.print "      "

def runLift (contracts : System.FilePath) (dirs : List String) : IO UInt32 := do
  let mut prev : Array (Std.HashMap UInt64 TStat) := #[]
  let mut feats : List Sym.Feature := []
  if let some d := (← IO.getEnv "SEGCOST_FEATS_FROM") then feats := features (← load d).fork
  for d in dirs do
    let t0 ← IO.monoMsNow
    let (num, lb) ← walkLift d
    let r ← load d
    feats := features r.fork
    let tot := lb.tmpls.fold (fun a _ v => a.add v) ({} : TStat)
    let seen := lb.tmpls.fold (fun (a : Nat × TStat) k v => if prev.any (·.contains k) then (a.1 + 1, a.2.add v) else a) (0, {})
    IO.println s!"\n=== block {num}: basic-block templates lifted (Seg.segLift) and lowered, {(← IO.monoMsNow) - t0} ms ==="
    IO.println s!"executions {fmt lb.execs} ({fmt lb.instrs} instructions); with a code-only template {fmt lb.covered} ({fmt lb.coveredInstrs} instructions, {pct lb.coveredInstrs lb.instrs})"
    IO.println s!"distinct (code, start) {fmt lb.starts.size}; (code, start, entry msize) {fmt lb.shapes.size}; (code, start) lifted {fmt lb.lifted.size}; executions shallower than their block's depth {fmt lb.shallow}"
    IO.println s!"distinct templates {fmt lb.tmpls.size}: {fmt tot.ands} AND rows, {fmt tot.muls} mul rows, {fmt tot.terms} terms, {fmt tot.words} words (the receiver's key work); seen in an earlier block {fmt seen.1} templates, {fmt seen.2.terms} terms"
    IO.println s!"instances (each covered execution its template's circuit, sharing lost at cuts): {fmt lb.inst.ands} AND rows, {fmt lb.inst.muls} mul rows, {fmt lb.inst.words} words"
    IO.println s!"Keccak-f calls (the keys' permutations, KeccakCall.liftKeccak): {fmt tot.calls} in the distinct templates, {fmt lb.inst.calls} in the instances; circuits the lift refused: {fmt tot.refused}"
    IO.println s!"memory table records of the instances (FrameMem.frameOps): {fmt lb.inst.mreads} entry reads, {fmt lb.inst.mwrites} cut writes; range requests (Keccak-256 of a length word, PathSpec.nr): {fmt lb.inst.reqs} in the instances"
    IO.println s!"rows no witness satisfies (Sym.failRow): {fmt tot.fails} in the distinct templates ({fmt (lb.tmpls.fold (fun a _ v => if v.fails > 0 then a + 1 else a) 0)} templates), {fmt lb.inst.fails} in the instances"
    let bt := lb.inst.brk.total
    IO.println s!"   breakdown (the path circuits with Keccak-f as calls, before linear elimination) sums to {fmt bt.ands} AND, {fmt bt.muls} mul, {fmt bt.words} words; the keys after elimination: {fmt lb.inst.ands}, {fmt lb.inst.muls}, {fmt lb.inst.words}"
    IO.println "WHERE THE INSTANCES' ROWS GO (sum over covered executions), beside form C (C1) on the same executed instructions:"
    let fcx := lb.fcCov
    let fcRows : List (String × Sym.Cost) := fcx.byOp.toList ++
      [("condition checks", Sym.Cost.scale fcx.jumpis Sym.condCheckCost),
       ("memory size gadget (every memory instruction)", Sym.Cost.scale fcx.memInstrs expansionCost),
       ("memory alignment and byte assembly", addCost (Sym.Cost.scale fcx.alignedData alignCheckCost)
          ((([Sym.Cost.scale fcx.asmRdC asmRdConstCost, Sym.Cost.scale fcx.asmRdD asmRdDataCost,
             Sym.Cost.scale (fcx.asmWrC / 2) asmWrConstCost, Sym.Cost.scale (fcx.asmWrD / 2) asmWrDataCost,
             Sym.Cost.scale fcx.byteC byteConstCost, Sym.Cost.scale fcx.byteD byteDataCost]).foldl addCost {}))),
       ("Keccak input layout and digest", fcx.kecLay)]
    let keys := (lb.inst.brk.toList.map (·.1) ++ fcRows.map (·.1)).eraseDups
    printBrk (keys.map fun k => (k, lb.inst.brk.getD k {}, (fcRows.lookup k).getD {}))
    let fcT := addCost (addCost fcx.c1 fcx.expCost) (fcx.extra false)
    IO.println s!"   totals: instances {fmt lb.inst.ands} AND + {fmt lb.inst.muls} mul, {fmt lb.inst.words} words; form C corrected (C1 + EXP + the four, JUMPI checks included: the template stops before its JUMPI) {fmt fcT.ands} AND + {fmt fcT.muls} mul, {fmt (fcx.words + (fcx.extra false).words)} words; table entries {fmt (fcx.memRd + fcx.memWr + fcx.rmwRd)}"
    let dt := lb.tmpls.fold (fun a _ v => Brk.merge a v.brk) ({} : Brk)
    let fcy := lb.fcTmpl
    IO.println s!"DISTINCT TEMPLATES (one instance each), beside form C on one execution of each: {fmt tot.ands} AND + {fmt tot.muls} mul against {fmt (addCost (addCost fcy.c1 fcy.expCost) (fcy.extra false)).ands} AND + {fmt (addCost (addCost fcy.c1 fcy.expCost) (fcy.extra false)).muls} mul"
    printBrk (dt.toList.map fun (k, c) => (k, c, (fcy.byOp[k]?).getD {}))
    flatBatch lb prev lb.pairs.size
    IO.println "stops before the cut (instruction: reason | lifts of (code, start)):"
    for (k, v) in (lb.stops.toArray.qsort fun a b => a.2 > b.2).extract 0 12 do
      IO.println s!"   {k}\t{fmt v}"
    IO.println "operands that must be literals, by the executions' words (stop | lifts | executions | distinct words summed over lifts | distinct 32-byte word counts summed over lifts | ceil(w/32) summed over executions | largest | most common word x executions):"
    let mut agg : Std.HashMap String (Nat × Nat × Nat × Nat × Nat × Nat × Std.HashMap Nat Nat) := {}
    for ((why, _, _), m) in lb.stopVals.toList do
      let (l, e, dv, dc, wB, mx, hist) := agg.getD why (0, 0, 0, 0, 0, 0, {})
      let vs := m.toList
      let ex := vs.foldl (fun a (_, c) => a + c) 0
      let cls := (vs.map fun (v, _) => (v + 31) / 32).eraseDups.length
      let wb := vs.foldl (fun a (v, c) => a + c * ((min v (2 ^ 32) + 31) / 32)) 0
      let mx' := vs.foldl (fun a (v, _) => max a v) mx
      let hist' := vs.foldl (fun hh (v, c) => hh.insert v (hh.getD v 0 + c)) hist
      agg := agg.insert why (l + 1, e + ex, dv + vs.length, dc + cls, wB + wb, mx', hist')
    for (why, (l, e, dv, dc, wB, mx, hist)) in agg.toArray.qsort (fun a b => a.2.1 > b.2.1) do
      let top := ((hist.toArray.qsort fun a b => a.2 > b.2).extract 0 8).toList.map fun (v, c) =>
        s!"{if v < 2 ^ 32 then toString v else "big"}x{c}"
      IO.println s!"   {why}\t{fmt l}\t{fmt e}\t{fmt dv}\t{fmt dc}\t{fmt wB}\t{if mx < 2 ^ 32 then toString mx else "≥2^32"}\t{top}"
    let (ne, ni) := lb.noKeyLanes.fold (fun (a, b) _ (e, i) => (a + e, b + i)) (0, 0)
    IO.println s!"executions in basic blocks WITH A KEY (Seg.segPlan, no row no witness satisfies): {fmt (lb.covered - ne)} ({fmt (lb.coveredInstrs - ni)} instructions, {pct (lb.coveredInstrs - ni) lb.instrs} of all instructions)"
    IO.println s!"templates with no key: {fmt lb.noKey.size}; covered executions and their instructions by reason:"
    for (k, (e, i)) in (lb.noKeyLanes.toArray.qsort fun a b => a.2.2 > b.2.2).extract 0 16 do
      IO.println s!"   {k}\t{fmt e}\t{fmt i}"
    let tps := lb.tdefs.fold (fun a _ v => a + (if v.2.2.2.2.1.isEmpty then 0 else 1)) 0
    let nbs := lb.tdefs.fold (fun a _ v => a + v.2.2.2.2.1.length) 0
    let ndec := lb.tdefs.fold (fun a _ v => a + (v.2.2.2.2.1.filter fun b => (Sym.lowFive [] b).isSome).length) 0
    let nws := lb.tdefs.fold (fun a _ v => a + v.2.2.2.2.2.length) 0
    let mxw := lb.tdefs.fold (fun a _ v => max a v.2.2.2.2.2.length) 0
    let mxs := lb.shapesOf.fold (fun a _ v => max a v.size) 0
    let multi := lb.shapesOf.fold (fun a _ v => a + (if v.size > 1 then 1 else 0)) 0
    IO.println s!"memory bases (Sym.MemShape): templates (code, start) {fmt lb.tdefs.size}, with a computed base {fmt tps}; computed bases {fmt nbs}, decided by their form alone (lowFive []) {fmt ndec}; shape words named {fmt nws} (most in one template {mxw}); distinct (template, shape) {fmt lb.tmpls.size}; templates with more than one shape {fmt multi}, most shapes of one template {mxs}"
    IO.println s!"executed computed bases (each distinct base once per execution): {fmt lb.baseAcc}, offset not zero at run time {fmt lb.baseNZ} ({pct lb.baseNZ lb.baseAcc}); offsets: {((lb.offHist.toArray.qsort fun a b => a.2 > b.2).toList.map fun (v, c) => s!"{v}x{c}")}"
    IO.println s!"covered executions whose template has no word: {fmt (lb.emptyLanes.fold (fun a _ v => a + v) 0)}; by block:"
    for (k, v) in (lb.emptyLanes.toArray.qsort fun a b => a.2 > b.2).extract 0 12 do
      IO.println s!"   {k}\t{fmt v}"
    (← IO.getStdout).flush
    prev := prev.push lb.tmpls
  if contracts.toString == "-" then return 0
  IO.println "\n=== contract libraries: every static block lifted at its depth (native, one thread) ==="
  IO.println "name | bytes | blocks | templates | instructions templated | AND rows | mul rows | terms | words | ms | stops"
  let mut files := (← System.FilePath.readDir contracts).map (·.path)
  files := (files.filter (·.extension == some "json")).qsort (·.toString < ·.toString)
  for p in files do
    let n ← readNamed p
    let t0 ← IO.monoNanosNow
    let (nb, nt, ni, st, stops) := library feats n.code
    let t1 ← IO.monoNanosNow
    let stopText := (stops.toList.map fun (k, v) => s!"{k} x{v}").take 3
    IO.println s!"{n.name}\t{fmt n.code.size}\t{nb}\t{nt}\t{fmt ni}\t{fmt st.ands}\t{fmt st.muls}\t{fmt st.terms}\t{fmt st.words}\t{(t1 - t0) / 1000000}\t{stopText}"
    (← IO.getStdout).flush
  return 0

/-- Where a library's derivation time goes: each block's lift, template key, walk and spec,
lowering and term count, timed apart (each phase's result is inspected before the next clock
read); blocks over 20 ms are printed with their distinct node count. -/
def libTime (feats : List Sym.Feature) (name : String) (code : ByteArray) : IO Unit := do
  let c := table code
  let cfg : Sym.Cfg := { features := feats, code := some c }
  let mut sums : Array Nat := #[0, 0, 0, 0, 0]
  for start in Seg.blockStarts c.getOp code.size do
    let t0 ← IO.monoNanosNow
    let depth := Seg.segDepth c.getOp start
    let r := Seg.segLift cfg c.getOp c.jumpOk start depth
    let t? : Option Sym.Tree := match r with
      | .ok t => some t
      | .error st => if st.why == .fuel then some (st.pre (Seg.cutLeaf [] st.state depth)) else none
    if t?.isNone then IO.print ""
    let t1 ← IO.monoNanosNow
    let some t := t? | continue
    let k := treeKey false 7 t
    if k == 12345 then IO.print "!"
    let t2 ← IO.monoNanosNow
    let some (cs, t') := t.walk t.lanes | continue
    let P := Sym.specOf cs t'
    if P.outs.length == 12345 then IO.print "!"
    let t3 ← IO.monoNanosNow
    let cc := ((Sym.lowerPath P).run SlabSt.empty).2.toCircuit
    if cc.numWords == 12345 then IO.print "!"
    let t4 ← IO.monoNanosNow
    let terms := cc.andRows.foldl (fun a r => a + r.a.terms.length + r.b.terms.length + r.c.terms.length) 0
    if terms == 12345 then IO.print "!"
    let t5 ← IO.monoNanosNow
    if (← IO.getEnv "SEGCOST_BRKCHECK").isSome then
      let bt := (breakdown P (2 * t'.allWrites.length) none).total
      if bt.ands != cc.andRows.length || bt.words != cc.numWords then
        IO.println s!"{name} block {start}: breakdown {bt.ands} AND {bt.words} words, circuit {cc.andRows.length} AND {cc.numWords} words"
        for (k, c) in (breakdown P (2 * t'.allWrites.length) none).toList do
          IO.println s!"   {k}: {c.ands} AND, {c.words} words"
    let ph := #[t1 - t0, t2 - t1, t3 - t2, t4 - t3, t5 - t4]
    sums := sums.zipWith (· + ·) ph
    if t5 - t0 > 20000000 then
      let nodes := (postOrder (P.defs.map (·.2) ++ P.conds.map (·.1) ++ P.outs)).size
      IO.println s!"{name} block {start}: lift {(t1 - t0) / 1000000} ms, treeKey {(t2 - t1) / 1000000} ms, walk+specOf {(t3 - t2) / 1000000} ms, lowerPath {(t4 - t3) / 1000000} ms, terms {(t5 - t4) / 1000000} ms; {nodes} distinct nodes, {cc.andRows.length} AND rows"
  IO.println s!"{name} all blocks: lift {sums[0]! / 1000000} ms, treeKey {sums[1]! / 1000000} ms, walk+specOf {sums[2]! / 1000000} ms, lowerPath {sums[3]! / 1000000} ms, terms {sums[4]! / 1000000} ms"

def runLibTime (contracts : System.FilePath) (dir : String) (names : List String) : IO UInt32 := do
  let r ← load dir
  let feats := features r.fork
  let files := ((← System.FilePath.readDir contracts).map (·.path)).filter (·.extension == some "json")
  for p in files.qsort (·.toString < ·.toString) do
    let n ← readNamed p
    if names.isEmpty || names.any (n.name == ·) then
      libTime feats n.name n.code
      (← IO.getStdout).flush
  return 0

end Dreggference.Evm.SegCost
