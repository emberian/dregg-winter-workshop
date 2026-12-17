-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Sym

/-!
# Segment templates: one basic block of a code, lifted from a symbolic entry

A segment template is the lifter's tree for one basic block of a code, lifted once from a
symbolic entry state with no execution, so that every execution of the block is an instance of
it. It is the lane's lifter (`Sym.lift` in `exec` mode, `ev = none`) run from `segEntry` with the
fuel of the block's body (`blockLen`), so the lift stops at the cut by fuel (`Stuck.pre`, the tree
before the cut; `Stuck.state`, the symbolic state at the cut), or ends the frame inside the block
(a halt), or stops earlier where the block needs a literal the code alone does not give.

**The entry state** (`segEntry pc depth msize`): the stack is `depth` observation atoms, top
first (`Expr.obs j` for the word at depth `j`: the words handed in); memory is `msize` bytes, each
32-byte word the atom `Expr.obs (memBase + i)` (the table's words); the recipient's storage is read
as observations (`called`, as after a call); the return data is unknown; the segment's own
observations are numbered from `ownBase`.

**What a template depends on.** The code and the start pc, and one shape fact of today's memory
model: the entry memory size (memory expansion gas and the reads past it are functions of it). Of
the entry stack only its depth matters, and only as far as the block reaches: a lift at any depth
the block does not exhaust gives the same tree, the deeper atoms untouched (`handedOut`). The template
carries no guard: `exec` makes none. Where the block needs a literal that is an entry word (a
memory offset that is a handed-in word or memory content, such as the free-memory pointer) the
lift stops there (`Stuck.Why.literal`): such a block has no code-only template in this memory
model. A block ends before its terminating `JUMP` or `JUMPI` (the jump is the hand-off to the next
segment), before a `JUMPDEST` that is not its start, or with a halt it contains.
-/

namespace Dreggference.Evm.Seg

open Jaune Sym

/-- Observation index of the first entry memory word. -/
def memBase : Nat := 2 ^ 32

/-- Observation index from which a segment numbers its own observations. -/
def ownBase : Nat := 2 ^ 33

/-- `n` memory words as atoms `obs (b + i)`, from word `i` on. -/
def memAtoms (b : Nat) : Nat → Nat → Data
  | _, 0 => .nil
  | i, n + 1 => .cons (.obs (b + i)) (memAtoms b (i + 1) n)

/-- The stack of `depth` handed-in words `obs (b + j)`, top first. -/
def stackAtoms (b depth : Nat) : List Expr := (List.range depth).map fun j => Expr.obs (b + j)

/-- **A segment entry** whose atoms are numbered from `b`: an instance of a template in a frame
whose segments share one environment takes its own `b`. -/
def segEntryAt (b pc depth msize : Nat) : SymState :=
  { pc, stack := stackAtoms b depth,
    mem := if msize = 0 then [] else [(0, memAtoms (b + memBase) 0 (msize / 32))],
    msize, store := .init, obs := b + ownBase, rd := none, called := true }

/-- **The segment entry** a template is lifted from: atoms numbered from zero. -/
def segEntry (pc depth msize : Nat) : SymState := segEntryAt 0 pc depth msize

/-- The instructions of the basic block at `start` that a template covers: up to, not including, a
`JUMP`, a `JUMPI` or a `JUMPDEST` after the first instruction; a halt or an undecodable byte is
included and ends it. `limit` bounds the walk. -/
def blockLen (getOp : Nat → Option Op) (start : Nat) (limit : Nat := 4096) : Nat := Id.run do
  let mut pc := start
  let mut n := 0
  for _ in [0:limit] do
    match getOp pc with
    | none => return n + 1
    | some (.jump .jump) | some (.jump .jumpi) => return n
    | some (.jump .jumpdest) =>
      if pc != start then return n
      pc := pc + 1
    | some (.halt _) => return n + 1
    | some (.next (.push bs _)) => pc := pc + 1 + bs.length
    | some (.next _) => pc := pc + 1
    n := n + 1
  return n

/-- The block starts of a code (a linear sweep of its decoding): its first instruction, every
`JUMPDEST`, and the instruction after every `JUMPI`. -/
def blockStarts (getOp : Nat → Option Op) (size : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[0]
  let mut pc := 0
  let mut afterJumpi := false
  for _ in [0:size] do
    if pc ≥ size then break
    let op := getOp pc
    let isDest := match op with | some (.jump .jumpdest) => true | _ => false
    if (afterJumpi || isDest) && pc != 0 then out := out.push pc
    afterJumpi := match op with | some (.jump .jumpi) => true | _ => false
    pc := match op with
      | some (.next (.push bs _)) => pc + 1 + bs.length
      | _ => pc + 1
  return out

/-- The lift of the block at `start` from the entry with atoms numbered from `b`. -/
def segLiftAt (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (b start depth msize : Nat) :
    Except Stuck Tree :=
  lift cfg getOp jumpOk none (blockLen getOp start) (segEntryAt b start depth msize)

/-- **The segment template** of the block at `start`: `lift` in `exec` mode from `segEntry` with
the block's fuel. -/
def segLift (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (start depth msize : Nat) :
    Except Stuck Tree :=
  segLiftAt cfg getOp jumpOk 0 start depth msize

/-- The stack words at the cut that a template hands out: those above the untouched bottom of
entry atoms (the longest suffix `obs j, ..., obs (depth - 1)` in place). -/
def handedOut (stack : List Expr) (depth : Nat) : List Expr :=
  let n := stack.length
  let rec go : List Expr → Nat → Nat
    | [], k => k
    | e :: rest, k =>
      -- `k` untouched words found below so far; `e` is the next one up.
      let atom := match e with | .obs i => i == depth - 1 - k | _ => false
      if k < depth && atom then go rest (k + 1) else k
  let untouched := go stack.reverse 0
  stack.take (n - untouched)

/-- The 32-byte aligned word addresses a template's memory writes touch: the symbolic memory's
entries above the entry memory, each write's words in order (a word written twice appears
twice). -/
def writtenWords (mem : List (Nat × Data)) (msize : Nat) : List Nat :=
  let ws := if msize = 0 then mem else mem.dropLast
  ws.reverse.flatMap fun (o, d) =>
    if d.size = 0 then [] else (List.range ((o + d.size + 31) / 32 - o / 32)).map fun i => 32 * (o / 32 + i)

/-- **The words a template publishes at its cut**: the handed-out stack words (top first), then
the memory word at each written address as the symbolic memory holds it there. -/
def segOuts (σ : SymState) (depth msize : Nat) : List Expr :=
  handedOut σ.stack depth ++ (writtenWords σ.mem msize).map fun a => wordOf (readData σ.mem a 32)

/-- The leaf a template ends with at its cut: it returns the published words (so that the path
lowering outputs them). -/
def cutLeaf (σ : SymState) (depth msize : Nat) : Tree :=
  let out := segOuts σ depth msize
  .ret (out.foldr (fun e d => Data.cons e d) Data.nil) (32 * out.length)

end Dreggference.Evm.Seg
