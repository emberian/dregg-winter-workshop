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

**The entry state** (`segEntry pc depth`): the stack is `depth` observation atoms, top first
(`Expr.obs j` for the word at depth `j`: the words handed in); the memory is the environment's
snapshot (`Mem.entry`, `Env.mem`) and its size the snapshot's size (`Size.entry`, `Env.msize`), so
an access at any offset word is a read of that memory or a write over it; the recipient's storage
is read as observations (`called`, as after a call); the return data is unknown; the segment's
own observations are numbered from `ownBase`.

**What a template depends on.** The code, the start pc and the depth of the entry stack, and of
the depth only as far as the block reaches: a lift at any depth the block does not exhaust gives
the same tree, the deeper atoms untouched (`handedOut`). No entry memory size: expansion is
charged on the size term (`Tree.grow`). The template carries no guard: `exec` makes none. Where
the block needs a literal the code alone does not give (a length that is a handed-in word or
memory content, an `EXP` exponent, a jump target) the lift stops there. A block ends before its
terminating `JUMP` or `JUMPI` (the jump is the hand-off to the next segment), before a `JUMPDEST`
that is not its start, or with a halt it contains.
-/

namespace Dreggference.Evm.Seg

open Jaune Sym

/-- Observation index from which a segment numbers its own observations. -/
def ownBase : Nat := 2 ^ 33

/-- The stack of `depth` handed-in words `obs (b + j)`, top first. -/
def stackAtoms (b depth : Nat) : List Expr := (List.range depth).map fun j => Expr.obs (b + j)

/-- **A segment entry** whose atoms are numbered from `b`: an instance of a template in a frame
whose segments share one environment takes its own `b`. -/
def segEntryAt (b pc depth : Nat) : SymState :=
  { pc, stack := stackAtoms b depth, mem := .entry b, msize := .entry b,
    store := .init, obs := b + ownBase, rd := none, called := true }

/-- **The segment entry** a template is lifted from: atoms numbered from zero. -/
def segEntry (pc depth : Nat) : SymState := segEntryAt 0 pc depth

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
def segLiftAt (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (b start depth : Nat) :
    Except Stuck Tree :=
  lift cfg getOp jumpOk none (blockLen getOp start) (segEntryAt b start depth)

/-- **The segment template** of the block at `start`: `lift` in `exec` mode from `segEntry` with
the block's fuel. -/
def segLift (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (start depth : Nat) :
    Except Stuck Tree :=
  segLiftAt cfg getOp jumpOk 0 start depth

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

/-- The writes a memory holds over the memory it started from, oldest first: each as its base,
displacement and bytes (`Mem.write`). -/
def memWrites : Mem → List (Expr × Nat × Data)
  | .write h c o d => memWrites h ++ [(c, o, d)]
  | _ => []

/-- The offset word of a write at base `c` and displacement `o`. -/
def addrWord (c : Expr) (o : Nat) : Expr :=
  match c with
  | .lit 0 => .lit o
  | c => if o = 0 then c else .op2 .add c (.lit o)

/-- The bytes of a write as words of 32 bytes, the last one shorter where the length is not a
multiple of 32. -/
def dataWords (d : Data) : List Expr :=
  (List.range ((d.size + 31) / 32)).map fun i => wordOf (d.slice (32 * i) 32)

/-- **The words a template publishes at its cut**: the handed-out stack words (top first), then
each memory write of the block in order, as its offset word followed by its bytes in words
(`dataWords`). -/
def segOuts (σ : SymState) (depth : Nat) : List Expr :=
  handedOut σ.stack depth ++ (memWrites σ.mem).flatMap fun (c, o, d) => addrWord c o :: dataWords d

/-- The leaf a template ends with at its cut: it returns the published words (so that the path
lowering outputs them). -/
def cutLeaf (σ : SymState) (depth : Nat) : Tree :=
  let out := segOuts σ depth
  .ret (out.foldr (fun e d => Data.cons e d) Data.nil) (32 * out.length)

end Dreggference.Evm.Seg
