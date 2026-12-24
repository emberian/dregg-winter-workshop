-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegFork
import Dreggference.Evm.SymEq

/-!
# Segment templates: a region of a code, lifted from a symbolic entry

A segment template is the lifter's tree for one region of a code (`Extent`: a basic block,
`Extent.basic`, or a longer one past `JUMPI`s, `Sym.Span`), lifted once from a
symbolic entry state with no execution, so that every execution of the region is an instance of
it. It is the lifter (`Sym.Span.lift`: `Sym.lift` in `exec` mode, `ev = none`, for the region's
instructions) run from `segEntry`, so the lift stops at the cut by fuel (`Stuck.pre`, the tree
before the cut; `Stuck.state`, the symbolic state at the cut), or ends the frame inside the block
(a halt), or stops earlier where the block needs a literal the code alone does not give.

**The words a template publishes and the route map.** At its cut a template publishes only the
words it computed (`pubWords`: each stack word that is neither a literal nor a handed-in word,
once), then those of its memory records (`SegKey`: `segOuts`, `memRecs`); every position of the
stack at the cut has a route that is a
function of the code (`routeAt`): a literal, the handed-in word at an entry depth (the link goes
on to that word's own producer), or a published word by index. Positions below the template's
stack are the deeper entry words in place.

**The entry state** (`segEntry pc depth`): the stack is `depth` observation atoms, top first
(`Expr.obs j` for the word at depth `j`: the words handed in); the memory is the environment's
snapshot (`Mem.entry`, `Env.mem`) and its size the snapshot's size (`Size.entry`, `Env.msize`), so
an access at any offset word is a read of that memory or a write over it; the recipient's storage
is read as observations (`called`, as after a call); the return data is the environment's
`Env.rd b` (the return data the block starts with: a call's in an earlier block, linked at the
hand-off as the memory is), so a `RETURNDATACOPY` after the block that called reads it; the
segment's own observations are numbered from `ownBase`.

**What a template depends on.** The code, the start pc and the extent. The template is lifted at the
extent's depth (for a basic block `segDepth`, a walk of the block's instructions); a lift from a deeper entry
gives the same tree with the deeper atoms untouched below the stack (`Sym.lift_extend`), so the
template serves every frame state with at least that many words. No entry memory size: expansion
is charged on the size term (`Tree.grow`). A basic block's template carries no guard: `exec` makes none. Where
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
    store := .init, obs := b + ownBase, rd := some b, called := true }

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

/-- The words an instruction takes from the stack and leaves on it, as `plainStep`, `callStep`,
`createStep`, `haltStep` and `lift` match them (`DUP` and `SWAP` take the words they reach and
leave them, with one more for `DUP`). -/
def plainUse (op : PlainOp) : Nat × Nat :=
  match op with
  | .pop => (1, 0)
  | .dup n => (n.val + 1, n.val + 2)
  | .swap n => (n.val + 2, n.val + 2)
  | .calldataload | .mload | .sload => (1, 1)
  | .mstore | .mstore8 | .sstore => (2, 0)
  | .keccak256 | .exp => (2, 1)
  | .calldatacopy | .codecopy | .returndatacopy | .mcopy => (3, 0)
  | .extcodecopy => (4, 0)
  | .log n => (n.val + 2, 0)
  | .msize | .pc => (0, 1)
  | op =>
    match effSpec op with
    | some nm => nm
    | none =>
      match Op2.ofPlain op, Op1.ofPlain op, Op3.ofPlain op, EnvOp.ofPlain op with
      | some _, _, _, _ => (2, 1)
      | none, some _, _, _ => (1, 1)
      | none, none, some _, _ => (3, 1)
      | none, none, none, some _ => (0, 1)
      | none, none, none, none => (0, 0)

/-- The words an instruction takes and leaves (`plainUse`; a call or creation takes its
operands and leaves its status word). -/
def stackUse : Op → Nat × Nat
  | .halt .stop => (0, 0)
  | .halt .return_ | .halt .revert => (2, 0)
  | .halt .selfdestruct => (1, 0)
  | .jump .jumpdest => (0, 0)
  | .jump .jump => (1, 0)
  | .jump .jumpi => (2, 0)
  | .next (.push _ _) => (0, 1)
  | .next (.plain op) => plainUse op
  | .next (.message x) =>
    match callArity x, createArity x with
    | some m, _ => (m, 1)
    | none, some m => (m, 1)
    | none, none => (0, 0)
  | .next _ => (0, 0)

/-- **The depth the block at `start` reaches**: the most entry words any of its instructions takes,
walking the block's instructions (`blockLen`) with their stack use. The template is lifted at this
depth; a depth that is too small only makes the lift stop (`Stuck.Why.stack`, no key). -/
def segDepth (getOp : Nat → Option Op) (start : Nat) : Nat := Id.run do
  let mut pc := start
  let mut h : Int := 0
  let mut need : Nat := 0
  for _ in [0:blockLen getOp start] do
    match getOp pc with
    | none => break
    | some op =>
      let (p, q) := stackUse op
      need := max need ((p : Int) - h).toNat
      h := h - p + q
      pc := match op with
        | .next (.push bs _) => pc + 1 + bs.length
        | _ => pc + 1
  return need

/-- The `k` entry words below the first `depth` of an entry whose atoms are numbered from `b`. -/
def extAtoms (b depth k : Nat) : List Expr := (List.range k).map fun j => Expr.obs (b + depth + j)

theorem stackAtoms_add (b depth k : Nat) :
    stackAtoms b (depth + k) = stackAtoms b depth ++ extAtoms b depth k := by
  simp only [stackAtoms, extAtoms, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Nat.add_assoc]

/-- A deeper entry is the entry with the deeper atoms below its stack. -/
theorem segEntryAt_add (b pc depth k : Nat) :
    segEntryAt b pc (depth + k) = (segEntryAt b pc depth).extend (extAtoms b depth k) := by
  simp [segEntryAt, SymState.extend, stackAtoms_add]

/-- **How far a template goes** from its start: the stack words it is lifted over and the region it
lifts (`Span`: instructions, `JUMPI`s taken to one side, forks whose arms meet). The theorems hold for
every extent; one that does not fit the code has no template. -/
structure Extent where
  depth : Nat
  span : Span
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The extent of the basic block at `start`. -/
def Extent.basic (getOp : Nat → Option Op) (start : Nat) : Extent :=
  ⟨segDepth getOp start, .run (blockLen getOp start) .cut⟩

/-- The lift of the region `x` at `start` from the entry with atoms numbered from `b`. -/
def segLiftAt (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (b start depth : Nat) (x : Span) :
    Except Stuck Tree :=
  x.lift cfg getOp jumpOk (segEntryAt b start depth)

/-- **The segment template** of the region `x` at `start`: `Span.lift` from `segEntry`. -/
def segLift (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (start depth : Nat) (x : Span) :
    Except Stuck Tree :=
  segLiftAt cfg getOp jumpOk 0 start depth x

/-- The entry depth of a word that is a handed-in word of an entry with `depth` words numbered
from `b`. -/
def entrySlot (b depth : Nat) : Expr → Option Nat
  | .obs i => if b ≤ i ∧ i < b + depth then some (i - b) else none
  | _ => none

/-- A word a template computed: neither a literal nor a handed-in word. -/
def computed (b depth : Nat) (e : Expr) : Bool :=
  match e with
  | .lit _ => false
  | e => (entrySlot b depth e).isNone

/-- **The stack words a template publishes at its cut**: those it computed, each once, in order of
first appearance from the top. -/
def pubWords (b depth : Nat) (stack : List Expr) : List Expr :=
  (stack.filter (computed b depth)).eraseDups

/-- Where a stack word at the cut comes from. -/
inductive Route where
  /-- A literal word. -/
  | lit (n : Nat)
  /-- The handed-in word at entry depth `i`: linked to that word's own producer. -/
  | slot (i : Nat)
  /-- The published word `k` (`pubWords`). -/
  | pub (k : Nat)
  deriving DecidableEq, Repr

/-- The route of a word at the cut. -/
def routeOf (b depth : Nat) (pubs : List Expr) (e : Expr) : Route :=
  match e with
  | .lit n => .lit n
  | e =>
    match entrySlot b depth e with
    | some i => .slot i
    | none => .pub (pubs.idxOf e)

/-- **The route map**: the route of the word at position `j` (top first) of the stack at a cut
`σ` of a template lifted at `depth`, for every position of every deeper stack: a position below
the template's stack is the deeper entry word in place. A function of the code (the template's
lift). -/
def routeAt (b depth : Nat) (σ : SymState) (j : Nat) : Route :=
  match σ.stack[j]? with
  | some e => routeOf b depth (pubWords b depth σ.stack) e
  | none => .slot (depth + (j - σ.stack.length))

/-- A route's word: a literal, the environment's handed-in word, or the published word `pub k`. -/
def Route.eval (env : Env) (b : Nat) (pub : Nat → U256) : Route → U256
  | .lit n => n.toU256
  | .slot i => env.obs (b + i)
  | .pub k => pub k

end Dreggference.Evm.Seg
