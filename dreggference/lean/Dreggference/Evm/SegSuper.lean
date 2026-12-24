-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegChain

/-!
# How far a template goes: regions chosen from the code

`region feats code start` walks a code from `start` symbolically, with no execution read, and gives the
region (`Seg.Extent`) a template lifts there:

* every instruction whose successor the region decides: straight-line code, a `JUMPDEST`, a jump whose
  target is a literal of the region (a call of an internal function, and its return);
* a `JUMPI` one of whose sides only reverts (`reverts`: every way on from it ends in `REVERT` or an
  exceptional halt within `Limits.revert` instructions): the other side, the condition a guard
  (`Span.take`);
* a `JUMPI` whose sides meet within `Limits.arm` instructions each and change the stack and memory alone until they do
  (`forkAt`): both sides (`Span.fork`), nested up to `Limits.nest`;
* a `JUMPI` of neither kind whose condition reads the entry point alone (`entryCond`: the comparisons of a
  function dispatcher): the side the run takes, so that a dispatcher and the function it finds are one
  region per entry point (`Limits.sides`);
* until a jump to a word the region does not know, any other `JUMPI`, a halt, or `Limits.len`
  instructions.

`Region.follow` is what a prover does with it: how much of the region one run goes along. A run that
reverts at an absorbed guard, or leaves a fork's arm, is proved against the region up to that `JUMPI`
(`Region.extent` of a prefix), and the next instance starts on the side the run took.

Nothing here is trusted: the segment theorems hold for every extent (`Seg.segKey_sound`), and an extent
that does not fit the code has no template.
-/

namespace Dreggference.Evm.Seg
open Jaune Sym
set_option autoImplicit false

/-- At which other `JUMPI`s a region goes on to the side its run takes, its template then one of several for
the code there (one per way taken). -/
inductive Sides where
  /-- None: the region ends. -/
  | none
  /-- Where the condition reads the entry point alone (`entryCond`): a dispatcher's comparisons. -/
  | entry
  /-- Every one: a region is a way through the code. -/
  | all
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- What a region may hold. -/
structure Limits where
  /-- Instructions on the longest way through it. -/
  len : Nat := 256
  /-- Instructions of one arm of a fork (0: no fork). -/
  arm : Nat := 32
  /-- Forks inside forks. -/
  nest : Nat := 3
  /-- Instructions walked to see that a side reverts (0: no guard is absorbed). -/
  revert : Nat := 64
  sides : Sides := .entry
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- One step of a region. -/
inductive Atom where
  | op
  | take (b : Bool)
  | fork (nz z : Span)
  deriving DecidableEq, Repr, Inhabited

/-- The span of a list of steps, its instructions in runs. -/
def Atom.span : List Atom → Span
  | [] => .cut
  | .op :: l =>
    match Atom.span l with
    | .run n k => .run (n + 1) k
    | k => .run 1 k
  | .take b :: l => .take b (Atom.span l)
  | .fork nz z :: l => .fork nz z (Atom.span l)

/-- A region: its steps, and after each prefix of them the entry words it has reached. -/
structure Region where
  atoms : Array Atom := #[]
  /-- `needs[i]`: the entry words the first `i` steps reach. -/
  needs : Array Nat := #[0]
  /-- Why it ends where it does. -/
  why : String := ""
  /-- The state it ends in. -/
  last : SymState := .entry
  /-- It ends at a `JUMPI` past which it goes with the run (`Region.along`). -/
  side : Bool := false
  deriving Inhabited

/-- The condition reads what the caller fixes by the entry point: the first call data word, the call data's
size, the call's value. -/
def entryCond : Expr → Bool
  | .lit _ | .arg (.lit 0) 0 | .env .calldatasize | .env .callvalue => true
  | .op1 _ a => entryCond a
  | .op2 _ a b => entryCond a && entryCond b
  | .op3 _ a b c => entryCond a && entryCond b && entryCond c
  | _ => false

/-- The extent of the first `m` steps. -/
def Region.extent (r : Region) (m : Nat) : Extent :=
  ⟨r.needs.getD m 0, Atom.span (r.atoms.toList.take m)⟩

/-- The `JUMPI` whose condition or target is not a literal: the lift needs a step for it. -/
def openJumpi (getOp : Nat → Option Op) (σ : SymState) : Bool :=
  match getOp σ.pc, σ.stack with
  | some (.jump .jumpi), .lit _ :: .lit _ :: _ => false
  | some (.jump .jumpi), _ => true
  | _, _ => false

/-- The state after one instruction that is no open `JUMPI`; `none` where the lift stops or the frame ends. -/
def next1 (cfg : Cfg) (c : Code) (σ : SymState) : Option SymState :=
  match Sym.lift cfg c.getOp c.jumpOk none 1 σ with
  | .error st => if st.why = .fuel then some st.state else none
  | .ok _ => none

/-- Every way on from `σ` ends in `REVERT` or an exceptional halt within `fuel` instructions. -/
partial def reverts (cfg : Cfg) (c : Code) (fuel : Nat) (σ : SymState) : Bool :=
  if fuel = 0 then false else
  match c.getOp σ.pc with
  | none => true
  | some (.halt .revert) => true
  | some (.halt _) => false
  | _ =>
    if openJumpi c.getOp σ then
      match armTake c.getOp c.jumpOk none true σ, armTake c.getOp c.jumpOk none false σ with
      | some a, some b => reverts cfg c (fuel / 2) a.state && reverts cfg c (fuel / 2) b.state
      | _, _ => false
    else
      match next1 cfg c σ with
      | some σ' => reverts cfg c (fuel - 1) σ'
      | none => false

/-- The entry words the instruction at `σ` reaches, in a walk whose entry has `D`. -/
def needAt (c : Code) (D : Nat) (σ : SymState) : Nat :=
  match c.getOp σ.pc with
  | some op => (stackUse op).1 + D - σ.stack.length
  | none => 0

/-- The entry words a walk is given. -/
def walkDepth : Nat := 64

/-- Why a region ends at an instruction without a circuit. -/
def bareWhy : String := "an operation with no circuit"

/-- The instruction leaves a word the lowering has no circuit for (`EXP` by a word
that is not a literal of a base that is not a power of two, `BLOCKHASH`, `BLOBHASH`): a region with it has no witness, so it is a region by itself. -/
def bare (c : Code) (σ σ' : SymState) : Bool :=
  match c.getOp σ.pc, σ'.stack with
  | some (.next (.plain .exp)), .op2 .exp a b :: _ => match a, b with
    | _, .lit _ => false
    | .lit n, _ => (pow2Of? n).isNone
    | _, _ => true
  | some (.next (.plain .blockhash)), _ | some (.next (.plain .blobhash)), _ => true
  | _, _ => false

/-- The gate an arm is walked under: a mask that is open. -/
def openGate : Gate := some (.lit (W - 1))

/-- A point of an arm: its pc and stack depth, the steps before it and the entry words they reach. -/
structure Pt where
  pc : Nat
  depth : Nat
  steps : Nat
  need : Nat
  /-- The instructions of the steps before it, both arms of a fork counted. -/
  cost : Nat

mutual
/-- The points of the arm from `σ`, with its steps, for at most `fuel` instructions. -/
partial def armPts (L : Limits) (cfg : Cfg) (c : Code) (D nest : Nat) (fuel : Nat) (σ : SymState)
    (steps : Array Atom := #[]) (pts : Array Pt := #[]) (need cost : Nat := 0) : Array Atom × Array Pt :=
  let pts := pts.push ⟨σ.pc, σ.stack.length, steps.size, need, cost⟩
  if cost ≥ fuel then (steps, pts) else
  let need := max need (needAt c D σ)
  if openJumpi c.getOp σ then
    match armTake c.getOp c.jumpOk none true σ, armTake c.getOp c.jumpOk none false σ with
    | some a, some b =>
      if reverts cfg c L.revert a.state then
        armPts L cfg c D nest fuel b.state (steps.push (.take false)) pts need (cost + 1)
      else if reverts cfg c L.revert b.state then
        armPts L cfg c D nest fuel a.state (steps.push (.take true)) pts need (cost + 1)
      else
        match forkAt L cfg c D nest (fuel - cost) σ with
        | some (nz, z, σ', n, k) =>
          armPts L cfg c D nest fuel σ' (steps.push (.fork nz z)) pts (max need n) (cost + 1 + k)
        | none => (steps, pts)
    | _, _ => (steps, pts)
  else
    match armStep cfg c.getOp c.jumpOk openGate σ with
    | some (_, _, σ') =>
      if bare c σ σ' then (steps, pts) else armPts L cfg c D nest fuel σ' (steps.push .op) pts need (cost + 1)
    | none => (steps, pts)

/-- The fork at the open `JUMPI` of `σ`, where its arms meet within `fuel` instructions each at the
nearest point: the arms, the state there, the entry words they reach and their instructions. -/
partial def forkAt (L : Limits) (cfg : Cfg) (c : Code) (D nest fuel : Nat) (σ : SymState) :
    Option (Span × Span × SymState × Nat × Nat) :=
  if nest = 0 || fuel = 0 then none else
  match armTake c.getOp c.jumpOk none true σ, armTake c.getOp c.jumpOk none false σ with
  | some a, some b => Id.run do
    let (sa, pa) := armPts L cfg c D (nest - 1) fuel a.state
    let (sb, pb) := armPts L cfg c D (nest - 1) fuel b.state
    let mut best : Option (Pt × Pt) := none
    for p in pa do
      for q in pb do
        if p.pc == q.pc && p.depth == q.depth &&
            (best.all fun (p', q') => p.cost + q.cost < p'.cost + q'.cost) then
          best := some (p, q)
    let some (p, q) := best | return none
    let nz := Atom.span (sa.toList.take p.steps)
    let z := Atom.span (sb.toList.take q.steps)
    let need := max (needAt c D σ) (max p.need q.need)
    match (Span.fork nz z .cut).arm cfg c.getOp c.jumpOk none σ with
    | some j => return some (nz, z, j.state, need, p.cost + q.cost)
    | none => return none
  | _, _ => none
end

/-- The instruction an arm of `armPts` ends before. -/
def armEnd (c : Code) (pts : Array Pt) : String :=
  match pts.back? with
  | none => "nothing"
  | some p => match c.getOp p.pc with
    | none => "an undefined instruction"
    | some (.next (.push ..)) => "PUSH (the arm's length)"
    | some (.next (.plain op)) => op.toString
    | some (.next _) => "a call"
    | some (.jump j) => j.toString
    | some (.halt h) => h.toString

/-- Why the arms of the `JUMPI` of `σ` do not meet: the instruction each ends before. -/
def apart (L : Limits) (cfg : Cfg) (c : Code) (σ : SymState) : String :=
  match armTake c.getOp c.jumpOk none true σ, armTake c.getOp c.jumpOk none false σ with
  | some a, some b =>
    s!"a JUMPI whose sides do not meet: {armEnd c (armPts L cfg c walkDepth 0 L.arm a.state).2}, \
      {armEnd c (armPts L cfg c walkDepth 0 L.arm b.state).2}"
  | _, _ => "a JUMPI to a word"


/-- The steps of the region from `σ`. -/
partial def regionFrom (L : Limits) (cfg : Cfg) (c : Code) (σ : SymState) (r : Region) : Region :=
  let stop (w : String) : Region := { r with why := w, last := σ }
  if r.atoms.size ≥ L.len then stop "length" else
  let need := max (r.needs.back?.getD 0) (needAt c walkDepth σ)
  let add (a : Atom) (n : Nat) : Region := { r with atoms := r.atoms.push a, needs := r.needs.push n }
  if openJumpi c.getOp σ then
    match armTake c.getOp c.jumpOk none true σ, armTake c.getOp c.jumpOk none false σ with
    | some a, some b =>
      if reverts cfg c L.revert a.state then regionFrom L cfg c b.state (add (.take false) need)
      else if reverts cfg c L.revert b.state then regionFrom L cfg c a.state (add (.take true) need)
      else
        match forkAt L cfg c walkDepth L.nest L.arm σ with
        | some (nz, z, σ', n, _) => regionFrom L cfg c σ' (add (.fork nz z) (max need n))
        | none =>
          let side := match L.sides, σ.stack with
            | .none, _ => false
            | .entry, _ :: x :: _ => entryCond x
            | .entry, _ => false
            | .all, _ => true
          { stop (if side then "a dispatcher's JUMPI" else apart L cfg c σ) with side }
    | _, _ => stop "a JUMPI to a word"
  else
    match c.getOp σ.pc with
    | none | some (.halt _) => { add .op need with why := "the frame ends" }
    | _ =>
      match next1 cfg c σ with
      | some σ' =>
        if bare c σ σ' then
          if r.atoms.isEmpty then { add .op need with why := bareWhy, last := σ' } else stop bareWhy
        else regionFrom L cfg c σ' (add .op need)
      | none => stop (match c.getOp σ.pc with
        | some (.jump .jump) => "a JUMP to a word"
        | _ => "an instruction the lift stops at")

/-- **The region of `code` at `start`**, a function of the code. -/
def region (L : Limits) (cfg : Cfg) (c : Code) (start : Nat) : Region :=
  regionFrom L cfg c (segEntry start walkDepth) {}

/-- The region past the `JUMPI` it ends at, on the side `b`. -/
def Region.along (L : Limits) (cfg : Cfg) (c : Code) (r : Region) (b : Bool) : Region :=
  match armTake c.getOp c.jumpOk none b r.last with
  | some a => regionFrom L cfg c a.state { r with
      atoms := r.atoms.push (.take b), needs := r.needs.push (max (r.needs.back?.getD 0) (needAt c walkDepth r.last)), side := false }
  | none => { r with side := false }

/-! ## A run along a region -/

/-- The run's instructions past `s` from index `i`; `none` where the run goes another way. A run that ends
inside goes along to its end. -/
partial def followSpan (runs : Array Frame.Running) : Span → Nat → Option Nat
  | .cut, i => some i
  | .run n k, i => followSpan runs k (i + n)
  | .take b k, i =>
    match runs[i]? with
    | none => some i
    | some r => if ((r.state.machine.stack.getD 1 0) != 0) == b then followSpan runs k (i + 1) else none
  | .fork nz z k, i =>
    match runs[i]? with
    | none => some i
    | some r =>
      (followSpan runs (if (r.state.machine.stack.getD 1 0) != 0 then nz else z) (i + 1)).bind (followSpan runs k)

/-- The run's instruction index after each step of the region it goes along, from `i`: entry `m` is the
index after `m` steps. The last entry is where the run leaves the region, or its end. -/
def Region.follow (r : Region) (runs : Array Frame.Running) (i : Nat) : Array Nat := Id.run do
  let mut out := #[i]
  let mut i := i
  for a in r.atoms do
    if i ≥ runs.size then return out
    match followSpan runs (Atom.span [a]) i with
    | none => return out
    | some j => i := j; out := out.push j
  return out

/-- The regions of a code, by start pc and the sides taken past it (`Region.along`). -/
abbrev Regions := Std.HashMap (Nat × List Bool) Region

/-- The region a run goes along from its instruction `i`, with the run's index after each of its steps
(`Region.follow`). -/
def regionOf (L : Limits) (cfg : Cfg) (c : Code) (runs : Array Frame.Running) (rs : Regions) (i : Nat) :
    Regions × Region × Array Nat := Id.run do
  let pc := ((runs[i]?).map (·.pc)).getD 0
  let mut rs := rs
  let mut key : Nat × List Bool := (pc, [])
  let mut rg := match rs[key]? with
    | some rg => rg
    | none => region L cfg c pc
  rs := rs.insert key rg
  for _ in [0:L.len] do
    let at_ := rg.follow runs i
    let j := at_.back?.getD i
    let some r := runs[j]? | return (rs, rg, at_)
    if !(rg.side && at_.size == rg.atoms.size + 1) then return (rs, rg, at_)
    let b := r.state.machine.stack.getD 1 0 != 0
    key := (pc, b :: key.2)
    rg := match rs[key]? with
      | some rg => rg
      | none => rg.along L cfg c b
    rs := rs.insert key rg
  return (rs, rg, rg.follow runs i)

/-- Where a shorter region may end: before a `JUMPI` step, a jump, a `JUMPDEST` or a halt, longest first,
below `m` steps. `pcs` is the pc before each step. -/
def Region.shorter (r : Region) (getOp : Nat → Option Op) (pcs : Nat → Nat) (m : Nat) : List Nat :=
  (List.range m).reverse.filter fun i => i != 0 &&
    (r.atoms[i]? != some .op ||
      (match getOp (pcs i) with | some (.jump _) | some (.halt _) => true | _ => false))

/-! ## A run cut into stages -/

def isJumpOp : Option Jaune.Op → Bool
  | some (.jump .jump) | some (.jump .jumpi) => true
  | _ => false

/-- The executed basic block from instruction `i` of a frame's run: the index of the instruction at its
cut (its closing `JUMP` or `JUMPI`, the `JUMPDEST` after it, or the run's end). -/
def basicEnd (runs : Array Frame.Running) (i : Nat) : Nat := Id.run do
  let mut j := i
  while j < runs.size do
    match (runs[j]?).bind (·.getOp) with
    | some (.jump .jumpdest) => if j != i then return j
    | some (.jump _) => return j
    | _ => pure ()
    j := j + 1
  return j

/-- The number of basic blocks a frame's run executes. -/
def basicBlocks (runs : Array Frame.Running) : Nat := Id.run do
  let mut i := 0
  let mut n := 0
  while i < runs.size do
    let j := basicEnd runs i
    n := n + 1
    i := if isJumpOp ((runs[j]?).bind (·.getOp)) then j + 1 else max j (i + 1)
  return n

/-- The hand-off of a stage whose cut is instruction `j` of the run, and the index of the next stage's
first instruction. -/
def handAt (runs : Array Frame.Running) (j : Nat) : Handoff × Nat :=
  match (runs[j]?).bind (·.getOp) with
  | some (.jump .jump) => (.jump, j + 1)
  | some (.jump .jumpi) => (.jumpi (((runs[j]?).bind fun r => r.state.machine.stack[1]?).getD 0 != 0), j + 1)
  | _ => (.fall, j)

/-- How a frame's run is cut: its executed basic blocks, its stages along the regions of its code, and why
each stage ends where it does. -/
structure Cuts where
  basic : Nat := 0
  stages : Nat := 0
  ends : Std.HashMap String Nat := {}

/-- Cut a run along the regions of its code (kept by start pc in `rs`), before any template is lowered. -/
def cutRun (L : Limits) (cfg : Cfg) (c : Code) (runs : Array Frame.Running) (rs : Regions)
    (acc : Cuts) : Regions × Cuts := Id.run do
  let mut rs := rs
  let mut acc := { acc with basic := acc.basic + basicBlocks runs }
  let mut at0 := 0
  while at0 < runs.size do
    let i := at0
    let (rs', rg, at_) := regionOf L cfg c runs rs i
    rs := rs'
    let m := at_.size - 1
    let j := at_.getD m i
    let why := if j ≥ runs.size then "the frame ends"
      else if m == rg.atoms.size then rg.why else "the run leaves the region"
    acc := { acc with stages := acc.stages + 1, ends := acc.ends.insert why (acc.ends.getD why 0 + 1) }
    at0 := max (handAt runs j).2 (i + 1)
  return (rs, acc)

end Dreggference.Evm.Seg
