-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegCost
import Dsig.Compiler.SlabPlanWeight

/-!
# `evm-plan-census`: what a block's proof plan costs at each region granularity

`evm-plan-census <recording dir>...` replays recorded blocks (Jaune) and measures the plan
problem: a block's proof is one circuit whose key is a function of (code, plan), the plan cuts each
frame's execution into regions, each an instance of a template, and the prover chooses the plan.
Each template in the dictionary costs the receiver its key terms (and the derivation of its key
when it is new); each instance costs its rows and words and its hand-off ports.

**Atoms.** The executed basic blocks of every code-running frame, cut as `SegCost.liftFrame` cuts
them (after `JUMP`/`JUMPI`, before `JUMPDEST`), each with its lifted template (`SegCost.tmplOf`,
`SegCost.lowerTmpl`: the key after Keccak-f calls and linear elimination) where it has a code-only
template and the execution fits its depth (the coverage of `evm-seg-cost --lift`).

**Ports, exactly, for any contiguous region.** A pass over each frame's stack gives every pushed
word a slot (a `DUP` makes a slot whose parent is the duplicated one; `SWAP` and `POP` move slots).
An instruction other than a move reads its operands' slots. A region's in ports are the distinct
roots of its reads, a read's root found by following `DUP` parents made inside the region; a root
made inside the region by a computing instruction is internal. At basic blocks this is the
walker's `Exec.inPorts` (printed as a control); for a fused run of blocks it is the in ports a
template of the whole run would have.

**Prices** (one core, microseconds): AND row 0.3, committed word 0.4, 64x64 multiplication row
19.6, table record 2, Keccak-f 100; the receiver 0.037 per key term, deriving a new template's key
70 (no elimination) or 640 (with), 0 when cached from an earlier block on the command line.
Hand-off, three prices: `alias` 0.037 per key term that reads a port (receiver), `copy` 0.45 + 0.1
per handed 64-bit word, `lane` 10.7 per instance with a port plus 0.07 per 64-bit port word.

**Granularities.** `bb` is counted on the lifted keys (uncovered blocks: form C times the covered
blocks' ratio of lifted to form C cost). `loop`, `loop+call` and whole frames have no lifted keys:
the instance rows are form C times that ratio (form C is additive, so they equal `bb`'s), table
records the walker's (`Exec.rdWords + wrWords`) times the `bb` ratio of lifted records to walker
records, dictionary terms the distinct templates' instructions times `bb`'s lifted terms per
distinct-template instruction. The one-instruction end is form C itself (`FormC`), no dictionary.

**Fusion.** Re-Pair over each frame's region sequence from `bb`: the most frequent adjacent pair
`(a, b)`, `a ≠ b`, among those whose fusion pays (the hand-off it removes, summed over its
occurrences, exceeds `0.037 (terms a + terms b)` plus the derivation price unless the fused rule is
cached), fused at every occurrence; until no pair pays. Runs of one symbol (loop bodies) are not
fused: they are reported apart. Uncovered blocks never fuse. No cross-cut simplification is
credited: a fused instance keeps its parts' rows and its template its parts' terms.

**The plan key's receiver count.** Each lifted key is read as a `SlabPlan.Tmpl` (`planStat`; two
adapters choose which public words are inputs) and the two sides of
`SlabPlanWeight.planKey_evalCount` are evaluated with `Tmpl.pureRows`, `Tmpl.portRows`,
`Tmpl.free`, `rowsTerms` and `mulProj` over the plan at basic blocks and at the copy and lane
fusion fixed points (`planCount`), beside the same plan under a per-instance block reference
(only the terms that read an input stay per instance). `--plan` runs only those two fusions.

**The registry.** `--reuse` measures only the cross-block template dictionary (`reuseRun`): per
block, the share of templates and executions an earlier block on the command line already derived,
and the dictionary's size as it grows.
-/

namespace Dreggference.Evm.PlanCensus

open Jaune Recording Census SegRanges SegCost

/-! ## Prices -/

def usAnd : Float := 0.3
def usWord : Float := 0.4
def usMul : Float := 19.6
def usTab : Float := 2.0
def usKf : Float := 100.0
def usTerm : Float := 0.037

inductive Hand where
  | alias
  | copy
  | lane
deriving BEq, Inhabited

def Hand.name : Hand → String
  | .alias => "alias"
  | .copy => "copy"
  | .lane => "lane link"

def hands : List Hand := [.alias, .copy, .lane]
def derivs : List Float := [0, 70, 640]

/-- Hand-off of `ports` 256-bit ports in `linked` instances, read by `terms` key terms. -/
def handUs (h : Hand) (ports linked : Nat) (terms : Float) : Float :=
  match h with
  | .alias => usTerm * terms
  | .copy => 0.55 * (4 * ports).toFloat
  | .lane => 10.7 * linked.toFloat + 0.07 * (4 * ports).toFloat

def f1 (x : Float) : String :=
  let r := (Float.abs x * 10).round.toUInt64.toNat
  (if x < 0 then "-" else "") ++ s!"{fmt (r / 10)}.{r % 10}"

def ms (us : Float) : String := f1 (us / 1000)

def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-! ## The walk -/

/-- An executed basic block. -/
structure Atom where
  key : UInt64 := 0
  cov : Bool := false
  frame : Nat := 0
  instrs : Nat := 0
  /-- The lifted key's rows, words and Keccak-f calls at the prices (covered), and its table
  records. -/
  liftUs : Float := 0
  liftTab : Nat := 0
  /-- Form C on the block's instructions: rows, words and Keccak-f at the prices, table entries. -/
  modelUs : Float := 0
  modelTab : Nat := 0
  /-- The walker's memory records (`rdWords + wrWords`) and in ports (`frameSegs .bb`). -/
  walkTab : Nat := 0
  walkPorts : Nat := 0
  terms : Nat := 0
  /-- In ports: (root slot, entry depth). -/
  ports : Array (Nat × Nat) := #[]
deriving Inhabited

/-! ## A lifted template as a `SlabPlan.Tmpl`

`SlabPlan.planKey` takes templates whose public words are their ports, the first `nin` the
inputs. A lifted key's public words follow its spec's chunks (`PathSpec.size`: the base atoms,
the storage records' keys then values, the handed-out words, the storage writes, the call data
records, the entry memory records), four words each. The adapter reorders `pubIoWords` so the
inputs come first and sets `nin`; rows, multiplication rows and words are the key's own, so every
count below is the Lean definition's on the lifted key, and the only choice is which public words
are inputs. Two adapters bracket it: `S` (0), the entry stack words alone (the census's ports);
`R` (1), every public word the template does not compute: the base atoms (stack words, context,
call data at fixed offsets) and every record word (storage, call data, memory). The handed-out
words and storage writes are outputs in both. Calls are left out (`calls := []`): the count of
`planKey_evalCount` reads the and-rows and multiplication rows only. -/

/-- One template under the two adapters. Arrays are indexed by adapter: 0 `S`, 1 `R`. -/
structure PStat where
  /-- The key's public words are as many as its circuit's (the chunk positions hold). -/
  ok : Bool := false
  flat : Bool := true
  readsIn : Bool := true
  rowsN : Nat := 0
  rowsT : Nat := 0
  /-- `mulProj`. -/
  mulP : Nat := 0
  /-- `(pureRows).length`, `rowsTerms pureRows`, `(portRows).length`, `rowsTerms portRows`,
  `free.length`, and the terms that read an input (what stays per instance under a per-instance
  block reference). -/
  pureN : Array Nat := #[0, 0]
  pureT : Array Nat := #[0, 0]
  portN : Array Nat := #[0, 0]
  portT : Array Nat := #[0, 0]
  free : Array Nat := #[0, 0]
  refT : Array Nat := #[0, 0]
  /-- `R`'s port rows: their terms, the entry depths they read, whether they read another input. -/
  rows : Array (Nat × Array Nat × Bool) := #[]
  /-- Terms reading each entry depth; terms reading another input. -/
  depthT : Array Nat := #[]
  otherT : Nat := 0
deriving Inhabited

open Dsig.Compiler.SlabPlanWeight (rowsTerms rowTerms mulProj) in
/-- The template of spec `P` with path circuit `c` and key base `k` under both adapters. -/
def planStat (P : Sym.PathSpec) (c k : Dsig.Compiler.SlabCircuit.SlabCircuit) : PStat := Id.run do
  let pw := k.pubIoWords.toArray
  if pw.size != c.pubIoWords.length then return {}
  let nb := P.plan.base.length
  let nl := P.plan.loads.length
  let ncb := nb + 2 * nl + P.outs.length + P.fins.length
  let mut depthOf : Std.HashMap Nat Nat := {}
  let mut stackW : Array Nat := #[]
  let mut otherW : Array Nat := #[]
  let mut restW : Array Nat := #[]
  for j in [0:pw.size / 4] do
    let ws := ((List.range 4).filterMap fun q => pw[4 * j + q]?).toArray
    let depth : Option Nat := if j < nb then
        match P.plan.base[j]? with
        | some (.obs i) => if i < Seg.ownBase then some i else none
        | _ => none
      else none
    match depth with
    | some i =>
      stackW := stackW ++ ws
      for x in ws do depthOf := depthOf.insert x i
    | none => if j < nb + 2 * nl || j ≥ ncb then otherW := otherW ++ ws else restW := restW ++ ws
  let other : Std.HashSet Nat := otherW.foldl (·.insert ·) {}
  let mk (ins outs : Array Nat) : Dsig.Compiler.SlabPlan.Tmpl :=
    { key := { base := { k with pubIoWords := (ins ++ outs).toList }, calls := [] }, nin := ins.size }
  let tms := #[mk stackW (otherW ++ restW), mk (stackW ++ otherW) restW]
  let mut depthT : Array Nat := Array.replicate (depthOf.fold (fun a _ i => max a (i + 1)) 0) 0
  let mut otherT := 0
  for r in k.andRows do
    for l in [r.a, r.b, r.c] do
      for (x, _) in l.terms do
        if let some i := depthOf[x]? then depthT := depthT.modify i (· + 1)
        else if other.contains x then otherT := otherT + 1
  let sT := depthT.foldl (· + ·) 0
  let rows := (tms[1]!).portRows.toArray.map fun r =>
    let ws := Dsig.Compiler.SlabCall.rowWords r
    (rowTerms r, (ws.filterMap fun x => depthOf[x]?).eraseDups.toArray, ws.any other.contains)
  return { ok := true, flat := Dsig.Compiler.SlabPlan.flatKey (tms[0]!).key,
           readsIn := Dsig.Compiler.SlabPlan.readsIn (tms[0]!).key,
           rowsN := k.andRows.length, rowsT := rowsTerms k.andRows, mulP := mulProj (tms[0]!),
           pureN := tms.map (·.pureRows.length), pureT := tms.map fun t => rowsTerms t.pureRows,
           portN := tms.map (·.portRows.length), portT := tms.map fun t => rowsTerms t.portRows,
           free := tms.map (·.free.length), refT := #[sT, sT + otherT], rows, depthT, otherT }

/-- One cut rule's executions, by the walker. -/
structure RuleAcc where
  execs : Nat := 0
  ports : Nat := 0
  withPorts : Nat := 0
  links : Nat := 0
  rd : Nat := 0
  wr : Nat := 0
  /-- Distinct keys, with the instructions of their first execution. -/
  keys : Std.HashMap UInt64 Nat := {}
deriving Inhabited

def RuleAcc.add (a : RuleAcc) (es : Array Exec) : RuleAcc :=
  es.foldl (fun a e =>
    { execs := a.execs + 1, ports := a.ports + e.inPorts,
      withPorts := a.withPorts + (if e.inPorts > 0 then 1 else 0), links := a.links + e.links,
      rd := a.rd + e.rdWords, wr := a.wr + e.wrWords,
      keys := if a.keys.contains e.key then a.keys else a.keys.insert e.key e.instrs }) a

def walkRules : List Rule := [.bb, .loop, .loopCall, .frame]

structure W where
  atoms : Array Atom := #[]
  /-- Slots: the creating atom + 1 (0: below the frame's entry), the parent slot + 1 (0: none). -/
  slotAtom : Array Nat := #[]
  slotPar : Array Nat := #[]
  /-- A slot a code constant made (`PUSH`, `PC`, `CODESIZE`), and the values of ports whose word
  is one (the plan's constant pool, stack ports only). -/
  slotConst : Array Bool := #[]
  constVals : Std.HashSet Nat := {}
  frames : Nat := 0
  tmpls : Std.HashMap UInt64 TStat := {}
  tmplInstrs : Std.HashMap UInt64 Nat := {}
  /-- Each template's key as a `SlabPlan.Tmpl` under the two adapters (`planStat`). -/
  pstat : Std.HashMap UInt64 PStat := {}
  lifted : Std.HashMap (Nat × Nat) (Option UInt64) := {}
  tables : Std.HashMap Nat Sym.Code := {}
  cache : CostCache := {}
  rules : Array RuleAcc := #[{}, {}, {}, {}]
  fc : FormC := {}
  instrs : Nat := 0
  /-- Frames whose basic blocks are not as many as the walker's `bb` segments. -/
  misaligned : Nat := 0
  /-- Instructions other than moves that read an operand, and their operand reads (the
  one-instruction end). -/
  readers : Nat := 0
  reads : Nat := 0
deriving Inhabited

def rowUs (t : TStat) : Float :=
  usAnd * t.ands.toFloat + usMul * t.muls.toFloat + usWord * t.words.toFloat + usKf * t.calls.toFloat

/-- Form C's corrected cost (C1, `EXP` at its exponent and `FormC.extra` with the size gadget on
every memory instruction): rows, words and Keccak-f at the prices, and its table entries. -/
def modelOf (fc : FormC) : Float × Nat :=
  let x := fc.extra false
  let ands := fc.c1.ands + fc.expCost.ands + x.ands
  let muls := fc.c1.muls + fc.expCost.muls + x.muls
  let words := fc.words + x.words
  (usAnd * ands.toFloat + usMul * muls.toFloat + usWord * words.toFloat + usKf * fc.perms.toFloat,
   fc.memRd + fc.memWr + fc.rmwRd)

/-- One frame: its basic blocks with their templates and ports, and the walker's executions under
every rule. -/
def stepFrame (feats : List Sym.Feature) (w : W) (fr : FrameRec) : W := Id.run do
  let code := fr.ctx.code
  let h := keccakNat code
  let mut w := w
  let (c, tables) := match w.tables[h]? with
    | some c => (c, w.tables)
    | none => let c := table code; (c, w.tables.insert h c)
  w := { w with tables }
  let cfg : Sym.Cfg := { features := feats, code := some c }
  let (fcF, cache, iw) := formCFrame w.cache fr
  w := { w with cache, fc := w.fc.add { fcF with hist := fcF.hist, members := {}, pairs := {} },
                instrs := w.instrs + fr.runs.size, frames := w.frames + 1 }
  let segs := walkRules.map fun ru => frameSegs ru h fr iw
  let bbSegs := segs.headD #[]
  for es in segs, k in [0:4] do
    w := { w with rules := w.rules.modify k (·.add es) }
  let runs := fr.runs
  let opAt (j : Nat) : Option Jaune.Op := (runs[j]?).bind (·.getOp)
  let byteAt (j : Nat) : Nat := match runs[j]? with
    | some r => if r.pc < code.size then (code.get! r.pc).toNat else 0
    | none => 0
  let frameIx := w.frames - 1
  let mut stack : Array Nat := #[]
  let mut i := 0
  let mut x := 0
  while i < runs.size do
    let some r := runs[i]? | break
    let start := r.pc
    let mut j := i + 1
    let mut pj := match r.getOp with | some (.jump .jump) | some (.jump .jumpi) => true | _ => false
    while j < runs.size && !pj && !(match opAt j with | some (.jump .jumpdest) => true | _ => false) do
      pj := match opAt j with | some (.jump .jump) | some (.jump .jumpi) => true | _ => false
      j := j + 1
    let d := r.state.machine.stack.length
    let key ← match w.lifted[(h, start)]? with
      | some key => pure key
      | none =>
        match tmplOf cfg c start with
        | .tree key t nHand _ nw cut =>
          if !w.tmpls.contains key then
            let (ts, ps) := lowerTmplWith planStat t nHand cut nw false
            w := { w with tmpls := w.tmpls.insert key ts, pstat := w.pstat.insert key (ps.getD {}),
                          tmplInstrs := w.tmplInstrs.insert key (j - i) }
          w := { w with lifted := w.lifted.insert (h, start) (some key) }
          pure (some key)
        | .stop .. =>
          w := { w with lifted := w.lifted.insert (h, start) none }
          pure none
    let fits := Seg.segDepth c.getOp start ≤ d && d + Seg.blockLen c.getOp start ≤ 1024
    let (fc, cache, _) := formCRange w.cache fr i j
    w := { w with cache }
    let (mUs, mTab) := modelOf fc
    let e := bbSegs.getD x { key := 0 }
    let g := w.atoms.size
    let mut a : Atom := { frame := frameIx, instrs := j - i, modelUs := mUs, modelTab := mTab,
                          walkTab := e.rdWords + e.wrWords, walkPorts := e.inPorts }
    if let some k := (if fits then key else none) then
      let t := (w.tmpls[k]?).getD {}
      a := { a with key := k, cov := true, liftUs := rowUs t, liftTab := t.mreads + t.mwrites,
                    terms := t.terms }
    -- the slot pass
    let entry := stack
    let mut ports : Array (Nat × Nat) := #[]
    let mut slotAtom := w.slotAtom
    let mut slotPar := w.slotPar
    let mut slotConst := w.slotConst
    let mut constVals := w.constVals
    w := { w with slotAtom := #[], slotPar := #[], slotConst := #[], constVals := {} }
    let mut readers := 0
    let mut reads := 0
    for q in [i:j] do
      let b := byteAt q
      let need := if b ≥ 0x80 && b ≤ 0x8f then b - 0x7f
        else if b ≥ 0x90 && b ≤ 0x9f then b - 0x8e
        else if b == 0x50 then 1
        else if b == 0x5b then 0
        else ((arity b).getD (0, 0)).1
      if stack.size < need then
        let mut low : Array Nat := #[]
        for _ in [0:need - stack.size] do
          low := low.push slotAtom.size
          slotAtom := slotAtom.push 0
          slotPar := slotPar.push 0
          slotConst := slotConst.push false
        stack := low ++ stack
      let n := stack.size
      if b ≥ 0x80 && b ≤ 0x8f then
        let src := stack[n - (b - 0x7f)]!
        stack := stack.push slotAtom.size
        slotAtom := slotAtom.push (g + 1)
        slotPar := slotPar.push (src + 1)
        slotConst := slotConst.push false
      else if b ≥ 0x90 && b ≤ 0x9f then
        stack := stack.swapIfInBounds (n - 1) (n - 1 - (b - 0x8f))
      else if b == 0x50 then
        stack := stack.pop
      else if b == 0x5b then
        pure ()
      else
        let (ar, p) := (arity b).getD (0, 0)
        if ar > 0 then readers := readers + 1
        reads := reads + ar
        for o in [0:ar] do
          let mut s := stack[n - 1 - o]!
          while slotPar[s]! != 0 && slotAtom[s]! == g + 1 do
            s := slotPar[s]! - 1
          if slotAtom[s]! != g + 1 && !ports.any (·.1 == s) then
            let mut dd := 0
            while dd < entry.size && entry[entry.size - 1 - dd]! != s do
              dd := dd + 1
            ports := ports.push (s, dd)
            -- a port whose word an earlier block pushed from its code: linked to a constant
            let mut root := s
            while slotPar[root]! != 0 do
              root := slotPar[root]! - 1
            if slotConst[root]! then
              if let some v := (runs[q]?).bind (·.state.machine.stack[o]?) then
                constVals := constVals.insert v.toNat
        stack := stack.shrink (n - ar)
        for _ in [0:p] do
          stack := stack.push slotAtom.size
          slotAtom := slotAtom.push (g + 1)
          slotPar := slotPar.push 0
          slotConst := slotConst.push (codeConst b)
    w := { w with slotAtom, slotPar, slotConst, constVals, readers := w.readers + readers,
                  reads := w.reads + reads, atoms := w.atoms.push { a with ports } }
    i := j
    x := x + 1
  if x != bbSegs.size then w := { w with misaligned := w.misaligned + 1 }
  return w

def walk (dir : String) : IO (Nat × W) := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  let ref ← IO.mkRef ({} : W)
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (_ : TxRun) (acc : Acc) => do
      for fr in acc.frames do
        if !fr.ranCode || fr.ctx.code.size == 0 then continue
        ref.modify fun w => stepFrame feats w fr
  return (r.number, ← ref.get)

/-! ## Fusion -/

/-- The root of slot `s` seen from a region that starts at atom `st`: `DUP` parents made inside
the region followed; `none` when the root is made inside the region (internal). -/
def resolve (slotAtom slotPar : Array Nat) (st s : Nat) : Option Nat := Id.run do
  let mut r := s
  while slotPar[r]! != 0 && slotAtom[r]! ≥ st + 1 do
    r := slotPar[r]! - 1
  return if slotAtom[r]! ≥ st + 1 then none else some r

def distinctRoots (ext : Array (Nat × Float)) : Nat :=
  if ext.size ≤ 1 then ext.size else
    (ext.foldl (fun (s : Std.HashSet Nat) (r, _) => s.insert r) {}).size

/-- The region starting at `s1` (ports `l`) followed by one with ports `r`: the fused region's
ports and the key terms of the reads that became internal. -/
def mergeExt (slotAtom slotPar : Array Nat) (s1 : Nat) (l r : Array (Nat × Float)) :
    Array (Nat × Float) × Nat × Float := Id.run do
  let mut out := l
  let mut saved : Float := 0
  for (s, t) in r do
    match resolve slotAtom slotPar s1 s with
    | none => saved := saved + t
    | some q => out := out.push (q, t)
  return (out, distinctRoots out, saved)

def b2n (b : Bool) : Nat := if b then 1 else 0

def saveUs (h : Hand) (npL npR npN : Nat) (savedT : Float) : Float :=
  let sp := npL + npR - npN
  match h with
  | .alias => usTerm * savedT
  | .copy => 2.2 * sp.toFloat
  | .lane => 10.7 * (b2n (npL > 0) + b2n (npR > 0) - b2n (npN > 0)).toFloat + 0.28 * sp.toFloat

/-- Adjacent symbol pairs: occurrences (left region starts, possibly stale) and counts. -/
structure Pairs where
  ids : Std.HashMap (Nat × Nat) Nat := {}
  syms : Array (Nat × Nat) := #[]
  cnt : Array Nat := #[]
  occ : Array (Array Nat) := #[]
  dead : Array Bool := #[]
deriving Inhabited

def Pairs.add (p : Pairs) (a b s : Nat) : Pairs × Option Nat :=
  if a == 0 || b == 0 || a == b then (p, none) else
  match p.ids[(a, b)]? with
  | some i => ({ p with cnt := p.cnt.modify i (· + 1), occ := p.occ.modify i (·.push s) }, some i)
  | none =>
    let i := p.syms.size
    ({ ids := p.ids.insert (a, b) i, syms := p.syms.push (a, b), cnt := p.cnt.push 1,
       occ := p.occ.push #[s], dead := p.dead.push false }, some i)

def Pairs.dec (p : Pairs) (a b : Nat) : Pairs :=
  if a == 0 || b == 0 || a == b then p else
  match p.ids[(a, b)]? with
  | some i => { p with cnt := p.cnt.modify i (· - 1) }
  | none => p

/-- A max-heap of (count, pair), ties to the older pair. -/
def hBelow (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 > b.2)

partial def siftUp (h : Array (Nat × Nat)) (i : Nat) : Array (Nat × Nat) :=
  if i == 0 then h else
    let p := (i - 1) / 2
    if hBelow h[p]! h[i]! then siftUp (h.swapIfInBounds p i) p else h

partial def siftDown (h : Array (Nat × Nat)) (i : Nat) : Array (Nat × Nat) :=
  let l := 2 * i + 1
  let m := if l < h.size && hBelow h[i]! h[l]! then l else i
  let m := if l + 1 < h.size && hBelow h[m]! h[l + 1]! then l + 1 else m
  if m == i then h else siftDown (h.swapIfInBounds i m) m

def hPush (h : Array (Nat × Nat)) (x : Nat × Nat) : Array (Nat × Nat) := siftUp (h.push x) h.size

def hPop (h : Array (Nat × Nat)) : Option ((Nat × Nat) × Array (Nat × Nat)) :=
  if h.isEmpty then none else
    let top := h[0]!
    let last := h.back!
    let h := h.pop
    if h.isEmpty then some (top, h) else some (top, siftDown (h.set! 0 last) 0)

def hashBase : UInt64 := 0x100000001b3

/-- A rule's hash from its basic-block keys in order (`hash a * base ^ |b| + hash b` for a
concatenation). -/
def atomHash (k : UInt64) : UInt64 := mixHash k 0x9e3779b97f4a7c15

/-- What fusion settles at. -/
structure Fixed where
  /-- Rules in use: hash ↦ (span in basic blocks, instances). -/
  rules : Std.HashMap UInt64 (Nat × Nat) := {}
  /-- The regions: a region starts at each live atom; its symbol. -/
  alive : Array Bool := #[]
  sym : Array Nat := #[]
deriving Inhabited

def bucket (n : Nat) : String :=
  if n ≤ 1 then "1" else
    let k := Nat.log2 (n - 1) + 1
    s!"{2 ^ (k - 1) + 1}-{2 ^ k}"

/-- The block's region sequence as it stands: runs of one symbol, and the hand-off between
consecutive repetitions (the ports one repetition reads from the one before). -/
def runsReport (indent : String) (alive : Array Bool) (sym nxt : Array Nat) (ext : Array (Array (Nat × Float)))
    (np : Array Nat) (slotAtom slotPar : Array Nat) (starts : Array Nat) (none_ : Nat) : IO Unit := do
  let mut runs := 0
  let mut reps := 0
  let mut longest := 0
  let mut sp := 0
  let mut st : Float := 0
  let mut unl := 0
  for s0 in starts do
    let mut s := s0
    let mut len := 0
    let mut prev := none_
    while s != none_ do
      if !alive[s]! then break
      if prev != none_ && sym[s]! != 0 && sym[s]! == sym[prev]! then
        len := len + 1
        let (_, npN, savedT) := mergeExt slotAtom slotPar prev ext[prev]! ext[s]!
        sp := sp + (np[prev]! + np[s]! - npN)
        st := st + savedT
        unl := unl + (b2n (np[prev]! > 0) + b2n (np[s]! > 0) - b2n (npN > 0))
      else
        if len ≥ 2 then
          runs := runs + 1
          reps := reps + len
          longest := max longest len
        len := 1
      prev := s
      s := nxt[s]!
    if len ≥ 2 then
      runs := runs + 1
      reps := reps + len
      longest := max longest len
  say s!"{indent}runs of one template (loop bodies, not fused): {fmt runs} runs, {fmt reps} repetitions, longest {fmt longest}; ports a repetition reads from the one before {fmt sp} (alias {ms (usTerm * st)} ms, copy {ms (2.2 * sp.toFloat)} ms, lane {ms (10.7 * unl.toFloat + 0.28 * sp.toFloat)} ms: what a run-length entry would remove if its iterations' hand-off were free)"

/-- Re-Pair from basic blocks under one setting; prints its trajectory and fixed point. -/
def repair (atoms : Array Atom) (aTerms : Array (Array (Nat × Float))) (slotAtom slotPar : Array Nat)
    (hand : Hand) (deriv : Float) (cache : Std.HashSet UInt64) (instTot : Float) : IO Fixed := do
  let n := atoms.size
  let none_ := n
  -- symbols: 0 is the barrier (an uncovered block)
  let mut symOf : Std.HashMap UInt64 Nat := {}
  let mut symTerms : Array Nat := #[0]
  let mut symSpan : Array Nat := #[1]
  let mut symHash : Array UInt64 := #[0]
  let mut symPow : Array UInt64 := #[hashBase]
  let mut symCount : Array Nat := #[0]
  let mut symCached : Array Bool := #[false]
  let mut sym : Array Nat := Array.replicate n 0
  for a in atoms, i in [0:n] do
    if a.cov then
      match symOf[a.key]? with
      | some s =>
        sym := sym.set! i s
        symCount := symCount.modify s (· + 1)
      | none =>
        let s := symTerms.size
        symOf := symOf.insert a.key s
        let hh := atomHash a.key
        symTerms := symTerms.push a.terms
        symSpan := symSpan.push 1
        symHash := symHash.push hh
        symPow := symPow.push hashBase
        symCount := symCount.push 1
        symCached := symCached.push (cache.contains hh)
        sym := sym.set! i s
  let mut nxt : Array Nat := Array.replicate n none_
  let mut prv : Array Nat := Array.replicate n none_
  let mut starts : Array Nat := #[]
  for i in [0:n] do
    if i + 1 < n && atoms[i + 1]!.frame == atoms[i]!.frame then
      nxt := nxt.set! i (i + 1)
      prv := prv.set! (i + 1) i
    if i == 0 || atoms[i - 1]!.frame != atoms[i]!.frame then starts := starts.push i
  let mut alive : Array Bool := Array.replicate n true
  let mut ext := aTerms
  let mut np : Array Nat := aTerms.map (·.size)
  let mut ports := np.foldl (· + ·) 0
  let mut linked := np.foldl (fun a k => a + b2n (k > 0)) 0
  let mut termsT : Float := aTerms.foldl (fun a e => e.foldl (fun a (_, t) => a + t) a) 0
  let mut inst := n
  let mut dictTerms := 0
  let mut dictN := 0
  let mut dictNew := 0
  for s in [1:symTerms.size] do
    dictTerms := dictTerms + symTerms[s]!
    dictN := dictN + 1
    if !symCached[s]! then dictNew := dictNew + 1
  let mut pairs : Pairs := {}
  for i in [0:n] do
    if nxt[i]! != none_ then
      pairs := (pairs.add sym[i]! sym[nxt[i]!]! i).1
  let mut heap : Array (Nat × Nat) := #[]
  for i in [0:pairs.cnt.size] do
    heap := hPush heap (pairs.cnt[i]!, i)
  let line (f inst dictN ports linked dictTerms dictNew : Nat) (termsT : Float) : String :=
    let hs := hands.map fun h => handUs h ports linked termsT
    let dict := usTerm * dictTerms.toFloat + deriv * dictNew.toFloat
    let tot := instTot + handUs hand ports linked termsT + dict
    s!"   {fmt f}\t{fmt inst}\t{fmt dictN}\t{fmt ports}\t{fmt linked}\t{ms (hs.getD 0 0)}/{ms (hs.getD 1 0)}/{ms (hs.getD 2 0)}\t{fmt dictTerms}\t{fmt dictNew}\t{ms dict}\t{ms tot}"
  say s!"-- fusion, hand-off {hand.name}, derivation {f1 deriv} us a new template (instances {ms instTot} ms throughout)"
  runsReport "   at basic blocks: " alive sym nxt ext np slotAtom slotPar starts none_
  say "   fusions\tinstances\ttemplates\tports\tinstances with a port\thand-off ms alias/copy/lane\tdictionary terms\tnew templates\tdictionary ms\tTOTAL ms"
  say (line 0 inst dictN ports linked dictTerms dictNew termsT)
  let mut fusions := 0
  let mut nextPrint := 1
  repeat
    match hPop heap with
    | none => break
    | some ((c, pid), h') =>
      heap := h'
      if pairs.dead[pid]! then continue
      let (a, b) := pairs.syms[pid]!
      let mut seen : Std.HashSet Nat := {}
      let mut occs : Array (Nat × Nat) := #[]
      for s in pairs.occ[pid]! do
        if !seen.contains s && alive[s]! && sym[s]! == a then
          let s2 := nxt[s]!
          if s2 != none_ && sym[s2]! == b then
            occs := occs.push (s, s2)
            seen := seen.insert s
      pairs := { pairs with occ := pairs.occ.set! pid (occs.map (·.1)), cnt := pairs.cnt.set! pid occs.size }
      if occs.isEmpty then
        pairs := { pairs with dead := pairs.dead.set! pid true }
        continue
      if occs.size < c then
        heap := hPush heap (occs.size, pid)
        continue
      let merged := occs.map fun (s1, s2) => mergeExt slotAtom slotPar s1 ext[s1]! ext[s2]!
      let mut saving : Float := 0
      for (s1, s2) in occs, (_, npN, savedT) in merged do
        saving := saving + saveUs hand np[s1]! np[s2]! npN savedT
      let hab := symHash[a]! * symPow[b]! + symHash[b]!
      let cached := cache.contains hab
      let dict := usTerm * (symTerms[a]! + symTerms[b]!).toFloat + (if cached then 0 else deriv)
      if saving ≤ dict then
        pairs := { pairs with dead := pairs.dead.set! pid true }
        continue
      -- fuse at every occurrence
      let ns := symTerms.size
      symTerms := symTerms.push (symTerms[a]! + symTerms[b]!)
      symSpan := symSpan.push (symSpan[a]! + symSpan[b]!)
      symHash := symHash.push hab
      symPow := symPow.push (symPow[a]! * symPow[b]!)
      symCount := symCount.push 0
      symCached := symCached.push cached
      let mut touched : Array Nat := #[]
      for (s1, s2) in occs, (e, npN, savedT) in merged do
        let p0 := prv[s1]!
        let x := if p0 != none_ then sym[p0]! else 0
        let n2 := nxt[s2]!
        let y := if n2 != none_ then sym[n2]! else 0
        pairs := (pairs.dec x a).dec b y
        sym := sym.set! s1 ns
        alive := alive.set! s2 false
        nxt := nxt.set! s1 n2
        if n2 != none_ then prv := prv.set! n2 s1
        ports := ports + npN - np[s1]! - np[s2]!
        linked := linked + b2n (npN > 0) - b2n (np[s1]! > 0) - b2n (np[s2]! > 0)
        termsT := termsT - savedT
        ext := (ext.set! s1 e).set! s2 #[]
        np := (np.set! s1 npN).set! s2 0
        inst := inst - 1
        for q in [a, b] do
          symCount := symCount.modify q (· - 1)
          if symCount[q]! == 0 then
            dictTerms := dictTerms - symTerms[q]!
            dictN := dictN - 1
            if !symCached[q]! then dictNew := dictNew - 1
        symCount := symCount.modify ns (· + 1)
        if symCount[ns]! == 1 then
          dictTerms := dictTerms + symTerms[ns]!
          dictN := dictN + 1
          if !cached then dictNew := dictNew + 1
        if p0 != none_ then
          let (p, i?) := pairs.add x ns p0
          pairs := p
          if let some i := i? then touched := touched.push i
        if n2 != none_ then
          let (p, i?) := pairs.add ns y s1
          pairs := p
          if let some i := i? then touched := touched.push i
      for i in touched do
        heap := hPush heap (pairs.cnt[i]!, i)
      fusions := fusions + 1
      if fusions == nextPrint then
        say (line fusions inst dictN ports linked dictTerms dictNew termsT)
        nextPrint := 2 * nextPrint
  say (line fusions inst dictN ports linked dictTerms dictNew termsT)
  -- the fixed point
  let dict := usTerm * dictTerms.toFloat + deriv * dictNew.toFloat
  let hs := hands.map fun h => handUs h ports linked termsT
  let barrier := atoms.foldl (fun s a => s + b2n (!a.cov)) 0
  say s!"   FIXED POINT ({hand.name}, derivation {f1 deriv}): {fmt fusions} fusions; instances {fmt inst} ({fmt barrier} uncovered blocks); templates {fmt dictN} ({fmt dictNew} new); ports {fmt ports} ({fmt (4 * ports)} 64-bit words), instances with a port {fmt linked}; instances {ms instTot} ms + hand-off {ms (handUs hand ports linked termsT)} ms (alias {ms (hs.getD 0 0)}, copy {ms (hs.getD 1 0)}, lane {ms (hs.getD 2 0)}) + dictionary {ms dict} ms ({fmt dictTerms} terms {ms (usTerm * dictTerms.toFloat)} ms, derivation {ms (deriv * dictNew.toFloat)} ms) = {ms (instTot + handUs hand ports linked termsT + dict)} ms"
  -- rule lengths
  let mut hist : Std.HashMap Nat (Nat × Nat) := {}
  let mut fx : Fixed := {}
  for s in [1:symTerms.size] do
    let k := symCount[s]!
    if k == 0 then continue
    let sp := symSpan[s]!
    let b := if sp ≤ 1 then 0 else Nat.log2 (sp - 1) + 1
    let (t, u) := hist.getD b (0, 0)
    hist := hist.insert b (t + 1, u + k)
    fx := { fx with rules := fx.rules.insert symHash[s]! (sp, k) }
  let hs := hist.toArray.qsort fun x y => x.1 < y.1
  say s!"   rule length (basic blocks spanned): templates / instances: {", ".intercalate (hs.toList.map fun (b, (t, u)) => s!"{bucket (2 ^ b)} {fmt t}/{fmt u}")}"
  runsReport "   at the fixed point: " alive sym nxt ext np slotAtom slotPar starts none_
  return { fx with alive, sym }

/-! ## The plan key's receiver count (`SlabPlanWeight.planKey_evalCount`) -/

/-- One adapter's count over a plan: the two sides of `planKey_evalCount` and the same plan under
a per-instance block reference. -/
structure PC where
  insts : Nat := 0
  tmpls : Nat := 0
  /-- Terms of the templates' slot-only rows, once per distinct template. -/
  pureT : Nat := 0
  /-- Per instance: terms of the rows that read an input port, and `mulProj`. -/
  portT : Nat := 0
  mulP : Nat := 0
  /-- Strided sums (one per slot word of a template with slot-only rows), by the mode the
  compiled `WiringC.strideSum` takes: the automaton, or term by term over the instance count. -/
  sums : Nat := 0
  sumsAuto : Nat := 0
  sumsTerm : Nat := 0
  sumsTermCount : Nat := 0
  /-- Under a per-instance block reference: each template's terms that read no input, once; per
  instance the terms that read an input; strided sums of every template's slot words. -/
  refTmplT : Nat := 0
  refInstT : Nat := 0
  refSums : Nat := 0
  /-- Flat (no groups): every instance's rows' terms. -/
  flatT : Nat := 0
  /-- Aligned groups (each template with slot-only rows: its slot rounded up to a power of two,
  its group aligned): range-sum products (`2 log2 count` a template), table reads (one a slot
  word), and the committed slot words exact, with slots rounded up, and with groups rounded up. -/
  rangeProd : Nat := 0
  tableReads : Nat := 0
  wordsExact : Nat := 0
  wordsSlot : Nat := 0
  wordsGroup : Nat := 0
  /-- Templates and their instances by instance count (bucket `k`: `2^(k-1) < count <= 2^k`). -/
  byCount : Array (Nat × Nat) := Array.replicate 20 (0, 0)
  /-- Each template grouped only where that is cheaper: its slot-only rows once plus its strided
  sums, or those rows in every instance (us, the slot-only part only). -/
  hybridUs : Float := 0
  hybridGrouped : Nat := 0
  /-- The same under the per-instance block reference. -/
  hybridRefUs : Float := 0
  hybridRefGrouped : Nat := 0
deriving Inhabited

/-- The least power of two at least `n` (1 for 0). -/
def pow2Up (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1) + 1)

/-- `ceil (log2 n)`. -/
def log2Up (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- The odd part of a stride and whether the compiled strided sum takes it term by term. -/
def termByTerm (stride count : Nat) : Bool :=
  if stride == 0 then false else
    let s := stride / (stride &&& (2 ^ 64 - stride))
    s > 256 && s > count / 4

/-- The count of a plan whose regions start at the live atoms (`alive`), each an instance of the
template `sym` names, made of the basic blocks up to the next live atom of its frame. A region
whose first block has no template is left out (the cold tier). An input port of a block is
internal to its region when the slot pass resolves its word inside the region; a row then reads
an input of the region's template when it reads an external depth (or, under `R`, another
input); the rows of a block that read only internal ports join the template's slot-only rows. -/
def planCount (atoms : Array Atom) (pstat : Std.HashMap UInt64 PStat) (slotAtom slotPar : Array Nat)
    (alive : Array Bool) (sym : Array Nat) : Array PC := Id.run do
  let n := atoms.size
  let mut acc : Array PC := #[{}, {}]
  -- per distinct template: instances; per adapter (pure terms, slot words, reference template
  -- terms, has slot-only rows)
  let mut bySym : Std.HashMap Nat (Nat × Array (Nat × Nat × Nat × Bool)) := {}
  -- per distinct template, summed over its instances: rows' terms, and per adapter the port
  -- rows' terms and the terms that read an input
  let mut perSym : Std.HashMap Nat (Nat × Array (Nat × Nat)) := {}
  for s in [0:n] do
    if !alive[s]! then continue
    let a0 := atoms[s]!
    if !a0.cov then continue
    let mut e := s + 1
    while e < n && atoms[e]!.frame == a0.frame && !alive[e]! do e := e + 1
    let mut portT := #[0, 0]
    let mut inner := #[0, 0]
    let mut ref := #[0, 0]
    let mut pureT := #[0, 0]
    let mut free := #[0, 0]
    let mut pureAny := #[false, false]
    let mut rowsT := 0
    let mut mulP := 0
    let mut innerPorts := 0
    for g in [s:e] do
      let a := atoms[g]!
      let p := (pstat[a.key]?).getD {}
      let mut ext : Std.HashSet Nat := {}
      let mut known : Std.HashSet Nat := {}
      for (σ, d) in a.ports do
        known := known.insert d
        if (resolve slotAtom slotPar s σ).isSome then ext := ext.insert d
        else innerPorts := innerPorts + 1
      let isExt (d : Nat) : Bool := ext.contains d || !known.contains d
      for (t, ds, oth) in p.rows do
        let x := ds.any isExt
        if !ds.isEmpty then
          if x then portT := portT.modify 0 (· + t) else inner := inner.modify 0 (· + t)
        if oth || x then portT := portT.modify 1 (· + t) else inner := inner.modify 1 (· + t)
      let refS := (List.range p.depthT.size).foldl (fun acc d => if isExt d then acc + p.depthT[d]! else acc) 0
      ref := #[ref[0]! + refS, ref[1]! + refS + p.otherT]
      for X in [0:2] do
        pureT := pureT.modify X (· + p.pureT[X]!)
        free := free.modify X (· + p.free[X]!)
        pureAny := pureAny.modify X (· || p.pureN[X]! > 0)
      rowsT := rowsT + p.rowsT
      mulP := mulP + p.mulP
    for X in [0:2] do
      acc := acc.modify X fun c =>
        { c with insts := c.insts + 1, portT := c.portT + portT[X]!, mulP := c.mulP + mulP,
                 refInstT := c.refInstT + ref[X]!, flatT := c.flatT + rowsT }
    let k := sym[s]!
    let (f0, q0) := perSym.getD k (0, #[(0, 0), (0, 0)])
    perSym := perSym.insert k (f0 + rowsT, (List.range 2).toArray.map fun X =>
      ((q0[X]!).1 + portT[X]!, (q0[X]!).2 + ref[X]!))
    match bySym[k]? with
    | some (u, v) => bySym := bySym.insert k (u + 1, v)
    | none =>
      bySym := bySym.insert k (1, (List.range 2).toArray.map fun X =>
        (pureT[X]! + inner[X]!, free[X]! + 4 * innerPorts, rowsT - ref[X]!, pureAny[X]! || inner[X]! > 0))
  for (sk, (u, v)) in bySym.toList do
    let (fT, q) := perSym.getD sk (0, #[(0, 0), (0, 0)])
    for X in [0:2] do
      let (pt, fr, rt, any) := v[X]!
      acc := acc.modify X fun c =>
        let tb := termByTerm fr u
        { c with
          tmpls := c.tmpls + 1, pureT := c.pureT + pt, refTmplT := c.refTmplT + rt,
          refSums := c.refSums + fr,
          sums := c.sums + (if any then fr else 0),
          sumsAuto := c.sumsAuto + (if any && !tb then fr else 0),
          sumsTerm := c.sumsTerm + (if any && tb then fr else 0),
          sumsTermCount := c.sumsTermCount + (if any && tb then fr * u else 0),
          rangeProd := c.rangeProd + (if any then 2 * log2Up u else 0),
          tableReads := c.tableReads + (if any then fr else 0),
          wordsExact := c.wordsExact + u * fr,
          wordsSlot := c.wordsSlot + u * (if any then pow2Up fr else fr),
          wordsGroup := c.wordsGroup + (if any then pow2Up (u * pow2Up fr) else u * fr),
          byCount := c.byCount.modify (log2Up u) fun (t, i) => (t + 1, i + u),
          hybridUs := c.hybridUs + min (usTerm * fT.toFloat)
            (usTerm * (pt + (q[X]!).1).toFloat + (if any then 5.0 * fr.toFloat else 0)),
          hybridGrouped := c.hybridGrouped + (if usTerm * (pt + (q[X]!).1).toFloat + (if any then 5.0 * fr.toFloat else 0) < usTerm * fT.toFloat then 1 else 0),
          hybridRefUs := c.hybridRefUs + min (usTerm * fT.toFloat)
            (usTerm * (rt + (q[X]!).2).toFloat + (if rt > 0 then 5.0 * fr.toFloat else 0)),
          hybridRefGrouped := c.hybridRefGrouped + (if usTerm * (rt + (q[X]!).2).toFloat + (if rt > 0 then 5.0 * fr.toFloat else 0) < usTerm * fT.toFloat then 1 else 0) }
  return acc

def adapterName (X : Nat) : String := if X == 0 then "S (entry stack words are the inputs)" else "R (every word the template does not compute is an input)"

def planLines (what : String) (pcs : Array PC) (pool : Nat) : IO Unit := do
  say s!"PLAN KEY COUNT, {what}"
  for c in pcs, X in [0:2] do
    let landed := c.pureT + pool + c.portT + c.mulP
    let refT := c.refTmplT + pool + c.refInstT + c.mulP
    say s!"   {adapterName X}: {fmt c.insts} instances of {fmt c.tmpls} templates"
    say s!"      landed (planKey_evalCount): pure rows' terms once per template {fmt c.pureT} + pool {fmt pool} + per instance: port rows' terms {fmt c.portT} + mulProj {fmt c.mulP} + pins 0 = evalTerms {fmt landed} = {ms (usTerm * landed.toFloat)} ms; evalSums {fmt c.sums} (automaton {fmt c.sumsAuto}, term by term {fmt c.sumsTerm} over {fmt c.sumsTermCount} instance terms)"
    say s!"      per-instance block reference: template terms reading no input once {fmt c.refTmplT} + pool {fmt pool} + per instance: terms reading an input {fmt c.refInstT} + mulProj {fmt c.mulP} = {fmt refT} = {ms (usTerm * refT.toFloat)} ms; strided sums {fmt c.refSums}"
    say s!"      landed / reference: {f1 (100 * landed.toFloat / (max refT 1).toFloat)}%; per-instance terms {fmt (c.portT + c.mulP)} against {fmt (c.refInstT + c.mulP)}"
    let flatT := c.flatT + c.mulP + pool
    let grouped := usTerm * landed.toFloat + 5.0 * c.sums.toFloat
    let aligned := usTerm * landed.toFloat + 0.025 * (c.rangeProd + c.tableReads).toFloat
    say s!"      FLAT {fmt flatT} terms = {ms (usTerm * flatT.toFloat)} ms | GROUPED as landed {ms (usTerm * landed.toFloat)} ms terms + {fmt c.sums} strided sums x 5 us (200 products x 25 ns, lv-wiring) {ms (5.0 * c.sums.toFloat)} ms = {ms grouped} ms | ALIGNED {ms (usTerm * landed.toFloat)} ms terms + {fmt c.rangeProd} range-sum products + {fmt c.tableReads} table reads at 25 ns each {ms (0.025 * (c.rangeProd + c.tableReads).toFloat)} ms = {ms aligned} ms"
    say s!"      HYBRID (a template grouped only where its strided sums cost less than its slot-only rows in every instance): {fmt c.hybridGrouped} of {fmt c.tmpls} templates grouped; {ms (c.hybridUs + usTerm * (pool + c.mulP).toFloat)} ms; under the per-instance reference {fmt c.hybridRefGrouped} grouped, {ms (c.hybridRefUs + usTerm * (pool + c.mulP).toFloat)} ms"
    say s!"      aligned padding: committed slot words exact {fmt c.wordsExact}, slots rounded up {fmt c.wordsSlot} ({f1 (100 * c.wordsSlot.toFloat / (max c.wordsExact 1).toFloat)}%, +{ms (0.4 * (c.wordsSlot - c.wordsExact).toFloat)} ms at 0.4 us a word), groups rounded up too {fmt c.wordsGroup} ({f1 (100 * c.wordsGroup.toFloat / (max c.wordsExact 1).toFloat)}%, +{ms (0.4 * (c.wordsGroup - c.wordsExact).toFloat)} ms)"
    if X == 0 then
      say s!"      templates / instances by instances per template: {", ".intercalate ((List.range 20).filterMap fun k => let (t, i) := c.byCount[k]!; if t == 0 then none else some s!"{if k == 0 then "1" else s!"{2 ^ (k - 1) + 1}-{2 ^ k}"}: {fmt t} / {fmt i} ({pct i c.insts})")}"

/-- Shares of a template's rows and terms that are port rows, over the covered instances. -/
def shareLines (cov : Array Atom) (pstat : Std.HashMap UInt64 PStat) : IO Unit := do
  for X in [0:2] do
    let mut hr : Array Nat := Array.replicate 11 0
    let mut ht : Array Nat := Array.replicate 11 0
    let mut pr := 0
    let mut ar := 0
    let mut pt := 0
    let mut allT := 0
    for a in cov do
      let p := (pstat[a.key]?).getD {}
      let br := if p.rowsN == 0 then 0 else 10 * p.portN[X]! / p.rowsN
      let bt := if p.rowsT == 0 then 0 else 10 * p.portT[X]! / p.rowsT
      hr := hr.modify br (· + 1)
      ht := ht.modify bt (· + 1)
      pr := pr + p.portN[X]!
      ar := ar + p.rowsN
      pt := pt + p.portT[X]!
      allT := allT + p.rowsT
    let bins (h : Array Nat) : String := ", ".intercalate ((List.range 11).map fun b =>
      s!"{if b == 10 then "100%" else s!"{10 * b}-{10 * b + 10}%"} {pct h[b]! cov.size}")
    say s!"   {adapterName X}: port rows {pct pr ar} of rows, port-row terms {pct pt allT} of terms, over instances"
    say s!"      instances by their template's share of port rows: {bins hr}"
    say s!"      instances by their template's share of terms in port rows: {bins ht}"

/-! ## The report -/

structure Base where
  name : String
  how : String
  inst : Nat
  distinct : Nat
  new : Nat
  ports : Nat
  withPorts : Nat
  links : Nat
  mem : Nat
  instUs : Float
  aliasTerms : Float
  dictTerms : Float
  /-- The terms of the new templates. -/
  newTerms : Float

/-- A baseline row and its totals; `meanT` is the basic-block templates' mean terms, the size the
derivation prices per template are for (a template of `t` terms priced `t / meanT` of it). -/
def baseLines (b : Base) (meanT : Float) : List String :=
  let hs := hands.map fun h => handUs h b.ports b.withPorts b.aliasTerms
  let tots := derivs.map fun d => hs.map fun x => b.instUs + x + usTerm * b.dictTerms + d * b.new.toFloat
  let scaled := derivs.map fun d => hs.map fun x => b.instUs + x + usTerm * b.dictTerms + d * b.newTerms / meanT
  [s!"{b.name}\t{b.how}\t{fmt b.inst}\t{fmt b.distinct}\t{fmt b.new}\t{fmt b.ports}\t{fmt (4 * b.ports)}\t{fmt b.withPorts}\t{fmt b.links}\t{fmt b.mem}\t{ms b.instUs}\t{ms (hs.getD 0 0)}\t{ms (hs.getD 1 0)}\t{ms (hs.getD 2 0)}\t{ms (usTerm * b.dictTerms)}\t{ms (70 * b.new.toFloat)}\t{ms (640 * b.new.toFloat)}",
   s!"   totals ms (derivation 0 / 70 / 640 per new template) x (hand-off alias, copy, lane): " ++
     " | ".intercalate (tots.map fun t => "/".intercalate (t.map ms)),
   s!"   totals ms with derivation by size (0 / 70 / 640 per {f1 meanT} terms): " ++
     " | ".intercalate (scaled.map fun t => "/".intercalate (t.map ms))]

/-- One recorded block as the registry sees it: per basic-block template of a covered execution,
its executions and their instructions. -/
structure RegBlock where
  num : Nat := 0
  instrs : Nat := 0
  ms : Nat := 0
  uses : Std.HashMap UInt64 (Nat × Nat) := {}
deriving Inhabited

/-- The registry table over `bs` from index `s` on: each block against the dictionary of the
blocks from `s` to the one before it (the cumulative cache), and against the block just before
only; the dictionary's size after the block (distinct templates, their key terms, AND rows and
words, as `TStat` counts them after Keccak-f calls and linear elimination); then the templates
and executions by the number of these blocks a template occurs in. -/
def regTable (bs : Array RegBlock) (tmpls : Std.HashMap UInt64 TStat) (s : Nat) : IO Unit := do
  let n := bs.size - s
  say s!"\nREGISTRY from block {(bs[s]!).num} ({n} blocks)"
  say "REUSE\tblock\tinstructions\tcovered executions\tcovered instructions\tdistinct templates\tnew templates\ttemplates cached\texecutions cached\tinstructions cached\ttemplates in the previous block\texecutions in the previous block\tnew templates' terms\tdictionary templates\tdictionary terms\tdictionary AND\tdictionary words"
  let mut dict : Std.HashSet UInt64 := {}
  let mut dT := 0
  let mut dA := 0
  let mut dW := 0
  let mut seenIn : Std.HashMap UInt64 (Nat × Nat) := {}
  for i in [s:bs.size] do
    let b := bs[i]!
    let prev : Std.HashMap UInt64 (Nat × Nat) := if i == s then {} else (bs[i - 1]!).uses
    let (ex, ins, hitT, hitE, hitN, prevT, prevE, newT) := b.uses.fold
      (fun (ex, ins, hT, hE, hN, pT, pE, nT) k (e, m) =>
        let hit := dict.contains k
        let inPrev := prev.contains k
        (ex + e, ins + m, hT + b2n hit, hE + (if hit then e else 0), hN + (if hit then m else 0),
         pT + b2n inPrev, pE + (if inPrev then e else 0),
         nT + (if hit then 0 else ((tmpls[k]?).map (·.terms)).getD 0)))
      (0, 0, 0, 0, 0, 0, 0, 0)
    for (k, (e, _)) in b.uses.toList do
      if !dict.contains k then
        let t := (tmpls[k]?).getD {}
        dT := dT + t.terms
        dA := dA + t.ands
        dW := dW + t.words
        dict := dict.insert k
      let (c, x) := seenIn.getD k (0, 0)
      seenIn := seenIn.insert k (c + 1, x + e)
    let c (a d : Nat) : String := if i == s then "-" else pct a d
    let nd := b.uses.size
    say s!"REUSE\t{b.num}\t{fmt b.instrs}\t{fmt ex}\t{fmt ins} ({pct ins b.instrs})\t{fmt nd}\t{fmt (nd - hitT)}\t{c hitT nd}\t{c hitE ex}\t{c hitN ins}\t{c prevT nd}\t{c prevE ex}\t{fmt newT}\t{fmt dict.size}\t{fmt dT}\t{fmt dA}\t{fmt dW}"
  say s!"TEMPLATES BY BLOCKS OCCURRED IN (of {n}): blocks\ttemplates\texecutions"
  for k in [1:n + 1] do
    let (t, e) := seenIn.fold (fun (t, e) _ (c, x) => if c == k then (t + 1, e + x) else (t, e)) (0, 0)
    say s!"BY\t{k}\t{fmt t}\t{fmt e}"

/-- `--reuse [--from <block>]...`: the cross-block template registry over the recordings in the
order given (`regTable`), from the first block and from each `--from` block. No fusion and no
plan key. -/
def reuseRun (dirs : List String) (froms : List Nat) : IO UInt32 := do
  let mut bs : Array RegBlock := #[]
  let mut tmpls : Std.HashMap UInt64 TStat := {}
  for dir in dirs do
    let t0 ← IO.monoMsNow
    let (num, w) ← walk dir
    let cov := w.atoms.filter (·.cov)
    let uses : Std.HashMap UInt64 (Nat × Nat) :=
      cov.foldl (fun m x => let (e, i) := m.getD x.key (0, 0); m.insert x.key (e + 1, i + x.instrs)) {}
    for (k, _) in uses.toList do
      if !tmpls.contains k then tmpls := tmpls.insert k ((w.tmpls[k]?).getD {})
    let ms := (← IO.monoMsNow) - t0
    say s!"walked block {num}: {fmt w.instrs} instructions, {fmt w.atoms.size} basic-block executions, {fmt cov.size} covered by a lifted template, of {fmt uses.size} templates, {ms} ms"
    bs := bs.push { num, instrs := w.instrs, ms, uses }
  for s in 0 :: ((froms.filterMap fun f => bs.findIdx? (·.num == f)).filter (· != 0)) do
    regTable bs tmpls s
  return 0

def run (dirs : List String) (planOnly : Bool) : IO UInt32 := do
  let mut prevKeys : Array (Std.HashSet UInt64) := #[{}, {}, {}, {}]
  let mut prevBb : Std.HashSet UInt64 := {}
  let settings : List (Hand × Float) := if planOnly then [(.copy, 0), (.lane, 0)]
    else hands.flatMap fun h => derivs.map fun d => (h, d)
  let ns := settings.length
  let mut caches : Array (Std.HashSet UInt64) := Array.replicate ns {}
  let mut blockNo := 0
  for dir in dirs do
    let t0 ← IO.monoMsNow
    let (num, w) ← walk dir
    let atoms := w.atoms
    say s!"\n=== block {num}: {fmt w.instrs} instructions in {fmt w.frames} code-running frames; walked and lifted in {(← IO.monoMsNow) - t0} ms ==="
    -- controls
    let cov := atoms.filter (·.cov)
    let covKeys := cov.foldl (fun (s : Std.HashSet UInt64) a => s.insert a.key) {}
    let covInstrs := cov.foldl (fun a x => a + x.instrs) 0
    let slotPorts := atoms.foldl (fun a x => a + x.ports.size) 0
    let walkPorts := atoms.foldl (fun a x => a + x.walkPorts) 0
    let tot := cov.foldl (fun (t : TStat) a => t.add { ((w.tmpls[a.key]?).getD {}) with portTerms := #[] }) {}
    say s!"controls: basic-block executions {fmt atoms.size} (walker bb segments {fmt (w.rules[0]!).execs}; frames whose counts differ {w.misaligned}); covered by a code-only template {fmt cov.size} ({fmt covInstrs} instructions, {pct covInstrs w.instrs}); distinct templates lifted {fmt w.tmpls.size}, of covered executions {fmt covKeys.size}; in ports by the slot pass {fmt slotPorts}, by the walker {fmt walkPorts}"
    let covUs := cov.foldl (fun a x => a + x.liftUs + usTab * x.liftTab.toFloat) 0
    say s!"   covered instances' keys: {fmt tot.ands} AND, {fmt tot.muls} mul, {fmt tot.words} words, {fmt tot.calls} Keccak-f, {fmt (tot.mreads + tot.mwrites)} table records = {ms covUs} ms"
    -- ratios
    let liftRows := cov.foldl (fun a x => a + x.liftUs) 0
    let modelCov := cov.foldl (fun a x => a + x.modelUs) 0
    let r := liftRows / modelCov
    let liftTab := cov.foldl (fun a x => a + x.liftTab) 0
    let walkTabCov := cov.foldl (fun a x => a + x.walkTab) 0
    let rho := liftTab.toFloat / (max walkTabCov 1).toFloat
    let dTerms := covKeys.fold (fun a k => a + ((w.tmpls[k]?).map (·.terms)).getD 0) 0
    let dInstrs := covKeys.fold (fun a k => a + (w.tmplInstrs[k]?).getD 0) 0
    let tau := dTerms.toFloat / (max dInstrs 1).toFloat
    let pt (a : Atom) (d : Nat) : Nat := (((w.tmpls[a.key]?).map (·.portTerms)).getD #[]).getD d 0
    let covPortTerms := cov.foldl (fun s a => a.ports.foldl (fun s (_, d) => s + pt a d) s) 0
    let covPorts := cov.foldl (fun s a => s + a.ports.size) 0
    let avgPT := covPortTerms.toFloat / (max covPorts 1).toFloat
    let unknown (a : Atom) : Bool := (((w.tmpls[a.key]?).map (·.portsUnknown)).getD 0) > 0
    let unkT := covKeys.fold (fun s k => s + (((w.tmpls[k]?).map (·.portsUnknown)).getD 0)) 0
    let unkP := cov.foldl (fun s a => if unknown a then s + a.ports.size else s) 0
    let zeroP := cov.foldl (fun s a => if unknown a then s else a.ports.foldl (fun s (_, d) => if pt a d == 0 then s + 1 else s) s) 0
    let meanT := dTerms.toFloat / (max covKeys.size 1).toFloat
    say s!"ratios from the covered basic blocks: lifted / form C rows+words+Keccak r = {f1 (100 * r)}% ({ms liftRows} / {ms modelCov} ms); lifted table records / walker records rho = {f1 (100 * rho)}% ({fmt liftTab} / {fmt walkTabCov}); lifted terms per distinct-template instruction tau = {f1 tau} ({fmt dTerms} / {fmt dInstrs}); key terms per in port {f1 avgPT} ({fmt covPortTerms} / {fmt covPorts}); in ports of covered instances read by no key term (the block's closing JUMP/JUMPI operands and words only moved to the cut) {fmt zeroP}; templates whose key's public words are not the circuit's (port terms unknown, counted 0) {fmt unkT}, their in ports {fmt unkP}; mean template terms {f1 meanT}"
    -- per-atom instance cost and port terms
    let instUs (a : Atom) : Float :=
      if a.cov then a.liftUs + usTab * a.liftTab.toFloat else r * a.modelUs + usTab * rho * a.walkTab.toFloat
    let aTerms : Array (Array (Nat × Float)) := atoms.map fun a =>
      a.ports.map fun (s, d) => (s, if a.cov then (pt a d).toFloat else avgPT)
    let instTot := atoms.foldl (fun s a => s + instUs a) 0
    let rowsAll := atoms.foldl (fun s a => s + (if a.cov then a.liftUs else r * a.modelUs)) 0
    -- baseline
    say "\nBASELINE (ports are 256-bit stack words; memory records are the walker's rdWords + wrWords)"
    say "granularity\thow\tinstances\tdistinct templates\tnew vs earlier blocks\tports\t64-bit port words\tinstances with a port\tproducer links\tmemory records\tinstances ms\thand-off ms alias\tcopy\tlane\tdictionary terms ms\tderivation ms at 70\tat 640"
    let bbNew := covKeys.fold (fun a k => if prevBb.contains k then a else a + 1) 0
    let bbAlias := aTerms.foldl (fun s e => e.foldl (fun s (_, t) => s + t) s) (0 : Float)
    let rb := w.rules[0]!
    let mut bases : Array Base := #[
      { name := "bb", how := "counted (lifted keys; uncovered blocks modelled)", inst := atoms.size,
        distinct := covKeys.size, new := bbNew, ports := slotPorts,
        withPorts := atoms.foldl (fun s a => s + b2n (!a.ports.isEmpty)) 0, links := rb.links,
        mem := rb.rd + rb.wr, instUs := instTot, aliasTerms := bbAlias, dictTerms := dTerms.toFloat,
        newTerms := covKeys.fold (fun a k => if prevBb.contains k then a else a + (((w.tmpls[k]?).map (fun (t : TStat) => t.terms)).getD 0).toFloat) (0 : Float) }]
    for ru in [Rule.loop, .loopCall, .frame], k in [1:4] do
      let ra := w.rules[k]!
      let nw := ra.keys.fold (fun a key _ => if (prevKeys[k]!).contains key then a else a + 1) 0
      let di := ra.keys.fold (fun a _ v => a + v) 0
      let ni := ra.keys.fold (fun a key v => if (prevKeys[k]!).contains key then a else a + v) 0
      bases := bases.push {
        name := ru.name, how := "modelled (form C x r, walker records x rho, terms tau x instructions)",
        inst := ra.execs, distinct := ra.keys.size, new := nw, ports := ra.ports, withPorts := ra.withPorts,
        links := ra.links, mem := ra.rd + ra.wr, instUs := rowsAll + usTab * rho * (ra.rd + ra.wr).toFloat,
        aliasTerms := avgPT * ra.ports.toFloat, dictTerms := tau * di.toFloat, newTerms := tau * ni.toFloat }
    for b in bases do
      for l in baseLines b meanT do say l
    -- the one-instruction end
    let fc := w.fc
    let (cUs, cTab) := modelOf fc
    let (_, linkedLanes, fcPorts, _) := fc.hist.fold (fun (a, b, c, d) _ (n, l, p, x) => (a + n, b + l, c + p, d + x)) (0, 0, 0, 0)
    let oneUs := cUs + usTab * cTab.toFloat
    say s!"one instruction per instance (form C, no dictionary): instances {fmt fc.instrs} instructions (lanes with rows or a result {fmt fc.lanes}); instance cost {ms oneUs} ms (rows, words, Keccak-f {ms cUs}, {fmt cTab} table entries {ms (usTab * cTab.toFloat)})"
    for (nm, p, l) in [("operands that are not literals of the block (form C's ports)", fcPorts, linkedLanes),
                        ("every operand read (the opcode's stack reads)", w.reads, w.readers)] do
      let hs := hands.map fun h => handUs h p l (avgPT * p.toFloat)
      say s!"   {nm}: ports {fmt p} ({fmt (4 * p)} 64-bit words), instances with a port {fmt l}; hand-off alias {ms (hs.getD 0 0)} ms (estimated: {f1 avgPT} terms a port), copy {ms (hs.getD 1 0)} ms, lane {ms (hs.getD 2 0)} ms; totals {"/".intercalate (hs.map fun x => ms (oneUs + x))} ms"
    say s!"   reference (SegCost.run, an older lowering): whole paths as lowered 33.1M distinct-template terms on block 26651203"
    -- fusion
    say "\nFUSION (Re-Pair from basic blocks; trajectory at every power of two of fusions)"
    let mut fixeds : Array Fixed := #[]
    -- the plan key at basic blocks
    let keyIds : Std.HashMap UInt64 Nat := covKeys.fold (fun m k => m.insert k m.size) {}
    let bbSym := atoms.map fun a => (keyIds[a.key]?).getD 0
    let nUnknown := covKeys.fold (fun a k => if ((w.pstat[k]?).map (·.ok)).getD false then a else a + 1) 0
    let nFlat := covKeys.fold (fun a k => if ((w.pstat[k]?).map (·.flat)).getD false then a else a + 1) 0
    let nIn := covKeys.fold (fun a k => if ((w.pstat[k]?).map (·.readsIn)).getD false then a else a + 1) 0
    say s!"\nPLAN KEY (SlabPlan.planKey, counted with Tmpl.pureRows, Tmpl.portRows, Tmpl.free, rowsTerms, mulProj on each lifted key): templates whose public words do not follow their spec (counted as no rows) {nUnknown}, their instances {fmt (cov.foldl (fun s a => if ((w.pstat[a.key]?).map (·.ok)).getD false then s else s + 1) 0)}, not flat {nFlat}, reading past numWords {nIn}; uncovered blocks (the cold tier, not counted) {fmt (atoms.size - cov.size)}; constant pool (distinct values of stack ports an earlier block pushed from its code) {fmt w.constVals.size}"
    planLines "basic blocks" (planCount atoms w.pstat w.slotAtom w.slotPar (Array.replicate atoms.size true) bbSym) w.constVals.size
    say "SHARE OF PORT ROWS (each covered instance weighted by one)"
    shareLines cov w.pstat
    for (h, d) in settings, si in [0:ns] do
      let t1 ← IO.monoMsNow
      let fx ← repair atoms aTerms w.slotAtom w.slotPar h d caches[si]! instTot
      say s!"   ({(← IO.monoMsNow) - t1} ms)"
      fixeds := fixeds.push fx
      if d == 0 && (h == .copy || h == .lane) then
        planLines s!"fusion fixed point ({h.name}, cached)" (planCount atoms w.pstat w.slotAtom w.slotPar fx.alive fx.sym) w.constVals.size
    -- across blocks
    if blockNo > 0 then
      let bbHit := covKeys.fold (fun a k => if prevBb.contains k then a + 1 else a) 0
      let bbHitI := cov.foldl (fun a x => if prevBb.contains x.key then a + 1 else a) 0
      say s!"\nACROSS BLOCKS (dictionaries of the {blockNo} earlier block(s) on the command line):"
      say s!"   basic-block templates already in the dictionary: {fmt bbHit} of {fmt covKeys.size} ({pct bbHit covKeys.size}), by executed instances {fmt bbHitI} of {fmt cov.size} ({pct bbHitI cov.size})"
      for (h, d) in settings, si in [0:ns] do
        let fx := fixeds[si]!
        let c := caches[si]!
        let (hit, hitI, all, allI) := fx.rules.fold (fun (a, b, c', d') k (_, u) =>
          if c.contains k then (a + 1, b + u, c' + 1, d' + u) else (a, b, c' + 1, d' + u)) (0, 0, 0, 0)
        let mark := if h == .copy && d == 0 then "  <- (copy, cached)" else ""
        say s!"   fused rules at the fixed point ({h.name}, derivation {f1 d}) already in that setting's dictionary: {fmt hit} of {fmt all} ({pct hit all}), by instances {fmt hitI} of {fmt allI} ({pct hitI allI}){mark}"
    -- the next block's caches
    prevBb := covKeys.fold (fun s k => s.insert k) prevBb
    for k in [1:4] do
      prevKeys := prevKeys.modify k fun s => (w.rules[k]!).keys.fold (fun s key _ => s.insert key) s
    for si in [0:ns] do
      caches := caches.modify si fun s => (fixeds[si]!).rules.fold (fun s k _ => s.insert k) s
    blockNo := blockNo + 1
  return 0

end Dreggference.Evm.PlanCensus

/-- The block numbers after each `--from`, and the arguments without the flags. -/
def splitArgs : List String → List Nat × List String
  | "--from" :: b :: rest => let (f, d) := splitArgs rest; ((b.toNat?).toList ++ f, d)
  | a :: rest => let (f, d) := splitArgs rest; (f, if a == "--plan" || a == "--reuse" then d else a :: d)
  | [] => ([], [])

def main (args : List String) : IO UInt32 := do
  let planOnly := args.contains "--plan"
  let reuse := args.contains "--reuse"
  let (froms, dirs) := splitArgs args
  if dirs.isEmpty then
    IO.eprintln "usage: evm-plan-census [--plan | --reuse [--from <block>]...] <recording dir>... (--plan: fusion only at (copy, cached) and (lane, cached); --reuse: the cross-block template registry only, from the first block and from each --from block)"
    return 2
  if reuse then Dreggference.Evm.PlanCensus.reuseRun dirs froms
  else Dreggference.Evm.PlanCensus.run dirs planOnly
