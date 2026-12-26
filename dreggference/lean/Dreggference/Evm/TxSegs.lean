-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxKeys
import Dreggference.Evm.SegFrame
import Dreggference.Evm.SegSuper

/-!
# A recorded transaction's frames as chains of template instances

`emit-evm-tx --segs <recording dir> <tx index>` replays the recorded block with Jaune and, for every
frame of the transaction that runs code, does what a prover and a receiver of a frame supplied as
basic-block instances (`CallTree.FrameKey.segs`, `Seg.segStmt`) do, on the recorded run:

* cuts the frame's run along the regions of its code (`Seg.region`: past the guards whose other side
  reverts and the forks whose arms meet; `--basic`: its executed basic blocks) and makes each a `Seg.Stage`:
  its start pc and extent, an atom base (`stride` apart), the frame's stack depth at its start, and the
  hand-off (the next stage follows, or the `JUMP` or `JUMPI` at the cut with the side the run takes). A
  region the run leaves inside, or that has no template or a large one, is cut shorter
  (`Region.follow`, `Region.shorter`);
* builds the frame's environment from the run (`frameEnv`): each instance's handed-in words are the
  stack at the block's entry, its snapshot the memory there, its entry return data (`Env.rd` at its
  base) the return data there, its own observations the words its
  observing instructions left (numbered as the lifter numbers them, by lifting the instance one
  instruction at a time), with no storage (`segStmt`'s environment);
* per instance: the template's plan (`segPlan`), the room (`Inst.deep`, `Inst.room`), the public
  words read at the instance's base, `KeyHyp` decided (`keyHypB`), and the witness solved from the
  public words against the template's key (`segKey`);
* per hand-off, what `Seg.Link` asks: the code (`Handoff.codeOk`), the depths, the jump target and
  condition read through the route map from the instance's published words (`cutPub`), every
  handed-in word of the next instance against its route's word, the next snapshot against the
  cut's memory and size, and the next entry return data against the return data the cut names;
* the composed tree (`chainTree`) run in the environment from the frame's first state, against
  Jaune's run of the frame.

Blocks with no template are reported by the reason the lift stops (`stopKey`), not hidden.
-/

namespace Dreggference.Evm.TxSegs
open Jaune Recording Sym Census TxKeys Seg
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl

/-- The spacing of the instances' atom bases: above every handed-in word and own observation. -/
def stride : Nat := 2 ^ 34

deriving instance Inhabited for Seg.Handoff
deriving instance Inhabited for Seg.Stage

/-- A template's circuit as a prover holds it: the path circuit of its spec (`lowerPathH`), the
prepared witness dependencies, and the key (`keyOfWith`: the circuit with its Keccak-f calls
lifted), or why there is none. -/
structure Lowered where
  circ : SlabCircuit
  solver : SlabSolve.Prepared
  key : Option (Dsig.Compiler.SlabCall.Circuit × (Nat → Nat))

def lowerSpec (P : PathSpec) : Lowered :=
  let r := (lowerPathH P).run SlabSt.empty
  let cc := r.2.toCircuit
  { circ := cc, solver := SlabSolve.prepare cc r.1.2, key := keyOfWith cc }

/-- The witness solved from the public words, and whether it satisfies the key (`keyOf` of the
path circuit), with the first failure. -/
def solveKey (L : Lowered) (pubV : List (BitVec 64)) : Bool × String × Array (BitVec 64) :=
  let cc := L.circ
  match L.key with
  | none => (false, "keyOf: the Keccak-f lift refused", #[])
  | some (kc, kmap) =>
    match L.solver.solve (cc.pubIoWords.zip pubV) with
    | .error e => (false, s!"solve: {e}", #[])
    | .ok wit =>
      let wf := fun i => wit.getD i 0#64
      if !SlabSolve.checkB cc pubV wf then (false, SlabSolve.firstFailure cc pubV wf, wit)
      else
        let wk := fun k => wf (kmap k)
        if SlabSolve.checkB kc.base pubV wk && callsOkB kc wk then (true, "", wit)
        else (false, s!"the key: {SlabSolve.firstFailure kc.base pubV wk}", wit)

/-- Sources of 256-bit values for the stage-map replay. Public indices are
absolute within the stage, stack slots are relative to the entry depth. -/
def routeText (offset : Nat) : Route → String
  | .slot i => s!"s{i}"
  | .pub i => s!"p{offset + i}"
  | .lit v => "l" ++ ":".intercalate ((limbs64 v).map fun x => toString x.toNat)

/-- The public indices consumed by `readsAt` and `reqsAt`. -/
def readRoutes (p : SegPlan) (h : Mem) : List String :=
  (p.spec.plan.mems.zipIdx.filterMap fun ((m, _, _), j) =>
    if m.beqP h then some s!"r{p.spec.nmb + j}:{p.spec.nmb + p.spec.nm + j}" else none) ++
  (p.spec.plan.reqs.zipIdx.filterMap fun ((m, _, _), j) =>
    if m.beqP h then some s!"k{p.spec.nrb + j}:{p.spec.nrb + p.spec.nr + j}:{p.spec.nrb + 2 * p.spec.nr + j}"
    else none)

/-- The ordering of `slotsOf`, including empty writes. The table's own old
values are omitted, as in `stripStep`. -/
def memoryRoutes (p : SegPlan) (source : Expr → String) : Mem → List String
  | .write h c o d =>
    let pairs := (writeRecs p.spec.shape (h, c, o, d)).map fun (a, v) => source a ++ "/" ++ source v
    memoryRoutes p source h ++ ("w" ++ ",".intercalate pairs) :: readRoutes p (.write h c o d)
  | h => readRoutes p h

/-- Template-side routes. These depend on the code and plan, independent
of which instance, its witness or the values in the emitted memory log. -/
def tableRoutes (p : SegPlan) : String :=
  let steps := match p.cut with
    | none => readRoutes p (.entry 0)
    | some cut =>
      let pubs := Seg.pubWords 0 p.depth (memFlat p.spec.shape cut.state.mem)
      let offset := p.spec.nb + 2 * p.spec.nl + 2 * p.path.allWrites.length +
        (Seg.pubWords 0 p.depth cut.state.stack).length
      memoryRoutes p (fun e => routeText offset (routeOf 0 p.depth pubs e)) cut.state.mem
  "|".intercalate ("e" :: steps)

/-- A template's circuit counts: the path circuit's AND and multiplication rows, words and public
words (its Keccak-f permutations as AND rows, as a batch member runs it), and the Keccak-f calls of
its key (`keyOfWith`). -/
structure TStat where
  ands : Nat := 0
  muls : Nat := 0
  words : Nat := 0
  pub : Nat := 0
  kec : Nat := 0
  depth : Nat := 0
  cutStack : Option Nat := none
  memory : String := ""
  deriving Inhabited

/-- A template as an instance is proved against: its start pc, its extent and the offsets of the words
its shape names (`Seg.shapeIn`), as `Tmpls.plans` is keyed. Two shapes of one region are two circuits. -/
structure TKey where
  start : Nat
  ext : Extent
  off : List Nat
  deriving BEq, Hashable, Inhabited

/-- One instance as a batch member: its template (`TKey`), whether its witness satisfies the key
(with the first failure), its public words and its witness (the path circuit's words). -/
structure InstOut where
  key : TKey
  stage : Nat
  ok : Bool
  why : String
  pub : List (BitVec 64)
  wit : Array (BitVec 64)

/-- The witnesses of a frame's instances (each a stage, its template's plan and its public words),
solved and checked against the keys, each template (start pc and shape) lowered once (the
witnesses kept where `keep` says); with each template lowered, its counts and, where `circ` asks for
it, its path circuit. -/
def solveAll (inst : Array (Nat × TKey × SegPlan × List (BitVec 64))) (circ : TKey → Bool) (keep : Bool) :
    Array InstOut × Array (TKey × TStat × Option SlabCircuit) := Id.run do
  let mut low : Std.HashMap TKey Lowered := {}
  let mut tmpl : Array (TKey × TStat × Option SlabCircuit) := #[]
  let mut out : Array InstOut := #[]
  -- Keep the circuit and its dependency lists only until their last use in this frame.
  let mut last : Std.HashMap TKey Nat := {}
  for (_, key, _, _) in inst, i in [0:inst.size] do
    last := last.insert key i
  for (stage, key, p, pubV) in inst, i in [0:inst.size] do
    let L ← match low[key]? with
      | some L => pure L
      | none =>
        let L := lowerSpec p.spec
        let kec := match L.key with
          | some (kc, _) => (kc.calls.map (·.instances)).sum
          | none => 0
        let st : TStat :=
          { ands := L.circ.andRows.length, muls := L.circ.mulRows.length,
            words := L.circ.numWords, pub := L.circ.pubIoWords.length, kec, depth := p.depth,
            cutStack := p.cut.map (·.state.stack.length), memory := if keep then tableRoutes p else "" }
        tmpl := tmpl.push (key, st, if circ key then some L.circ else none)
        pure L
    low := if last[key]? == some i then low.erase key else low.insert key L
    let (ok, why, wit) := solveKey L pubV
    -- a template whose lowering emitted `failRow` has no witness: say what it did not lower
    let why := if !ok && L.circ.andRows.contains failRow then
      let P := p.spec
      s!"a row no witness satisfies (failRow); operations not lowered: \
        {(sharedCost (P.defs.map Prod.snd ++ P.conds.map Prod.fst ++ P.outs ++ P.fins ++ P.bases)).missing}" else why
    out := out.push { key, stage, ok, why, pub := pubV, wit := if keep then wit else #[] }
  return (out, tmpl)

/-- The words of a frame's environment, by index. -/
structure Words where
  obs : Std.HashMap Nat U256 := {}
  rd : Std.HashMap Nat Bytes := {}
  mem : Std.HashMap Nat Memory := {}

def Words.env (w : Words) (ctx : CallContext) : Env :=
  { ctx, store := fun _ => 0, obs := fun n => w.obs.getD n 0, rd := fun n => w.rd.getD n []
    mem := fun b k => ((w.mem[b]?).map fun m => mb m k).getD 0
    msize := fun b => ((w.mem[b]?).map (·.size)).getD 0 }

/-- The instance at base `b` of the region `sp` from instruction `i` of the run: its handed-in words, its
snapshot, and the words its observing instructions left, numbered by lifting it one instruction at a
time from its entry. Returns the words and why the lift does not go through the region, if it does not. -/
def instWords (cfg : Cfg) (c : Code) (runs : Array Frame.Running) (w : Words) (b i : Nat) (sp : Span) :
    Words × Option String := Id.run do
  let some r := runs[i]? | return (w, some "no run")
  let st := r.state.machine.stack
  let mut w := w
  for word in st, k in [0:st.length] do
    w := { w with obs := w.obs.insert (b + k) word }
  w := { w with mem := w.mem.insert b r.state.machine.memory,
                rd := w.rd.insert b r.state.machine.returnData }
  let mut σ := segEntryAt b r.pc st.length
  let mut sp := sp
  let mut q := i
  while true do
    match sp with
    | .cut => return (w, none)
    | .run 0 k => sp := k
    | .run (n + 1) k =>
      match Sym.lift cfg c.getOp c.jumpOk none 1 σ with
      | .ok _ => return (w, none)
      | .error s =>
        if s.why != .fuel then return (w, some (stopKey s))
        for n in [σ.obs:s.state.obs] do
          if let (some r0, some r1) := (runs[q]?, runs[q + 1]?) then
            w := { w with obs := w.obs.insert n ((r1.state.machine.stack.head?).getD 0),
                          rd := w.rd.insert n (runBytes r0 r1) }
        σ := s.state
        q := q + 1
        sp := .run n k
    | .take t k =>
      let some a := armTake c.getOp c.jumpOk none t σ | return (w, some "a JUMPI side the lift does not take")
      σ := a.state
      q := q + 1
      sp := k
    | .fork nz z k =>
      let some a := (Span.fork nz z .cut).arm cfg c.getOp c.jumpOk none σ | return (w, some "a fork the lift does not take")
      let some q' := followSpan runs (.fork nz z .cut) q | return (w, some "a fork the run leaves")
      σ := a.state
      q := q'
      sp := k
  return (w, none)

/-- The first `size` bytes of a symbolic memory read in `env` (one memo for all of them, `memBytesC`). -/
def concMem (env : Env) (size : Nat) (h : Mem) : Array UInt8 := (memBytes env h 0 size).toArray

/-- An expression's form to depth `n`, for the report (`…` below it). -/
def Expr.brief : Nat → Expr → String
  | 0, _ => "…"
  | n + 1, e =>
    match e with
    | .lit k => toString k
    | .arg b o => s!"cd({Expr.brief n b}+{o})"
    | .env o => s!"{repr o}"
    | .obs i => s!"obs{i}"
    | .op1 o a => s!"{repr o}({Expr.brief n a})"
    | .op2 o a b => s!"{repr o}({Expr.brief n a}, {Expr.brief n b})"
    | .op3 o a b c => s!"{repr o}({Expr.brief n a}, {Expr.brief n b}, {Expr.brief n c})"
    | .keccak _ => "keccak(…)"
    | .load _ k => s!"sload({Expr.brief n k})"
    | .word (.mem _ b o l _) => s!"mload({Expr.brief n b}+{o}, {l})"
    | .word _ => "word(…)"
    | .rdsize j => s!"rdsize{j}"
    | .keccakR _ x l => s!"keccakR({Expr.brief n x}, {Expr.brief n l})"

/-- The distinct nodes a template may have: what planning and lowering it costs grows with their square
(`Plan` keeps lists of the nodes seen). -/
def budget : Nat := 4000

/-- The stage's template has at most `budget` distinct nodes. -/
def readable (p : SegPlan) : Bool :=
  let P := p.spec
  (postOrder (P.plan.base ++ P.outs ++ P.fins ++ P.defs.map (·.2) ++ P.conds.map (·.1) ++ P.bases)).size ≤ budget

/-- The computed bases a template's circuit checks (`PathSpec.bases`) or splits (`Seg.specBases`:
the bases of the memory reads its words make, and of the writes those memories hold). -/
def checkedBases (p : SegPlan) : List Expr :=
  p.mbases ++ (Seg.specBases p.spec).filter fun b => !p.mbases.any (·.beqP b)

/-- A template of one code, planned once: `segPlan` at its start pc and shape, whether it is within
the budget (`readable`), and the computed bases the circuit checks or splits (`Seg.specBases`
of the plan's spec). -/
structure Tmpl where
  plan : Option SegPlan
  readable : Bool := false
  bases : List Expr := []
  deriving Inhabited

/-- The templates of one code: its regions (`Seg.Regions`), the words each template's shape names
(`Seg.shapeWords`), by start pc and extent, and the plans by those and the offsets of the words
(`MemShape`). -/
structure Tmpls where
  regions : Regions := {}
  words : Std.HashMap (Nat × Extent) (List Expr) := {}
  plans : Std.HashMap TKey Tmpl := {}

/-- What one frame gave. -/
structure FrameSegs where
  frame : Nat
  /-- Its instances, and the basic blocks its run executes. -/
  blocks : Nat := 0
  basic : Nat := 0
  /-- Why each instance ends where it does. -/
  ends : Std.HashMap String Nat := {}
  planned : Nat := 0
  fits : Nat := 0
  hyp : Nat := 0
  sat : Nat := 0
  links : Nat := 0
  linksOk : Nat := 0
  memOk : Nat := 0
  /-- Whether the frame's read/write table holds over its instances' records (`tableRun`; `none`
  where a block has no template). -/
  table : Option Bool := none
  outcome : Bool := false
  composed : String := "none"
  real : String := ""
  /-- Blocks with no template or whose checks fail, by reason. -/
  why : Std.HashMap String Nat := {}
  /-- The first reason noted. -/
  first : String := ""
  /-- The instances solved, and the templates lowered for them. -/
  insts : Array InstOut := #[]
  tmpls : Array (TKey × TStat × Option SlabCircuit) := #[]
  /-- Stage and table records retained for the member map. -/
  stages : Array Stage := #[]
  routes : Array String := #[]
  memory : Array String := #[]
  mreads : Nat := 0
  mwrites : Nat := 0
  /-- The links a single circuit of the block would carry: each handed-in word the next
  instance's template reads (an atom of its plan), by the route of the cut word it is linked to
  (a literal, a handed-in word of the instance, a word the instance published). -/
  lk : Array Nat := #[0, 0, 0]

def FrameSegs.note (f : FrameSegs) (k : String) : FrameSegs :=
  { f with why := f.why.insert k (f.why.getD k 0 + 1), first := if f.first.isEmpty then k else f.first }

/-- Every block has a template whose instance holds, every hand-off holds and the composed tree's
run is Jaune's. -/
def FrameSegs.chains (f : FrameSegs) : Bool := f.first.isEmpty && f.composed == f.real

/-- Index a cut once for both the hand-off checks and the link counts. The tail
below the lifted stack still routes directly to the deeper entry words. -/
def cutRoutes (depth : Nat) (σ : SymState) : Nat → Route :=
  let pubs := pubWords 0 depth σ.stack
  let routes := (σ.stack.map (routeOf 0 depth pubs)).toArray
  fun j => match routes[j]? with
    | some r => r
    | none => .slot (depth + (j - routes.size))

theorem cutRoutes_eq (depth : Nat) (σ : SymState) (j : Nat) :
    cutRoutes depth σ j = routeAt 0 depth σ j := by
  simp only [cutRoutes, routeAt, List.getElem?_toArray, List.getElem?_map, List.size_toArray, List.length_map]
  cases σ.stack[j]? <;> rfl

def handWordsB (w : Nat → U256) (next : Nat) : Handoff → Bool
  | .fall => true
  | .jump => w 0 == next.toU256
  | .jumpi true => w 0 == next.toU256 && w 1 != 0
  | .jumpi false => w 1 == 0

/-- The words a range request's step reads, as the run has them: the lifted memory's words of
request `j`'s memory at the instance's base (`Seg.mw`). -/
def reqWords (env : Env) (b : Nat) (p : SegPlan) (j A : Nat) : Nat :=
  match p.spec.plan.reqs[j]? with
  | some (h, _, _) => mw (env.comap (b + ·)) h A
  | none => 0

/-- **The frame's read/write table on the run** (`Seg.MemTable.Holds`): the instances' records in
program order (`Seg.instSteps`: each instance's entry reads, its writes, its cut reads, as the
receiver derives them from the published words and route maps; each range request's step reads the
lifted memory's words at its aligned words, `reqWords`), run through a table whose words start at
zero: every read finds the word the table holds, and every write sets its word. Returns whether
every read held, the reads and writes, and the first read that did not.
Records are in table time order for each stage. Odd times are reads and
even times are writes. A write's old value comes from the table. -/
structure TableRun where
  reads : Nat := 0
  writes : Nat := 0
  records : Array String := #[]
  why : String := ""

def tableRun (env : Env) (ps : List (Stage × SegPlan)) (keep : Bool) : TableRun := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  let mut nr := 0
  let mut nw := 0
  let mut time := 0
  let mut records := #[]
  for (s, p) in ps do
    let mut rows := #[]
    for st in instSteps env s.base p s.pubIo (reqWords env s.base p) do
      for (A, v) in st.reads do
        nr := nr + 1
        if m.getD A 0 != v then
          return ⟨nr, nw, records, s!"the instance at pc {s.start} reads {v} at {A}, where the table holds {m.getD A 0}"⟩
        if keep then rows := rows.push s!"{time + 1}:{A}:{v}:{v}"
      for (A, _, v) in st.writes do
        nw := nw + 1
        if keep then rows := rows.push s!"{time + 2}:{A}:{m.getD A 0}:{v}"
        m := m.insert A v
      time := time + 2
    if keep then records := records.push (",".intercalate rows.toList)
  return ⟨nr, nw, records, ""⟩

/-- Hand-offs over the published words and the preceding stack, in top-first
order, including jump operands. The receiver also checks every entry stack
atom read by this template against its public word. -/
def stageRoutes (stages : Array Stage) (plans : Array (Option SegPlan)) (k : Nat) : String := Id.run do
  let some (some p) := plans[k]? | return "-\t-\t\t"
  let atoms := p.spec.plan.base.zipIdx.filterMap fun (e, i) =>
    match e with
    | .obs j => if j < p.depth then some s!"{j}:{i}" else none
    | _ => none
  let vars := ",".intercalate atoms
  let some next := stages[k + 1]? | return s!"end\t-\t\t{vars}"
  let some cut := p.cut | return s!"-\t-\t\t{vars}"
  let hand := stages[k]!.hand
  let tag := match hand with
    | .fall => "fall" | .jump => "jump"
    | .jumpi true => "taken" | .jumpi false => "skip"
  let routes := cutRoutes p.depth cut.state
  let offset := p.spec.nb + 2 * p.spec.nl + 2 * p.path.allWrites.length
  let src := (List.range (hand.drop + next.depth)).map fun j => routeText offset (routes j)
  return s!"{tag}\t{cut.state.pc}\t{",".intercalate src}\t{vars}"

/-- A region in short: the instructions of its runs, `T`/`F` for a `JUMPI` taken to one side, and
`(nz|z)` for a fork. -/
def _root_.Dreggference.Evm.Sym.Span.brief : Span → String
  | .cut => ""
  | .run n k => s!"{n}{match k with | .run _ _ => "." | _ => ""}{k.brief}"
  | .take b k => s!"{if b then "T" else "F"}{k.brief}"
  | .fork nz z k => s!"({nz.brief}|{z.brief}){k.brief}"

/-- `f ()` and the wall nanoseconds it took (`IO.lazyPure` keeps the work at this point). -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

/-- Milliseconds of nanoseconds. -/
def ms (ns : Nat) : Nat := ns / 1000000

/-- The first part of `keyHypB` that does not hold, by name and index (for the report). -/
def keyHypWhy (P : PathSpec) (pubV : List (BitVec 64)) (env : Env) : String :=
  if let some (i, _) := P.defs.find? fun (i, e) => env.obs i != e.eval env then s!"definition {i}" else
  if let some j := (List.range P.plan.base.length).find? (fun j => match P.plan.base[j]? with
      | some e => pubNat pubV j != (e.eval env).toNat
      | none => false) then s!"atom {j}" else
  if let some j := (List.range P.nl).find? (fun j =>
      (env.store (Nat.toU256 (pubNat pubV (P.nb + j)))).toNat != pubNat pubV (P.nb + P.nl + j)) then
    s!"storage read {j}" else
  if let some j := (List.range P.nc).find? (fun j => match P.plan.cds[j]? with
      | some (_, o) => (Bytes.toU256 (env.ctx.calldata.sliceD (pubNat pubV (P.ncb + j) + o) 32 0)).toNat !=
          pubNat pubV (P.ncb + P.nc + j)
      | none => false) then s!"call data record {j}" else
  if let some j := (List.range P.nm).find? (fun j => match P.plan.mems[j]? with
      | some (h, _, _) => (memWord env h (pubNat pubV (P.nmb + j))).toNat != pubNat pubV (P.nmb + P.nm + j)
      | none => false) then
    s!"memory record {j} at {pubNat pubV (P.nmb + j)}: memory {(match P.plan.mems[j]? with
      | some (h, _, _) => (memWord env h (pubNat pubV (P.nmb + j))).toNat | none => 0)}, published {pubNat pubV (P.nmb + P.nm + j)}" else
  if let some j := (List.range P.nr).find? (fun j => match P.plan.reqs[j]? with
      | some (h, _, _) =>
        (Bytes.keccak (memBytes env h (pubNat pubV (P.nrb + j)) (pubNat pubV (P.nrb + P.nr + j)))).toNat !=
          pubNat pubV (P.nrb + 2 * P.nr + j)
      | none => false) then
    let a := pubNat pubV (P.nrb + j)
    let l := pubNat pubV (P.nrb + P.nr + j)
    let hm := match P.plan.reqs[j]? with | some (h, _, _) => some h | none => none
    s!"range request {j} of {P.nr}: offset {a}, length {l}, hash of the memory \
      {hm.map fun h => (Bytes.keccak (memBytes env h a l)).toNat}, published {pubNat pubV (P.nrb + 2 * P.nr + j)}, \
      outs {P.outs.length}, request memory is entry {hm.map fun h => h.beqP (.entry 0)}"
  else "none"

/-- One frame as a chain of instances, checked on its run. -/
def frameSegs (feats : List Feature) (L : Option Limits) (fr : FrameRec) (solve : Bool) (tm : Tmpls) (verbose : Bool := false)
    (circ : TKey → Bool := fun _ => false) (keep : Bool := false) : IO (FrameSegs × Tmpls) := do
  let say := fun (m : String) => do if verbose then IO.eprintln s!"{← IO.monoMsNow} ms: {m}"
  -- a stage or hand-off over a second is reported with its parts' times
  let slow := fun (what : String) (parts : List (String × Nat)) => do
    let tot := parts.foldl (fun a x => a + x.2) 0
    if verbose || tot > 1000000000 then
      IO.eprintln s!"frame {fr.frame} {what}: {ms tot} ms ({", ".intercalate (parts.map fun (k, v) => s!"{k} {ms v}")})"
  let code := fr.ctx.code
  let c := codeTable code
  let cfg := keyCfg feats code
  let runs := fr.runs
  let mut f : FrameSegs := { frame := fr.frame, basic := basicBlocks runs }
  let mut w : Words := {}
  let mut stages : Array Stage := #[]
  let mut tmplOf : Array (TKey × Tmpl) := #[]
  let mut ranges : Array (Nat × Nat) := #[]
  let mut tm := tm
  -- cut the run into stages, each the longest extent of its region that the run goes along and that has a
  -- template of at most `budget` nodes, else its basic block
  let mut at0 := 0
  while at0 < runs.size do
    let i := at0
    let some r := runs[i]? | break
    let depth := r.state.machine.stack.length
    let b := (stages.size + 1) * stride
    let jb := basicEnd runs i
    let mut cands : List (Extent × Nat × String) := [(Extent.basic c.getOp r.pc, jb, "a basic block")]
    if let some L := L then
      let ((rs, rg, at_), tReg) ← timed fun _ => regionOf L cfg c runs tm.regions i
      slow s!"region at pc {r.pc}" [("walk", tReg)]
      tm := { tm with regions := rs }
      let m := at_.size - 1
      let ends := if at_.getD m 0 ≥ runs.size then "the frame ends"
        else if m == rg.atoms.size then rg.why else "the run leaves the region"
      let pcs := fun k => ((runs[at_.getD k 0]?).map (·.pc)).getD 0
      -- a run that ends inside its region is an instance of the whole region
      let m' := if at_.getD m 0 ≥ runs.size then rg.atoms.size else m
      let more := ((rg.shorter c.getOp pcs m).filter fun k => at_.getD k 0 > jb).map fun k =>
        (rg.extent k, at_.getD k 0, "a shorter region: the whole has no template, or a large one")
      if m > 0 && at_.getD m 0 ≥ jb then
        cands := (rg.extent m', at_.getD m 0, ends) :: more ++ cands
    let mut got := false
    for (ex, j, why) in cands do
      if got then break
      let last := why == "a basic block"
      let ((w', stop), tInst) ← timed fun _ => instWords cfg c runs w b i ex.span
      let envI := (w'.env fr.ctx).comap (b + ·)
      let (ws, tWords) ← match tm.words[(r.pc, ex)]? with
        | some ws => pure (ws, 0)
        | none => timed fun _ => Seg.shapeWordsAt cfg c r.pc ex
      tm := { tm with words := tm.words.insert (r.pc, ex) ws }
      let (shape, tShape) ← timed fun _ => Seg.shapeIn ws envI
      let tk : TKey := ⟨r.pc, ex, shape.map (·.2)⟩
      let (T, tPlan) ← match tm.plans[tk]? with
        | some T => pure (T, 0)
        | none => timed fun _ =>
          let plan := planOf cfg c r.pc ex shape
          let rd := plan.any readable
          let bases := if rd then (plan.map checkedBases).getD [] else []
          { plan, readable := rd && (last || bases.all fun e => (lowFive shape e).isSome), bases : Tmpl }
      tm := { tm with plans := tm.plans.insert tk T }
      slow s!"stage {stages.size} (pc {r.pc}, {ex.span.size} steps, {T.readable})"
        [("instance", tInst), ("shape words", tWords), ("shape", tShape), ("plan", tPlan)]
      -- an address of the arm a run does not take can be any word: the circuit asks every base below 2^128
      if last || (stop.isNone && T.readable && ex.depth ≤ depth && depth + ex.span.size ≤ 1024 &&
          (Seg.evals envI T.bases).all (·.toNat < 2 ^ 128)) then
        got := true
        w := w'
        if let some why := stop then f := f.note s!"lift stops: {why}"
        let (hand, next) := handAt runs j
        f := { f with ends := f.ends.insert why (f.ends.getD why 0 + 1) }
        ranges := ranges.push (i, j)
        stages := stages.push { start := r.pc, base := b, depth, pubIo := [], hand, ext := ex, shape }
        tmplOf := tmplOf.push (tk, T)
        at0 := max next (i + 1)
  f := { f with blocks := stages.size }
  let env := w.env fr.ctx
  say "environment built"
  -- the instances' public words, KeyHyp, witnesses
  let mut plans : Array (Option SegPlan) := #[]
  let mut unread := false
  let mut inst : Array (Nat × TKey × SegPlan × List (BitVec 64)) := #[]
  for k in [0:stages.size] do
    let s := stages[k]!
    let (tk, T) := tmplOf[k]!
    match T.plan with
    | none => plans := plans.push none; f := f.note "no template"
    | some p =>
      f := { f with planned := f.planned + 1 }
      if !T.readable then
        plans := plans.push none; unread := true
        f := f.note "a template with too many nodes (budget)"
        continue
      plans := plans.push (some p)
      if p.depth ≤ s.depth && s.depth + s.ext.span.size ≤ 1024 then f := { f with fits := f.fits + 1 }
      else f := f.note "stack too shallow or no room"
      let envI := env.comap (s.base + ·)
      let (pubV, tPub) ← timed fun _ => (pubWords p.spec envI).flatMap limbs64
      stages := stages.set! k { s with pubIo := pubV }
      let (hyp, tHyp) ← timed fun _ => keyHypB p.spec pubV envI
      if hyp then f := { f with hyp := f.hyp + 1 }
      else
        f := f.note "KeyHyp"
        IO.eprintln s!"frame {fr.frame} stage {k} (pc {s.start}): KeyHyp: {keyHypWhy p.spec pubV envI}"
      if solve then inst := inst.push (k, tk, p, pubV)
      -- every computed base the circuit checks or splits has its offset decided by the shape's
      -- words (`lowFive`; where it is, it is the run's: `lowFive_ok`), and the write bases it
      -- checks (`PathSpec.bases`) are below 2^128
      for c in T.bases do
        let v := (c.eval envI).toNat
        match lowFive p.spec.shape c with
        | none =>
          f := f.note "a computed base whose offset the shape's words do not decide"
          IO.eprintln s!"frame {fr.frame} stage {k} (pc {s.start}): base {v} (mod 32: {v % 32}) undecided: \
            {Expr.brief 6 c}; words to name (needWords 12) {(Seg.needWords 12 c).map (Expr.brief 4)}; \
            the block's shape words {s.shape.map fun x => Expr.brief 4 x.1}"
        | some o =>
          if o % 32 != v % 32 then
            f := f.note "a computed base whose decided offset differs from the run's"
            IO.eprintln s!"frame {fr.frame} stage {k} (pc {s.start}): base {v} (mod 32: {v % 32}), decided offset {o}"
      for c in p.mbases do
        if (c.eval envI).toNat ≥ 2 ^ 128 then
          f := f.note "a write base is not below 2^128"
          IO.eprintln s!"frame {fr.frame} stage {k} (pc {s.start}): write base {(c.eval envI).toNat} is not below 2^128"
      slow s!"stage {k} (pc {s.start})" [("public words", tPub), ("KeyHyp", tHyp)]
  if solve then
    let ((res, tl), tSolve) ← timed fun _ => solveAll inst circ keep
    for o in res do
      if o.ok then f := { f with sat := f.sat + 1 }
      else
        f := f.note s!"witness: {(o.why.splitOn ":").headD o.why}"
        IO.eprintln s!"frame {fr.frame} stage {o.stage} (pc {o.key.start}, shape {o.key.off}): the witness does not satisfy: {o.why}"
    f := { f with insts := res, tmpls := tl }
    slow "witnesses" [("lower, solve and check", tSolve)]
  say "instances checked"
  -- the hand-offs
  for k in [0:stages.size - 1] do
    let s := stages[k]!
    let s' := stages[k + 1]!
    let some (some p) := plans[k]? | continue
    f := { f with links := f.links + 1 }
    match p.cut with
    | none => f := f.note "a block that ends the frame is followed by another"
    | some st =>
      let (routes, tRoutes) ← timed fun _ => cutRoutes p.depth st.state
      let rw := fun j => (routes j).eval env s.base (cutPub p s.pubIo)
      let codeOk := s.hand.codeOk c.getOp c.jumpOk st.state.pc s'.start
      let lenOk := st.state.stack.length + (s.depth - p.depth) == s.hand.drop + s'.depth
      let (handOk, tHand) ← timed fun _ => handWordsB rw s'.start s.hand
      let (wordsOk, tWords) ← timed fun _ =>
        (List.range s'.depth).all fun j => env.obs (s'.base + j) == rw (s.hand.drop + j)
      let rdOk := match st.state.rd with
        | some j => env.rd s'.base == env.rd (s.base + j)
        | none => false
      if codeOk && lenOk && handOk && wordsOk && rdOk then f := { f with linksOk := f.linksOk + 1 }
      else f := f.note s!"link: code {codeOk} depth {lenOk} jump words {handOk} handed-in words {wordsOk} return data {rdOk}"
      let envI := env.comap (s.base + ·)
      let sz := env.msize s'.base
      let (memOk, tMem) ← timed fun _ =>
        let cm := concMem envI sz st.state.mem
        sz == st.state.msize.eval envI && (List.range sz).all fun k => env.mem s'.base k == cm.getD k 0
      if memOk then f := { f with memOk := f.memOk + 1 }
      else
        f := f.note "link: memory or size"
        let cm := concMem envI sz st.state.mem
        let bad := (List.range sz).find? fun k => env.mem s'.base k != cm.getD k 0
        IO.eprintln s!"frame {fr.frame} hand-off {k} (pc {s.start} to {s'.start}): next snapshot size {sz}, \
          cut size {st.state.msize.eval envI}, first byte that differs {bad}"
        -- the block's instructions (pc, opcode, the stack's top words) and the bytes that differ:
        -- the next snapshot's, the cut's as `concMem` reads it, and `Mem.byte`'s
        let (i, j) := ranges[k]!
        for q in [i:j] do
          if let some r := runs[q]? then
            IO.eprintln s!"  pc {r.pc} op 0x{String.ofList (Nat.toDigits 16 (code.byteD r.pc).toNat)} \
              stack {(r.state.machine.stack.take 4).map (·.toNat)}"
        let diffs := ((List.range sz).filter fun k => env.mem s'.base k != cm.getD k 0).take 16
        for d in diffs do
          IO.eprintln s!"  byte {d}: next snapshot {env.mem s'.base d}, cut {cm.getD d 0}, \
            Mem.byte {st.state.mem.byte envI d}, this block's entry snapshot {env.mem s.base d}"
      if let some (some p') := plans[k + 1]? then
        for e in p'.spec.plan.base do
          if let .obs j := e then
            if j < p'.depth then
              let i := match routes (s.hand.drop + j) with
                | .lit _ => 0 | .slot _ => 1 | .pub _ => 2
              f := { f with lk := f.lk.modify i (· + 1) }
      slow s!"hand-off {k}" [("routes", tRoutes), ("jump words", tHand), ("handed-in words", tWords), ("memory", tMem)]
  say "hand-offs checked"
  -- the frame's read/write table over the instances' records
  if !unread && plans.all (·.isSome) then
    let ps := (stages.zip plans).toList.filterMap fun (s, p) => p.map (s, ·)
    let (tab, tTab) ← timed fun _ => tableRun env ps keep
    let why := tab.why
    let ok := why.isEmpty
    f := { f with table := some ok, mreads := tab.reads, mwrites := tab.writes, memory := tab.records }
    if !ok then
      f := f.note "memory table: a read the table does not hold"
      IO.eprintln s!"frame {fr.frame}: {why}"
    slow "memory table" [("records", tTab)]
  -- the composed tree against Jaune's run
  if let some r0 := runs[0]? then
    f := { f with real := resKey (realFrom fr r0) }
    if unread then f := { f with composed := "not read: a stage too large" } else
    let tmF := tm
    let (ct, tTree) ← timed fun _ => chainTreeOf cfg c (fun st ex sp => (tmF.plans[(⟨st, ex, sp.map (·.2)⟩ : TKey)]?).bind (·.plan)) stages.toList
    match ct with
    | some t =>
      let (res, tRun) ← timed fun _ => t.run env (strip r0.state)
      f := { f with composed := resKey res, outcome := frameOutcome res }
      slow "composed tree" [("tree", tTree), ("run", tRun)]
    | none => f := { f with composed := "no composed tree" }
  if keep then
    f := { f with stages, routes := Array.ofFn fun i : Fin stages.size => stageRoutes stages plans i.val }
  return (f, tm)

/-- Little-endian bytes of a 64-bit word. -/
def le64 (b : ByteArray) (x : BitVec 64) : ByteArray :=
  let v := x.toNat
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (v / 256 ^ i))) b

/-- The stage map for one replayed frame. Template ids persist across batches.
A missing id means no template. A missing lane means no member proof. -/
structure FrameMap where
  tx : Nat
  frame : Nat
  code : ByteArray
  checked : Bool
  stages : Array Stage
  refs : Array (Option (Nat × Option Nat))
  routes : Array String
  memory : Array String
  reads : Nat
  writes : Nat

/-- What a run gathers over the frames it checks. -/
structure RunAcc where
  maps : Array FrameMap := #[]
  frames : Nat := 0
  basic : Nat := 0
  ends : Std.HashMap String Nat := {}
  chained : Nat := 0
  eq : Nat := 0
  tot : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0]
  why : Std.HashMap String Nat := {}
  /-- Frames that do not chain, by their first reason. -/
  frameWhy : Std.HashMap String Nat := {}
  mreads : Nat := 0
  mwrites : Nat := 0
  lk : Array Nat := #[0, 0, 0]
  /-- Frames whose table was run, and in how many it held. -/
  tables : Nat := 0
  tablesOk : Nat := 0
  /-- Templates instantiated, by the code's hash, exact-code bucket index, start pc and shape (`TKey`): their number, counts
  and instances (all, and with a witness that satisfies the key). -/
  tmpl : Std.HashMap (UInt64 × Nat × TKey) (Nat × TStat × Nat × Nat) := {}
  /-- The templates planned so far, by the code's hash, then the code. -/
  cache : Std.HashMap UInt64 (Array (ByteArray × Tmpls)) := {}
  /-- With an output directory: each template's path circuit and its instances whose witness
  satisfies the key (public words, witness), by template id. -/
  circ : Std.HashMap Nat SlabCircuit := {}
  mems : Std.HashMap Nat (Array (List (BitVec 64) × Array (BitVec 64))) := {}

/-- Check the frames of one transaction; with `out`, keep each template's circuit and its
instances whose witness satisfies the key. -/
def runTx (feats : List Feature) (L : Option Limits) (txi : Nat) (frames : Array FrameRec) (solve : Bool) (only : Option Nat)
    (out : Bool) (acc : RunAcc) : IO RunAcc := do
  let mut a := acc
  for fr in frames do
    if !fr.ranCode then continue
    if only.any (fun x => x != fr.frame) then continue
    let code := fr.ctx.code
    let h := hash code.data
    let codes := a.cache.getD h #[]
    let i? := codes.findIdx? (·.1.data == code.data)
    let tm := (i?.bind (codes[·]?)).elim {} (·.2)
    let bucket := i?.getD codes.size
    let known := a.tmpl
    let (f, tm) ← frameSegs feats L fr solve tm only.isSome (fun st => out && !known.contains (h, bucket, st)) out
    a := { a with cache := a.cache.insert h (match i? with
      | some i => codes.set! i (code, tm)
      | none => codes.push (code, tm)) }
    let same := f.composed == f.real
    a := { a with basic := a.basic + f.basic,
                  ends := f.ends.fold (fun m k v => m.insert k (m.getD k 0 + v)) a.ends }
    a := { a with frames := a.frames + 1, eq := a.eq + (if same then 1 else 0),
                  chained := a.chained + (if f.chains then 1 else 0),
                  tot := #[a.tot[0]! + f.blocks, a.tot[1]! + f.planned, a.tot[2]! + f.fits,
                    a.tot[3]! + f.hyp, a.tot[4]! + f.sat, a.tot[5]! + f.links, a.tot[6]! + f.linksOk,
                    a.tot[7]! + f.memOk],
                  why := f.why.fold (fun m k v => m.insert k (m.getD k 0 + v)) a.why,
                  mreads := a.mreads + f.mreads, mwrites := a.mwrites + f.mwrites,
                  lk := (a.lk.zip f.lk).map fun (x, y) => x + y,
                  tables := a.tables + (if f.table.isSome then 1 else 0),
                  tablesOk := a.tablesOk + (if f.table == some true then 1 else 0) }
    if !f.chains then
      let k := if f.first.isEmpty then s!"composed run differs: {(f.composed.take 40).toString}" else f.first
      a := { a with frameWhy := a.frameWhy.insert k (a.frameWhy.getD k 0 + 1) }
    -- the templates lowered, numbered in the order they are first met
    for (key, st, cc) in f.tmpls do
      if !a.tmpl.contains (h, bucket, key) then
        let id := a.tmpl.size
        a := { a with tmpl := a.tmpl.insert (h, bucket, key) (id, st, 0, 0) }
        if let some cc := cc then a := { a with circ := a.circ.insert id cc }
    let mut refs : Array (Option (Nat × Option Nat)) := Array.replicate f.stages.size none
    for o in f.insts do
      let some (id, st, n, nok) := a.tmpl[(h, bucket, o.key)]? | continue
      a := { a with tmpl := a.tmpl.insert (h, bucket, o.key) (id, st, n + 1, nok + (if o.ok then 1 else 0)) }
      if out then refs := refs.set! o.stage (some (id, if o.ok then some nok else none))
      if out && o.ok then
        a := { a with mems := a.mems.insert id ((a.mems.getD id #[]).push (o.pub, o.wit)) }
    if out then
      let checked := solve && f.outcome && f.chains && f.table == some true && f.sat == f.blocks &&
        f.blocks > 0 && f.linksOk + 1 == f.blocks && f.memOk == f.linksOk
      a := { a with maps := a.maps.push ⟨txi, f.frame, code, checked, f.stages, refs, f.routes,
        f.memory, f.mreads, f.mwrites⟩ }
    IO.println s!"{txi}\t{f.frame}\t{f.blocks}\t{f.planned}\t{f.fits}\t{f.hyp}\t{if solve then toString f.sat else "-"}\t\
      {f.links}\t{f.linksOk}\t{f.memOk}\t{match f.table with | some true => "holds" | some false => "FAILS" | none => "-"}\t\
      {if f.chains then "chains" else "no"}\t{(f.composed.take 60).toString}\t\
      {if same then "equal" else (f.real.take 60).toString}"
    (← IO.getStdout).flush
  return a

/-- Resolve the member references only after trimming and writing the stacks.
A frame marked checked has no holes, its lane map was checked against the code,
and the hand-off and table checks of the recorded run passed. The output
retains every stage of incomplete frames too, without claiming a frame proof. -/
def writeStageMap (o : String) (feats : List Feature) (a : RunAcc)
    (written : Std.HashMap Nat (Nat × Nat)) : IO Unit := do
  let mut ms : Std.HashMap Nat StackMember := {}
  for (id, _) in written.toArray do
    let some cc := a.circ[id]? | throw (IO.userError "missing template")
    let lanes := a.mems.getD id #[]
    ms := ms.insert id ⟨cc, lanes.size, lanes.toList.flatMap Prod.fst⟩
  let file ← IO.FS.Handle.mk s!"{o}/stages.tsv" .write
  file.putStrLn "tx\tframe\tstage\tcount\tchecked\tpc\tdepth\ttemplate\tlane\tpublic\thand\tcut\troutes\tatoms\tmemory\treads\twrites"
  let mut checked := 0
  for f in a.maps do
    let lanes := f.refs.map fun ref => ref.bind fun (id, lane) =>
      if written.contains id then lane.map (id, ·) else none
    if f.checked then
      if !checkStageMap (fun id => ms[id]?) feats f.code f.stages.toList lanes.toList then
        throw (IO.userError s!"tx {f.tx} frame {f.frame}: stage map does not match the template stacks")
      checked := checked + 1
    for s in f.stages, i in [0:f.stages.size] do
      let id := (f.refs[i]!.map fun x => toString x.1).getD "-"
      let lane := (lanes[i]!.map fun x => toString x.2).getD "-"
      let words := ",".intercalate (s.pubIo.map fun x => toString x.toNat)
      file.putStrLn s!"{f.tx}\t{f.frame}\t{i}\t{f.stages.size}\t{f.checked}\t{s.start}\t{s.depth}\t{id}\t{lane}\t{words}\t{f.routes[i]!}\t{f.memory.getD i ""}\t{f.reads}\t{f.writes}"
  file.flush
  IO.println s!"stage map: {checked} checked frames of {a.maps.size}"

/-- `emit-evm-tx --segs[-nowit] <dir> <tx>|all [<frame>] [--out <dir>]`: one transaction's frames,
or every transaction's; `L` what a region may hold, or `none` for basic blocks. -/
def run (dir : System.FilePath) (tx : Option Nat) (solve : Bool) (only : Option Nat := none)
    (outDir : Option String := none) (L : Option Limits := some {}) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  if let some o := outDir then IO.FS.createDirAll o
  IO.println s!"block {r.number} {match tx with | some t => s!"tx {t}" | none => "every transaction"}: \
    frames as chains of {if L.isSome then "region" else "basic-block"} instances{(L.map fun L => s!" (regions of at most {L.len} steps, arms {L.arm}, nested {L.nest}, guards {L.revert}, sides {repr L.sides})").getD ""}"
  IO.println "tx | frame | blocks | with a template | room | KeyHyp | witness | hand-offs | links hold | memory links hold | memory table | chains | composed tree's run | Jaune's run"
  let accR ← IO.mkRef ({} : RunAcc)
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Census.Acc))
    fun (t : TxRun) (c : Census.Acc) => do
      if tx.all (· == t.index) then
        accR.set (← runTx feats L t.index c.frames solve only outDir.isSome (← accR.get))
  let a ← accR.get
  let tot := a.tot
  IO.println s!"total: {a.frames} code frames; {a.basic} executed basic blocks in {tot[0]!} instances, with a template {tot[1]!}, room {tot[2]!}, \
    KeyHyp {tot[3]!}, witness satisfies the key {if solve then toString tot[4]! else "not solved"}; \
    hand-offs {tot[5]!}, links hold {tot[6]!}, memory links hold {tot[7]!}; \
    composed tree's run equals Jaune's in {a.eq} of {a.frames} frames; {a.chained} frames chain"
  IO.println "why each instance ends where it does:"
  for (k, v) in a.ends.toArray.qsort (fun a b => a.2 > b.2) do
    IO.println s!"   {k}\t{v}"
  let ts := a.tmpl.toArray
  let sumBy := fun (g : TStat → Nat) => ts.foldl (fun s (_, (_, st, n, _)) => s + n * g st) 0
  let distinctBy := fun (g : TStat → Nat) => ts.foldl (fun s (_, (_, st, _, _)) => s + g st) 0
  if solve then
    IO.println s!"instances {ts.foldl (fun s (_, (_, _, n, _)) => s + n) 0} of {ts.size} distinct templates; \
      instance AND rows {sumBy (·.ands)}, multiplication rows {sumBy (·.muls)}, words {sumBy (·.words)}, \
      public words {sumBy (·.pub)}, Keccak-f calls of the keys {sumBy (·.kec)}; distinct templates' AND rows \
      {distinctBy (·.ands)}, words {distinctBy (·.words)}; memory table: {a.mreads} reads and \
      {a.mwrites} writes over {a.tables} frames whose every block has a template, the table holds in {a.tablesOk}; \
      links of one block circuit (handed-in words the next template reads, by the route of the cut word): \
      literal {a.lk[0]!}, handed-in {a.lk[1]!}, published {a.lk[2]!}"
  if let some o := outDir then
    -- one batch member per template: its satisfied instances side by side (`SegStack.stack`)
    let mut nm := 0
    let mut ni := 0
    -- Keep the raw counts for the coverage check, and measure only emitted instances here.
    let mut savedAnd := 0
    let mut savedMul := 0
    let mut written : Std.HashMap Nat (Nat × Nat) := {}
    for (id, cc) in a.circ.toArray do
      let ms := a.mems.getD id #[]
      if ms.isEmpty || cc.numWords == 0 || !decide (SegStack.Plain cc) then continue
      let tc := SegStack.trimTemplate cc
      let na := tc.andRows.length
      let nmul := tc.mulRows.length
      savedAnd := savedAnd + ms.size * (cc.andRows.length - na)
      savedMul := savedMul + ms.size * (cc.mulRows.length - nmul)
      IO.FS.writeBinFile s!"{o}/m{id}.slbc" (encodeSlabCircuitSlbc (SegStack.stack tc ms.size))
      IO.FS.writeBinFile s!"{o}/m{id}.pub" (ms.foldl (fun b m => m.1.foldl le64 b) .empty)
      IO.FS.writeBinFile s!"{o}/m{id}.wit" (ms.foldl (fun b m => m.2.foldl le64 b) .empty)
      nm := nm + 1
      ni := ni + ms.size
      written := written.insert id (na, nmul)
    let lines := (ts.qsort (fun x y => x.2.1 < y.2.1)).toList.map fun ((h, _, ⟨start, ex, sh⟩), (id, st, n, nok)) =>
      let (na, nmul) := written.getD id (0, 0)
      s!"{id}\t{h}\t{start}\t{ex.depth}:{ex.span.brief}\t{",".intercalate (sh.map toString)}\t{st.ands}\t{st.muls}\t{st.words}\t{st.pub}\t{st.kec}\t{n}\t{nok}\t\
        {if written.contains id then "m" ++ toString id else "-"}\t{na}\t{nmul}\t{st.depth}\t{(st.cutStack.map toString).getD "-"}\t{st.memory}"
    IO.FS.writeFile s!"{o}/templates.tsv"
      ("id\tcode hash\tstart pc\textent\tshape offsets\tAND rows\tmul rows\twords\tpublic words\tKeccak-f calls\tinstances\tsatisfied\tmember\temitted AND rows\temitted mul rows\ttemplate depth\tcut stack\tmemory routes\n" ++
        String.intercalate "\n" lines ++ "\n")
    writeStageMap o feats a written
    IO.println s!"wrote {o}: {nm} batch members (m<id>.slbc, .pub, .wit), each a template's satisfied \
      instances side by side, {ni} instances, trimmed {savedAnd} AND and {savedMul} multiplication rows"
  IO.println "frames that do not chain, by their first reason:"
  for (k, v) in a.frameWhy.toArray.qsort (fun a b => a.2 > b.2) do
    IO.println s!"   {k}\t{v}"
  IO.println "blocks or hand-offs whose check does not hold, by reason:"
  for (k, v) in a.why.toArray.qsort (fun a b => a.2 > b.2) do
    IO.println s!"   {k}\t{v}"
  return 0

end Dreggference.Evm.TxSegs
