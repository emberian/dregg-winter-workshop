-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxKeys
import Dreggference.Evm.SegStack

/-!
# A recorded transaction's frames as chains of basic-block instances

`emit-evm-tx --segs <recording dir> <tx index>` replays the recorded block with Jaune and, for every
frame of the transaction that runs code, does what a prover and a receiver of a frame supplied as
basic-block instances (`CallTree.FrameKey.segs`, `Seg.segStmt`) do, on the recorded run:

* cuts the frame's run into its executed basic blocks (`blocksOf`) and makes each a `Seg.Stage`:
  its start pc, an atom base (`stride` apart), the frame's stack depth at the block, and the
  hand-off (the next block follows, or the block's `JUMP` or `JUMPI` with the side the run takes);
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
division hints its witness needs, and the key (`keyOfWith`: the circuit with its Keccak-f calls
lifted), or why there is none. -/
structure Lowered where
  circ : SlabCircuit
  hints : List SlabSolve.DivHint
  key : Option (Dsig.Compiler.SlabCall.Circuit × (Nat → Nat))

def lowerSpec (P : PathSpec) : Lowered :=
  let r := (lowerPathH P).run SlabSt.empty
  let cc := r.2.toCircuit
  { circ := cc, hints := r.1.2, key := keyOfWith cc }

/-- The witness solved from the public words, and whether it satisfies the key (`keyOf` of the
path circuit), with the first failure. -/
def solveKey (L : Lowered) (pubV : List (BitVec 64)) : Bool × String × Array (BitVec 64) :=
  let cc := L.circ
  match L.key with
  | none => (false, "keyOf: the Keccak-f lift refused", #[])
  | some (kc, kmap) =>
    match SlabSolve.solve cc L.hints (cc.pubIoWords.zip pubV) with
    | .error e => (false, s!"solve: {e}", #[])
    | .ok wit =>
      let wf := fun i => wit.getD i 0#64
      if !SlabSolve.checkB cc pubV wf then (false, SlabSolve.firstFailure cc pubV wf, wit)
      else
        let wk := fun k => wf (kmap k)
        if SlabSolve.checkB kc.base pubV wk && callsOkB kc wk then (true, "", wit)
        else (false, s!"the key: {SlabSolve.firstFailure kc.base pubV wk}", wit)

/-- A template's circuit counts: the path circuit's AND and multiplication rows, words and public
words (its Keccak-f permutations as AND rows, as a batch member runs it), and the Keccak-f calls of
its key (`keyOfWith`). -/
structure TStat where
  ands : Nat := 0
  muls : Nat := 0
  words : Nat := 0
  pub : Nat := 0
  kec : Nat := 0
  deriving Inhabited

/-- A template as an instance is proved against: its start pc and the offsets of the words its
shape names (`Seg.shapeIn`), as `Tmpls.plans` is keyed. Two shapes of one block are two circuits. -/
abbrev TKey := Nat × List Nat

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
  for (stage, key, p, pubV) in inst do
    let L ← match low[key]? with
      | some L => pure L
      | none =>
        let L := lowerSpec p.spec
        let kec := match L.key with
          | some (kc, _) => (kc.calls.map (·.instances)).sum
          | none => 0
        let st : TStat :=
          { ands := L.circ.andRows.length, muls := L.circ.mulRows.length,
            words := L.circ.numWords, pub := L.circ.pubIoWords.length, kec }
        tmpl := tmpl.push (key, st, if circ key then some L.circ else none)
        pure L
    low := low.insert key L
    let (ok, why, wit) := solveKey L pubV
    -- a template whose lowering emitted `failRow` has no witness: say what it did not lower
    let why := if !ok && L.circ.andRows.contains failRow then
      let P := p.spec
      s!"a row no witness satisfies (failRow); operations not lowered: \
        {(sharedCost (P.defs.map Prod.snd ++ P.conds.map Prod.fst ++ P.outs ++ P.fins ++ P.bases)).missing}" else why
    out := out.push { key, stage, ok, why, pub := pubV, wit := if keep then wit else #[] }
  return (out, tmpl)

def isJumpOp : Option Jaune.Op → Bool
  | some (.jump .jump) | some (.jump .jumpi) => true
  | _ => false

/-- The executed basic blocks of a frame's run, as instruction ranges `[i, j)`: a block ends after
its `JUMP` or `JUMPI` or before a `JUMPDEST`. -/
def blocksOf (runs : Array Frame.Running) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut i := 0
  while i < runs.size do
    let some r := runs[i]? | break
    let mut j := i + 1
    let mut pj := isJumpOp r.getOp
    while j < runs.size && !pj &&
        !(match (runs[j]?).bind (·.getOp) with | some (.jump .jumpdest) => true | _ => false) do
      pj := isJumpOp ((runs[j]?).bind (·.getOp))
      j := j + 1
    out := out.push (i, j)
    i := j
  return out

/-- The hand-off of the block `[i, j)`: its last instruction's jump and the side the run takes. -/
def handOf (runs : Array Frame.Running) (i j : Nat) : Handoff :=
  match (runs[j - 1]?).bind (·.getOp) with
  | some (.jump .jump) => if j - 1 ≥ i then .jump else .fall
  | some (.jump .jumpi) =>
    .jumpi ((runs[j]?.map (·.pc)) != ((runs[j - 1]?).map (·.pc + 1)))
  | _ => .fall

/-- The words of a frame's environment, by index. -/
structure Words where
  obs : Std.HashMap Nat U256 := {}
  rd : Std.HashMap Nat Bytes := {}
  mem : Std.HashMap Nat Memory := {}

def Words.env (w : Words) (ctx : CallContext) : Env :=
  { ctx, store := fun _ => 0, obs := fun n => w.obs.getD n 0, rd := fun n => w.rd.getD n []
    mem := fun b k => ((w.mem[b]?).map fun m => mb m k).getD 0
    msize := fun b => ((w.mem[b]?).map (·.size)).getD 0 }

/-- The instance of the block `[i, j)` at base `b`: its handed-in words, its snapshot, and the words
its observing instructions left, numbered by lifting it one instruction at a time from its entry
(the jump that hands off is not the instance's). Returns the words and whether the lift went
through the block. -/
def instWords (cfg : Cfg) (c : Code) (runs : Array Frame.Running) (w : Words) (b i j : Nat)
    (hand : Handoff) : Words × Option String := Id.run do
  let some r := runs[i]? | return (w, some "no run")
  let st := r.state.machine.stack
  let mut w := w
  for k in [0:st.length] do
    w := { w with obs := w.obs.insert (b + k) (st.getD k 0) }
  w := { w with mem := w.mem.insert b r.state.machine.memory,
                rd := w.rd.insert b r.state.machine.returnData }
  let mut σ := segEntryAt b r.pc st.length
  let last := if hand.drop > 0 then j - 1 else j
  for q in [i:last] do
    match lift cfg c.getOp c.jumpOk none 1 σ with
    | .ok _ => return (w, none)
    | .error s =>
      if s.why != .fuel then return (w, some (stopKey s))
      for n in [σ.obs:s.state.obs] do
        if let (some r0, some r1) := (runs[q]?, runs[q + 1]?) then
          w := { w with obs := w.obs.insert n ((r1.state.machine.stack.head?).getD 0),
                        rd := w.rd.insert n (runBytes r0 r1) }
      σ := s.state
  return (w, none)

/-- The first `size` bytes of a symbolic memory read in `env`, each write's bytes evaluated once
(`Mem.byte` at every index, computed). -/
def concMem (env : Env) (size : Nat) : Mem → Array UInt8
  | .zero => Array.replicate size 0
  | .entry b => (Array.range size).map (env.mem b)
  | .write h c o d =>
    let base := (c.eval env).toNat + o
    (d.bytes env).zipIdx.foldl (fun a (x, k) => if base + k < size then a.set! (base + k) x else a)
      (concMem env size h)
  | .copy h c s o l =>
    let a := concMem env size h
    let dst := (c.eval env).toNat
    let off := (o.eval env).toNat
    let n := s.count env (l.eval env).toNat
    (List.range (min n (size - min size dst))).foldl (fun acc k =>
      acc.set! (dst + k) (s.byte env (fun i => if i < size then a.getD i 0 else h.byte env i) (off + k))) a

/-! ## Expressions too large to read as trees

A template's expressions are trees, and a straight-line block of word arithmetic that reuses its
results (a 512-bit `mulDiv`) gives a tree exponentially larger than the block; reading one with
`Expr.eval` does not finish. `Tree.within` counts nodes up to a budget, so such a stage is
reported instead of read. -/

mutual
partial def Expr.within : Nat → Expr → Nat
  | 0, _ => 0
  | n + 1, e =>
    match e with
    | .lit _ | .env _ | .obs _ | .rdsize _ => n
    | .arg b _ | .op1 _ b => Expr.within n b
    | .op2 _ a b => Expr.within (Expr.within n a) b
    | .op3 _ a b c => Expr.within (Expr.within (Expr.within n a) b) c
    | .keccak d | .word d => Data.within n d
    | .load h k => Store.within (Expr.within n k) h
    | .keccakR h x l => Mem.within (Expr.within (Expr.within n x) l) h
partial def Data.within : Nat → Data → Nat
  | 0, _ => 0
  | n + 1, d =>
    match d with
    | .nil => n
    | .cons w ws | .part w _ _ ws | .cd w _ _ ws => Data.within (Expr.within n w) ws
    | .lit _ ws | .rd _ _ _ ws | .zeros _ ws => Data.within n ws
    | .mem h c _ _ ws => Data.within (Mem.within (Expr.within n c) h) ws
partial def Store.within : Nat → Store → Nat
  | 0, _ => 0
  | n + 1, .init => n
  | n + 1, .write h k v => Store.within (Expr.within (Expr.within n k) v) h
partial def Mem.within : Nat → Mem → Nat
  | 0, _ => 0
  | n + 1, .zero | n + 1, .entry _ => n
  | n + 1, .write h c _ d => Mem.within (Data.within (Expr.within n c) d) h
  | n + 1, .copy h c _ o l => Mem.within (Expr.within (Expr.within (Expr.within n c) o) l) h
end

partial def Size.within : Nat → Size → Nat
  | 0, _ => 0
  | n + 1, .lit _ | n + 1, .entry _ => n
  | n + 1, .after s x _ => Size.within (Expr.within n x) s
  | n + 1, .afterR s x l => Size.within (Expr.within (Expr.within n x) l) s

def exprsWithin (n : Nat) (es : List Expr) : Nat := es.foldl Expr.within n

partial def Tree.within : Nat → Tree → Nat
  | 0, _ => 0
  | n + 1, t =>
    match t with
    | .charge _ k => Tree.within n k
    | .grow _ s rs k => Tree.within (exprsWithin (Size.within n s) (rs.map (·.1))) k
    | .sload x k | .guard x _ k => Tree.within (Expr.within n x) k
    | .sstore x y k => Tree.within (exprsWithin n [x, y]) k
    | .log ts d k => Tree.within (Data.within (exprsWithin n ts) d) k
    | .branch c a b => Tree.within (Tree.within (Expr.within n c) a) b
    | .eff _ args _ k => Tree.within (exprsWithin n args) k
    | .extcopy args s _ k => Tree.within (Size.within (exprsWithin n args) s) k
    | .call _ args s d _ _ k => Tree.within (Data.within (Size.within (exprsWithin n args) s) d) k
    | .ret d _ | .revert d _ => Data.within n d
    | .selfdestruct x s => Size.within (Expr.within n x) s
    | .stop | .invalid => n
    | .growR _ _ _ len s rs k =>
      Tree.within (exprsWithin (Size.within (Expr.within n len) s) (rs.map (·.1) ++ rs.map (·.2))) k
    | .logR ts h x l k => Tree.within (Mem.within (exprsWithin n (x :: l :: ts)) h) k
    | .callR _ args s h _ k => Tree.within (Mem.within (Size.within (exprsWithin n args) s) h) k
    | .retR h x l | .revertR h x l => Mem.within (exprsWithin n [x, l]) h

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

/-- The node budget of one stage's tree and words. -/
def budget : Nat := 200000

/-- The stage's template tree, its plan's words and its cut's stack and memory fit the budget. -/
def readable (p : SegPlan) : Bool :=
  let P := p.spec
  let n := Tree.within budget p.tree
  let n := exprsWithin n (P.plan.base ++ P.outs ++ P.fins ++ P.defs.map (·.2) ++ P.conds.map (·.1))
  let n := match p.cut with
    | some st => Mem.within (Size.within (exprsWithin n st.state.stack) st.state.msize) st.state.mem
    | none => n
  n > 0

/-- The computed bases a template's circuit checks (`PathSpec.bases`) or splits (`Seg.specBases`:
the bases of the memory reads its words make, and of the writes those memories hold). -/
def checkedBases (p : SegPlan) : List Expr :=
  p.mbases ++ (Seg.specBases p.spec).filter fun b => !p.mbases.any (·.beqP b)

/-- A template of one code, planned once: `segPlan` at its start pc and shape, whether its words
fit the budget (`readable`), and the computed bases the circuit checks or splits (`Seg.specBases`
of the plan's spec). -/
structure Tmpl where
  plan : Option SegPlan
  readable : Bool := false
  bases : List Expr := []

/-- The templates of one code: the words each block's shape names (`Seg.shapeWords`), by start pc,
and the plans by start pc and the offsets of those words (`MemShape`). -/
structure Tmpls where
  words : Std.HashMap Nat (List Expr) := {}
  plans : Std.HashMap TKey Tmpl := {}

/-- What one frame gave. -/
structure FrameSegs where
  frame : Nat
  blocks : Nat := 0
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
  composed : String := "none"
  real : String := ""
  /-- Blocks with no template or whose checks fail, by reason. -/
  why : Std.HashMap String Nat := {}
  /-- The first reason noted. -/
  first : String := ""
  /-- The instances solved, and the templates lowered for them. -/
  insts : Array InstOut := #[]
  tmpls : Array (TKey × TStat × Option SlabCircuit) := #[]
  /-- The frame's memory table records (`tableRun`): reads and writes. -/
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

/-- The words at the cut of stage `s` (plan `p`, cut `st`), through the route map and the
instance's published words: `Link.hand`'s and `Link.words`' right-hand sides. -/
def routeWord (env : Env) (s : Stage) (p : SegPlan) (st : Stuck) (j : Nat) : U256 :=
  (routeAt 0 p.depth st.state j).eval env s.base (cutPub p s.pubIo)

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
every read held, the reads and writes, and the first read that did not. -/
def tableRun (env : Env) (ps : List (Stage × SegPlan)) : Bool × Nat × Nat × String := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  let mut nr := 0
  let mut nw := 0
  for (s, p) in ps do
    for st in instSteps env s.base p s.pubIo (reqWords env s.base p) do
      for (A, v) in st.reads do
        nr := nr + 1
        if m.getD A 0 != v then
          return (false, nr, nw, s!"the instance at pc {s.start} reads {v} at {A}, where the table holds {m.getD A 0}")
      for (A, _, v) in st.writes do
        nw := nw + 1
        m := m.insert A v
  return (true, nr, nw, "")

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
def frameSegs (feats : List Feature) (fr : FrameRec) (solve : Bool) (tm : Tmpls) (verbose : Bool := false)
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
  let bl := blocksOf runs
  let mut f : FrameSegs := { frame := fr.frame, blocks := bl.size }
  let mut w : Words := {}
  let mut stages : Array Stage := #[]
  for (idx, (i, j)) in bl.toList.zipIdx.map (fun (x, n) => (n, x)) do
    let some r := runs[i]? | continue
    let hand := handOf runs i j
    let b := (idx + 1) * stride
    let (w', stop) := instWords cfg c runs w b i j hand
    w := w'
    if let some why := stop then f := f.note s!"lift stops: {why}"
    stages := stages.push { start := r.pc, base := b, depth := r.state.machine.stack.length, pubIo := [], hand }
  let env := w.env fr.ctx
  say "environment built"
  -- the instances' public words, KeyHyp, witnesses
  let mut plans : Array (Option SegPlan) := #[]
  let mut unread := false
  let mut tm := tm
  let mut inst : Array (Nat × TKey × SegPlan × List (BitVec 64)) := #[]
  for k in [0:stages.size] do
    -- the instance's shape: its block's shape words with their offsets in its run
    let ws ← match tm.words[stages[k]!.start]? with
      | some ws => pure ws
      | none => pure (Seg.shapeWords feats code stages[k]!.start)
    tm := { tm with words := tm.words.insert stages[k]!.start ws }
    stages := stages.set! k { stages[k]! with shape := Seg.shapeIn ws (env.comap (stages[k]!.base + ·)) }
    let s := stages[k]!
    let tk : TKey := (s.start, s.shape.map (·.2))
    let (T, tPlan) ← match tm.plans[tk]? with
      | some T => pure (T, 0)
      | none => timed fun _ =>
        let plan := segPlan feats code s.start s.shape
        let rd := plan.any readable
        { plan, readable := rd, bases := if rd then (plan.map checkedBases).getD [] else [] : Tmpl }
    tm := { tm with plans := tm.plans.insert tk T }
    match T.plan with
    | none => plans := plans.push none; f := f.note "no template"
    | some p =>
      f := { f with planned := f.planned + 1 }
      if !T.readable then
        plans := plans.push none; unread := true
        f := f.note "expressions too large to read as trees (Tree.within)"
        slow s!"stage {k} (pc {s.start}, unread)" [("plan", tPlan)]
        continue
      plans := plans.push (some p)
      if p.depth ≤ s.depth && s.depth + blockLen c.getOp s.start ≤ 1024 then f := { f with fits := f.fits + 1 }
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
            the block's shape words {ws.map (Expr.brief 4)}"
        | some o =>
          if o % 32 != v % 32 then
            f := f.note "a computed base whose decided offset differs from the run's"
            IO.eprintln s!"frame {fr.frame} stage {k} (pc {s.start}): base {v} (mod 32: {v % 32}), decided offset {o}"
      for c in p.mbases do
        if (c.eval envI).toNat ≥ 2 ^ 128 then
          f := f.note "a write base is not below 2^128"
          IO.eprintln s!"frame {fr.frame} stage {k} (pc {s.start}): write base {(c.eval envI).toNat} is not below 2^128"
      slow s!"stage {k} (pc {s.start})" [("plan", tPlan), ("public words", tPub), ("KeyHyp", tHyp)]
  if solve then
    let ((res, tl), tSolve) ← timed fun _ => solveAll inst circ keep
    for o in res do
      if o.ok then f := { f with sat := f.sat + 1 }
      else
        f := f.note s!"witness: {(o.why.splitOn ":").headD o.why}"
        IO.eprintln s!"frame {fr.frame} stage {o.stage} (pc {o.key.1}, shape {o.key.2}): the witness does not satisfy: {o.why}"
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
      let rw := routeWord env s p st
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
        let (i, j) := bl[k]!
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
              let i := match routeAt 0 p.depth st.state (s.hand.drop + j) with
                | .lit _ => 0 | .slot _ => 1 | .pub _ => 2
              f := { f with lk := f.lk.modify i (· + 1) }
      slow s!"hand-off {k}" [("jump words", tHand), ("handed-in words", tWords), ("memory", tMem)]
  say "hand-offs checked"
  -- the frame's read/write table over the instances' records
  if !unread && plans.all (·.isSome) then
    let ps := (stages.zip plans).toList.filterMap fun (s, p) => p.map (s, ·)
    let ((ok, nr, nw, why), tTab) ← timed fun _ => tableRun env ps
    f := { f with table := some ok, mreads := nr, mwrites := nw }
    if !ok then
      f := f.note "memory table: a read the table does not hold"
      IO.eprintln s!"frame {fr.frame}: {why}"
    slow "memory table" [("records", tTab)]
  -- the composed tree against Jaune's run
  if let some r0 := runs[0]? then
    f := { f with real := resKey (realFrom fr r0) }
    if unread then f := { f with composed := "not read: a stage too large" } else
    let tmF := tm
    let (ct, tTree) ← timed fun _ => chainTreeOf cfg c (fun st sp => (tmF.plans[(st, sp.map (·.2))]?).bind (·.plan)) stages.toList
    match ct with
    | some t =>
      let (res, tRun) ← timed fun _ => resKey (t.run env (strip r0.state))
      f := { f with composed := res }
      slow "composed tree" [("tree", tTree), ("run", tRun)]
    | none => f := { f with composed := "no composed tree" }
  return (f, tm)

/-- Little-endian bytes of a 64-bit word. -/
def le64 (b : ByteArray) (x : BitVec 64) : ByteArray :=
  let v := x.toNat
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (v / 256 ^ i))) b

/-- What a run gathers over the frames it checks. -/
structure RunAcc where
  frames : Nat := 0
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
  /-- Templates instantiated, by the code's hash, start pc and shape (`TKey`): their number, counts
  and instances (all, and with a witness that satisfies the key). -/
  tmpl : Std.HashMap (UInt64 × TKey) (Nat × TStat × Nat × Nat) := {}
  /-- The templates planned so far, by the code's hash, then the code. -/
  cache : Std.HashMap UInt64 (Array (ByteArray × Tmpls)) := {}
  /-- With an output directory: each template's path circuit and its instances whose witness
  satisfies the key (public words, witness), by template id. -/
  circ : Std.HashMap Nat SlabCircuit := {}
  mems : Std.HashMap Nat (Array (List (BitVec 64) × Array (BitVec 64))) := {}

/-- Check the frames of one transaction; with `out`, keep each template's circuit and its
instances whose witness satisfies the key. -/
def runTx (feats : List Feature) (txi : Nat) (frames : Array FrameRec) (solve : Bool) (only : Option Nat)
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
    let known := a.tmpl
    let (f, tm) ← frameSegs feats fr solve tm only.isSome (fun st => out && !known.contains (h, st)) out
    a := { a with cache := a.cache.insert h (match i? with
      | some i => codes.set! i (code, tm)
      | none => codes.push (code, tm)) }
    let same := f.composed == f.real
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
      if !a.tmpl.contains (h, key) then
        let id := a.tmpl.size
        a := { a with tmpl := a.tmpl.insert (h, key) (id, st, 0, 0) }
        if let some cc := cc then a := { a with circ := a.circ.insert id cc }
    for o in f.insts do
      let some (id, st, n, nok) := a.tmpl[(h, o.key)]? | continue
      a := { a with tmpl := a.tmpl.insert (h, o.key) (id, st, n + 1, nok + (if o.ok then 1 else 0)) }
      if out && o.ok then
        a := { a with mems := a.mems.insert id ((a.mems.getD id #[]).push (o.pub, o.wit)) }
    IO.println s!"{txi}\t{f.frame}\t{f.blocks}\t{f.planned}\t{f.fits}\t{f.hyp}\t{if solve then toString f.sat else "-"}\t\
      {f.links}\t{f.linksOk}\t{f.memOk}\t{match f.table with | some true => "holds" | some false => "FAILS" | none => "-"}\t\
      {if f.chains then "chains" else "no"}\t{(f.composed.take 60).toString}\t\
      {if same then "equal" else (f.real.take 60).toString}"
    (← IO.getStdout).flush
  return a

/-- `emit-evm-tx --segs[-nowit] <dir> <tx>|all [<frame>] [--out <dir>]`: one transaction's frames,
or every transaction's. -/
def run (dir : System.FilePath) (tx : Option Nat) (solve : Bool) (only : Option Nat := none)
    (outDir : Option String := none) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  if let some o := outDir then IO.FS.createDirAll o
  IO.println s!"block {r.number} {match tx with | some t => s!"tx {t}" | none => "every transaction"}: \
    frames as chains of basic-block instances"
  IO.println "tx | frame | blocks | with a template | room | KeyHyp | witness | hand-offs | links hold | memory links hold | memory table | chains | composed tree's run | Jaune's run"
  let accR ← IO.mkRef ({} : RunAcc)
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Census.Acc))
    fun (t : TxRun) (c : Census.Acc) => do
      if tx.all (· == t.index) then
        accR.set (← runTx feats t.index c.frames solve only outDir.isSome (← accR.get))
  let a ← accR.get
  let tot := a.tot
  IO.println s!"total: {a.frames} code frames; blocks {tot[0]!}, with a template {tot[1]!}, room {tot[2]!}, \
    KeyHyp {tot[3]!}, witness satisfies the key {if solve then toString tot[4]! else "not solved"}; \
    hand-offs {tot[5]!}, links hold {tot[6]!}, memory links hold {tot[7]!}; \
    composed tree's run equals Jaune's in {a.eq} of {a.frames} frames; {a.chained} frames chain"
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
    let mut written : Std.HashSet Nat := {}
    for (id, cc) in a.circ.toArray do
      let ms := a.mems.getD id #[]
      if ms.isEmpty || cc.numWords == 0 || !decide (SegStack.Plain cc) then continue
      IO.FS.writeBinFile s!"{o}/m{id}.slbc" (encodeSlabCircuitSlbc (SegStack.stack cc ms.size))
      IO.FS.writeBinFile s!"{o}/m{id}.pub" (ms.foldl (fun b m => m.1.foldl le64 b) .empty)
      IO.FS.writeBinFile s!"{o}/m{id}.wit" (ms.foldl (fun b m => m.2.foldl le64 b) .empty)
      nm := nm + 1
      ni := ni + ms.size
      written := written.insert id
    let lines := (ts.qsort (fun x y => x.2.1 < y.2.1)).toList.map fun ((h, (start, sh)), (id, st, n, nok)) =>
      s!"{id}\t{h}\t{start}\t{",".intercalate (sh.map toString)}\t{st.ands}\t{st.muls}\t{st.words}\t{st.pub}\t{st.kec}\t{n}\t{nok}\t\
        {if written.contains id then "m" ++ toString id else "-"}"
    IO.FS.writeFile s!"{o}/templates.tsv"
      ("id\tcode hash\tstart pc\tshape offsets\tAND rows\tmul rows\twords\tpublic words\tKeccak-f calls\tinstances\tsatisfied\tmember\n" ++
        String.intercalate "\n" lines ++ "\n")
    IO.println s!"wrote {o}: {nm} batch members (m<id>.slbc, .pub, .wit), each a template's satisfied \
      instances side by side, {ni} instances"
  IO.println "frames that do not chain, by their first reason:"
  for (k, v) in a.frameWhy.toArray.qsort (fun a b => a.2 > b.2) do
    IO.println s!"   {k}\t{v}"
  IO.println "blocks or hand-offs whose check does not hold, by reason:"
  for (k, v) in a.why.toArray.qsort (fun a b => a.2 > b.2) do
    IO.println s!"   {k}\t{v}"
  return 0

end Dreggference.Evm.TxSegs
