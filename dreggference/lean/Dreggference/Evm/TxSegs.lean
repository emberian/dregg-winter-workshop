-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxKeys

/-!
# A recorded transaction's frames as chains of basic-block instances

`emit-evm-tx --segs <recording dir> <tx index>` replays the recorded block with Jaune and, for every
frame of the transaction that runs code, does what a prover and a receiver of a frame supplied as
basic-block instances (`CallTree.FrameKey.segs`, `Seg.segStmt`) do, on the recorded run:

* cuts the frame's run into its executed basic blocks (`blocksOf`) and makes each a `Seg.Stage`:
  its start pc, an atom base (`stride` apart), the frame's stack depth at the block, and the
  hand-off (the next block follows, or the block's `JUMP` or `JUMPI` with the side the run takes);
* builds the frame's environment from the run (`frameEnv`): each instance's handed-in words are the
  stack at the block's entry, its snapshot the memory there, its own observations the words its
  observing instructions left (numbered as the lifter numbers them, by lifting the instance one
  instruction at a time), with no storage (`segStmt`'s environment);
* per instance: the template's plan (`segPlan`), the room (`Inst.deep`, `Inst.room`), the public
  words read at the instance's base, `KeyHyp` decided (`keyHypB`), and the witness solved from the
  public words against the template's key (`segKey`);
* per hand-off, what `Seg.Link` asks: the code (`Handoff.codeOk`), the depths, the jump target and
  condition read through the route map from the instance's published words (`cutPub`), every
  handed-in word of the next instance against its route's word, and the next snapshot against the
  cut's memory and size;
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

/-- Whether the witness solved from the public words satisfies the key (`keyOf` of the path
circuit), with the first failure. -/
def solveKey (L : Lowered) (pubV : List (BitVec 64)) : Bool × String :=
  let cc := L.circ
  match L.key with
  | none => (false, "keyOf: the Keccak-f lift refused")
  | some (kc, kmap) =>
    match SlabSolve.solve cc L.hints (cc.pubIoWords.zip pubV) with
    | .error e => (false, s!"solve: {e}")
    | .ok wit =>
      let wf := fun i => wit.getD i 0#64
      if !SlabSolve.checkB cc pubV wf then (false, SlabSolve.firstFailure cc pubV wf)
      else
        let wk := fun k => wf (kmap k)
        if SlabSolve.checkB kc.base pubV wk && callsOkB kc wk then (true, "")
        else (false, s!"the key: {SlabSolve.firstFailure kc.base pubV wk}")

/-- The witnesses of a frame's instances (each a template's plan and its public words), solved and
checked against the keys, each template lowered once. -/
def solveAll (inst : Array (Nat × SegPlan × List (BitVec 64))) : Array (Bool × String) := Id.run do
  let mut low : Std.HashMap Nat Lowered := {}
  let mut out : Array (Bool × String) := #[]
  for (start, p, pubV) in inst do
    let L := (low[start]?).getD (lowerSpec p.spec)
    low := low.insert start L
    out := out.push (solveKey L pubV)
  return out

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
  w := { w with mem := w.mem.insert b r.state.machine.memory }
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
end

partial def Size.within : Nat → Size → Nat
  | 0, _ => 0
  | n + 1, .lit _ | n + 1, .entry _ => n
  | n + 1, .after s x _ => Size.within (Expr.within n x) s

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

/-- A template of one code, planned once: `segPlan` at its start pc and whether its words fit the
budget (`readable`). -/
structure Tmpl where
  plan : Option SegPlan
  readable : Bool := false

/-- The templates of one code, by start pc. -/
abbrev Tmpls := Std.HashMap Nat Tmpl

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
  composed : String := "none"
  real : String := ""
  /-- Blocks with no template or whose checks fail, by reason. -/
  why : Std.HashMap String Nat := {}

def FrameSegs.note (f : FrameSegs) (k : String) : FrameSegs :=
  { f with why := f.why.insert k (f.why.getD k 0 + 1) }

/-- The words at the cut of stage `s` (plan `p`, cut `st`), through the route map and the
instance's published words: `Link.hand`'s and `Link.words`' right-hand sides. -/
def routeWord (env : Env) (s : Stage) (p : SegPlan) (st : Stuck) (j : Nat) : U256 :=
  (routeAt 0 p.depth st.state j).eval env s.base (cutPub p s.pubIo)

def handWordsB (w : Nat → U256) (next : Nat) : Handoff → Bool
  | .fall => true
  | .jump => w 0 == next.toU256
  | .jumpi true => w 0 == next.toU256 && w 1 != 0
  | .jumpi false => w 1 == 0

/-- `f ()` and the wall nanoseconds it took (`IO.lazyPure` keeps the work at this point). -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

/-- Milliseconds of nanoseconds. -/
def ms (ns : Nat) : Nat := ns / 1000000

/-- One frame as a chain of instances, checked on its run. -/
def frameSegs (feats : List Feature) (fr : FrameRec) (solve : Bool) (tm : Tmpls) (verbose : Bool := false) :
    IO (FrameSegs × Tmpls) := do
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
  let mut inst : Array (Nat × SegPlan × List (BitVec 64)) := #[]
  let mut stageOf : Array Nat := #[]
  for k in [0:stages.size] do
    let s := stages[k]!
    let (T, tPlan) ← match tm[s.start]? with
      | some T => pure (T, 0)
      | none => timed fun _ =>
        let plan := segPlan feats code s.start
        let rd := plan.any readable
        { plan, readable := rd : Tmpl }
    tm := tm.insert s.start T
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
      if hyp then f := { f with hyp := f.hyp + 1 } else f := f.note "KeyHyp"
      if solve then inst := inst.push (s.start, p, pubV); stageOf := stageOf.push k
      -- the write bases the circuit checks (`PathSpec.bases`): multiples of 32 below 2^128
      for c in p.mbases do
        let v := (c.eval envI).toNat
        if v % 32 != 0 || v ≥ 2 ^ 128 then
          f := f.note s!"a write base is not a multiple of 32 below 2^128"
          IO.eprintln s!"frame {fr.frame} stage {k} (pc {s.start}): write base {v} (mod 32: {v % 32})"
      slow s!"stage {k} (pc {s.start})" [("plan", tPlan), ("public words", tPub), ("KeyHyp", tHyp)]
  if solve then
    let (res, tSolve) ← timed fun _ => solveAll inst
    for ((ok, why), (k, (start, _, _))) in res.zip (stageOf.zip inst) do
      if ok then f := { f with sat := f.sat + 1 }
      else
        f := f.note s!"witness: {(why.splitOn ":").headD why}"
        IO.eprintln s!"frame {fr.frame} stage {k} (pc {start}): the witness does not satisfy: {why}"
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
      if codeOk && lenOk && handOk && wordsOk then f := { f with linksOk := f.linksOk + 1 }
      else f := f.note s!"link: code {codeOk} depth {lenOk} jump words {handOk} handed-in words {wordsOk}"
      let envI := env.comap (s.base + ·)
      let sz := env.msize s'.base
      let (memOk, tMem) ← timed fun _ =>
        let cm := concMem envI sz st.state.mem
        sz == st.state.msize.eval envI && (List.range sz).all fun k => env.mem s'.base k == cm.getD k 0
      if memOk then f := { f with memOk := f.memOk + 1 } else f := f.note "link: memory or size"
      slow s!"hand-off {k}" [("jump words", tHand), ("handed-in words", tWords), ("memory", tMem)]
  say "hand-offs checked"
  -- the composed tree against Jaune's run
  if let some r0 := runs[0]? then
    f := { f with real := resKey (realFrom fr r0) }
    if unread then f := { f with composed := "not read: a stage too large" } else
    let (ct, tTree) ← timed fun _ => chainTree feats code stages.toList
    match ct with
    | some t =>
      let (res, tRun) ← timed fun _ => resKey (t.run env (strip r0.state))
      f := { f with composed := res }
      slow "composed tree" [("tree", tTree), ("run", tRun)]
    | none => f := { f with composed := "no composed tree" }
  return (f, tm)

def run (dir : System.FilePath) (tx : Nat) (solve : Bool) (only : Option Nat := none) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  let found ← IO.mkRef (none : Option (Array FrameRec))
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (t : TxRun) (acc : Acc) => do
      if t.index == tx then found.set (some acc.frames)
  let some frames ← found.get | do IO.eprintln s!"no transaction {tx}"; return 1
  IO.println s!"block {r.number} tx {tx}: {frames.size} frames, each as a chain of basic-block instances"
  IO.println "frame | blocks | with a template | room | KeyHyp | witness | hand-offs | links hold | memory links hold | composed tree's run | Jaune's run"
  let mut nCode := 0
  let mut eq := 0
  let mut tot : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0]
  let mut why : Std.HashMap String Nat := {}
  -- the templates planned so far, by the code's hash, then the code
  let mut cache : Std.HashMap UInt64 (Array (ByteArray × Tmpls)) := {}
  for fr in frames do
    if !fr.ranCode then continue
    nCode := nCode + 1
    if only.any (fun x => x != fr.frame) then continue
    let code := fr.ctx.code
    let h := hash code.data
    let codes := cache.getD h #[]
    let i? := codes.findIdx? (·.1.data == code.data)
    let tm := (i?.bind (codes[·]?)).elim {} (·.2)
    let (f, tm) ← frameSegs feats fr solve tm only.isSome
    cache := cache.insert h (match i? with
      | some i => codes.set! i (code, tm)
      | none => codes.push (code, tm))
    let same := f.composed == f.real
    if same then eq := eq + 1
    tot := #[tot[0]! + f.blocks, tot[1]! + f.planned, tot[2]! + f.fits, tot[3]! + f.hyp, tot[4]! + f.sat,
      tot[5]! + f.links, tot[6]! + f.linksOk, tot[7]! + f.memOk]
    why := f.why.fold (fun m k v => m.insert k (m.getD k 0 + v)) why
    IO.println s!"{f.frame}\t{f.blocks}\t{f.planned}\t{f.fits}\t{f.hyp}\t{if solve then toString f.sat else "-"}\t\
      {f.links}\t{f.linksOk}\t{f.memOk}\t{f.composed}\t{if same then "equal" else f.real}"
    (← IO.getStdout).flush
  IO.println s!"total: {nCode} code frames; blocks {tot[0]!}, with a template {tot[1]!}, room {tot[2]!}, \
    KeyHyp {tot[3]!}, witness satisfies the key {if solve then toString tot[4]! else "not solved"}; \
    hand-offs {tot[5]!}, links hold {tot[6]!}, memory links hold {tot[7]!}; \
    composed tree's run equals Jaune's in {eq} of {nCode} frames"
  IO.println "blocks or hand-offs whose check does not hold, by reason:"
  for (k, v) in why.toArray.qsort (fun a b => a.2 > b.2) do
    IO.println s!"   {k}\t{v}"
  return 0

end Dreggference.Evm.TxSegs
