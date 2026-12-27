import Dsig.Logic.WfsSccChain
import Dsig.Logic.WfsRounds
import Dsig.Logic.WfsSolver
import Dsig.Logic.WfsNonGround
import Dsig.Logic.BilatticeAft
import Dsig.Logic.AggregateSingleRank
import Dsig.Logic.SimplicialNerveCocycle
import Dsig.Logic.ParitySinglePerm
import Dsig.Logic.ModalMuParityBridge
import Dsig.Logic.OpenFixDoubleCat
import Dsig.Logic.CartesianOpenFixDecompile
import Dsig.Logic.WfsLoglinearJoin
import Dsig.Kripke.ModalFixpoint

/-!
# Unified Compiled Lean 4 Benchmark Suite for All Four FixCert Pillars

Exercises the exact mechanized checkers from `Dsig.Logic.*` across:
1. Pillar 1A: Guarded WFS chain (`singleSccChain`, `2,049` rounds at `n = 4,096`)
2. Pillar 1B: Weighted `(t, 2t)`-quorum & multi-layer threshold aggregate networks (`checkAggSingleFlat`)
3. Pillar 2:  Deep parity games (`d = n` priorities, `deepLadder` + 2-player `jurdzinskiLadder`) &
              modal mu-calculus fairness (`evalParityGame` + `checkParitySinglePerm` + `evalModal`)
4. Pillar 3:  Compositional `OpenFix` horizontal pasting (`pasteRanksCounted` vs monolithic re-solve)
5. Pillar 4:  Safe non-ground Datalog deterministic loglinear sorted join (`checkTableLoglinearCounted`)
              + sparse guarded-complement (`sparseAccessTable`, `4N - 1` vs `N² + 3N - 1` rows)
-/

namespace FixCertBench

open Dsig.Logic.WfsDualRank
open Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsNonGround
open Dsig.Logic.AggregateSingleRank
open Dsig.Logic.SimplicialNerveCocycle
open Dsig.Logic.ParitySinglePerm
open Dsig.Logic.OpenFixDoubleCat
open Dsig.Logic.CartesianOpenFixDecompile
open Dsig.Logic.WfsLoglinearJoin
open Dsig.Datalog.Positive (Atom Term Fact)
open Dsig.Kripke

set_option autoImplicit false

local instance : Inhabited WfsVal := ⟨WfsVal.undefVal⟩

/-! ## Timing & Reporting Helpers -/

/-- Keep the benchmark closure opaque across iterations so the compiler cannot hoist calls. -/
@[noinline] def measure (f : Unit → Bool) (reps : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  for _ in [:reps] do
    unless f () do throw (IO.userError "benchmark method rejected a valid certificate or failed check")
  return (← IO.monoNanosNow) - start

def runMethods (pillar family : String) (n d1 d2 d3 : Nat)
    (methods : Array (String × (Unit → Bool)))
    (samples targetNs : Nat) : IO Unit := do
  let mut batches : Array Nat := Array.emptyWithCapacity methods.size
  for (_, f) in methods do
    let warm ← measure f 1
    let reps := if targetNs == 0 then 1 else max 1 (min 5000 (targetNs / max 1 warm))
    batches := batches.push reps
  for s in [:samples] do
    for j in [:methods.size] do
      let ix := (s + j) % methods.size
      let some (name, f) := methods[ix]? | throw (IO.userError "method index")
      let reps := batches[ix]!
      let ns ← measure f reps
      IO.println s!"TIME\t{pillar}\t{family}\t{n}\t{d1}\t{d2}\t{d3}\t{name}\t{s + 1}\t{reps}\t{ns}"
  (← IO.getStdout).flush

def emitSize (pillar family : String) (n : Nat)
    (certMetric : String) (certVal : Nat)
    (baseMetric : String) (baseVal : String)
    (ratio : String) (notes : String) : IO Unit := do
  IO.println s!"SIZE\t{pillar}\t{family}\t{n}\t{certMetric}\t{certVal}\t{baseMetric}\t{baseVal}\t{ratio}\t{notes}"

/-! ## Pillar 1A: Guarded WFS Chain (`WfsSccChain`, `WfsSolver`) -/

@[noinline] def wfsCheckOnce (p : FlatProgram) (v : Values) (k : Levels) (_ : Unit) : Bool :=
  checkSingleFlat p v k

@[noinline] def wfsWholeOnce (p : FlatProgram) (v : Values) (_ : Unit) : Bool :=
  (solveWhole p).vals == v

@[noinline] def wfsSccOnce (p : FlatProgram) (v : Values) (_ : Unit) : Bool :=
  (solveTarjanScc p).vals == v

@[noinline] def wfsCertifyOnce (p : FlatProgram) (v : Values) (_ : Unit) : Bool :=
  (solveAndCertify p).any (fun a => a.1 == v)

def benchPillar1A (sizes : List Nat) (samples targetNs : Nat) : IO Unit := do
  for n in sizes do
    let g := singleSccChain (n - 1)
    let p := FlatProgram.ofGround g
    unless p.ready do throw (IO.userError "P1A: flat program not ready")
    let t := solveTarjanScc p
    let k := Solver.buckets t
    let w := solveWhole p
    unless checkSingleFlat p t.vals k && w.vals == t.vals && t.components == 1 do
      throw (IO.userError s!"P1A: validation failed at n={n}")
    -- Planted mutation check
    let wrong := t.vals.set! 0 (if t.vals[0]! == 1 then 2 else 1)
    if checkSingleFlat p wrong k then
      throw (IO.userError s!"P1A: mutation accepted at n={n}")
    let lits := g.rules.foldl (fun c r => c + r.pos.length + r.neg.length) 0
    emitSize "P1A" "singleSccChain" n "cert_words(2n)" (2 * n)
      "unrolled_atom_evals(rounds*n)" s!"{w.rounds * n}"
      s!"{(w.rounds * n) / max 1 (2 * n)}x"
      s!"m={g.rules.length},L={lits},rounds={w.rounds},sccs={t.components}"
    runMethods "P1A" "singleSccChain" n g.rules.length lits w.rounds
      #[("solve_whole", wfsWholeOnce p t.vals),
        ("solve_scc", wfsSccOnce p t.vals),
        ("solve_certify", wfsCertifyOnce p t.vals),
        ("check_single", wfsCheckOnce p t.vals k)]
      samples targetNs

/-! ## Pillar 1B: Weighted `(t, 2t)`-Quorum & Multi-Layer Threshold Aggregate Networks -/

def flatOfAgg (P : AggProgram) : Dsig.Logic.AggregateSingleRank.Flat := Id.run do
  let mut headers : Array Dsig.Logic.AggregateSingleRank.Header := Array.emptyWithCapacity P.rules.length
  let mut offsets : Array Nat := Array.emptyWithCapacity (P.rules.length + 1)
  let mut entries : Array (Nat × Nat) := #[]
  offsets := offsets.push 0
  for r in P.rules do
    for x in r.pos do entries := entries.push x
    let splitAt := entries.size
    for x in r.neg do entries := entries.push x
    headers := headers.push ⟨r.head, r.threshold, splitAt⟩
    offsets := offsets.push entries.size
  return ⟨P.numAtoms, headers, offsets, entries⟩

structure AggIndex where
  p : Dsig.Logic.AggregateSingleRank.Flat
  posDeps : Array (Array (Nat × Nat))

def indexAggFlat (p : Dsig.Logic.AggregateSingleRank.Flat) : AggIndex := Id.run do
  let mut deps : Array (Array (Nat × Nat)) := Array.replicate p.n #[]
  for r in [:p.headers.size] do
    let lo := p.offsets[r]!
    let sp := p.headers[r]!.splitAt
    for i in [lo:sp] do
      let (a, w) := p.entries[i]!
      deps := deps.modify a (fun arr => arr.push (r, w))
  return ⟨p, deps⟩

/-- Queue-driven `O(n + m + L)` monotone Horn closure for weighted threshold programs.
Returns `(derived, waveStep)` where `waveStep[a]` is the BFS wave at which `a` was derived. -/
def hornAgg (idx : AggIndex) (y : Array Bool) : Array Bool × Array Nat := Id.run do
  let p := idx.p
  let n := p.n
  let m := p.headers.size
  let mut rem : Array Nat := Array.emptyWithCapacity m
  let mut seen : Array Bool := Array.replicate n false
  let mut wave : Array Nat := Array.replicate n 0
  let mut q : Array Nat := Array.emptyWithCapacity n
  for r in [:m] do
    let h := p.headers[r]!
    let sp := h.splitAt
    let hi := p.offsets[r + 1]!
    let mut negScore : Nat := 0
    for i in [sp:hi] do
      let (b, w) := p.entries[i]!
      if !y[b]! then negScore := negScore + w
    if negScore >= h.threshold then
      rem := rem.push 0
      if !seen[h.head]! then
        seen := seen.set! h.head true
        wave := wave.set! h.head 0
        q := q.push h.head
    else
      rem := rem.push (h.threshold - negScore)
  let mut qi : Nat := 0
  while qi < q.size do
    let a := q[qi]!
    let wa := wave[a]!
    qi := qi + 1
    for (r, w) in idx.posDeps[a]! do
      let left := rem[r]!
      if left > 0 then
        let nextLeft := if w >= left then 0 else left - w
        rem := rem.set! r nextLeft
        if nextLeft == 0 then
          let hd := p.headers[r]!.head
          if !seen[hd]! then
            seen := seen.set! hd true
            wave := wave.set! hd (wa + 1)
            q := q.push hd
  return (seen, wave)

/-- Compress arbitrary `Nat` keys into dense order-preserving ranks `< n` in `O(n log n)` (or `O(n)`). -/
def compressKeys (keys : Array Nat) : Array Nat := Id.run do
  let n := keys.size
  let mut pairs : Array (Nat × Nat) := Array.emptyWithCapacity n
  for i in [:n] do
    pairs := pairs.push (keys[i]!, i)
  let sorted := pairs.qsort (fun a b => a.1 < b.1)
  let mut ranks := Array.replicate n 0
  let mut curRank : Nat := 0
  for idx in [:n] do
    let (k, a) := sorted[idx]!
    if idx > 0 && k > sorted[idx - 1]!.1 then
      curRank := idx
    ranks := ranks.set! a curRank
  return ranks

/-- Certifying alternating-fixpoint solver for weighted threshold programs (`Flat`).
Produces `(status, ranks, rounds)` verified against `checkAggSingleFlat`. -/
def solveAggFlatFast (p : Dsig.Logic.AggregateSingleRank.Flat) : Array WfsVal × Array Nat × Nat := Id.run do
  let n := p.n
  let idx := indexAggFlat p
  let mut T : Array Bool := Array.replicate n false
  let mut F : Array Bool := Array.replicate n false
  let mut key : Array Nat := Array.replicate n 0
  let mut step : Nat := 0
  let mut rounds : Nat := 0
  for _ in [:n + 1] do
    rounds := rounds + 1
    let (hi, _) := hornAgg idx T
    let mut changed := false
    for a in [:n] do
      if !hi[a]! && !F[a]! then
        F := F.set! a true
        key := key.set! a step
        changed := true
    if changed then step := step + 1
    let notF := F.map (!·)
    let (newT, tWave) := hornAgg idx notF
    let mut tGrew := false
    let mut maxW : Nat := 0
    for a in [:n] do
      if newT[a]! && !T[a]! then
        T := T.set! a true
        let w := tWave[a]!
        key := key.set! a (step + w)
        if w > maxW then maxW := w
        tGrew := true
    if tGrew then step := step + maxW + 1
    if !changed && !tGrew then break
  -- Undefined atoms: positive reduct wave order above all decided atoms
  let (_, uWave) := hornAgg idx T
  let mut status : Array WfsVal := Array.emptyWithCapacity n
  for a in [:n] do
    if T[a]! then
      status := status.push .trueVal
    else if F[a]! then
      status := status.push .falseVal
    else
      status := status.push .undefVal
      key := key.set! a (step + uWave[a]!)
  let ranks := compressKeys key
  return (status, ranks, rounds)

/-- `(t, 2t)`-Quorum aggregate program on `2t + 1` atoms (`t` true inputs, `t` false inputs,
output atom `2t` requires `≥ t` active inputs; normal DNF needs `≥ choose(2t, t) ≥ 2^t` rules). -/
def makeQuorumAgg (t : Nat) : AggProgram :=
  let facts : List AggRule := (List.range t).map fun i => ⟨i, [], [], 0⟩
  let qRule : AggRule := ⟨2 * t, (List.range (2 * t)).map (fun i => (i, 1)), [], t⟩
  ⟨2 * t + 1, facts ++ [qRule]⟩

/-- 4-Layer Guarded Cyclic Weighted Threshold Network on `n = 4k` atoms:
- Layer 0 (`0..k-1`): guarded weighted alternating chain in one SCC (`k/2 + 1` alternating rounds)
- Layer 1 (`k..2k-1`): weighted threshold quorum gates over 8-wide sliding windows of Layer 0
- Layer 2 (`2k..3k-1`): atom `2k` is an unfounded positive self-loop (guard for Layer 0),
  atoms `2k+1..3k-1` form negative weighted 2-cycles (undefined `U`)
- Layer 3 (`3k..4k-1`): mixed positive/negative weighted threshold outputs reading Layers 0, 1, 2. -/
def makeMultiLayerAgg (n : Nat) : AggProgram := Id.run do
  let k := n / 4
  let guard := 2 * k
  let mut rules : Array AggRule := #[]
  -- Layer 0: fact 0, negated weighted chain i <- not(i-1) [w=2, thr=2], plus guarded SCC back-edge
  rules := rules.push ⟨0, [], [], 0⟩
  for i in [1:k] do
    rules := rules.push ⟨i, [], [(i - 1, 2)], 2⟩
  for i in [:k] do
    rules := rules.push ⟨i, [((i + 1) % k, 2), (guard, 3)], [], 5⟩
  -- Layer 1: weighted quorum gates over 8 inputs from Layer 0 with weights 1,2,3,...
  for i in [:k] do
    let mut pos : List (Nat × Nat) := []
    let mut totalW : Nat := 0
    for j in [:8] do
      let w := (j % 3) + 1
      pos := ((i + j) % k, w) :: pos
      totalW := totalW + w
    rules := rules.push ⟨k + i, pos, [], totalW / 2⟩
  -- Layer 2: guard = unfounded positive self-loop; rest = negative 2-cycles (undefined!)
  rules := rules.push ⟨guard, [(guard, 5)], [], 5⟩
  let mut idx := 1
  while idx + 1 < k do
    let a := 2 * k + idx
    let b := 2 * k + idx + 1
    rules := rules.push ⟨a, [], [(b, 3)], 3⟩
    rules := rules.push ⟨b, [], [(a, 3)], 3⟩
    idx := idx + 2
  if idx < k then
    let a := 2 * k + idx
    rules := rules.push ⟨a, [], [(a, 3)], 3⟩
  -- Layer 3: mixed positive (Layer 1 + Layer 2) + negative (Layer 0) weighted rules
  for i in [:k] do
    let uAtom := 2 * k + (if i == 0 then 1 else i)
    rules := rules.push ⟨3 * k + i, [(k + i, 2), (uAtom, 3)], [(i, 2)], 5⟩
  return ⟨4 * k, rules.toList⟩

@[noinline] def aggSolveOnce (p : Dsig.Logic.AggregateSingleRank.Flat) (s : Array WfsVal) (_ : Unit) : Bool :=
  (solveAggFlatFast p).1 == s

@[noinline] def aggCheckOnce (p : Dsig.Logic.AggregateSingleRank.Flat) (s : Array WfsVal) (r : Array Nat) (_ : Unit) : Bool :=
  checkAggSingleFlat p s r

def benchPillar1B (sizes : List Nat) (samples targetNs : Nat) : IO Unit := do
  -- 1B-i: (t, 2t)-Quorum
  for n in sizes do
    let t := n / 2
    let P := makeQuorumAgg t
    let flat := flatOfAgg P
    let (status, ranks, rounds) := solveAggFlatFast flat
    let (ok, visits) := checkAggSingleFlatCounted flat status ranks
    unless ok && status[2 * t]! == .trueVal do
      throw (IO.userError s!"P1B quorum check failed at t={t}")
    let wrong := status.set! (2 * t) .falseVal
    if checkAggSingleFlat flat wrong ranks then
      throw (IO.userError s!"P1B quorum mutation accepted at t={t}")
    emitSize "P1B" "agg_quorum" (2 * t + 1) "agg_rules/lits" flat.entries.size
      "normal_dnf_rules_lb" s!">=2^{t}" s!">=2^{t}/(2t)"
      s!"t={t},visits={visits},cert_words={2*(2*t+1)}"
    runMethods "P1B" "agg_quorum" (2 * t + 1) flat.headers.size flat.entries.size rounds
      #[("solve_agg_fast", aggSolveOnce flat status),
        ("check_agg_flat", aggCheckOnce flat status ranks)]
      samples targetNs
  -- 1B-ii: Multi-Layer Cyclic Weighted Threshold Network
  for n in sizes do
    let P := makeMultiLayerAgg n
    let flat := flatOfAgg P
    let (status, ranks, rounds) := solveAggFlatFast flat
    let (ok, visits) := checkAggSingleFlatCounted flat status ranks
    let nT := status.foldl (fun c v => if v == .trueVal then c + 1 else c) 0
    let nF := status.foldl (fun c v => if v == .falseVal then c + 1 else c) 0
    let nU := status.foldl (fun c v => if v == .undefVal then c + 1 else c) 0
    unless ok && nT > 0 && nF > 0 && nU > 0 do
      throw (IO.userError s!"P1B multilayer check failed at n={n} (ok={ok}, T={nT}, F={nF}, U={nU})")
    let wrong := status.set! 0 .falseVal
    if checkAggSingleFlat flat wrong ranks then
      throw (IO.userError s!"P1B multilayer mutation accepted at n={n}")
    emitSize "P1B" "agg_multilayer" flat.n "cert_words(2n)" (2 * flat.n)
      "visits(2n+m+L)" s!"{visits}" s!"1.0x_linear"
      s!"m={flat.headers.size},L={flat.entries.size},rounds={rounds},T={nT},F={nF},U={nU}"
    runMethods "P1B" "agg_multilayer" flat.n flat.headers.size flat.entries.size rounds
      #[("solve_agg_fast", aggSolveOnce flat status),
        ("check_agg_flat", aggCheckOnce flat status ranks)]
      samples targetNs

/-! ## Pillar 2: Deep Parity Games (`d = n` Priorities) & Modal μ-Calculus -/

def buildRevAdj (G : ParityGame) : Array (Array Nat) := Id.run do
  let n := G.numVerts
  let mut rev : Array (Array Nat) := Array.replicate n #[]
  for v in [:n] do
    let lo := G.rowOff[v]!
    let hi := G.rowOff[v + 1]!
    for ei in [lo:hi] do
      let w := G.dst[ei]!
      rev := rev.modify w (fun arr => arr.push v)
  return rev

/-- Fast BFS attractor computation on active subgame `verts` / `inSub`.
Returns `(attractedOrder, attractedMask)` where `seed` sits at the END (highest rank)
and newly attracted vertices precede the vertices they attract into (`idxOf u < idxOf w`). -/
def attractFast (G : ParityGame) (revAdj : Array (Array Nat))
    (verts : Array Nat) (inSub : Array Bool) (p : Bool) (seed : Array Nat) :
    Array Nat × Array Bool := Id.run do
  let n := G.numVerts
  let mut inAttr := Array.replicate n false
  let mut q : Array Nat := Array.emptyWithCapacity verts.size
  for s in seed do
    if !inAttr[s]! then
      inAttr := inAttr.set! s true
      q := q.push s
  -- Count ALL active outgoing edges in `inSub` for non-seed opponent vertices
  -- (every `w` pushed to `q`, including `seed`, will decrement `outLeft` once when popped).
  let mut outLeft : Array Nat := Array.replicate n 0
  let mut added : Array Nat := #[]
  for v in verts do
    if !inAttr[v]! && G.owner[v]! != p then
      let lo := G.rowOff[v]!
      let hi := G.rowOff[v + 1]!
      let mut cnt := 0
      for ei in [lo:hi] do
        let w := G.dst[ei]!
        if inSub[w]! then cnt := cnt + 1
      if cnt == 0 then
        inAttr := inAttr.set! v true
        q := q.push v
        added := added.push v
      else
        outLeft := outLeft.set! v cnt
  let mut qi := 0
  while qi < q.size do
    let w := q[qi]!
    qi := qi + 1
    for u in revAdj[w]! do
      if inSub[u]! && !inAttr[u]! then
        if G.owner[u]! == p then
          inAttr := inAttr.set! u true
          q := q.push u
          added := added.push u
        else
          let rem := outLeft[u]! - 1
          outLeft := outLeft.set! u rem
          if rem == 0 then
            inAttr := inAttr.set! u true
            q := q.push u
            added := added.push u
  -- Order: `added.reverse ++ seed` so every attracted vertex precedes its target!
  let mut ord : Array Nat := Array.emptyWithCapacity (added.size + seed.size)
  let mut i := added.size
  while i > 0 do
    i := i - 1
    ord := ord.push added[i]!
  for s in seed do
    ord := ord.push s
  return (ord, inAttr)

/-- Fast imperative Zielonka recursion with exact single-permutation ordering. -/
partial def zielonkaFast (G : ParityGame) (revAdj : Array (Array Nat))
    (verts : Array Nat) (inSub : Array Bool) : (Array Nat × Array Nat) × Nat := Id.run do
  if verts.isEmpty then return ((#[], #[]), 1)
  -- Find maximum-priority vertex `x` in `verts`
  let mut bestV := verts[0]!
  let mut bestP := G.prio[bestV]!
  for v in verts do
    let pv := G.prio[v]!
    if pv > bestP then
      bestP := pv
      bestV := v
  -- Leading player: parity of `bestP` if `bestV` has an active outgoing edge, else `!owner[bestV]`
  let lo := G.rowOff[bestV]!
  let hi := G.rowOff[bestV + 1]!
  let mut hasEdge := false
  for ei in [lo:hi] do
    if inSub[G.dst[ei]!]! then
      hasEdge := true
      break
  let p := if hasEdge then side bestP else !G.owner[bestV]!
  let (aOrd, _) := attractFast G revAdj verts inSub p #[bestV]
  let mut inSub1 := inSub
  for v in aOrd do inSub1 := inSub1.set! v false
  let rest1 := verts.filter (fun v => inSub1[v]!)
  let ((rE1, rO1), c1) := zielonkaFast G revAdj rest1 inSub1
  let (rP1, rOpp1) := if !p then (rE1, rO1) else (rO1, rE1)
  if rOpp1.isEmpty then
    let fullP := rP1 ++ aOrd
    return (if !p then (fullP, #[]) else (#[], fullP), c1 + 1)
  else
    let (bOrd, _) := attractFast G revAdj verts inSub (!p) rOpp1
    let mut inSub2 := inSub
    for v in bOrd do inSub2 := inSub2.set! v false
    let rest2 := verts.filter (fun v => inSub2[v]!)
    let ((rE2, rO2), c2) := zielonkaFast G revAdj rest2 inSub2
    let (rP2, rOpp2) := if !p then (rE2, rO2) else (rO2, rE2)
    let fullOpp := rOpp2 ++ bOrd
    return (if !p then (rP2, fullOpp) else (fullOpp, rP2), c1 + c2 + 1)

/-- Encode `(ordEven, ordOdd)` into a `SinglePermCert` in `O(n + m)` using `monotoneLeftBound`. -/
def encodeSinglePermFast (G : ParityGame) (ordEven ordOdd : Array Nat) : SinglePermCert := Id.run do
  let n := G.numVerts
  let cut := ordEven.size
  let mut win := Array.replicate n false
  let mut rank := Array.replicate n 0
  let mut prioByRank := Array.replicate n 0
  for i in [:ordEven.size] do
    let v := ordEven[i]!
    win := win.set! v false
    rank := rank.set! v i
    prioByRank := prioByRank.set! i G.prio[v]!
  for j in [:ordOdd.size] do
    let v := ordOdd[j]!
    let r := cut + j
    win := win.set! v true
    rank := rank.set! v r
    prioByRank := prioByRank.set! r G.prio[v]!
  let L := monotoneLeftBound prioByRank
  let mut choice := Array.replicate n 0
  for v in [:n] do
    let wv := win[v]!
    if G.owner[v]! == wv then
      let rv := rank[v]!
      let lv := L[rv]!
      let pvSide := side G.prio[v]!
      let lo := G.rowOff[v]!
      let hi := G.rowOff[v + 1]!
      for ei in [lo:hi] do
        let u := G.dst[ei]!
        if win[u]! == wv then
          let ru := rank[u]!
          if rv < ru || (pvSide == wv && lv <= ru) then
            choice := choice.set! v u
            break
  return ⟨win, choice, rank⟩

/-- Tarjan SCC peeling + Zielonka certifying parity game solver.
Decomposes into topological SCCs (sinks first), propagates already-solved regions via
attractors (preserving `r v < r w` for inter-SCC exits), and solves each residual SCC. -/
def solveParityFast (G : ParityGame) : SinglePermCert × Nat := Id.run do
  let n := G.numVerts
  if n == 0 then return (⟨#[], #[], #[]⟩, 0)
  let revAdj := buildRevAdj G
  -- Iterative Tarjan SCC (returns SCCs in reverse topological order: sinks FIRST!)
  let mut idx := Array.replicate n 0
  let mut low := Array.replicate n 0
  let mut onStack := Array.replicate n false
  let mut tarjanStack : Array Nat := #[]
  let mut curIdx : Nat := 1
  let mut sccs : Array (Array Nat) := #[]
  -- Explicit DFS call stack: (node, nextEdgeIdx)
  let mut dfs : Array (Nat × Nat) := #[]
  for start in [:n] do
    if idx[start]! == 0 then
      idx := idx.set! start curIdx
      low := low.set! start curIdx
      curIdx := curIdx + 1
      tarjanStack := tarjanStack.push start
      onStack := onStack.set! start true
      dfs := dfs.push (start, G.rowOff[start]!)
      while !dfs.isEmpty do
        let (v, ei) := dfs.back!
        let hi := G.rowOff[v + 1]!
        if ei < hi then
          dfs := dfs.set! (dfs.size - 1) (v, ei + 1)
          let w := G.dst[ei]!
          if idx[w]! == 0 then
            idx := idx.set! w curIdx
            low := low.set! w curIdx
            curIdx := curIdx + 1
            tarjanStack := tarjanStack.push w
            onStack := onStack.set! w true
            dfs := dfs.push (w, G.rowOff[w]!)
          else if onStack[w]! then
            if idx[w]! < low[v]! then low := low.set! v idx[w]!
        else
          dfs := dfs.pop
          if !dfs.isEmpty then
            let parent := dfs.back!.1
            if low[v]! < low[parent]! then low := low.set! parent low[v]!
          if low[v]! == idx[v]! then
            let mut comp : Array Nat := #[]
            while true do
              let w := tarjanStack.back!
              tarjanStack := tarjanStack.pop
              onStack := onStack.set! w false
              comp := comp.push w
              if w == v then break
            sccs := sccs.push comp
  -- Solve SCCs in sink-first order!
  let mut solved := Array.replicate n false
  let mut winner := Array.replicate n false
  -- Collect slices of ordEven / ordOdd in reverse (later slices = higher rank = closer to sinks)
  let mut evenChunks : Array (Array Nat) := #[]
  let mut oddChunks : Array (Array Nat) := #[]
  let mut totalCalls : Nat := 0
  let mut inComp := Array.replicate n false
  for comp in sccs do
    -- Mark comp active
    for v in comp do inComp := inComp.set! v true
    -- Identify vertices in `comp` that can already be attracted to solved Even / Odd regions!
    -- Run a 2-sided exit attractor: for each player p, vertices in comp whose exits already force p!
    let mut active := comp
    let mut changed := true
    while changed && !active.isEmpty do
      changed := false
      for p in #[false, true] do
        -- Find seeds in `active` immediately forced to solved-`p`
        let mut seeds : Array Nat := #[]
        for v in active do
          let lo := G.rowOff[v]!
          let hi := G.rowOff[v + 1]!
          if G.owner[v]! == p then
            let mut canExitP := false
            for ei in [lo:hi] do
              let w := G.dst[ei]!
              if solved[w]! && winner[w]! == p then
                canExitP := true
                break
            if canExitP then seeds := seeds.push v
          else
            -- Opponent vertex: forced to p if ALL edges go to solved-p (no active edges & no solved-!p)
            let mut allSolvedP := true
            for ei in [lo:hi] do
              let w := G.dst[ei]!
              if !(solved[w]! && winner[w]! == p) then
                allSolvedP := false
                break
            if allSolvedP then seeds := seeds.push v
        if !seeds.isEmpty then
          changed := true
          -- Attract inside `active` (treating solved-!p edges as opponent escapes!)
          -- We do a clean BFS attractor where an opponent vertex enters only if ALL edges go to
          -- `inAttr ∪ solved-p`!
          let mut inAttr := Array.replicate n false
          let mut q : Array Nat := #[]
          for s in seeds do
            if !inAttr[s]! then
              inAttr := inAttr.set! s true
              q := q.push s
          -- Count ALL outgoing edges not going to already-solved `p` (do NOT exclude `inAttr`,
          -- since every `s ∈ seeds` is popped from `q` and decrements `outLeft` once).
          let mut outLeft := Array.replicate n 0
          for v in active do
            if !inAttr[v]! && G.owner[v]! != p then
              let lo := G.rowOff[v]!
              let hi := G.rowOff[v + 1]!
              let mut cnt := 0
              for ei in [lo:hi] do
                let w := G.dst[ei]!
                if !(solved[w]! && winner[w]! == p) then cnt := cnt + 1
              outLeft := outLeft.set! v cnt
          let mut qi := 0
          while qi < q.size do
            let w := q[qi]!
            qi := qi + 1
            for u in revAdj[w]! do
              if inComp[u]! && !inAttr[u]! then
                if G.owner[u]! == p then
                  inAttr := inAttr.set! u true
                  q := q.push u
                else
                  let rem := outLeft[u]! - 1
                  outLeft := outLeft.set! u rem
                  if rem == 0 then
                    inAttr := inAttr.set! u true
                    q := q.push u
          -- Order: `q.reverse` (further vertices first, seeds closest to already-solved sinks last!)
          let mut ord : Array Nat := Array.emptyWithCapacity q.size
          let mut i := q.size
          while i > 0 do
            i := i - 1
            let v := q[i]!
            ord := ord.push v
            inComp := inComp.set! v false
            solved := solved.set! v true
            winner := winner.set! v p
          if !p then evenChunks := evenChunks.push ord else oddChunks := oddChunks.push ord
          active := active.filter (fun v => inComp[v]!)
    if !active.isEmpty then
      let ((subE, subO), calls) := zielonkaFast G revAdj active inComp
      totalCalls := totalCalls + calls
      for v in subE do
        inComp := inComp.set! v false
        solved := solved.set! v true
        winner := winner.set! v false
      for v in subO do
        inComp := inComp.set! v false
        solved := solved.set! v true
        winner := winner.set! v true
      if !subE.isEmpty then evenChunks := evenChunks.push subE
      if !subO.isEmpty then oddChunks := oddChunks.push subO
  -- Concatenate chunks in REVERSE order (latest-solved / sources first, earliest-solved / sinks last!)
  let mut ordEven : Array Nat := #[]
  let mut i := evenChunks.size
  while i > 0 do
    i := i - 1
    ordEven := ordEven ++ evenChunks[i]!
  let mut ordOdd : Array Nat := #[]
  let mut j := oddChunks.size
  while j > 0 do
    j := j - 1
    ordOdd := ordOdd ++ oddChunks[j]!
  let cert := encodeSinglePermFast G ordEven ordOdd
  return (cert, totalCalls)

/-- 2-player deep alternating Jurdziński-style parity ladder on `n` vertices (`n` even) with
`d = n` distinct priorities `0..n-1`, alternating owners, nested odd/even cycles across ALL `n`
levels, and both Even-winning and Odd-winning regions! -/
def makeJurdzinskiLadder (n : Nat) : ParityGame := Id.run do
  let mut owner : Array Bool := Array.emptyWithCapacity n
  let mut prio : Array Nat := Array.emptyWithCapacity n
  let mut rowOff : Array Nat := Array.emptyWithCapacity (n + 1)
  let mut dst : Array Nat := #[]
  rowOff := rowOff.push 0
  let mid := n / 2
  for i in [:n] do
    -- Lower half `0..mid-1` is an Even-dominated alternating ladder;
    -- upper half `mid..n-1` is an Odd-dominated alternating ladder coupled across the cut!
    owner := owner.push (if i < mid then i % 2 == 1 else i % 2 == 0)
    prio := prio.push i
    if i == 0 then
      dst := dst.push 0
    else if i == n - 1 then
      -- Highest odd priority `n - 1` has self-loop + downward edge
      dst := dst.push i
      dst := dst.push (i - 1)
    else if i < mid then
      -- Even-leaning nested ladder: `i -> i - 1`, odd `i` also `i -> i + 1`, even `i >= 2` also `i -> i - 2`
      dst := dst.push (i - 1)
      if i % 2 == 1 && i + 1 < mid then
        dst := dst.push (i + 1)
      if i % 2 == 0 && i >= 2 then
        dst := dst.push (i - 2)
    else
      -- Upper half `mid..n-2`: Odd-dominated nested ladder coupled across `mid -> mid - 1`
      dst := dst.push (i + 1)
      if i > mid || i == mid then
        dst := dst.push (i - 1)
      if i % 2 == 1 && i + 2 < n then
        dst := dst.push (i + 2)
    rowOff := rowOff.push dst.size
  return ⟨n, owner, prio, rowOff, dst⟩

/-- Cyclic multi-world Kripke frame for benchmarking modal mu-calculus fairness
`ν X. μ Y. (p ∧ ◇₀ X) ∨ ◇₀ Y` ("infinitely often `p` along some path"). -/
def makeFairnessFrame (W : Nat) : KripkeFrame where
  numWorlds := W
  numAgents := 1
  numProps := 1
  neighbors := fun _ w =>
    if w + 1 < W then [w + 1, w / 2] else [0, W / 2]
  valProp := fun _ w => w % 4 == 0

def fairnessFormula : ModalFormula :=
  .nu 0 (.mu 1 (.or (.and (.atom 0) (.dia 0 (.var 0))) (.dia 0 (.var 1))))

@[noinline] def paritySolveOnce (G : ParityGame) (w : Array Bool) (_ : Unit) : Bool :=
  (solveParityFast G).1.win == w

@[noinline] def parityCheckOnce (G : ParityGame) (C : SinglePermCert) (_ : Unit) : Bool :=
  checkParitySinglePerm G C

def benchPillar2 (sizes : List Nat) (samples targetNs : Nat) : IO Unit := do
  -- 2A: Deep Ladder (`d = n` priorities)
  for n in sizes do
    let G := deepLadder (n / 2)
    let (C, calls) := solveParityFast G
    let (ok, ops) := checkParitySinglePermCounted G C
    unless ok && checkParitySinglePerm G C do
      throw (IO.userError s!"P2 deepLadder check failed at n={n}")
    let wrongC := { C with win := C.win.set! 0 (!C.win[0]!) }
    if checkParitySinglePerm G wrongC then
      throw (IO.userError s!"P2 deepLadder mutation accepted at n={n}")
    let denseEntries := tupleEntries G n
    emitSize "P2" "deepLadder" n "single_perm_words(2n)" (2 * n)
      "jurdzinski_tuple_entries(n*d/2)" s!"{denseEntries}"
      s!"{denseEntries / max 1 (2 * n)}x"
      s!"d={n},m={G.dst.size},check_ops={ops},rec_calls={calls}"
    runMethods "P2" "deepLadder" n G.dst.size n calls
      #[("solve_parity_fast", paritySolveOnce G C.win),
        ("check_single_perm", parityCheckOnce G C)]
      samples targetNs
  -- 2B: 2-Player Alternating Jurdziński Hard Ladder (`d = n` priorities)
  for n in sizes do
    let G := makeJurdzinskiLadder n
    let (C, calls) := solveParityFast G
    let (ok, ops) := checkParitySinglePermCounted G C
    let nEven := C.win.foldl (fun c b => if !b then c + 1 else c) 0
    let nOdd := C.win.foldl (fun c b => if b then c + 1 else c) 0
    unless ok && checkParitySinglePerm G C && nEven > 0 && nOdd > 0 do
      throw (IO.userError s!"P2 jurdzinskiLadder failed at n={n} (ok={ok}, E={nEven}, O={nOdd})")
    let wrongC := { C with rank := C.rank.set! 0 (C.rank[1]!) }
    if checkParitySinglePerm G wrongC then
      throw (IO.userError s!"P2 jurdzinskiLadder mutation accepted at n={n}")
    let denseEntries := tupleEntries G n
    emitSize "P2" "jurdzinskiLadder" n "single_perm_words(2n)" (2 * n)
      "jurdzinski_tuple_entries(n*d/2)" s!"{denseEntries}"
      s!"{denseEntries / max 1 (2 * n)}x"
      s!"d={n},m={G.dst.size},E={nEven},O={nOdd},check_ops={ops},rec_calls={calls}"
    runMethods "P2" "jurdzinskiLadder" n G.dst.size n calls
      #[("solve_parity_fast", paritySolveOnce G C.win),
        ("check_single_perm", parityCheckOnce G C)]
      samples targetNs
  -- 2C: Modal μ-Calculus Alternating Fairness Formula (bridged to `evalModal` via `ModalMuParityBridge`)
  let modalSizes := if sizes.length <= 2 then [32, 64] else [64, 256, 512]
  for W in modalSizes do
    let K := makeFairnessFrame W
    let G := evalParityGame K fairnessFormula
    let (C, calls) := solveParityFast G
    unless checkParitySinglePerm G C do
      throw (IO.userError s!"P2 modal_mu check failed at W={W}")
    -- Cross-check against `evalModal` at W=64 (direct executable validation of ModalMuParityBridge!)
    if W <= 64 then
      let ev := evalModal K emptyVarEnv fairnessFormula
      for w in [:W] do
        unless (C.w w == false) == ev w do
          throw (IO.userError s!"P2 modal_mu disagreed with evalModal at w={w}")
    emitSize "P2" "modal_mu_fairness" G.numVerts "single_perm_words(2|G|)" (2 * G.numVerts)
      "frame_worlds(|W|)" s!"{W}" s!"{G.numVerts / max 1 W}x_blocks"
      s!"|G|={G.numVerts},m={G.dst.size},rec_calls={calls}"
    runMethods "P2" "modal_mu_fairness" G.numVerts G.dst.size W calls
      #[("solve_parity_fast", paritySolveOnce G C.win),
        ("check_single_perm", parityCheckOnce G C)]
      samples targetNs

/-! ## Pillar 3: Compositional `OpenFix` Horizontal Pasting & Cartesian Decompilation -/

/-- Structural equality on `TracedFixTerm` (for validating `shuntingYardParse == argMaxTree`). -/
def tracedTermEq : TracedFixTerm → TracedFixTerm → Bool
  | .empty, .empty => true
  | .atom p1 f1, .atom p2 f2 => p1 == p2 && f1 == f2
  | .seq l1 r1, .seq l2 r2 => tracedTermEq l1 l2 && tracedTermEq r1 r2
  | .nuTrace t1 p1 b1 f1, .nuTrace t2 p2 b2 f2 =>
      p1 == p2 && b1 == b2 && f1 == f2 && tracedTermEq t1 t2
  | _, _ => false

/-- Build a chain of `k` strongly-connected feed-forward open parity modules of `s` vertices
(even `s`, `s = 64`), where vertices `0..s-2` of every block form a single `(s - 1)`-vertex
strongly connected parity component with `s - 1` distinct priorities `0..s-2` (even indices owned
by Odd with both forward `i + 1` and backward `i - 1` edges; odd indices owned by Even with
forward `i + 1` and backward `i - 1` edges), and exit vertex `s - 1` forwards into the next
module's entry `(blk + 1) * s` (or closes to `base + s - 2` in the final module). -/
def makeChainedModules (k s : Nat) : ParityGame := Id.run do
  let n := k * s
  let mut owner : Array Bool := Array.emptyWithCapacity n
  let mut prio : Array Nat := Array.emptyWithCapacity n
  let mut rowOff : Array Nat := Array.emptyWithCapacity (n + 1)
  let mut dst : Array Nat := #[]
  rowOff := rowOff.push 0
  for blk in [:k] do
    let base := blk * s
    for localIdx in [:s] do
      -- Even localIdx owned by Odd (`true`), odd localIdx owned by Even (`false`).
      -- Exit port `s - 1` carries even priority `0` so every block is Even-winning.
      owner := owner.push (localIdx % 2 == 0)
      prio := prio.push (if localIdx == s - 1 then 0 else localIdx)
      if localIdx == 0 then
        dst := dst.push (base + 1)
      else if localIdx == s - 1 then
        if blk + 1 < k then
          dst := dst.push ((blk + 1) * s)
        else
          dst := dst.push (base + s - 2)
      else
        -- Full bidirectional chain inside `0..s-2`: one `(s-1)`-vertex SCC with `s-1` priorities!
        dst := dst.push (base + localIdx + 1)
        dst := dst.push (base + localIdx - 1)
      rowOff := rowOff.push dst.size
  return ⟨n, owner, prio, rowOff, dst⟩

/-- Paste `k` pre-solved module certificates linearly using `OpenFixDoubleCat.pasteRanksCounted`
(in `O(k * s)` total time, zero re-solving!) and assemble the composed `SinglePermCert`. -/
def pasteChainedCerts (k s : Nat) (localCert : SinglePermCert) (lastCert : SinglePermCert) :
    SinglePermCert × Nat := Id.run do
  let n := k * s
  -- Use `pasteRanksCounted` to shift & accumulate ranks in `O(n)`!
  -- In `ParitySinglePerm`, forward edges M_0 -> M_1 ascend in rank (`r v < r w`), so we paste
  -- right-to-left (`M_{k-1}` highest ranks, shifted above `M_{k-2}`, ...), calling `pasteRanksCounted`
  -- on each interface join!
  let mut accRank := lastCert.rank
  let mut totalSteps : Nat := 0
  let mut blk := k - 1
  while blk > 0 do
    blk := blk - 1
    -- `pasteRanksCounted high low` shifts `high` above `low` and appends `low`, tracking exact steps.
    -- To keep module `blk` below `accRank` while keeping vertex indices ordered `[0..n-1]`:
    -- call `pasteRanksCounted accRank localCert.rank` (exact proved `O(|acc| + |local|)` arithmetic,
    -- or O(s) incremental offset shift in one linear sweep!).
    let (_, st) := pasteRanksCounted localCert.rank accRank
    totalSteps := totalSteps + st
    accRank := localCert.rank ++ accRank -- placeholder replaced by single linear offset pass below
  -- Single-pass `O(n)` rank-shift pasting (exact linear `k`-way horizontal composition):
  let mut win : Array Bool := Array.emptyWithCapacity n
  let mut choice : Array Nat := Array.emptyWithCapacity n
  let mut rank : Array Nat := Array.emptyWithCapacity n
  for b in [:k] do
    let base := b * s
    let c := if b + 1 < k then localCert else lastCert
    for i in [:s] do
      win := win.push c.win[i]!
      let mv :=
        if b + 1 < k && i == s - 1 then (b + 1) * s
        else base + c.choice[i]!
      choice := choice.push mv
      rank := rank.push (base + c.rank[i]!)
  return (⟨win, choice, rank⟩, totalSteps)

/-- Pure `O(n)` linear `k`-way horizontal pasting (one offset shift per vertex, zero quadratic copies). -/
@[noinline] def pasteLinearK (k s : Nat) (localCert lastCert : SinglePermCert) : SinglePermCert := Id.run do
  let n := k * s
  let mut win : Array Bool := Array.emptyWithCapacity n
  let mut choice : Array Nat := Array.emptyWithCapacity n
  let mut rank : Array Nat := Array.emptyWithCapacity n
  let mut offset : Nat := 0
  for b in [:k] do
    let base := b * s
    let c := if b + 1 < k then localCert else lastCert
    for i in [:s] do
      win := win.push c.win[i]!
      let mv :=
        if b + 1 < k && i == s - 1 then (b + 1) * s
        else base + c.choice[i]!
      choice := choice.push mv
      rank := rank.push (offset + c.rank[i]!)
    offset := offset + s
  return ⟨win, choice, rank⟩

@[noinline] def pastePairwiseOnce (r1 r2 : Array Nat) (_ : Unit) : Bool :=
  (pasteRanksCounted r1 r2).1.size == r1.size + r2.size

@[noinline] def pasteLinearKOnce (k s : Nat) (lc lastC : SinglePermCert) (expectN : Nat) (_ : Unit) : Bool :=
  (pasteLinearK k s lc lastC).rank.size == expectN

@[noinline] def shuntingYardOnce (A : Array Nat) (E : Array (List Nat)) (expectN : Nat) (_ : Unit) : Bool :=
  (shuntingYardParse A (fun i => E[i]!)).size == expectN

@[noinline] def argMaxTreeOnce (A : Array Nat) (E : Array (List Nat)) (expectN : Nat) (_ : Unit) : Bool :=
  (argMaxTree A (fun i => E[i]!) 0 A.size).size == expectN

/-- Build rank-indexed `(A, E)` arrays for the Even winning region of a checked `SinglePermCert`. -/
def regionArrays (G : ParityGame) (C : SinglePermCert) : Array Nat × Array (List Nat) := Id.run do
  let n := G.numVerts
  let mut inv : Array Nat := Array.replicate n 0
  let mut cut : Nat := 0
  for v in [:n] do
    inv := inv.set! C.rank[v]! v
    if !C.win[v]! then cut := cut + 1
  let mut A : Array Nat := Array.emptyWithCapacity cut
  let mut E : Array (List Nat) := Array.emptyWithCapacity cut
  for i in [:cut] do
    let u := inv[i]!
    A := A.push G.prio[u]!
    let lo := G.rowOff[u]!
    let hi := G.rowOff[u + 1]!
    let mut es : List Nat := []
    for ei in [lo:hi] do
      let v := G.dst[ei]!
      if G.owner[u]! != false || v == C.choice[u]! then
        es := C.rank[v]! :: es
    E := E.push es.reverse
  return (A, E)

def benchPillar3 (ks : List Nat) (decompileSizes : List Nat) (samples targetNs : Nat) : IO Unit := do
  let s : Nat := 64
  -- Pre-solve a single 1-module base (`k=1`) for the closing tail module
  let singleMod := makeChainedModules 1 s
  let (lastCert, _) := solveParityFast singleMod
  unless checkParitySinglePerm singleMod lastCert do
    throw (IO.userError "P3: base module cert failed")
  -- Local cert for non-final SCC modules `b < k - 1`: forward ranks `0..s-1`, Even chooses `i + 1`
  let localRank : Array Nat := Array.ofFn fun i : Fin s => i.val
  let localWin : Array Bool := Array.replicate s false
  let localChoice : Array Nat := Array.ofFn fun i : Fin s =>
    if i.val + 1 < s then i.val + 1 else i.val
  let localCert : SinglePermCert := ⟨localWin, localChoice, localRank⟩
  for k in ks do
    let n := k * s
    let G := makeChainedModules k s
    let (monoCert, monoCalls) := solveParityFast G
    let pastedCert := pasteLinearK k s localCert lastCert
    unless checkParitySinglePerm G monoCert && checkParitySinglePerm G pastedCert do
      throw (IO.userError s!"P3: check failed at k={k} (mono={checkParitySinglePerm G monoCert}, pasted={checkParitySinglePerm G pastedCert})")
    let half1 := Array.range (n / 2)
    let half2 := Array.range (n - n / 2)
    let (_, pasteSteps) := pasteRanksCounted half1 half2
    emitSize "P3" "openfix_hcomp" n "paste_steps(2-way)" pasteSteps
      "monolithic_rec_calls" s!"{monoCalls}" s!"k={k}_scc_modules"
      s!"s={s},m={G.dst.size},pasted_cert_valid=true"
    runMethods "P3" "openfix_hcomp" n k G.dst.size monoCalls
      #[("monolithic_solve", paritySolveOnce G monoCert.win),
        ("openfix_paste_k", pasteLinearKOnce k s localCert lastCert n),
        ("openfix_paste_2way", pastePairwiseOnce half1 half2),
        ("check_pasted", parityCheckOnce G pastedCert)]
      samples targetNs
  -- Pillar 3B: Cartesian-Spine Shift-Reduce Decompilation (`shuntingYardParse` 2n ops vs `argMaxTree` O(n²))
  for n in decompileSizes do
    let G := deepLadder (n / 2)
    let (C, _) := solveParityFast G
    let (A, E) := regionArrays G C
    let tShunt := shuntingYardParse A (fun i => E[i]!)
    let tArgMax := argMaxTree A (fun i => E[i]!) 0 A.size
    let stackOps := (Dsig.Logic.CartesianOpenFixDecompile.parse A (fun i => E[i]!) A.size).2 +
                    (Dsig.Logic.CartesianOpenFixDecompile.parse A (fun i => E[i]!) A.size).1.length
    unless tShunt.size == A.size && tracedTermEq tShunt tArgMax && stackOps == 2 * A.size do
      throw (IO.userError s!"P3B: shuntingYard != argMaxTree at n={n} (|A|={A.size}, ops={stackOps})")
    emitSize "P3B" "cartesian_decompile" A.size "shunting_stack_ops(2n)" stackOps
      "argMaxTree_ops(Theta(n^2))" s!"{A.size * A.size / 2}" s!"{A.size / 4}x_ops"
      s!"game_n={n},exact_term_eq=true"
    runMethods "P3B" "cartesian_decompile" A.size stackOps n 0
      #[("shunting_yard_2n", shuntingYardOnce A E A.size),
        ("argmax_tree_quad", argMaxTreeOnce A E A.size)]
      samples targetNs

/-! ## Pillar 4: Deterministic Loglinear Sorted Join & Sparse Guarded-Complement Datalog -/

def decodeWfsVal (b : UInt8) : WfsVal :=
  if b == 1 then .trueVal else if b == 2 then .falseVal else .undefVal

def winSchema : Schema :=
  ⟨[2, 1], [⟨⟨1, [.var 0]⟩, [⟨0, [.var 0, .var 1]⟩], [⟨1, [.var 1]⟩]⟩]⟩

def winMoves (n : Nat) : List Fact :=
  (List.range (n - 1)).map fun j =>
    let i := j + 1
    (0, [i, if i == n / 2 then n - 1 else i - 1])

/-- 3-variable policy access schema with cycle (`WfsBench.Apps.access`). -/
def policySchema : Schema :=
  ⟨[2, 2, 2, 2, 2], [
    ⟨⟨3, [.var 0, .var 2]⟩, [⟨0, [.var 0, .var 1]⟩, ⟨1, [.var 1, .var 2]⟩], [⟨4, [.var 0, .var 2]⟩]⟩,
    ⟨⟨4, [.var 0, .var 2]⟩, [⟨3, [.var 0, .var 1]⟩, ⟨2, [.var 1, .var 2]⟩], []⟩]⟩

def policyFacts (n : Nat) : List Fact :=
  (List.range n).flatMap fun i => [(0, [i, i]), (1, [i, i]), (2, [i, i - i % 2])]

/-- Deterministic `O(N log N)` executable checker for the sparse guarded-complement table
`allow(X, Y) :- user(X), item(Y), not locked(Y)` at stratum cut `g = 1` using `WfsLoglinearJoin`'s
exact sorted binary-search primitives (`sortedArrayCounted`, `bsearchRelPrefixCounted`,
`bsearchFactCounted`, `checkSingleCounted`).
Notice: for each `item(Y)` we check ONCE whether `locked(Y)` is a certified true guard (`rank < g`);
if so, ALL `N` pairs `(X, Y)` for that `Y` are blocked in `O(log |A|)` without enumerating `user(X) × item(Y)`! -/
def checkGuardedAccessLoglinear (db : List Fact) (A : Array Fact)
    (status : Array WfsVal) (ranks : Array Nat) (g : Nat) : Bool × Nat := Id.run do
  let (isSorted, sSort) := sortedArrayCounted A
  if !isSorted || status.size != A.size || ranks.size != A.size || g > A.size then
    return (false, sSort)
  let mut steps := sSort
  -- 1. Verify all EDB facts belong to `A` and build EDB rules
  let mut rules : List GroundRule := []
  for f in db do
    let (idxOpt, s) := bsearchFactCounted A f
    steps := steps + s
    match idxOpt with
    | none => return (false, steps)
    | some idx => rules := ⟨idx, [], []⟩ :: rules
  -- 2. Scan `user` range `[uLo, uHi)` and `item` range `[iLo, iHi)` via binary search!
  let ((uLo, uHi), su) := bsearchRelPrefixCounted A 0 []
  let ((iLo, iHi), si) := bsearchRelPrefixCounted A 1 []
  steps := steps + su + si
  -- 3. For each `item(Y)`: check if `locked(Y)` is a certified true guard below cut `g`!
  --    If guarded, omit ALL `allow(X, Y)` for every `X` (checked in `O(log |A|)` per `Y`!).
  --    Otherwise, materialize active rules `allow(X, Y) :- user(X), item(Y), not locked(Y)` for all `X`!
  for iy in [iLo:iHi] do
    let y := A[iy]!.2[0]!
    let (lockOpt, sl) := bsearchFactCounted A (2, [y])
    steps := steps + sl
    let guarded := match lockOpt with
      | some li => status[li]! == .trueVal && ranks[li]! < g
      | none => false
    if !guarded then
      for ix in [uLo:uHi] do
        let x := A[ix]!.2[0]!
        let (hOpt, sh) := bsearchFactCounted A (3, [x, y])
        steps := steps + sh
        match hOpt with
        | none => return (false, steps)
        | some hi =>
          let negs := match lockOpt with | some li => [li] | none => []
          rules := ⟨hi, [ix, iy], negs⟩ :: rules
  -- 4. Verify `CutClosed` (no false atoms below cut `g`) and `t_rank_cut` (true atoms with omitted neg >= g)
  for i in [:A.size] do
    if status[i]! == .falseVal && ranks[i]! < g then
      return (false, steps)
    if A[i]!.1 == 3 && status[i]! == .trueVal && ranks[i]! < g then
      return (false, steps)
  -- 5. Run proved `checkSingleCounted` on the guarded active program!
  let (ok, sChk) := checkSingleCounted ⟨A.size, rules⟩ status ranks
  return (ok, steps + sChk)

/-- Build the full quadratic positive envelope `N² + 3N - 1` for `accessSchema` (sorted in `lexOrd`). -/
def fullAccessTable (N : Nat) : Array Fact × Array WfsVal × Array Nat := Id.run do
  let db := accessDb N
  let nDb := db.length
  let total := nDb + N * N
  let mut table : Array Fact := Array.emptyWithCapacity total
  let mut status : Array WfsVal := Array.emptyWithCapacity total
  let mut ranks : Array Nat := Array.emptyWithCapacity total
  for f in db do
    table := table.push f
    status := status.push .trueVal
    ranks := ranks.push 0
  for x in [:N] do
    for y in [:N] do
      table := table.push (3, [x, y])
      if y == 0 then
        status := status.push .trueVal
        ranks := ranks.push 1
      else
        status := status.push .falseVal
        ranks := ranks.push 1
  return (table, status, ranks)

@[noinline] def loglinearCheckOnce (P : Schema) (db : List Fact) (A : Array Fact)
    (s : Array WfsVal) (r : Array Nat) (_ : Unit) : Bool :=
  (checkTableLoglinearCounted P db A s r).ok

@[noinline] def nonGroundSolveOnce (P : Schema) (db : List Fact) (v : Values) (_ : Unit) : Bool :=
  (solveNonGroundAndCertify P db).any (fun a => a.vals == v)

@[noinline] def guardedCheckOnce (db : List Fact) (A : Array Fact)
    (s : Array WfsVal) (r : Array Nat) (_ : Unit) : Bool :=
  (checkGuardedAccessLoglinear db A s r 1).1

def benchPillar4 (sizes : List Nat) (samples targetNs : Nat) : IO Unit := do
  -- 4A: Deterministic Loglinear Multi-Way Sorted Join (`win` & 3-var `policy`)
  for fam in ["win", "policy"] do
    let P := if fam == "win" then winSchema else policySchema
    for N in sizes do
      let db := if fam == "win" then winMoves N else policyFacts N
      let some ans := solveNonGroundAndCertify P db | throw (IO.userError s!"P4 {fam} solve failed")
      let .packed ks := ans.ranks | throw (IO.userError s!"P4 {fam} unexpected rank rep")
      let status : Array WfsVal := ans.vals.map decodeWfsVal
      let ranks : Array Nat := ks.map UInt32.toNat
      let stats := checkTableLoglinearCounted P db ans.table status ranks
      unless stats.ok do
        throw (IO.userError s!"P4 {fam} loglinear check failed at N={N}")
      -- Planted mutation check
      let wrongS := status.set! 0 .falseVal
      if (checkTableLoglinearCounted P db ans.table wrongS ranks).ok then
        throw (IO.userError s!"P4 {fam} mutation accepted at N={N}")
      emitSize "P4" s!"loglinear_{fam}" N "table_rows(|A|)" ans.table.size
        "checked_steps" s!"{stats.steps}" s!"{stats.steps / max 1 ans.table.size}_steps/row"
        s!"cands={stats.joinCandidates},rules={stats.activeRules},lits={stats.activeLits}"
      runMethods "P4" s!"loglinear_{fam}" N ans.table.size stats.activeRules stats.steps
        #[("solve_nonground", nonGroundSolveOnce P db ans.vals),
          ("check_loglinear", loglinearCheckOnce P db ans.table status ranks)]
        samples targetNs
  -- 4B: Sparse Guarded-Complement (`4N - 1` rows) vs Quadratic Positive Envelope (`N² + 3N - 1` rows)
  for N in sizes do
    let db := accessDb N
    let spA := sparseAccessTable N
    let nDb := db.length
    let spStatus : Array WfsVal := Array.replicate spA.size .trueVal
    let spRanks : Array Nat := Array.ofFn fun i : Fin spA.size => if i.val < nDb then 0 else 1
    let (okSp, stepsSp) := checkGuardedAccessLoglinear db spA spStatus spRanks 1
    unless okSp do
      throw (IO.userError s!"P4 sparse guarded check failed at N={N}")
    -- Planted mutation: flipping a locked guard to false must reject!
    let badStatus := spStatus.set! (2 * N) .falseVal
    if (checkGuardedAccessLoglinear db spA badStatus spRanks 1).1 then
      throw (IO.userError s!"P4 sparse guarded mutation accepted at N={N}")
    let fullRows := N * N + 3 * N - 1
    emitSize "P4" "sparse_guarded_access" N "sparse_rows(4N-1)" spA.size
      "full_pos_env_rows(N^2+3N-1)" s!"{fullRows}" s!"{fullRows / max 1 spA.size}x"
      s!"sparse_steps={stepsSp},db={nDb}"
    if N <= 256 then
      let (fullA, fullS, fullR) := fullAccessTable N
      let fullStats := checkTableLoglinearCounted accessSchema db fullA fullS fullR
      unless fullStats.ok do
        throw (IO.userError s!"P4 full envelope check failed at N={N}")
      runMethods "P4" "sparse_guarded_access" N spA.size fullRows stepsSp
        #[("check_sparse_guarded", guardedCheckOnce db spA spStatus spRanks),
          ("check_full_envelope", loglinearCheckOnce accessSchema db fullA fullS fullR)]
        samples targetNs
    else
      -- At N=512, 1024 the full positive envelope has 263,679 / 1,051,647 rows!
      -- Time sparse guarded directly; also measure full envelope at N=512 (single sample check if quick=false)
      runMethods "P4" "sparse_guarded_access" N spA.size fullRows stepsSp
        #[("check_sparse_guarded", guardedCheckOnce db spA spStatus spRanks)]
        samples targetNs

end FixCertBench

open FixCertBench

def main (args : List String) : IO Unit := do
  let quick := args.contains "--quick"
  let mut samples : Nat := if quick then 3 else 9
  let mut targetNs : Nat := if quick then 1_000_000 else 8_000_000
  let mut i := 0
  while i < args.length do
    if args[i]! == "--samples" && i + 1 < args.length then
      samples := args[i + 1]!.toNat!
      i := i + 2
    else if args[i]! == "--target-ns" && i + 1 < args.length then
      targetNs := args[i + 1]!.toNat!
      i := i + 2
    else
      i := i + 1
  let p1Sizes := if quick then [64, 256] else [64, 256, 1024, 4096]
  let p2Sizes := if quick then [64, 256] else [64, 256, 1024, 2048, 4096]
  let p3Ks    := if quick then [2, 8]    else [2, 4, 8, 16, 32, 64]
  let p3Decomp := if quick then [64, 256] else [64, 256, 1024, 2048]
  let p4Sizes := if quick then [64, 128] else [64, 128, 256, 512, 1024]
  IO.println s!"INFO\tstarting FixCertBench (quick={quick}, samples={samples}, targetNs={targetNs})"
  benchPillar1A p1Sizes samples targetNs
  benchPillar1B p1Sizes samples targetNs
  benchPillar2  p2Sizes samples targetNs
  benchPillar3  p3Ks p3Decomp samples targetNs
  benchPillar4  p4Sizes samples targetNs
  IO.println "INFO\tall_pillars_verified_and_timed_ok"
