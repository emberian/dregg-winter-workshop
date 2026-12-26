import Dsig.Logic.WfsWorked
import Dsig.Certs.RankedReasonsSlabEmit

/-!
The older specifications are propositions. For timings we implement their local
predicates on the same ground programs and arrays as the new checker. Circuit
sizes come separately from the original emitters.
-/

namespace WfsBench
open Dsig.Logic.WfsDualRank Dsig.Logic.WfsSingleRank
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

structure Example where
  program : GroundProgram
  status : Array WfsVal
  rank : Array Nat

def chainRule (a : Nat) : GroundRule :=
  if a == 0 then ⟨0, [], []⟩ else ⟨a, [], [a - 1]⟩

def parity (a : Nat) : WfsVal := if a % 2 == 0 then .trueVal else .falseVal

def chain (n : Nat) : Example :=
  ⟨⟨n, (List.range n).map chainRule⟩, (Array.range n).map parity, Array.range n⟩

def cycle (n : Nat) : Example :=
  ⟨⟨n, (List.range n).map fun a => ⟨a, [(a+1) % n], []⟩⟩,
   Array.replicate n .falseVal, Array.replicate n 0⟩

def mixed (n : Nat) : Example :=
  let k := n / 4
  let rules := (List.range k).flatMap fun i =>
    let j := (i + 1) % k
    [chainRule i, ⟨i, [k + i, 2*k + i], []⟩, ⟨k + i, [k + j], []⟩,
     ⟨k + i, [], [0]⟩, ⟨2*k + i, [], [2*k + j]⟩, ⟨3*k + i, [2*k + i, 0], [k + i]⟩]
  let status := (Array.range n).map fun a =>
    if a < k then parity a else if a < 2*k then .falseVal else .undefVal
  let rank := (Array.range n).map fun a =>
    if a < k then a else if a < 2*k then 1 else if a < 3*k then k+1 else k+2
  ⟨⟨n, rules⟩, status, rank⟩

/-- Reuse the index for all reducts. Each positive occurrence supplies one notification. -/
structure Index where
  rules : Array GroundRule
  dependents : Array (List Nat)

def indexProgram (P : GroundProgram) : Index := Id.run do
  let mut deps := Array.replicate P.numAtoms ([] : List Nat)
  let rules := P.rules.toArray
  for i in [:rules.size] do
    for a in rules[i]!.pos do
      deps := deps.modify a (i :: ·)
  return ⟨rules, deps⟩

/-- Linear Horn closure. A removed rule starts with one extra unmet premise.
Mark a head at enqueue so repeated derivations never re-notify dependents. -/
def horn (idx : Index) (j : Array Bool) : Array Bool := Id.run do
  let mut remaining : Array Nat := Array.emptyWithCapacity idx.rules.size
  let mut seen := Array.replicate j.size false
  let mut queue : Array Nat := #[]
  for r in idx.rules do
    let pending := r.pos.length + (if r.neg.any (fun a => j[a]!) then 1 else 0)
    remaining := remaining.push pending
    if pending == 0 && !seen[r.head]! then
      seen := seen.set! r.head true
      queue := queue.push r.head
  for i in [:j.size] do
    if i >= queue.size then break
    for k in idx.dependents[queue[i]!]! do
      let left := remaining[k]! - 1
      remaining := remaining.set! k left
      if left == 0 then
        let h := idx.rules[k]!.head
        if !seen[h]! then
          seen := seen.set! h true
          queue := queue.push h
  return seen

/-- Count the final equality round too. Fuel exhaustion is an error. -/
def alternate (idx : Index) : Array Bool × Array Bool × Nat := Id.run do
  let n := idx.dependents.size
  let mut low := Array.replicate n false
  for i in [:n+1] do
    let high := horn idx low
    let next := horn idx high
    if low == next then return (low, high, i+1)
    low := next
  return panic! "alternation failed to stabilize"

def matchesStatus (lo hi : Array Bool) (status : Array WfsVal) : Bool := Id.run do
  if lo.size != status.size then return false
  for a in [:lo.size] do
    let v : WfsVal := if lo[a]! then .trueVal else if hi[a]! then .undefVal else .falseVal
    if status.getD a .undefVal != v then return false
  return true

def direct (idx : Index) (status : Array WfsVal) : Bool :=
  let (lo, hi, _) := alternate idx
  matchesStatus lo hi status

/-- Fold the two older rule predicates in the same style as checkSingleProfile.
"possible" means the body holds in the upper reduct, including for true heads. -/
private structure Body where
  inside : Bool
  holds : Bool
  earlier : Bool
  blocked : Bool
  possible : Bool
  founded : Bool
  visits : Nat

private structure Scan where
  ok : Bool
  marksT : Array Bool
  marksS : Array Bool
  visits : Nat

-- The two mark arrays must be unshared by the time each write occurs.
@[noinline] private def updateScan (ok : Bool) (visits h : Nat)
    (t s : Bool) (ts ss : Array Bool) : Scan :=
  ⟨ok, if t then ts.setIfInBounds h true else ts,
    if s then ss.setIfInBounds h true else ss, visits⟩

@[inline] private def step (triple : Bool) (n : Nat) (v : Array WfsVal)
    (stage lower upper : Array Nat) (s : Scan) (r : GroundRule) : Scan :=
  let h := r.head
  let sh := stage.getD h 0
  let uh := upper.getD h 0
  let start : Body := ⟨true, true, true, false, true, true, 0⟩
  let pos := r.pos.foldl (fun b a =>
    let ta := trueSet v a
    let fa := falseSet v a
    let sa := stage.getD a 0
    let earlier := decide (sa < sh) ||
       (triple && sa == sh && decide (lower.getD a 0 < lower.getD h 0))
    ⟨b.inside && decide (a < n), b.holds && ta, b.earlier && ta && earlier,
     b.blocked || (fa && decide (sa ≤ sh)), b.possible && !fa,
     b.founded && !fa && decide (upper.getD a 0 < uh), b.visits+1⟩) start
  let body := r.neg.foldl (fun b a =>
    let ta := trueSet v a
    let fa := falseSet v a
    let sa := stage.getD a 0
    let block := ta && (if triple then decide (sa ≤ sh) else decide (sa < sh))
    ⟨b.inside && decide (a < n), b.holds && fa, b.earlier && fa && decide (sa < sh),
     b.blocked || block, b.possible && !ta, b.founded && !ta, b.visits+1⟩) pos
  let good := decide (h < n) && body.inside && (!body.holds || trueSet v h) &&
    (!falseSet v h || body.blocked) && (triple || !body.possible || !falseSet v h)
  updateScan (s.ok && good) (s.visits+1+body.visits) h body.earlier body.founded s.marksT s.marksS

/-- The two-column version uses (sigma, ellS), the three-column one uses
(stage, rankT, rankU). Borrow witnesses are replaced by their unsigned comparisons. -/
@[inline] private def columns (triple : Bool) (P : GroundProgram) (v : Array WfsVal)
    (stage lower upper : Array Nat) : Bool :=
  let n := P.numAtoms
  if decide (0 < n ∧ n < 2^32) && v.size == n && stage.size == n && upper.size == n &&
      (!triple || lower.size == n) then
    let s := P.rules.foldl (step triple n v stage lower upper)
      ⟨true, Array.replicate n false, Array.replicate n false, 2*n⟩
    (n.fold (fun a _ (acc : Bool × Nat) =>
      (acc.1 && decide (stage.getD a 0 < 2^64) && decide (upper.getD a 0 < 2^64) &&
        (!triple || decide (lower.getD a 0 < 2^64)) &&
        (!trueSet v a || s.marksT.getD a false) &&
        (falseSet v a || s.marksS.getD a false), acc.2 + 1)) (s.ok, s.visits)).1
  else false

def two (e : Example) (upper : Array Nat) : Bool :=
  columns false e.program e.status e.rank #[] upper

def three (e : Example) (lower upper : Array Nat) : Bool :=
  columns true e.program e.status e.rank lower upper

def normalForm (P : GroundProgram) : Dsig.Certs.RankedReasonsZk.NormalProgram :=
  ⟨P.numAtoms, P.rules.map fun r =>
    ⟨UInt32.ofNat r.head, r.pos.map UInt32.ofNat, r.neg.map UInt32.ofNat⟩⟩

def reportSize (tag : String) (c : SlabCircuit) : IO Unit := do
  IO.println s!"size,{tag},{c.numWords},{c.pubIoWords.length},{c.allAndRows.length},{c.allShoutReads.length}"

/-- Keep the callback opaque across the loop so calls cannot be hoisted. -/
@[noinline] def measure (f : Unit → Bool) (reps : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  for _ in [:reps] do
    unless f () do throw (IO.userError "rejected a valid benchmark case")
  return (← IO.monoNanosNow) - start

def bench (family : String) (e : Example) (samples targetNs : Nat) : IO Unit := do
  let P := e.program
  let n := P.numAtoms
  let m := P.rules.length
  let l := literalCount P.rules
  let idx := indexProgram P
  let upper := e.rank.map (· + 1)
  let lower := e.rank.map (· + 2)
  let checks : Example → Array (String × (Unit → Bool)) := fun x =>
    #[("one", fun () => checkSingle x.program x.status x.rank),
      ("two", fun () => two x upper),
      ("three", fun () => three x lower upper),
      ("direct", fun () => direct idx x.status)]
  let changed := if e.status.getD 0 .undefVal == .trueVal then WfsVal.falseVal else .trueVal
  for (name, f) in checks { e with status := e.status.set! 0 changed } do
    if f () then throw (IO.userError s!"{family}/{n}/{name} accepted a wrong answer")
  let rounds := (alternate idx).2.2
  let tag := s!"{family},{n},{m},{l}"
  if n <= 256 then
    reportSize (tag ++ ",one") (emitWfsSingleRankCircuit P)
    reportSize (tag ++ ",two") (emitWfsDualRankCircuit P)
    reportSize (tag ++ ",three") (Dsig.Certs.RankedReasonsSlabEmit.emitWfsSlabCircuit (normalForm P))
  let methods := checks e
  let mut batches := #[]
  for (_, method) in methods do
    let ns ← measure method 1
    batches := batches.push (max 1 (min 5000 (targetNs / max 1 ns)))
  for i in [:samples] do
    for j in [:methods.size] do
      let k := (i+j) % methods.size
      let some (name, method) := methods[k]? | throw (IO.userError "index")
      let reps := batches[k]!
      let elapsed ← measure method reps
      IO.println s!"time,{tag},{rounds},{name},{i+1},{reps},{elapsed}"
  (← IO.getStdout).flush

def subsets : List (List Nat) := [[], [0], [1], [0,1]]

def choose : Nat → List GroundRule → List (List GroundRule)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, r :: rs => ((choose k rs).map (r :: ·)) ++ choose (k+1) rs

/-- All sets of at most four distinct rules out of 2 × 4 × 4. The two body
subsets are independent. For each answer, existentially quantify the two ranks. -/
def census : IO Unit := do
  let rules : List GroundRule := [0,1].flatMap fun a =>
    subsets.flatMap fun pos => subsets.map fun neg => ⟨a, pos, neg⟩
  let vals : List WfsVal := [.trueVal, .falseVal, .undefVal]
  let ranks := [#[0,0], #[0,1], #[1,0], #[1,1]]
  let mut programs := 0
  let mut decisions := 0
  let mut accepts := 0
  for k in [:5] do
    for rs in choose k rules do
      let P : GroundProgram := ⟨2, rs⟩
      let (lo, hi, _) := alternate (indexProgram P)
      programs := programs + 1
      for x in vals do
        for y in vals do
          let status := #[x,y]
          let expected := matchesStatus lo hi status
          let single := ranks.any (checkSingle P status)
          if single != expected then
            throw (IO.userError s!"disagreement on {repr P} with {repr status}")
          decisions := decisions + 1
          if single then accepts := accepts + 1
  if programs != 41449 || decisions != 373041 || accepts != programs then
    throw (IO.userError "unexpected census counts")
  IO.println s!"census,{programs},{decisions},{accepts}"

def workedExample : IO Unit := do
  let P := Worked.program
  IO.println s!"canonical ranks = {canonicalRanks P}"
  IO.println s!"accept, visits = {checkSingleProfile P Worked.answer Worked.ranks}"
  let tag := s!"example,{P.numAtoms},{P.rules.length},{literalCount P.rules}"
  reportSize (tag ++ ",one") (emitWfsSingleRankCircuit P)
  reportSize (tag ++ ",two") (emitWfsDualRankCircuit P)
  reportSize (tag ++ ",three") (Dsig.Certs.RankedReasonsSlabEmit.emitWfsSlabCircuit (normalForm P))

-- Keep the timed conversion separate from validation of its result.
-- A closure over a previously computed result would only time reading its size.
@[noinline] private def convertOnce (s : Array WfsVal) (sigma ell : Array (BitVec 64))
    (_ : Unit) : Bool :=
  (generateFromArrays s sigma ell).size == s.size

/-- Time conversion separately from computing either input mapping. -/
def generation (family : String) (e : Example) : IO Unit := do
  let n := e.program.numAtoms
  let sigma := e.rank.map (BitVec.ofNat 64)
  let ell := e.rank.map (fun x => BitVec.ofNat 64 (x+1))
  let out := generateFromArrays e.status sigma ell
  unless checkSingle e.program e.status out do throw (IO.userError "invalid generated ranks")
  let method := convertOnce e.status sigma ell
  let warm ← measure method 1
  let reps := max 1 (min 5000 (5000000 / max 1 warm))
  for i in [:7] do
    let elapsed ← measure method reps
    IO.println s!"{family},{n},{i+1},{reps},{elapsed}"

end WfsBench

open WfsBench

def main (args : List String) : IO Unit := do
  if args.contains "--example" then return ← workedExample
  if args.contains "--generation" then
    IO.println "family,n,sample,repetitions,elapsed_ns"
    for n in [64,256,1024,4096] do
      generation "chain" (chain n)
      generation "cycle" (cycle n)
      generation "mixed" (mixed n)
    return
  let quick := args.contains "--quick"
  let sizes := if quick then [64] else [64,256,1024,4096]
  let run := fun name ex => bench name ex (if quick then 1 else 7)
    (if quick then 0 else 5000000)
  for n in sizes do
    run "chain" (chain n)
    run "cycle" (cycle n)
    run "mixed" (mixed n)
  if !quick then
    for n in [16384,65536] do run "cycle" (cycle n)
  census
