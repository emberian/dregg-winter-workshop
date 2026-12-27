import Dsig.Logic.WfsWitness
import Dsig.Logic.WfsWorked
import Dsig.Logic.WfsSolver
import Dsig.Logic.WfsSccChain
import Dsig.Certs.RankedReasonsSlabEmit

/-! All timed certificate columns come from the SCC evaluator. The
independent list-based Horn engine is retained as a census oracle only. -/

namespace WfsBench
open Dsig.Logic.WfsDualRank Dsig.Logic.WfsSingleRank
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

def chainRule (a : Nat) : GroundRule :=
  if a == 0 then ⟨0, [], []⟩ else ⟨a, [], [a - 1]⟩


def chain := negChain
def cycle (n : Nat) : GroundProgram :=
  ⟨n, (List.range n).map fun a => ⟨a, [(a+1) % n], []⟩⟩

def mixed (n : Nat) : GroundProgram :=
  let k := n / 4
  let rules := (List.range k).flatMap fun i =>
    let j := (i + 1) % k
    [chainRule i, ⟨i, [k + i, 2*k + i], []⟩, ⟨k + i, [k + j], []⟩,
     ⟨k + i, [], [0]⟩, ⟨2*k + i, [], [2*k + j]⟩, ⟨3*k + i, [2*k + i, 0], [k + i]⟩]
  ⟨n,rules⟩

def families (n : Nat) : Array (String × GroundProgram) :=
  #[("chain",chain n), ("cycle",cycle n), ("singleSccChain",singleSccChain (n-1)), ("mixed",mixed n)]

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


def encode : WfsVal → UInt8
  | .undefVal => 0
  | .trueVal => 1
  | .falseVal => 2

def validated (p : FlatProgram) : IO Solver.Trace := do
  unless p.ready do throw (IO.userError "invalid fixture")
  let t := solveTarjanScc p
  let k := Solver.buckets t
  for levels in #[t.stage,t.derivStep,t.upper,k] do
    unless levels.size == p.n.toNat && levels.all (· < p.n) do
      throw (IO.userError "out-of-range solver level")
  unless checkSingleFlat p t.vals k && checkDualFlat p t.vals t.stage t.upper &&
      checkTripleFlat p t.vals t.stage t.derivStep t.upper do
    throw (IO.userError s!"SCC proposal failed {repr p.toGround} {t.vals} {k} {t.stage} {t.upper}")
  unless solveAndCertify p == some (t.vals,k) do throw (IO.userError "certified result changed")
  return t

@[noinline] def bucketsOnce (t : Solver.Trace) (_ : Unit) : Bool :=
  (Solver.buckets t).size == t.vals.size

@[noinline] def wholeOnce (p : FlatProgram) (v : Values) (_ : Unit) : Bool :=
  (solveWhole p).vals == v

@[noinline] def sccOnce (p : FlatProgram) (v : Values) (_ : Unit) : Bool :=
  (solveTarjanScc p).vals == v

@[noinline] def certifiedOnce (p : FlatProgram) (v : Values) (_ : Unit) : Bool :=
  (solveAndCertify p).any (fun answer => answer.1 == v)

def methodsFor (p : FlatProgram) (t : Solver.Trace) (k : Levels) (v : Values) :
    Array (String × (Unit → Bool)) :=
    #[("one", fun (_ : Unit) => checkSingleFlat p v k),
      ("two", fun _ => checkDualFlat p v t.stage t.upper),
      ("three", fun _ => checkTripleFlat p v t.stage t.derivStep t.upper),
      ("whole", wholeOnce p v),
      ("scc", sccOnce p v),
      ("certify", certifiedOnce p v)]

/-- Setup and the warmup happen before perf enables the counters. -/
def countBatch (family method : String) (n reps : Nat) (ctl ack : System.FilePath) : IO Unit := do
  let some (_,g) := (families n).find? (fun x => x.1 == family) | throw (IO.userError "family")
  let p := FlatProgram.ofGround g
  let t ← validated p
  let methods := (methodsFor p t (Solver.buckets t) t.vals).push ("buckets",bucketsOnce t)
  let some (_,run) := methods.find? (fun x => x.1 == method) | throw (IO.userError "method")
  let _ ← measure run 1
  let writer ← IO.FS.Handle.mk ctl .write
  let reader ← IO.FS.Handle.mk ack .read
  let send := fun cmd => do
    writer.putStrLn cmd
    writer.flush
    -- perf can include a trailing NUL after the newline.
    let first ← reader.read 1
    let a ← if first == ByteArray.mk #[0] then reader.read 1 else pure first
    unless a ++ (← reader.read 3) == "ack\n".toUTF8 do
      throw (IO.userError "perf acknowledgement")
  send "enable"
  let ns ← measure run reps
  send "disable"
  IO.println s!"{ns}"

def bench (family : String) (g : GroundProgram) (samples targetNs : Nat) : IO Unit := do
  let n := g.numAtoms
  let p := FlatProgram.ofGround g
  unless p.toGround == g do throw (IO.userError "CSR roundtrip")
  let t ← validated p
  let k := Solver.buckets t
  let whole := solveWhole p
  unless whole.vals == t.vals && checkSingleFlat p whole.vals (Solver.buckets whole) do
    throw (IO.userError "whole-program proposal failed")
  if family == "singleSccChain" && (t.components != 1 || t.rounds != n/2+1 ||
      whole.rounds != n/2+1 || k != (Array.range n).map Nat.toUInt32) then
    throw (IO.userError "single-component result")
  if family == "chain" && t.components != n then throw (IO.userError "acyclic decomposition")
  let checks := methodsFor p t k
  let wrong := t.vals.set! 0 (if flatT t.vals 0 then 2 else 1)
  for (name, f) in checks wrong do
    if f () then throw (IO.userError s!"{family}/{n}/{name} accepted a wrong answer")
  let tag := s!"{family},{n},{g.rules.length},{literalCount g.rules}"
  if n <= 256 then
    reportSize (tag ++ ",one") (emitWfsSingleRankCircuit g)
    reportSize (tag ++ ",two") (emitWfsDualRankCircuit g)
    reportSize (tag ++ ",three") (Dsig.Certs.RankedReasonsSlabEmit.emitWfsSlabCircuit (normalForm g))
  let methods := (checks t.vals).push ("buckets",bucketsOnce t)
  let mut batches := #[]
  for (_, method) in methods do
    let ns ← measure method 1
    batches := batches.push (max 1 (min 5000 (targetNs / max 1 ns)))
  for i in [:samples] do
    for j in [:methods.size] do
      let ix := (i+j) % methods.size
      let some (name, method) := methods[ix]? | throw (IO.userError "index")
      let reps := batches[ix]!
      let elapsed ← measure method reps
      IO.println s!"time,{tag},{whole.rounds},{t.components},{t.rounds},{name},{i+1},{reps},{elapsed}"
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
  let ranks : List Levels := [#[0,0], #[0,1], #[1,0], #[1,1]]
  let mut programs := 0
  let mut decisions := 0
  let mut accepts := 0
  for k in [:5] do
    for rs in choose k rules do
      let P : GroundProgram := ⟨2, rs⟩
      let (lo, hi, _) := alternate (indexProgram P)
      let p := FlatProgram.ofGround P
      let t ← validated p
      unless p.toGround == P && (solveWhole p).vals == t.vals do
        throw (IO.userError "census roundtrip or whole-program mismatch")
      programs := programs + 1
      for x in vals do
        for y in vals do
          let status := #[x,y]
          let expected := matchesStatus lo hi status
          let v := status.map encode
          let single := ranks.any (checkSingleFlat p v)
          let dual := ranks.any (fun a => ranks.any (checkDualFlat p v a))
          let triple := ranks.any (fun a => ranks.any (fun b => ranks.any (checkTripleFlat p v a b)))
          if single != expected || dual != expected || triple != expected || (t.vals == v) != expected then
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


/-- Write the actual verified assignment and descriptor, with no Rust reconstruction. -/
def exportCase (out : System.FilePath) (name : String) (g : GroundProgram) : IO Unit := do
  let p := FlatProgram.ofGround g
  unless p.toGround == g do throw (IO.userError "CSR export mismatch")
  let t ← validated p
  let assignment := prepareAssignment p t.vals (Solver.buckets t)
  let c := emitWfsSingleRankCircuit p.toGround
  let stem := out / s!"{name}-{g.numAtoms}"
  let pub := (flatPublic p t.vals).foldl pushU64LE ByteArray.empty
  let wit := c.numWords.fold (fun i _ acc => pushU64LE acc (assignment.read i)) ByteArray.empty
  IO.FS.writeBinFile (stem.addExtension "slbc") (encodeSlabCircuitSlbc c)
  IO.FS.writeBinFile (stem.addExtension "pub") pub
  IO.FS.writeBinFile (stem.addExtension "wit") wit
  IO.println s!"exported {stem}, {c.numWords} words"
  (← IO.getStdout).flush

end WfsBench
open WfsBench Dsig.Logic.WfsSingleRank

def main (args : List String) : IO Unit := do
  if let ["--counter", family, method, n, reps, ctl, ack] := args then
    return ← countBatch family method n.toNat! reps.toNat! ctl ack
  if let ["--export", out] := args then
    IO.FS.createDirAll out
    for n in [1024,4096] do
      exportCase out "singleSccChain" (singleSccChain (n-1))
      exportCase out "mixed" (mixed n)
    return
  if args.contains "--example" then return ← workedExample
  let quick := args.contains "--quick"
  for n in (if quick then [64] else [64,256,1024,4096]) do
    for (name,g) in families n do
      bench name g (if quick then 1 else 7) (if quick then 0 else 5000000)
  census
