import Dsig.Logic.WfsWitness
import Dsig.Logic.WfsWorked
import Dsig.Logic.WfsSolver
import Dsig.Logic.WfsSccChain
import Dsig.Logic.WfsNonGround
import Dsig.Logic.WfsAlternating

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
  unless checkSingleFlat p t.vals k do throw (IO.userError "SCC proposal failed")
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

def methodsFor (p : FlatProgram) (k : Levels) (v : Values) :
    Array (String × (Unit → Bool)) :=
    #[("one", fun (_ : Unit) => checkSingleFlat p v k),
      ("whole", wholeOnce p v),
      ("scc", sccOnce p v),
      ("certify", certifiedOnce p v)]


namespace Apps
open Dsig.Logic.WfsNonGround Dsig.Logic.WfsAlternating
open Dsig.Datalog.Positive (Atom Term Fact)

def win : Schema :=
  ⟨[2,1],[⟨⟨1,[.var 0]⟩,[⟨0,[.var 0,.var 1]⟩],[⟨1,[.var 1]⟩]⟩]⟩

/-- An acyclic spine ending at 0 and a disjoint directed cycle. -/
def moves (n : Nat) : List Fact :=
  (List.range (n-1)).map fun j =>
    let i := j+1
    (0,[i,if i == n/2 then n-1 else i-1])

/-- member(U,G), policy(G,R), conflict(Q,R), active(U,R), blocked(U,R).
There are exactly three distinct variables in each rule. -/
def access : Schema :=
  ⟨[2,2,2,2,2],[
    ⟨⟨3,[.var 0,.var 2]⟩,[⟨0,[.var 0,.var 1]⟩,⟨1,[.var 1,.var 2]⟩],[⟨4,[.var 0,.var 2]⟩]⟩,
    ⟨⟨4,[.var 0,.var 2]⟩,[⟨3,[.var 0,.var 1]⟩,⟨2,[.var 1,.var 2]⟩],[]⟩]⟩

def policies (n : Nat) : List Fact :=
  (List.range n).flatMap fun i => [(0,[i,i]),(1,[i,i]),(2,[i,i-i%2])]

/-- Row 0 has no successor. Rows 1 through n-1 form one SCC with
one exit to 0. Row 1 also points back to the last vertex. -/
def guarded (n : Nat) : CSR :=
  ⟨n,Array.ofFn fun i : Fin (n+1) => if i.val < 2 then 0 else i.val,
    #[n-1] ++ Array.range (n-1)⟩

abbrev Methods := Array (String × (Unit → Bool))
structure Case where
  tag : String
  methods : Methods

@[noinline] def solveOnce (P : Schema) (db : List Fact) (v : Values) (_ : Unit) : Bool :=
  (solveNonGroundAndCertify P db).any fun a => a.vals == v

@[noinline] def checkOnce (P : Schema) (db : List Fact) (a : Answer) (_ : Unit) :=
  checkNonGroundSingle P db a.table a.vals a.ranks

def datalog (family : String) (n : Nat) : IO Case := do
  let (p,db,exponent) := if family == "win" then (win,moves n,2) else (access,policies n,3)
  let some a := solveNonGroundAndCertify p db | throw (IO.userError "unsafe fixture")
  let .packed ks := a.ranks | throw (IO.userError "unexpected reference path")
  let g := activeProgram p db a.table.toList
  let t ← validated (FlatProgram.ofGround g)
  let joins := g.rules.length - db.length
  let expected := if family == "win" then n-1 else 2*n
  unless joins == expected && a.table.size == db.length + expected && a.vals == t.vals &&
      ks == Solver.buckets t && checkOnce p db a () do throw (IO.userError "join result")
  if checkNonGroundSingle p db a.table (a.vals.set! 0 2) a.ranks ||
      checkNonGroundSingle p db a.table a.vals (.packed (ks.set! 0 a.table.size.toUInt32)) ||
      checkNonGroundSingle p db a.table.pop a.vals.pop (.packed ks.pop) then
    throw (IO.userError "non-ground mutation accepted")
  let hb := capacity p n
  let tag := s!"{family},{n},{hb},{n^exponent},{p.clauses.length*n^exponent},{db.length},{a.table.size},{joins},0,{t.components},{t.rounds}"
  return ⟨tag,#[("solve",solveOnce p db a.vals),("buckets",bucketsOnce t),("check",checkOnce p db a)]⟩

@[noinline] def arenaOnce (arg : Bool) (G : CSR) (v : Values) (k : Array Nat) (_ : Unit) :=
  if arg then G.checkArg v k else G.checkGame v k

def arena (family : String) (n : Nat) : IO Case := do
  if n < 2 then throw (IO.userError "guarded arena needs at least two vertices")
  let G := guarded n
  let arg := family == "dung"
  let g := if arg then G.dung else G.game
  let p := FlatProgram.ofGround g
  let t ← validated p
  let k := (Solver.buckets t).map UInt32.toNat
  let run := arenaOnce arg G t.vals k
  let expected : Values := (Array.range n).map fun i =>
    if (i % 2 == 0) == arg then 1 else 2
  let wholeRounds := (if arg then (n+1)/2 else n/2) + 1
  let localRounds := if arg then wholeRounds else wholeRounds+1
  unless run () && t.components == 2 && t.rounds == localRounds &&
      t.vals == expected && arenaOnce arg G expected (Array.range n) () &&
      (solveWhole p).rounds == wholeRounds do throw (IO.userError s!"guarded {family} rounds {t.rounds}")
  if arenaOnce arg G t.vals (k.set! 0 n) () ||
      arenaOnce arg G (t.vals.set! 0 0) k () ||
      arenaOnce arg { G with dst := G.dst.set! 0 n } t.vals k () then
    throw (IO.userError "arena mutation accepted")
  return ⟨s!"{family},{n},0,0,0,0,{n},0,{G.dst.size},{t.components},{t.rounds}",#[("check",run)]⟩

def prepare (family : String) (n : Nat) : IO Case :=
  if family == "win" || family == "access" then datalog family n else arena family n

def runCase (c : Case) : IO Unit := do
  for (name,method) in c.methods do
    let warm ← measure method 1
    let reps := max 1 (min 10000 (10000000 / max 1 warm))
    for i in [:7] do
      let ns ← measure method reps
      IO.println s!"applications,{c.tag},{name},{i+1},{reps},{ns}"
  (← IO.getStdout).flush

/-- Untimed boundary fixtures. Undefined local variables in negative
literals are unsafe. A missing negative relation is false at level 0. -/
def fixtures : IO Unit := do
  let h : Atom := ⟨0,[]⟩
  let b : Atom := ⟨1,[]⟩
  let p : Schema := ⟨[0,0],[⟨h,[],[b]⟩]⟩
  let unsafeRule : Schema := ⟨[0,1],[⟨h,[],[⟨1,[.var 0]⟩]⟩]⟩
  let rep : Schema := ⟨[0,2],[⟨h,[⟨1,[.var 0,.var 0]⟩],[]⟩]⟩
  let ok := fun (P : Schema) (db : List Fact) (A : Array Fact) (v : Values) (k : Levels) =>
    checkNonGroundSingle P db A v (.packed k)
  unless ok ⟨[],[]⟩ [] #[] #[] #[] && ok p [] #[(0,[])] #[1] #[0] &&
      ok p [] #[(0,[]),(1,[])] #[1,2] #[1,0] &&
      !ok p [] #[(0,[]),(1,[])] #[1,2] #[0,0] &&
      !ok p [] #[] #[] #[] && !ok p [] #[(0,[]),(0,[])] #[1,1] #[0,0] &&
      !ok p [] #[(0,[])] #[3] #[0] &&
      (solveNonGroundAndCertify unsafeRule []).isNone &&
      (solveNonGroundAndCertify p [(0,[1])]).isNone &&
      (envelope rep [(1,[2,3])]).length == 1 &&
      (envelope rep [(1,[2,2])]).length == 2 do throw (IO.userError "non-ground boundary")
  let mutualNeg : Schema := ⟨[0,0,0],[⟨h,[],[b]⟩,⟨b,[],[h]⟩]⟩
  let blocked : Schema := ⟨[2,1,1],[⟨⟨2,[.var 0]⟩,[⟨0,[.var 0,.var 1]⟩],[⟨1,[.var 1]⟩]⟩]⟩
  unless ok mutualNeg [] #[(0,[]),(1,[])] #[0,0] #[0,0] &&
      ok blocked [(0,[0,1]),(1,[1])] #[(0,[0,1]),(1,[1]),(2,[0])] #[1,1,2] #[0,0,1] &&
      !ok blocked [(0,[0,1]),(1,[1])] #[(0,[0,1]),(1,[1]),(2,[0])] #[1,1,1] #[0,0,1] do
    throw (IO.userError "body-local blocking or draw")
  -- A many-to-many composition with nonconsecutive variables, reversed
  -- projection, an unmatched row and a unary negative literal.
  let pair : Schema := ⟨[2,2,2,1],[⟨⟨2,[.var 5,.var 13]⟩,
    [⟨0,[.var 13,.var 97]⟩,⟨1,[.var 97,.var 5]⟩],[⟨3,[.var 5]⟩]⟩]⟩
  let data : List Fact := [(0,[4,7]),(0,[6,7]),(1,[7,2]),(1,[7,3]),(1,[8,9])]
  let rows := (data ++ [(2,[2,4]),(2,[2,6]),(2,[3,4]),(2,[3,6]),(3,[3])]).toArray
  let ranks : Levels := #[0,0,0,0,0,1,1,1,1,0]
  let base := data ++ [(3,[3])]
  unless ok pair base rows #[1,1,1,1,1,1,1,2,2,1] ranks &&
      !ok pair base rows #[1,1,1,1,1,1,1,2,1,1] ranks &&
      (activeProgram pair base rows.toList).rules.length == 10 do
    throw (IO.userError "many-to-many join")
  for n in [4,5] do
    for name in ["game","dung"] do discard (arena name n)
  unless CSR.exampleGraph.checkGame #[2,1,0,0] #[0,1,0,0] &&
      CSR.exampleGraph.checkArg #[1,2,0,0] #[0,1,0,0] do throw (IO.userError "arena example")

end Apps

/-- Setup and the warmup happen before perf enables the counters. -/
def countBatch (family method : String) (n reps : Nat) (ctl ack : System.FilePath) : IO Unit := do
  let methods ← if ["win","access","game","dung"].contains family then do
      pure (← Apps.prepare family n).methods
    else do
      let some (_,g) := (families n).find? (fun x => x.1 == family) | throw (IO.userError "family")
      let p := FlatProgram.ofGround g
      let t ← validated p
      pure ((methodsFor p (Solver.buckets t) t.vals).push ("buckets",bucketsOnce t))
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
  let checks := methodsFor p k
  let wrong := t.vals.set! 0 (if flatT t.vals 0 then 2 else 1)
  for (name, f) in checks wrong do
    if f () then throw (IO.userError s!"{family}/{n}/{name} accepted a wrong answer")
  let tag := s!"{family},{n},{g.rules.length},{literalCount g.rules}"
  if n <= 256 then
    reportSize (tag ++ ",one") (emitWfsSingleRankCircuit g)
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
          if single != expected || (t.vals == v) != expected then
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


end WfsBench
open WfsBench Dsig.Logic.WfsSingleRank

def main (args : List String) : IO Unit := do
  if let ["--counter", family, method, n, reps, ctl, ack] := args then
    return ← countBatch family method n.toNat! reps.toNat! ctl ack
  if args.contains "--fixtures" then
    Apps.fixtures
    census
    return
  Apps.fixtures
  if args.contains "--example" then return ← workedExample
  let quick := args.contains "--quick"
  for n in (if quick then [64] else [64,256,1024,4096]) do
    for (name,g) in families n do
      bench name g (if quick then 1 else 7) (if quick then 0 else 5000000)
  if !quick then
    for n in [64,128,256,512] do
      for family in ["win","access"] do Apps.runCase (← Apps.prepare family n)
    for n in [1024,4096] do
      for family in ["game","dung"] do Apps.runCase (← Apps.prepare family n)
  census
