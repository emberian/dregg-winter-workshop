import Dsig.Emit.DatalogDescriptor
import Dsig.Datalog.Stratified

/-! # `stratified`: a goal fact is in the perfect model of a stratified program

`compileStratDescriptor c` compiles a stratified program with negation over the domain `[0, N)`
(`Dsig.Datalog.Strat`). Its satisfying assignments carry a model of the whole Herbrand base that
is the perfect model of the ground program over the public EDB, and whose goal bit is set
(`Dsig.Emit.Strat.Sound.compileStratDescriptor_sound`).

## Tables

`h` (`2^logH` rows, row `k` is the `k`-th fact of `herbrand`): public EDB bit `e`; committed model
bit `m`, its `rank`, and `need = m · (1 - e)`. Rows past the Herbrand base are `valid = 0`.

`g` (`2^logG` rows, row `r` is the `r`-th ground instance of `instances`, `live = 1`): preprocessed
head key `hk`, positive keys `pk{s}` with slot flags `ps{s}`, negated keys `nk{l}` with flags
`ns{l}`; committed membership bits `mb{s}`, `nb{l}`, the positive premises' ranks `qr{s}`, the
running product `cj{t}`, `fire`, the support flag `sup`, the head's rank `hrank`.

## Checks

* `pos{s}`, `neg{l}`: every used slot's `(key, bit[, rank])` is the `h` row of that key, so `mb`,
  `nb` and `qr` are the model's bits and ranks.
* `fire = live · Π_s (ps_s → mb_s) · Π_l ¬(ns_l ∧ nb_l)` through the chain `cj`.
* `close`: a firing instance has its head in the model (closure).
* `need`: every model fact outside the EDB is the head of an instance with `sup = 1` and
  `hrank = rank`; `sup` implies `fire`, and `lt{s}` puts each positive premise of a supporting
  instance at a strictly smaller, range-checked rank (well-founded support).
* `h_edb`: the EDB lies in the model; `h_edbok`: EDB facts are facts of input relations (no
  clause defines them); `goal`: the public goal key's bit is `1`.

Closure and well-founded support make the model stable (`Dsig.Datalog.SccStratification.Stable`);
for a stratified program that is the perfect model. The descriptor does not depend on the strata:
stratification is the theorem's hypothesis, which the parser checks. -/
namespace Dsig.Emit.Strat

open Dsig.Ir
open Dsig.Piop
open Dsig.Datalog.Positive
open Dsig.Datalog.Strat
open Dsig.Datalog.SccStratification
open Dsig.Emit.Datalog (sumE)

set_option autoImplicit false

structure StratCircuit where
  prog : Dsig.Datalog.Strat.Program
  pslots : Nat
  nslots : Nat
  logH : Nat
  logG : Nat
  logRange : Nat
  deriving Repr, DecidableEq

def StratCircuit.wf (c : StratCircuit) : Bool :=
  c.prog.wf && c.prog.clauses.all (fun cl => decide (cl.pos.length ≤ c.pslots ∧ cl.neg.length ≤ c.nslots)) &&
    decide ((herbrand c.prog).length ≤ 1 <<< c.logH) && decide ((instances c.prog).length ≤ 1 <<< c.logG) &&
    decide (1 ≤ c.logH ∧ c.logH ≤ 24 ∧ 1 ≤ c.logG ∧ c.logG ≤ 24 ∧ 1 ≤ c.logRange ∧ c.logRange ≤ 24)

/-! ### Column names -/

def pkCol (s : Nat) : String := s!"pk{s}"
def psCol (s : Nat) : String := s!"ps{s}"
def mbCol (s : Nat) : String := s!"mb{s}"
def qrCol (s : Nat) : String := s!"qr{s}"
def spCol (s : Nat) : String := s!"sp{s}"
def nkCol (l : Nat) : String := s!"nk{l}"
def nsCol (l : Nat) : String := s!"ns{l}"
def nbCol (l : Nat) : String := s!"nb{l}"
def cjCol (t : Nat) : String := s!"cj{t}"
def hpCol (s : Nat) : String := s!"hp{s}"
def hnCol (l : Nat) : String := s!"hn{l}"
def nlCol (s : Nat) : String := s!"nl{s}"

/-! ### Preprocessed data -/

def keyOf (c : StratCircuit) (f : Fact) : Nat := (herbrand c.prog).idxOf f

def ruleAt (c : StratCircuit) (r : Nat) : Option (Rule Fact) := ((instances c.prog)[r]?).map (instRule c.prog)

def liveVal (c : StratCircuit) (r : Nat) : Nat := if r < (instances c.prog).length then 1 else 0
def hkVal (c : StratCircuit) (r : Nat) : Nat := ((ruleAt c r).map fun ru => keyOf c ru.head).getD 0
def pkVal (c : StratCircuit) (s r : Nat) : Nat := ((ruleAt c r).bind fun ru => ru.pos[s]?.map (keyOf c)).getD 0
def psVal (c : StratCircuit) (s r : Nat) : Nat := ((ruleAt c r).map fun ru => if s < ru.pos.length then 1 else 0).getD 0
def nkVal (c : StratCircuit) (l r : Nat) : Nat := ((ruleAt c r).bind fun ru => ru.neg[l]?.map (keyOf c)).getD 0
def nsVal (c : StratCircuit) (l r : Nat) : Nat := ((ruleAt c r).map fun ru => if l < ru.neg.length then 1 else 0).getD 0
def validVal (c : StratCircuit) (k : Nat) : Nat := if k < (herbrand c.prog).length then 1 else 0
/-- `1` on the facts of input relations (those no clause defines): only they may be EDB facts. -/
def edbOkVal (c : StratCircuit) (k : Nat) : Nat :=
  match (herbrand c.prog)[k]? with
  | some f => if c.prog.isInput f.1 then 1 else 0
  | none => 0

def gRows (c : StratCircuit) : List Nat := List.range (1 <<< c.logG)
def hRows (c : StratCircuit) : List Nat := List.range (1 <<< c.logH)

/-! ### The descriptor -/

def hTable (c : StratCircuit) : EmitTable :=
  { name := "h"
    logRows := c.logH
    columns :=
      [.preprocessedIndex "k", .preprocessedValues "valid" ((hRows c).map (validVal c)),
       .preprocessedValues "edbok" ((hRows c).map (edbOkVal c)), .pubCol "e",
       .committed "m", .committed "rank", .committed "need", .committed "hc", .committed "hg"] ++
      (List.range c.pslots).map (fun s => .committed (hpCol s)) ++
      (List.range c.nslots).map (fun l => .committed (hnCol l)) }

def gTable (c : StratCircuit) : EmitTable :=
  { name := "g"
    logRows := c.logG
    columns :=
      [.preprocessedValues "live" ((gRows c).map (liveVal c)), .preprocessedValues "hk" ((gRows c).map (hkVal c)),
       .committed "fire", .committed "sup", .committed "hrank", .committed "ms"] ++
      (List.range c.pslots).flatMap (fun s =>
        [.preprocessedValues (pkCol s) ((gRows c).map (pkVal c s)),
         .preprocessedValues (psCol s) ((gRows c).map (psVal c s)),
         .committed (mbCol s), .committed (qrCol s), .committed (spCol s)]) ++
      (List.range c.nslots).flatMap (fun l =>
        [.preprocessedValues (nkCol l) ((gRows c).map (nkVal c l)),
         .preprocessedValues (nsCol l) ((gRows c).map (nsVal c l)),
         .committed (nbCol l)]) ++
      (List.range (c.pslots + c.nslots)).map (fun t => .committed (cjCol t)) }

def goalTable : EmitTable :=
  { name := "goal", logRows := 1, columns := [.preprocessedValues "sel" [1, 0], .pubCol "gk"] }

def rngTable (c : StratCircuit) : EmitTable :=
  { name := "rng"
    logRows := c.logRange
    columns := [.preprocessedIndex "v", .committed "nr"] ++ (List.range c.pslots).map (fun s => .committed (nlCol s)) }

def gate (name table : String) (e : EmitExpr) : EmitPolyGate := { name := name, table := table, expr := e }

/-- The literal of chain position `t`: a positive slot reads `ps → mb`, a negated slot `¬(ns ∧ nb)`. -/
def chainLit (c : StratCircuit) (t : Nat) : EmitExpr :=
  if t < c.pslots then .add [.sub (.const 1) (.col (psCol t)), .mul [.col (psCol t), .col (mbCol t)]]
  else .sub (.const 1) (.mul [.col (nsCol (t - c.pslots)), .col (nbCol (t - c.pslots))])

def chainPrev (t : Nat) : EmitExpr := if t = 0 then .col "live" else .col (cjCol (t - 1))

def hGates : List EmitPolyGate :=
  [mkBoolGate "bool_m" "h" "m", mkBoolGate "bool_e" "h" "e", mkBoolGate "bool_need" "h" "need",
   gate "h_valid" "h" (.mul [.sub (.const 1) (.col "valid"), .col "m"]),
   gate "h_edb" "h" (.mul [.col "e", .sub (.const 1) (.col "m")]),
   gate "h_edbok" "h" (.mul [.col "e", .sub (.const 1) (.col "edbok")]),
   gate "h_need" "h" (.sub (.col "need") (.mul [.col "m", .sub (.const 1) (.col "e")]))]

def gGates (c : StratCircuit) : List EmitPolyGate :=
  let L := c.pslots + c.nslots
  [mkBoolGate "bool_fire" "g" "fire", mkBoolGate "bool_sup" "g" "sup",
   gate "g_sup" "g" (.mul [.col "sup", .sub (.const 1) (.col "fire")]),
   gate "g_fire" "g" (.sub (.col "fire") (chainPrev L))] ++
  (List.range c.pslots).flatMap (fun s =>
    [mkBoolGate s!"bool_mb{s}" "g" (mbCol s), mkBoolGate s!"bool_sp{s}" "g" (spCol s),
     gate s!"g_sp{s}" "g" (.sub (.col (spCol s)) (.mul [.col "sup", .col (psCol s)]))]) ++
  (List.range c.nslots).map (fun l => mkBoolGate s!"bool_nb{l}" "g" (nbCol l)) ++
  (List.range L).map (fun t => gate s!"g_c{t}" "g" (.sub (.col (cjCol t)) (.mul [chainPrev t, chainLit c t])))

def pull (name src tgt : String) (sel : EmitExpr) (mult : String) (st tt : List EmitExpr) : EmitLogUpPull :=
  { name := name, source := src, target := tgt, selector := sel, multiplicity := mult,
    sourceTuple := st, targetTuple := tt }

def posPull (s : Nat) : EmitLogUpPull :=
  pull s!"pos{s}" "g" "h" (.col (psCol s)) (hpCol s) [.col (pkCol s), .col (mbCol s), .col (qrCol s)]
    [.col "k", .col "m", .col "rank"]
def negPull (l : Nat) : EmitLogUpPull :=
  pull s!"neg{l}" "g" "h" (.col (nsCol l)) (hnCol l) [.col (nkCol l), .col (nbCol l)] [.col "k", .col "m"]
def closePull : EmitLogUpPull :=
  pull "close" "g" "h" (.col "fire") "hc" [.col "hk", .const 1] [.col "k", .col "m"]
def needPull : EmitLogUpPull :=
  pull "need" "h" "g" (.col "need") "ms" [.col "k", .const 1, .col "rank"] [.col "hk", .col "sup", .col "hrank"]
def goalPull : EmitLogUpPull :=
  pull "goal" "goal" "h" (.col "sel") "hg" [.col "gk", .const 1] [.col "k", .col "m"]

def rankBound : EmitBeforeBound :=
  { name := "rank_range", table := "h", selector := .const 1, lower := .const 0,
    upper := .add [.col "rank", .const 1], rangeTable := "rng", rangeColumn := "v", multiplicity := "nr" }
def ltBound (s : Nat) : EmitBeforeBound :=
  { name := s!"lt{s}", table := "g", selector := .col (spCol s), lower := .col (qrCol s),
    upper := .col "hrank", rangeTable := "rng", rangeColumn := "v", multiplicity := nlCol s }

def compileStratDescriptor (c : StratCircuit) : CanonicalDescriptor :=
  { tables := [hTable c, gTable c, goalTable, rngTable c]
    polyGates := hGates ++ gGates c
    logupPulls := [closePull, needPull, goalPull] ++ (List.range c.pslots).map posPull ++
      (List.range c.nslots).map negPull
    linmemBuses := []
    beforeBounds := rankBound :: (List.range c.pslots).map ltBound
    keccakCalls := [] }

/-! ### The relation's public inputs -/

/-- The facts of the `h` rows with `e = 1`. -/
def edbFacts (c : StratCircuit) (pub : TableAssignment) : List Fact :=
  (List.range (herbrand c.prog).length).filterMap fun k =>
    if (pub "h" "e" k).val = 1 then (herbrand c.prog)[k]? else none

def goalFact (c : StratCircuit) (pub : TableAssignment) : Fact :=
  ((herbrand c.prog)[(pub "goal" "gk" 0).val]?).getD (0, [])

/-! ## Parsing

The `.dl` syntax of `Dsig.Emit.Datalog`, with negated body atoms `!rel(...)` and
`.circuit domain <N>`. Every variable of the head and of each negated atom must occur in a
positive body atom (safety), and `_` may not appear inside a negation. The relations are
stratified by `inferStrata`, which fails on a cycle through negation; `Program.stratOk` is then
checked on the result. -/

def resolveClause (decls : Array Datalog.Decl) (head : Datalog.SAtom) (body : List Datalog.SAtom) :
    Except String Clause := do
  let mut names : List String := []
  let mut pos : List Atom := []
  for a in body.filter (!·.neg) do
    let (ns, atom) ← Datalog.resolveAtom decls names a
    names := ns
    pos := pos ++ [atom]
  let bound := names.length
  let mut neg : List Atom := []
  for a in body.filter (·.neg) do
    if a.args.contains .wild then throw s!"line {a.line}: `_` inside a negation is not supported"
    let (ns, atom) ← Datalog.resolveAtom decls names a
    unless ns.length == bound do
      throw s!"line {a.line}: a negated atom uses a variable no positive atom binds"
    neg := neg ++ [atom]
  if head.args.contains .wild then throw s!"line {head.line}: `_` in a head"
  let (ns, h) ← Datalog.resolveAtom decls names head
  unless ns.length == bound do
    throw s!"line {head.line}: head variable not bound by a positive body atom"
  pure ⟨h, pos, neg, bound⟩

/-- Least strata with positive premises `≤` and negated premises `<` the head; `none` when no
assignment exists (a cycle through negation). -/
def inferStrata (R : Nat) (cs : List Clause) : Option (List Nat) :=
  let get (st : List Nat) (r : Nat) : Nat := st.getD (r - 1) 0
  let round (st : List Nat) : List Nat := cs.foldl (init := st) fun st cl =>
    let need := (cl.pos.map fun a => get st a.rel) ++ (cl.neg.map fun a => get st a.rel + 1)
    st.set (cl.head.rel - 1) (need.foldl max (get st cl.head.rel))
  let rec go : Nat → List Nat → Option (List Nat)
    | 0, _ => none
    | fuel + 1, st => let st' := round st; if st' == st then some st else go fuel st'
  go (R + 2) (List.replicate R 0)

/-- Smallest `n ≥ 1` with `k ≤ 2^n`. -/
def clog2 (k : Nat) : Nat := Id.run do
  let mut n := 1
  while (1 <<< n) < k do n := n + 1
  return n

structure StratSpec where
  circuit : StratCircuit
  relations : List (String × Nat)
  deriving Repr

/-- Resolve, stratify and size a parsed surface over the domain `[0, domain)`. -/
def compileSurface (s : Datalog.Surface) (domain : Nat) : Except String StratSpec := do
  unless 1 ≤ domain do throw "the domain must be nonempty"
  let mut clauses : List Clause := []
  for (h, b) in s.rules do
    clauses := clauses ++ [← resolveClause s.decls h b]
  if clauses.isEmpty then throw "no rules"
  for cl in clauses do
    for a in cl.head :: cl.pos ++ cl.neg do
      for t in a.args do
        if let .const n := t then
          unless n < domain do throw s!"constant {n} is outside the domain [0, {domain})"
  let R := s.decls.size
  let some strata := inferStrata R clauses | throw "the program is not stratified: a cycle goes through negation"
  let prog : Dsig.Datalog.Strat.Program :=
    { width := s.decls.foldl (fun m d => max m d.arity) 0, arity := s.decls.toList.map (·.arity),
      clauses := clauses, domain := domain, stratum := strata }
  unless prog.stratOk do throw "the program is not stratified"
  -- count before enumerating: both sets are exponential in arities and variable counts
  let cap := 1 <<< 24
  let KH0 := prog.arity.foldl (fun n a => n + domain ^ a) 0
  let KG0 := clauses.foldl (fun n cl => n + domain ^ cl.nvars) 0
  unless KH0 ≤ cap ∧ KG0 ≤ cap do
    throw s!"too large: {KH0} facts and {KG0} ground instances (each at most 2^24)"
  let KH := (herbrand prog).length
  let KG := (instances prog).length
  let c : StratCircuit :=
    { prog := prog, pslots := clauses.foldl (fun m cl => max m cl.pos.length) 0,
      nslots := clauses.foldl (fun m cl => max m cl.neg.length) 0,
      logH := clog2 KH, logG := clog2 KG, logRange := clog2 (KH + 2) }
  unless c.logH ≤ 24 ∧ c.logG ≤ 24 ∧ c.logRange ≤ 24 do
    throw s!"too large: {KH} facts and {KG} ground instances (each at most 2^24)"
  unless c.wf do throw "internal: parsed program is not well-formed"
  pure ⟨c, s.decls.toList.map fun d => (d.name, d.arity)⟩

def parseStratified (text : String) : Except String StratSpec := do
  let s ← Datalog.parseSurface text
  compileSurface s (← Datalog.circuitKey s ["domain"] "domain")

/-! ### The program manifest the Rust witness builder reads

```
slprog v1
width <w> domain <N> pslots <p> nslots <q> log_h <n> log_g <n> log_range <n>
rel <id> <name> <arity> <stratum>                       (one per relation)
clause <nvars> <npos> <nneg> <head> <pos atoms> <neg atoms>   (atom = <rel> <nargs> <term>*, term = c<n> | v<n>)
const <name> <value>                                    (policies: named constants)
```

The Rust builder enumerates the Herbrand base and the ground instances in the order of
`herbrand` and `instances` from these fields alone. -/

private def termText : Term → String
  | .const n => s!"c{n}"
  | .var v => s!"v{v}"

private def atomText (a : Atom) : String :=
  " ".intercalate ([toString a.rel, toString a.args.length] ++ a.args.map termText)

def StratSpec.manifest (s : StratSpec) : String :=
  let c := s.circuit
  let P := c.prog
  let rels := s.relations.zipIdx.map fun ((n, a), i) => s!"rel {i + 1} {n} {a} {P.stratum.getD i 0}\n"
  let cls := P.clauses.map fun cl =>
    s!"clause {cl.nvars} {cl.pos.length} {cl.neg.length} " ++
      " ".intercalate ((cl.head :: cl.pos ++ cl.neg).map atomText) ++ "\n"
  s!"slprog v1\nwidth {P.width} domain {P.domain} pslots {c.pslots} nslots {c.nslots} log_h {c.logH} log_g {c.logG} log_range {c.logRange}\n" ++
    String.join rels ++ String.join cls

def StratSpec.manifestPin (s : StratSpec) : String :=
  byteListToHexLower (turboShake256List s.manifest.toUTF8.data.toList Datalog.manifestPinDomain 32)

/-- The manifest with named constants (`const <name> <value>` lines, used by policies). -/
def StratSpec.manifestWith (s : StratSpec) (names : List (String × Nat)) : String :=
  s.manifest ++ String.join (names.map fun (n, v) => s!"const {n} {v}\n")

def pinOf (text : String) : String :=
  byteListToHexLower (turboShake256List text.toUTF8.data.toList Datalog.manifestPinDomain 32)

/-! ## The canonical witness

The perfect model, stratum by stratum: in each round of a stratum every live instance of that
stratum (in row order) whose body holds in the model so far and whose head is new adds its head,
at rank = the round number (rounds count up across strata from `1`; EDB facts have rank `0`).
The first such instance of a fact is its support. `crates/dsig-certs/src/stratified.rs`
reproduces it. -/

structure InstData where
  head : Nat
  pos : List Nat
  neg : List Nat
  stratum : Nat
  deriving Repr, Inhabited

def instData (c : StratCircuit) : Array InstData :=
  ((instances c.prog).map fun ie =>
    let ru := instRule c.prog ie
    ⟨keyOf c ru.head, ru.pos.map (keyOf c), ru.neg.map (keyOf c), relStratum c.prog ru.head.1⟩).toArray

/-- Model bits, ranks and the support row of each fact. -/
def perfectWitness (c : StratCircuit) (edbKeys : List Nat) : Array Bool × Array Nat × Array (Option Nat) := Id.run do
  let KH := (herbrand c.prog).length
  let insts := instData c
  let mut m := Array.replicate KH false
  let mut rank := Array.replicate KH 0
  let mut sup : Array (Option Nat) := Array.replicate KH none
  for k in edbKeys do
    m := m.set! k true
  let mut t := 1
  for s in List.range (maxStratum c.prog + 1) do
    for _ in List.range (KH + 1) do
      let mut fresh : List (Nat × Nat) := []
      for r in List.range insts.size do
        let d := insts[r]!
        if d.stratum == s && !m[d.head]! && !(fresh.any (·.1 == d.head)) &&
            d.pos.all (m[·]!) && d.neg.all (!m[·]!) then
          fresh := fresh ++ [(d.head, r)]
      if fresh.isEmpty then break
      for (k, r) in fresh do
        m := m.set! k true
        rank := rank.set! k t
        sup := sup.set! k (some r)
      t := t + 1
  return (m, rank, sup)

def buildStratWitness (c : StratCircuit) (edb : List Fact) (goal : Fact) : Except String (FinAssign × FinAssign) := do
  unless c.wf && c.prog.stratOk do throw "the circuit is not well formed or its program is not stratified"
  let hb := herbrand c.prog
  let KH := hb.length
  let TH := 1 <<< c.logH
  let TG := 1 <<< c.logG
  let RT := 1 <<< c.logRange
  unless (goal :: edb).all (hb.contains ·) do throw "a fact lies outside the Herbrand base (relation, width or domain)"
  unless edb.all (fun f => c.prog.isInput f.1) do throw "an EDB fact belongs to a relation the program defines"
  let edbKeys := edb.map (keyOf c)
  let (m, rank, sup) := perfectWitness c edbKeys
  let gk := keyOf c goal
  unless m[gk]! do throw "the goal is not in the perfect model"
  let insts := instData c
  let e (k : Nat) : Bool := edbKeys.contains k
  let mb (k : Nat) : Bool := k < KH && m[k]!
  let rk (k : Nat) : Nat := if k < KH then rank[k]! else 0
  let inst (r : Nat) : Option InstData := insts[r]?
  let supRow (r : Nat) : Bool := match inst r with
    | some d => !e d.head && sup[d.head]! == some r
    | none => false
  let lit (r t : Nat) : Bool := match inst r with
    | none => false
    | some d =>
      if t < c.pslots then (match d.pos[t]? with | some k => mb k | none => true)
      else (match d.neg[t - c.pslots]? with | some k => !mb k | none => true)
  let chain (r t : Nat) : Bool := (inst r).isSome && (List.range (t + 1)).all (lit r)
  let L := c.pslots + c.nslots
  let fire (r : Nat) : Bool := (inst r).isSome && (List.range L).all (lit r)
  let b (x : Bool) : Fp61 := Fp61.ofNat (if x then 1 else 0)
  let n (x : Nat) : Fp61 := Fp61.ofNat x
  let hcol (f : Nat → Fp61) : List Fp61 := (List.range TH).map f
  let gcol (f : Nat → Fp61) : List Fp61 := (List.range TG).map f
  -- histograms in one pass over the instances
  let bump (a : Array Nat) (k : Nat) : Array Nat := if k < a.size then a.modify k (· + 1) else a
  let hcA := (List.range TG).foldl (init := Array.replicate TH 0) fun a r =>
    if fire r then match inst r with | some d => bump a d.head | none => a else a
  let hpA : Array (Array Nat) := (List.range c.pslots).toArray.map fun s =>
    (List.range TG).foldl (init := Array.replicate TH 0) fun a r =>
      match (inst r).bind (·.pos[s]?) with | some k => bump a k | none => a
  let hnA : Array (Array Nat) := (List.range c.nslots).toArray.map fun l =>
    (List.range TG).foldl (init := Array.replicate TH 0) fun a r =>
      match (inst r).bind (·.neg[l]?) with | some k => bump a k | none => a
  let nrA := (List.range TH).foldl (init := Array.replicate RT 0) fun a k => bump a (rk k)
  let nlA : Array (Array Nat) := (List.range c.pslots).toArray.map fun s =>
    (List.range TG).foldl (init := Array.replicate RT 0) fun a r =>
      if supRow r then match inst r, (inst r).bind (·.pos[s]?) with
        | some d, some k => if rk k + 1 ≤ rk d.head then bump a (rk d.head - (rk k + 1)) else a
        | _, _ => a
      else a
  let pub : FinAssign := ⟨[("h", "e", hcol fun k => b (e k)), ("goal", "gk", [n gk, n 0])]⟩
  let wit : FinAssign := ⟨
    [("h", "m", hcol fun k => b (mb k)), ("h", "rank", hcol fun k => n (rk k)),
     ("h", "need", hcol fun k => b (mb k && !e k)),
     ("h", "hc", hcol fun k => n hcA[k]!),
     ("h", "hg", hcol fun k => b (k == gk))] ++
    (List.range c.pslots).map (fun s => ("h", hpCol s, hcol fun k => n hpA[s]![k]!)) ++
    (List.range c.nslots).map (fun l => ("h", hnCol l, hcol fun k => n hnA[l]![k]!)) ++
    [("g", "fire", gcol fun r => b (fire r)), ("g", "sup", gcol fun r => b (supRow r)),
     ("g", "hrank", gcol fun r => n (if supRow r then ((inst r).map fun d => rk d.head).getD 0 else 0)),
     ("g", "ms", gcol fun r => b (supRow r))] ++
    (List.range c.pslots).flatMap (fun s =>
      [("g", mbCol s, gcol fun r => b (((inst r).bind (·.pos[s]?)).any mb)),
       ("g", qrCol s, gcol fun r => n ((((inst r).bind (·.pos[s]?)).map rk).getD 0)),
       ("g", spCol s, gcol fun r => b (supRow r && ((inst r).bind (·.pos[s]?)).isSome))]) ++
    (List.range c.nslots).map (fun l => ("g", nbCol l, gcol fun r => b (((inst r).bind (·.neg[l]?)).any mb))) ++
    (List.range L).map (fun t => ("g", cjCol t, gcol fun r => b (chain r t))) ++
    [("rng", "nr", (List.range RT).map fun v => n nrA[v]!)] ++
    (List.range c.pslots).map (fun s => ("rng", nlCol s, (List.range RT).map fun v => n nlA[s]![v]!))⟩
  unless (List.range KH).all (fun k => rk k < RT) do throw "a rank exceeds the range table"
  pure (pub, wit)

/-! ### Fixture: allow unless denied -/

def guardSpecText : String :=
  "// a request is allowed if the user holds a role granting it, unless a deny rule fires\n" ++
  ".decl role(user: number, role: number)\n.decl grants(role: number, action: number)\n" ++
  ".decl blocked(user: number)\n.decl request(user: number, action: number)\n" ++
  ".decl deny(user: number, action: number)\n.decl allow(user: number, action: number)\n" ++
  ".circuit domain 4\n" ++
  "deny(u, a) :- request(u, a), blocked(u).\n" ++
  "allow(u, a) :- request(u, a), role(u, r), grants(r, a), !deny(u, a).\n"

/-- `role(1, 2)`, `grants(2, 3)`, `request(1, 3)`: allowed. -/
def guardEdb : List Fact := [(1, [1, 2]), (2, [2, 3]), (4, [1, 3])]
def guardGoal : Fact := (6, [1, 3])
/-- The same with `blocked(1)`: the deny rule fires. -/
def guardEdbBlocked : List Fact := guardEdb ++ [(3, [1, 0])]

def guardSpec : Except String StratSpec := parseStratified guardSpecText

#guard match guardSpec with
  | .ok s => s.circuit.wf && (validateDescriptor (compileStratDescriptor s.circuit)).isOk
  | .error _ => false

#guard match guardSpec with
  | .ok s => match buildStratWitness s.circuit guardEdb guardGoal with
    | .ok (p, w) => checkSatBool (compileStratDescriptor s.circuit) p.toAssign w.toAssign
    | .error _ => false
  | .error _ => false

-- Blocked: allow(1, 3) is not in the perfect model, and the builder refuses it.
#guard match guardSpec with
  | .ok s => (buildStratWitness s.circuit guardEdbBlocked guardGoal).toOption.isNone
  | .error _ => false

/-! ### Emitted fixture and its witness KAT

`crates/dsig-certs/tests/kat/<name>.kat.txt`: `edb`/`goal` fact lines, then every public and
committed column of `buildStratWitness` (`pub|wit <table> <column> <values>`). -/

def stratFixtures : List (String × String × List Fact × Fact) :=
  [("strat_guard", guardSpecText, guardEdb, guardGoal)]

private def factLine (tag : String) (f : Fact) : String :=
  " ".intercalate (tag :: toString f.1 :: f.2.map toString)

def stratKatLines (c : StratCircuit) (edb : List Fact) (goal : Fact) : Except String (List String) := do
  let (p, w) ← buildStratWitness c edb goal
  let cols (tag : String) (a : FinAssign) := a.entries.map fun (t, cn, vs) =>
    " ".intercalate (tag :: t :: cn :: vs.map fun v => toString v.val)
  pure (edb.map (factLine "edb") ++ [factLine "goal" goal] ++ cols "pub" p ++ cols "wit" w)

end Dsig.Emit.Strat
