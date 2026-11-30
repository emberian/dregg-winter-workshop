import Dsig.Horn.Linear
import Dsig.Emit.DatalogDescriptor
import Dsig.Ir.IntReflect

/-! # `linear`: a run of a linear Horn program, as one LinMem bus

`compileLinearDescriptor c` compiles a linear program (`Dsig.Horn.Linear.LProgram`) into a
descriptor whose satisfying assignments are runs from a public initial multiset to a public final
multiset, reading persistent facts from a public EDB (`linearDescriptor_sound`).

## Tables

`step` (`2^logSteps` rows, preprocessed index `t`): row `t` is the step at time `t`, or idle.
Committed: the rule selectors `r{i}`, the variables `x{v}`, and per slot the slot flag and fact:
persistent slots `e{k}`, `er{k}`, `ea{k}_{j}`; consumed slots `c{k}`, `cr{k}`, `ca{k}_{j}` and the
consumed token's birth `cq{k}`; produced slots `p{k}`, `pr{k}`, `pa{k}_{j}`.

`init`, `final` (`2^logIo` rows): public `iv`/`fv` (row in use), the fact `irel`, `ia{j}` /
`frel`, `fa{j}`; `final` also commits the birth `q` of the token it takes.

`edb` (`2^logEdb` rows): public `dv` (row in use), `drel`, `da{j}`; committed lookup counts `m{k}`.

`rng` (`2^logRange` rows): preprocessed index `v`, committed counts `n{k}`.

## Checks

* Booleanity of every selector and flag.
* `g{i}_e{k}`, `g{i}_c{k}`, `g{i}_p{k}`: under `r{i} = 1` a slot is in use exactly when rule `i`
  has it. `idle_*`: `(1 - Σ r{i}) · flag = 0`, so a row with no rule selected uses no slot. On a
  row with two or more rules selected, `1 - Σ r{i} ≠ 0` and the idle gates zero every flag, so
  only rules without slots can share a row; they consume and produce nothing, and either one
  describes the row.
* `g{i}_*`: under `r{i} = 1`, every slot in use holds rule `i`'s atom under `x`.
* The LinMem bus `lin` pushes `(irel, ia*, 0)` for every initial fact and `(pr{k}, pa{k}_*, t + 1)`
  for every product, and pops `(cr{k}, ca{k}_*, cq{k})` for every consumed fact and
  `(frel, fa*, q)` for every final fact. Push and pop multisets are equal.
* `born{k}`: on consumed slots, `t + 1 - cq{k} - 1 = t - cq{k}` lies in `[0, 2^logRange)`: a step
  consumes only tokens born no later than itself.
* `pers{k}`: every persistent slot in use is a row of `edb` with `dv = 1`.

`LinearCircuit.wf` is what the soundness theorem needs; the Rust loader's own limits (columns,
bus terms, tuple arity) are checked when a descriptor is emitted (`validateDescriptor` in
`scripts/LinearFixtures.lean`). The tuples carry the fact's relation and all `width` arguments. Column names start with a letter
that tells their kind (`t`, `v` preprocessed; `i`, `f`, `d` public; everything else committed);
`linearDescriptor_sound` relies on that. -/
namespace Dsig.Horn.Linear

open Dsig.Ir
open Dsig.Piop
open Dsig.Datalog.Positive
open Dsig.Emit.Datalog (sumE termWf)

set_option autoImplicit false

structure LinearCircuit where
  prog : LProgram
  vars : Nat
  persSlots : Nat
  consSlots : Nat
  prodSlots : Nat
  logSteps : Nat
  logIo : Nat
  logEdb : Nat
  logRange : Nat
  deriving Repr, DecidableEq

def rCol (i : Nat) : String := s!"r{i}"
def xCol (v : Nat) : String := s!"x{v}"
def eCol (k : Nat) : String := s!"e{k}"
def erCol (k : Nat) : String := s!"er{k}"
def eaCol (k j : Nat) : String := s!"ea{k}_{j}"
def cCol (k : Nat) : String := s!"c{k}"
def crCol (k : Nat) : String := s!"cr{k}"
def caCol (k j : Nat) : String := s!"ca{k}_{j}"
def cqCol (k : Nat) : String := s!"cq{k}"
def pCol (k : Nat) : String := s!"p{k}"
def prCol (k : Nat) : String := s!"pr{k}"
def paCol (k j : Nat) : String := s!"pa{k}_{j}"
def iaCol (j : Nat) : String := s!"ia{j}"
def faCol (j : Nat) : String := s!"fa{j}"
def daCol (j : Nat) : String := s!"da{j}"
def mCol (k : Nat) : String := s!"m{k}"
def nCol (k : Nat) : String := s!"n{k}"

def termExpr : Term → EmitExpr
  | .const c => .const c
  | .var v => .col (xCol v)

/-! ### Well-formedness -/

def atomWf (c : LinearCircuit) (a : Atom) : Bool :=
  decide (a.rel < p61) && decide (a.args.length ≤ c.prog.width) && a.args.all (termWf c.vars)

def LinearCircuit.wf (c : LinearCircuit) : Bool :=
  c.prog.rules.all (fun r =>
    r.pers.all (atomWf c) && r.cons.all (atomWf c) && r.prod.all (atomWf c) &&
      decide (r.pers.length ≤ c.persSlots) && decide (r.cons.length ≤ c.consSlots) &&
      decide (r.prod.length ≤ c.prodSlots)) &&
    decide (1 ≤ c.logSteps ∧ c.logSteps ≤ 24) && decide (1 ≤ c.logIo ∧ c.logIo ≤ 24) &&
    decide (1 ≤ c.logEdb ∧ c.logEdb ≤ 24) && decide (1 ≤ c.logRange ∧ c.logRange ≤ 24) &&
    decide (c.prog.rules.length < p61)

/-! ### The descriptor -/

def cols (f : Nat → String) (n : Nat) : List EmitColumn := (List.range n).map fun j => .committed (f j)
def pcols (f : Nat → String) (n : Nat) : List EmitColumn := (List.range n).map fun j => .pubCol (f j)

def stepTable (c : LinearCircuit) : EmitTable :=
  let w := c.prog.width
  { name := "step"
    logRows := c.logSteps
    columns :=
      [.preprocessedIndex "t"] ++ cols rCol c.prog.rules.length ++ cols xCol c.vars ++
      (List.range c.persSlots).flatMap (fun k => [.committed (eCol k), .committed (erCol k)] ++ cols (eaCol k) w) ++
      (List.range c.consSlots).flatMap (fun k =>
        [.committed (cCol k), .committed (crCol k), .committed (cqCol k)] ++ cols (caCol k) w) ++
      (List.range c.prodSlots).flatMap (fun k => [.committed (pCol k), .committed (prCol k)] ++ cols (paCol k) w) }

def initTable (c : LinearCircuit) : EmitTable :=
  { name := "init", logRows := c.logIo,
    columns := [.pubCol "iv", .pubCol "irel"] ++ pcols iaCol c.prog.width }

def finalTable (c : LinearCircuit) : EmitTable :=
  { name := "final", logRows := c.logIo,
    columns := [.pubCol "fv", .pubCol "frel"] ++ pcols faCol c.prog.width ++ [.committed "q"] }

def edbTable (c : LinearCircuit) : EmitTable :=
  { name := "edb", logRows := c.logEdb,
    columns := [.pubCol "dv", .pubCol "drel"] ++ pcols daCol c.prog.width ++ cols mCol c.persSlots }

def rngTable (c : LinearCircuit) : EmitTable :=
  { name := "rng", logRows := c.logRange, columns := .preprocessedIndex "v" :: cols nCol c.consSlots }

def tup (rel : String) (arg : Nat → String) (w : Nat) (last : List EmitExpr) : List EmitExpr :=
  .col rel :: (List.range w).map (fun j => .col (arg j)) ++ last

/-- `sel · e = 0` on the step table. -/
def guarded (name sel : String) (e : EmitExpr) : EmitPolyGate :=
  { name := name, table := "step", expr := .mul [.col sel, e] }

def atomGates (w i : Nat) (tag : String) (rel : String) (arg : Nat → String) (a : Atom) : List EmitPolyGate :=
  guarded s!"g{i}_{tag}r" (rCol i) (.sub (.col rel) (.const a.rel)) ::
  (List.range w).map fun j => guarded s!"g{i}_{tag}a{j}" (rCol i) (.sub (.col (arg j)) (termExpr (a.termAt j)))

def ruleGates (w i : Nat) (r : LRule) : List EmitPolyGate :=
  (List.finRange r.pers.length).flatMap (fun (k : Fin r.pers.length) => atomGates w i s!"e{k.val}" (erCol k.val) (eaCol k.val) (r.pers.get k)) ++
  (List.finRange r.cons.length).flatMap (fun (k : Fin r.cons.length) => atomGates w i s!"c{k.val}" (crCol k.val) (caCol k.val) (r.cons.get k)) ++
  (List.finRange r.prod.length).flatMap (fun (k : Fin r.prod.length) => atomGates w i s!"p{k.val}" (prCol k.val) (paCol k.val) (r.prod.get k))

def selSum (c : LinearCircuit) : EmitExpr := sumE ((List.range c.prog.rules.length).map fun i => .col (rCol i))

/-- Under `r{i} = 1`, slot flag `flag` is `1` exactly when rule `i` has slot `k`. -/
def shapeGate (i : Nat) (name flag : String) (used : Bool) : EmitPolyGate :=
  guarded name (rCol i) (.sub (.col flag) (.const (if used then 1 else 0)))

/-- On a row with no rule selected, slot flag `flag` is `0`. -/
def idleGate (c : LinearCircuit) (name flag : String) : EmitPolyGate :=
  { name := name, table := "step", expr := .mul [.sub (.const 1) (selSum c), .col flag] }

def boolGates (c : LinearCircuit) : List EmitPolyGate :=
  (List.range c.prog.rules.length).map (fun i => mkBoolGate s!"bool_r{i}" "step" (rCol i)) ++
  (List.range c.persSlots).map (fun k => mkBoolGate s!"bool_e{k}" "step" (eCol k)) ++
  (List.range c.consSlots).map (fun k => mkBoolGate s!"bool_c{k}" "step" (cCol k)) ++
  (List.range c.prodSlots).map (fun k => mkBoolGate s!"bool_p{k}" "step" (pCol k)) ++
  [mkBoolGate "bool_iv" "init" "iv", mkBoolGate "bool_fv" "final" "fv", mkBoolGate "bool_dv" "edb" "dv"]

def flagGates (c : LinearCircuit) : List EmitPolyGate :=
  (List.range c.persSlots).map (fun k => idleGate c s!"idle_e{k}" (eCol k)) ++
  (List.range c.consSlots).map (fun k => idleGate c s!"idle_c{k}" (cCol k)) ++
  (List.range c.prodSlots).map (fun k => idleGate c s!"idle_p{k}" (pCol k)) ++
  (List.finRange c.prog.rules.length).flatMap (fun i =>
    let r := c.prog.rules.get i
    (List.range c.persSlots).map (fun k => shapeGate i s!"g{i.val}_e{k}" (eCol k) (decide (k < r.pers.length))) ++
    (List.range c.consSlots).map (fun k => shapeGate i s!"g{i.val}_c{k}" (cCol k) (decide (k < r.cons.length))) ++
    (List.range c.prodSlots).map (fun k => shapeGate i s!"g{i.val}_p{k}" (pCol k) (decide (k < r.prod.length))))

def initTerm (c : LinearCircuit) : EmitLinMemTerm :=
  { op := "push", table := "init", multiplicity := .col "iv", tuple := tup "irel" iaCol c.prog.width [.const 0] }

def prodTerm (c : LinearCircuit) (k : Nat) : EmitLinMemTerm :=
  { op := "push", table := "step", multiplicity := .col (pCol k),
    tuple := tup (prCol k) (paCol k) c.prog.width [.add [.col "t", .const 1]] }

def consTerm (c : LinearCircuit) (k : Nat) : EmitLinMemTerm :=
  { op := "pop", table := "step", multiplicity := .col (cCol k),
    tuple := tup (crCol k) (caCol k) c.prog.width [.col (cqCol k)] }

def finalTerm (c : LinearCircuit) : EmitLinMemTerm :=
  { op := "pop", table := "final", multiplicity := .col "fv", tuple := tup "frel" faCol c.prog.width [.col "q"] }

def linBus (c : LinearCircuit) : EmitLinMemBus :=
  { name := "lin"
    terms := [initTerm c] ++ (List.range c.prodSlots).map (prodTerm c) ++
      (List.range c.consSlots).map (consTerm c) ++ [finalTerm c] }

def persPull (c : LinearCircuit) (k : Nat) : EmitLogUpPull :=
  { name := s!"pers{k}", source := "step", target := "edb", selector := .col (eCol k), multiplicity := mCol k,
    sourceTuple := .const 1 :: tup (erCol k) (eaCol k) c.prog.width []
    targetTuple := .col "dv" :: tup "drel" daCol c.prog.width [] }

def bornBound (k : Nat) : EmitBeforeBound :=
  { name := s!"born{k}", table := "step", selector := .col (cCol k), lower := .col (cqCol k),
    upper := .add [.col "t", .const 1], rangeTable := "rng", rangeColumn := "v", multiplicity := nCol k }

def compileLinearDescriptor (c : LinearCircuit) : CanonicalDescriptor :=
  { tables := [stepTable c, initTable c, finalTable c, edbTable c, rngTable c]
    polyGates := boolGates c ++ flagGates c ++
      (List.finRange c.prog.rules.length).flatMap (fun i => ruleGates c.prog.width i.val (c.prog.rules.get i))
    logupPulls := (List.range c.persSlots).map (persPull c)
    linmemBuses := [linBus c]
    beforeBounds := (List.range c.consSlots).map bornBound
    keccakCalls := [] }

/-! ### The statement, read from the public columns -/

def factAt (pub : TableAssignment) (tbl rel : String) (arg : Nat → String) (w r : Nat) : Fact :=
  ((pub tbl rel r).val, (List.range w).map fun j => (pub tbl (arg j) r).val)

def usedRows (pub : TableAssignment) (tbl flag : String) (logRows : Nat) : List Nat :=
  (List.range (1 <<< logRows)).filter fun r => (pub tbl flag r).val = 1

def initFacts (c : LinearCircuit) (pub : TableAssignment) : List Fact :=
  (usedRows pub "init" "iv" c.logIo).map (factAt pub "init" "irel" iaCol c.prog.width)

def finalFacts (c : LinearCircuit) (pub : TableAssignment) : List Fact :=
  (usedRows pub "final" "fv" c.logIo).map (factAt pub "final" "frel" faCol c.prog.width)

def edbFacts (c : LinearCircuit) (pub : TableAssignment) : List Fact :=
  (usedRows pub "edb" "dv" c.logEdb).map (factAt pub "edb" "drel" daCol c.prog.width)

/-! ### The run, read from the witness -/

def envOf (w : TableAssignment) (r : Nat) (v : Nat) : Nat := (w "step" (xCol v) r).val

/-- The rule row `r` fires, if any. -/
def activeRule (c : LinearCircuit) (w : TableAssignment) (r : Nat) : Option Nat :=
  (List.range c.prog.rules.length).find? fun i => (w "step" (rCol i) r).val = 1

/-- The extracted run: the rule and the row (whose variables are its environment) of every
active step, in row order. -/
def firings (c : LinearCircuit) (w : TableAssignment) : List (Nat × Nat) :=
  (List.range (1 <<< c.logSteps)).filterMap fun r => (activeRule c w r).map fun i => (i, r)

def firingEvent (c : LinearCircuit) (w : TableAssignment) (f : Nat × Nat) : List Fact × List Fact :=
  (c.prog.rules.getD f.1 ⟨[], [], []⟩).event c.prog.width (envOf w f.2)

/-! ### The manifest

The program and dimensions as text, the analogue of the datalog `.dlprog` manifest: the Rust
builder reads it under its pin, next to the descriptor's pin. -/

def termText : Term → String
  | .var v => s!"v{v}"
  | .const c => s!"c{c}"

def atomText (kind : String) (a : Atom) : String :=
  " ".intercalate (kind :: toString a.rel :: a.args.map termText)

def linearManifest (c : LinearCircuit) : String :=
  let header := [ "linear v1", s!"width {c.prog.width}", s!"vars {c.vars}",
    s!"slots {c.persSlots} {c.consSlots} {c.prodSlots}",
    s!"logs {c.logSteps} {c.logIo} {c.logEdb} {c.logRange}" ]
  let rules := c.prog.rules.flatMap fun r =>
    "rule" :: r.pers.map (atomText "pers") ++ r.cons.map (atomText "cons") ++ r.prod.map (atomText "prod")
  "\n".intercalate (header ++ rules) ++ "\n"

/-- Domain of the linear manifest pin (`TurboSHAKE256`): distinct from the descriptor pin's `0x21`
and the datalog manifest's `0x23`. -/
def linearManifestPinDomain : UInt8 := 0x24

def linearManifestPin (c : LinearCircuit) : String :=
  Dsig.Emit.byteListToHexLower (Dsig.Emit.turboShake256List (linearManifest c).toUTF8.data.toList
    linearManifestPinDomain 32)

end Dsig.Horn.Linear
