import Dsig.Piop.Core
import Dsig.Emit.Dcbor
import Dsig.Emit.Pass

/-! # `Dsig.Ir.UnifiedSatAndDcbor` — Single Wire-Connected `CanonicalDescriptor` `Sat` + `Dcbor` Spine

Eliminates disconnected IR and codec twins by anchoring **every** specification, compiler pass,
validator, and `.dsig.cbor` wire pin onto **one** `CanonicalDescriptor`:
1. Exact Version-1 `CanonicalDescriptor` AST and `validateDescriptor` schema/degree/booleanity gate
   validator (`falsifier_missing_booleanity_gate_rejected`).
2. Declarative `Sat (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d) : Prop`
   paired with total decidable checker `checkSatBool` (`checkSatBool_iff_sat`), finite-assignment
   canonicalization (`FinAssign`), and unified `Pass` target language `descriptorSatLang`.
3. Canonical `Dcbor.Cbor` bijection (`encodeDescriptor` / `decodeDescriptor`) composed directly with
   `Dcbor.decode_encode` and `Dcbor.encode_decode` (`decodeDescriptorBytes_encodeDescriptorBytes`
   and `encodeDescriptorBytes_decodeDescriptorBytes`).
4. `SparseMvIntPoly` (`List (List Nat × Int)` multivariate polynomial reflection) lifting
   polymorphically to any `LawfulCommRing` — including `Fp61` and quintic `Ext5` (`Fp61[X]/(X^5 - X - 5)`).
-/
namespace Dsig.Ir

open Dsig.Piop
open Dsig.Emit

set_option autoImplicit false

/-! ## 1. `CanonicalDescriptor` AST & Schema / Degree / Unit-Numerator Booleanity Validator -/

inductive EmitColumn where
  | committed (name : String)
  | pubCol (name : String)
  | preprocessedIndex (name : String)
  | preprocessedValues (name : String) (values : List Nat)
  deriving DecidableEq, Repr

def EmitColumn.name : EmitColumn → String
  | .committed n | .pubCol n | .preprocessedIndex n | .preprocessedValues n _ => n

structure EmitTable where
  name : String
  logRows : Nat
  columns : List EmitColumn
  deriving DecidableEq, Repr

inductive EmitExpr where
  | col (name : String)
  | const (val : Nat)
  | add (xs : List EmitExpr)
  | mul (xs : List EmitExpr)
  | sub (a b : EmitExpr)
  | neg (a : EmitExpr)
  | pow (a : EmitExpr) (k : Nat)
  deriving Repr

mutual
def decEqEmitExpr : (a b : EmitExpr) → Decidable (a = b)
  | .col x, .col y =>
    match decEq x y with
    | isTrue h => isTrue (congrArg EmitExpr.col h)
    | isFalse h => isFalse (fun heq => EmitExpr.noConfusion heq h)
  | .const x, .const y =>
    match decEq x y with
    | isTrue h => isTrue (congrArg EmitExpr.const h)
    | isFalse h => isFalse (fun heq => EmitExpr.noConfusion heq h)
  | .add xs, .add ys =>
    match decEqEmitExprList xs ys with
    | isTrue h => isTrue (congrArg EmitExpr.add h)
    | isFalse h => isFalse (fun heq => EmitExpr.noConfusion heq h)
  | .mul xs, .mul ys =>
    match decEqEmitExprList xs ys with
    | isTrue h => isTrue (congrArg EmitExpr.mul h)
    | isFalse h => isFalse (fun heq => EmitExpr.noConfusion heq h)
  | .sub a₁ b₁, .sub a₂ b₂ =>
    match decEqEmitExpr a₁ a₂, decEqEmitExpr b₁ b₂ with
    | isTrue ha, isTrue hb => isTrue (ha ▸ hb ▸ rfl)
    | isFalse ha, _ => isFalse (fun heq => EmitExpr.noConfusion heq fun h1 _ => ha h1)
    | _, isFalse hb => isFalse (fun heq => EmitExpr.noConfusion heq fun _ h2 => hb h2)
  | .neg a, .neg b =>
    match decEqEmitExpr a b with
    | isTrue h => isTrue (congrArg EmitExpr.neg h)
    | isFalse h => isFalse (fun heq => EmitExpr.noConfusion heq h)
  | .pow a₁ k₁, .pow a₂ k₂ =>
    match decEqEmitExpr a₁ a₂, decEq k₁ k₂ with
    | isTrue ha, isTrue hk => isTrue (ha ▸ hk ▸ rfl)
    | isFalse ha, _ => isFalse (fun heq => EmitExpr.noConfusion heq fun h1 _ => ha h1)
    | _, isFalse hk => isFalse (fun heq => EmitExpr.noConfusion heq fun _ h2 => hk h2)
  | .col _, .const _ | .col _, .add _ | .col _, .mul _ | .col _, .sub _ _ | .col _, .neg _ | .col _, .pow _ _
  | .const _, .col _ | .const _, .add _ | .const _, .mul _ | .const _, .sub _ _ | .const _, .neg _ | .const _, .pow _ _
  | .add _, .col _ | .add _, .const _ | .add _, .mul _ | .add _, .sub _ _ | .add _, .neg _ | .add _, .pow _ _
  | .mul _, .col _ | .mul _, .const _ | .mul _, .add _ | .mul _, .sub _ _ | .mul _, .neg _ | .mul _, .pow _ _
  | .sub _ _, .col _ | .sub _ _, .const _ | .sub _ _, .add _ | .sub _ _, .mul _ | .sub _ _, .neg _ | .sub _ _, .pow _ _
  | .neg _, .col _ | .neg _, .const _ | .neg _, .add _ | .neg _, .mul _ | .neg _, .sub _ _ | .neg _, .pow _ _
  | .pow _ _, .col _ | .pow _ _, .const _ | .pow _ _, .add _ | .pow _ _, .mul _ | .pow _ _, .sub _ _ | .pow _ _, .neg _ =>
    isFalse (fun h => EmitExpr.noConfusion h)

def decEqEmitExprList : (xs ys : List EmitExpr) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun h => nomatch h)
  | _ :: _, [] => isFalse (fun h => nomatch h)
  | x :: xs, y :: ys =>
    match decEqEmitExpr x y, decEqEmitExprList xs ys with
    | isTrue hx, isTrue hxs => isTrue (hx ▸ hxs ▸ rfl)
    | isFalse hx, _ => isFalse (fun h => hx (List.cons.inj h).1)
    | _, isFalse hxs => isFalse (fun h => hxs (List.cons.inj h).2)
end

instance : DecidableEq EmitExpr := decEqEmitExpr

structure EmitPolyGate where
  name : String
  table : String
  expr : EmitExpr
  deriving DecidableEq, Repr

/-- A source term of a LogUp pull: the rows of `table` whose `selector` is `1` look `tuple` up. -/
structure EmitPullSource where
  table : String
  selector : EmitExpr
  tuple : List EmitExpr
  deriving DecidableEq, Repr

/-- A LogUp pull. Its source terms are `(source, selector, sourceTuple)` followed by
`extraSources`, possibly over other tables; all of them are balanced against the one
`multiplicity` column of `target` (`logupPullSat`). With `extraSources = []` it is a one-source
pull; with more, one multiplicity column serves every source (a shared-multiplicity pull). -/
structure EmitLogUpPull where
  name : String
  source : String
  target : String
  selector : EmitExpr
  multiplicity : String
  sourceTuple : List EmitExpr
  targetTuple : List EmitExpr
  extraSources : List EmitPullSource := []
  deriving DecidableEq, Repr

/-- Every source term of a pull, the first one first. -/
def EmitLogUpPull.sources (p : EmitLogUpPull) : List EmitPullSource :=
  ⟨p.source, p.selector, p.sourceTuple⟩ :: p.extraSources

/-- The most source terms one pull may have: with at most `2^24` rows per table, the source rows
of a pull number at most `2^36 < p61`, so a tuple's source count never wraps. -/
def maxPullSources : Nat := 4096

structure EmitLinMemTerm where
  op : String
  table : String
  multiplicity : EmitExpr
  tuple : List EmitExpr
  deriving DecidableEq, Repr

structure EmitLinMemBus where
  name : String
  terms : List EmitLinMemTerm
  deriving DecidableEq, Repr

structure EmitBeforeBound where
  name : String
  table : String
  selector : EmitExpr
  lower : EmitExpr
  upper : EmitExpr
  rangeTable : String
  rangeColumn : String
  multiplicity : String
  deriving DecidableEq, Repr

structure EmitKeccakCall where
  name : String
  variant : String
  input : String × String
  midpoint : Option (String × String)
  output : String × String
  deriving DecidableEq, Repr

/-- The polynomial `Σ_rows weight(row) · value(row) · X^exponent(row)` over the rows of `table`.
    `weight` and `exponent` name preprocessed columns of `table`; `value` is affine. -/
structure EmitEvalPoly where
  table : String
  weight : String
  exponent : String
  value : EmitExpr
  deriving DecidableEq, Repr

/-- The polynomial `coeff · X^shift · F(X) · V(X)`, with `V` read from `poly` and `F` from `factor`
    (public and preprocessed columns only; `none` is the constant `1`). -/
structure EmitEvalTerm where
  coeff : Nat
  shift : Nat
  factor : Option EmitEvalPoly
  poly : EmitEvalPoly
  deriving DecidableEq, Repr

/-- The identity `Σ_terms coeff · X^shift · F(X) · V(X) = 0` in `Fp61[X]`. The relation is the
    polynomial identity (`Dsig.Ir.evalCheckSat`); a verifier checks it at one random point, which
    costs a Schwartz–Zippel error of the identity's degree over the challenge field. -/
structure EmitEvalCheck where
  name : String
  terms : List EmitEvalTerm
  deriving DecidableEq, Repr

/-- The second phase of a descriptor: the committed and public columns (`(table, column)` names)
    whose values are fixed only after the challenge named `challenge`, which the verifier draws
    once every other column is bound. In the semantics a second-phase column is a function of the
    challenge (`Dsig.Ir.SatAt`); the soundness statement is `Dsig.Piop.Verifier.piop_sound_phase2`. -/
structure SecondPhase where
  challenge : String
  columns : List (String × String)
  deriving DecidableEq, Repr

structure CanonicalDescriptor where
  tables : List EmitTable
  polyGates : List EmitPolyGate
  logupPulls : List EmitLogUpPull
  linmemBuses : List EmitLinMemBus
  beforeBounds : List EmitBeforeBound
  keccakCalls : List EmitKeccakCall
  /-- Polynomial identities checked at a verifier challenge. They are not part of `Sat` (as
      `keccakCalls` are not): `Dsig.Ir.SatEval` is `Sat` together with them, and
      `validateEvalChecks` validates them. -/
  evalChecks : List EmitEvalCheck := []
  /-- The columns bound after a challenge. Not part of `Sat`, which reads every column alike;
      `validateSecondPhase` validates it. -/
  secondPhase : Option SecondPhase := none
  deriving DecidableEq, Repr

/-- Canonical booleanity gate `c * (1 - c)` recognized by `booleanityGateTarget`. -/
def mkBoolGate (gateName tableName colName : String) : EmitPolyGate :=
  { name := gateName
    table := tableName
    expr := .mul [.col colName, .sub (.const 1) (.col colName)] }

def strBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

def validIdent (s : String) : Bool :=
  let bs := strBytes s
  !bs.isEmpty && decide (bs.length ≤ 64) &&
  bs.all fun c =>
    (decide (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x7A)) ||
    (decide (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39)) ||
    c == 0x5F

def allUniqueStrings : List String → Bool
  | [] => true
  | s :: rest => !rest.contains s && allUniqueStrings rest

def findTable (d : CanonicalDescriptor) (name : String) : Option EmitTable :=
  d.tables.find? (fun t => t.name == name)

def findColumn (t : EmitTable) (name : String) : Option EmitColumn :=
  t.columns.find? (fun c => c.name == name)

mutual
def exprValidOn (t : EmitTable) : EmitExpr → Bool
  | .col c => (findColumn t c).isSome
  | .const v => decide (v < p61)
  | .add xs | .mul xs => decide (2 ≤ xs.length) && exprListValidOn t xs
  | .sub a b => exprValidOn t a && exprValidOn t b
  | .neg a => exprValidOn t a
  | .pow a k => decide (2 ≤ k ∧ k ≤ 16) && exprValidOn t a

def exprListValidOn (t : EmitTable) : List EmitExpr → Bool
  | [] => true
  | e :: es => exprValidOn t e && exprListValidOn t es
end

mutual
def exprDegree : EmitExpr → Nat
  | .col _ => 1
  | .const _ => 0
  | .add xs => exprMaxDegree xs
  | .mul xs => exprSumDegree xs
  | .sub a b => max (exprDegree a) (exprDegree b)
  | .neg a => exprDegree a
  | .pow a k => exprDegree a * k

def exprMaxDegree : List EmitExpr → Nat
  | [] => 0
  | e :: es => max (exprDegree e) (exprMaxDegree es)

def exprSumDegree : List EmitExpr → Nat
  | [] => 0
  | e :: es => exprDegree e + exprSumDegree es
end

def booleanityGateTarget : EmitExpr → Option String
  | .mul [a, b] =>
    let matchPair (colNode subNode : EmitExpr) : Option String :=
      match colNode, subNode with
      | .col c, .sub (.col d) (.const 1) => if c == d then some c else none
      | .col c, .sub (.const 1) (.col d) => if c == d then some c else none
      | _, _ => none
    match matchPair a b with
    | some c => some c
    | none => matchPair b a
  | _ => none

def isBooleanColumn (d : CanonicalDescriptor) (t : EmitTable) (colName : String) : Bool :=
  match findColumn t colName with
  | none => false
  | some (.preprocessedValues _ vs) => vs.all (fun x => decide (x ≤ 1))
  | some (.preprocessedIndex _) => false
  | some (.committed _) | some (.pubCol _) =>
    d.polyGates.any (fun g => g.table == t.name && booleanityGateTarget g.expr == some colName)

def isUnitNumerator (d : CanonicalDescriptor) (t : EmitTable) : EmitExpr → Bool
  | .const 0 | .const 1 => true
  | .col c => isBooleanColumn d t c
  | .sub (.const 1) (.col c) => isBooleanColumn d t c
  | _ => false

def affineValidOn (t : EmitTable) (e : EmitExpr) : Bool :=
  exprValidOn t e && decide (exprDegree e ≤ 1)

/-- The most entries a bus tuple may have. The verifier compresses a tuple with powers of one
challenge `β` over `Ext5`, so the compression's error grows linearly in the arity; at 128 it stays
negligible. -/
def maxTupleArity : Nat := 128

def tupleValidOn (t : EmitTable) (tup : List EmitExpr) : Bool :=
  decide (1 ≤ tup.length ∧ tup.length ≤ maxTupleArity) && tup.all (affineValidOn t)

def validateTable (t : EmitTable) : Except String Unit := do
  unless validIdent t.name do throw s!"invalid table name: {t.name}"
  unless 1 ≤ t.logRows && t.logRows ≤ 24 do throw s!"table {t.name}: log_rows outside 1..=24"
  unless 1 ≤ t.columns.length && t.columns.length ≤ 4096 do throw s!"table {t.name}: invalid column count"
  unless allUniqueStrings (t.columns.map EmitColumn.name) do throw s!"table {t.name}: duplicate column names"
  for col in t.columns do
    unless validIdent col.name do throw s!"table {t.name}: invalid column name {col.name}"
    if let .preprocessedValues _ vs := col then
      unless vs.length == (1 <<< t.logRows) do throw s!"table {t.name}.{col.name}: bad row count"
      unless vs.all (fun x => decide (x < p61)) do throw s!"table {t.name}.{col.name}: value >= p61"

def validateDescriptor (d : CanonicalDescriptor) : Except String Unit := do
  unless 1 ≤ d.tables.length && d.tables.length ≤ 256 do throw "descriptor needs 1..=256 tables"
  for t in d.tables do validateTable t
  unless allUniqueStrings (d.tables.map EmitTable.name) do throw "duplicate table names"
  for g in d.polyGates do
    unless validIdent g.name do throw s!"invalid gate name: {g.name}"
    let some t := findTable d g.table | throw s!"gate {g.name}: unknown table {g.table}"
    unless exprValidOn t g.expr do throw s!"gate {g.name}: invalid expression"
    let deg := exprDegree g.expr
    unless 1 ≤ deg && deg ≤ 8 do throw s!"gate {g.name}: degree outside 1..=8"
  unless allUniqueStrings (d.polyGates.map EmitPolyGate.name) do throw "duplicate poly_gate names"
  for p in d.logupPulls do
    unless validIdent p.name do throw s!"invalid logup name: {p.name}"
    let some src := findTable d p.source | throw s!"logup {p.name}: unknown source"
    let some tgt := findTable d p.target | throw s!"logup {p.name}: unknown target"
    unless affineValidOn src p.selector && isUnitNumerator d src p.selector do
      throw s!"logup {p.name}: selector needs booleanity gate"
    unless (findColumn tgt p.multiplicity).isSome do throw s!"logup {p.name}: unknown multiplicity"
    unless tupleValidOn src p.sourceTuple && tupleValidOn tgt p.targetTuple do
      throw s!"logup {p.name}: invalid affine tuple"
    unless p.sourceTuple.length == p.targetTuple.length do throw s!"logup {p.name}: arity mismatch"
    unless p.extraSources.length < maxPullSources do throw s!"logup {p.name}: too many sources"
    for s in p.extraSources do
      let some st := findTable d s.table | throw s!"logup {p.name}: unknown source {s.table}"
      unless affineValidOn st s.selector && isUnitNumerator d st s.selector do
        throw s!"logup {p.name}: selector needs booleanity gate"
      unless tupleValidOn st s.tuple do throw s!"logup {p.name}: invalid affine tuple"
      unless s.tuple.length == p.targetTuple.length do throw s!"logup {p.name}: arity mismatch"
  for b in d.linmemBuses do
    unless validIdent b.name do throw s!"invalid linmem name: {b.name}"
    let first :: _ := b.terms | throw s!"linmem {b.name}: empty terms"
    unless b.terms.length ≤ 64 do throw s!"linmem {b.name}: > 64 terms"
    let arity := first.tuple.length
    for term in b.terms do
      unless term.op == "push" || term.op == "pop" do throw s!"linmem {b.name}: invalid op"
      let some t := findTable d term.table | throw s!"linmem {b.name}: unknown table"
      unless affineValidOn t term.multiplicity && isUnitNumerator d t term.multiplicity do
        throw s!"linmem {b.name}: multiplicity needs booleanity gate"
      unless tupleValidOn t term.tuple && term.tuple.length == arity do
        throw s!"linmem {b.name}: invalid tuple"
  for b in d.beforeBounds do
    unless validIdent b.name do throw s!"invalid before name: {b.name}"
    let some t := findTable d b.table | throw s!"before {b.name}: unknown table"
    let some rt := findTable d b.rangeTable | throw s!"before {b.name}: unknown range table"
    unless affineValidOn t b.lower && affineValidOn t b.upper do throw s!"before {b.name}: non-affine"
    unless affineValidOn t b.selector && isUnitNumerator d t b.selector do
      throw s!"before {b.name}: selector needs booleanity gate"
    match findColumn rt b.rangeColumn with
    | some (.preprocessedIndex _) => pure ()
    | _ => throw s!"before {b.name}: range column must be preprocessed index"
    unless (findColumn rt b.multiplicity).isSome do throw s!"before {b.name}: unknown multiplicity"
  let allBusNames :=
    d.logupPulls.map EmitLogUpPull.name ++
    d.linmemBuses.map EmitLinMemBus.name ++
    d.beforeBounds.map EmitBeforeBound.name
  unless allUniqueStrings allBusNames do throw "duplicate bus names"
  for k in d.keccakCalls do
    unless validIdent k.name do throw s!"invalid keccak call name: {k.name}"
    unless k.variant == "turboshake12" || k.variant == "keccak24" do throw s!"keccak {k.name}: bad variant"
    if k.variant == "turboshake12" && k.midpoint.isSome then throw s!"keccak {k.name}: bad midpoint"
    let checkBitCol (pair : String × String) (needBool : Bool) : Except String Nat := do
      let some t := findTable d pair.1 | throw s!"keccak {k.name}: unknown table"
      unless 11 ≤ t.logRows do throw s!"keccak {k.name}: log_rows < 11"
      match findColumn t pair.2 with
      | some (.committed _) => pure ()
      | _ => throw s!"keccak {k.name}: bit column must be committed"
      if needBool && !isBooleanColumn d t pair.2 then throw s!"keccak {k.name}: missing bool gate"
      pure t.logRows
    let inLog ← checkBitCol k.input true
    let outLog ← checkBitCol k.output false
    unless inLog == outLog do throw s!"keccak {k.name}: log_rows mismatch"
    if let some m := k.midpoint then
      let midLog ← checkBitCol m true
      unless midLog == inLog do throw s!"keccak {k.name}: midpoint log_rows mismatch"
  unless allUniqueStrings (d.keccakCalls.map EmitKeccakCall.name) do throw "duplicate keccak call names"

mutual
/-- The column names an expression reads. -/
def exprCols : EmitExpr → List String
  | .col c => [c]
  | .const _ => []
  | .add xs | .mul xs => exprListCols xs
  | .sub a b => exprCols a ++ exprCols b
  | .neg a | .pow a _ => exprCols a

def exprListCols : List EmitExpr → List String
  | [] => []
  | e :: es => exprCols e ++ exprListCols es
end

/-- The largest value of a preprocessed column (`none` for any other kind or a missing column). -/
def preprocessedMax (t : EmitTable) (name : String) : Option Nat :=
  match findColumn t name with
  | some (.preprocessedIndex _) => some ((1 <<< t.logRows) - 1)
  | some (.preprocessedValues _ vs) => some (vs.foldr max 0)
  | _ => none

/-- Every column `e` reads is public or preprocessed. -/
def exprPublicOn (t : EmitTable) (e : EmitExpr) : Bool :=
  (exprCols e).all fun c => match findColumn t c with
    | some (.pubCol _) | some (.preprocessedIndex _) | some (.preprocessedValues _ _) => true
    | _ => false

/-- The degree bound of one polynomial of an eval term: the largest exponent its rows carry. -/
def validateEvalPoly (d : CanonicalDescriptor) (ctx : String) (p : EmitEvalPoly) (isFactor : Bool) :
    Except String Nat := do
  let some t := findTable d p.table | throw s!"{ctx}: unknown table {p.table}"
  let some _ := preprocessedMax t p.weight | throw s!"{ctx}: weight must be a preprocessed column"
  let some m := preprocessedMax t p.exponent | throw s!"{ctx}: exponent must be a preprocessed column"
  unless affineValidOn t p.value do throw s!"{ctx}: value must be affine"
  if isFactor && !exprPublicOn t p.value then throw s!"{ctx}: a factor reads only public and preprocessed columns"
  pure m

/-- Largest degree of an eval check `validateEvalChecks` accepts: the Schwartz–Zippel error of one
    check at a random `Ext5` point is at most `evalDegreeMax / |Ext5|`. -/
def evalDegreeMax : Nat := 1 <<< 24

/-- The checks of `evalChecks` (`validateDescriptor` does not look at them). -/
def validateEvalChecks (d : CanonicalDescriptor) : Except String Unit := do
  for e in d.evalChecks do
    unless validIdent e.name do throw s!"invalid eval check name: {e.name}"
    unless 1 ≤ e.terms.length && e.terms.length ≤ 4096 do throw s!"eval {e.name}: 1..=4096 terms"
    for tm in e.terms do
      unless tm.coeff < p61 do throw s!"eval {e.name}: coefficient >= p61"
      let dv ← validateEvalPoly d s!"eval {e.name}" tm.poly false
      let df ← match tm.factor with
        | none => pure 0
        | some f => validateEvalPoly d s!"eval {e.name} factor" f true
      unless tm.shift + df + dv ≤ evalDegreeMax do throw s!"eval {e.name}: degree above 2^24"
  unless allUniqueStrings (d.evalChecks.map EmitEvalCheck.name) do throw "duplicate eval check names"

theorem falsifier_missing_booleanity_gate_rejected :
    let unguarded : CanonicalDescriptor := {
      tables := [
        { name := "src", logRows := 2, columns := [.committed "sel", .committed "x"] },
        { name := "tgt", logRows := 2, columns := [.preprocessedIndex "v", .committed "m"] }
      ]
      polyGates := []
      logupPulls := [{
        name := "bad_pull", source := "src", target := "tgt", selector := .col "sel",
        multiplicity := "m", sourceTuple := [.col "x"], targetTuple := [.col "v"]
      }]
      linmemBuses := [], beforeBounds := [], keccakCalls := []
    }
    let guarded := { unguarded with polyGates := [mkBoolGate "sel_bool" "src" "sel"] }
    (validateDescriptor unguarded).isOk = false ∧
    (validateDescriptor guarded).isOk = true := by
  decide

/-! ## 2. Unified `CanonicalDescriptor` Satisfaction (`Sat` & Decidable `checkSatBool`) -/

abbrev TableAssignment : Type := String → String → Nat → Fp61
abbrev PublicAssign (_d : CanonicalDescriptor) : Type := TableAssignment
abbrev WitnessAssign (_d : CanonicalDescriptor) : Type := TableAssignment

structure FinAssign where
  entries : List (String × String × List Fp61)
  deriving DecidableEq, Repr

def FinAssign.toAssign (fa : FinAssign) : TableAssignment :=
  fun tbl col r =>
    match fa.entries.find? (fun e => e.1 == tbl && e.2.1 == col) with
    | some (_, _, vals) => vals[r]?.getD (Fp61.ofNat 0)
    | none => Fp61.ofNat 0

def extractFinPublic (d : CanonicalDescriptor) (pub : PublicAssign d) : FinAssign :=
  ⟨d.tables.flatMap fun t =>
    t.columns.filterMap fun c =>
      match c with
      | .pubCol n => some (t.name, n, (List.range (1 <<< t.logRows)).map (pub t.name n))
      | _ => none⟩

def extractFinWitness (d : CanonicalDescriptor) (w : WitnessAssign d) : FinAssign :=
  ⟨d.tables.flatMap fun t =>
    t.columns.filterMap fun c =>
      match c with
      | .committed n => some (t.name, n, (List.range (1 <<< t.logRows)).map (w t.name n))
      | _ => none⟩

def evalEmitColAt {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    (t : EmitTable) (r : Nat) (colName : String) : Fp61 :=
  match t.columns.find? (fun c => c.name == colName) with
  | some (.committed n) => w t.name n r
  | some (.pubCol n) => pub t.name n r
  | some (.preprocessedIndex _) => Fp61.ofNat r
  | some (.preprocessedValues _ vs) => Fp61.ofNat (vs[r]?.getD 0)
  | none => Fp61.ofNat 0

mutual
def evalEmitExpr (env : String → Fp61) : EmitExpr → Fp61
  | .col n => env n
  | .const v => Fp61.ofNat v
  | .add xs => evalEmitAdd env xs
  | .mul xs => evalEmitMul env xs
  | .sub a b => CommRingOps.sub (evalEmitExpr env a) (evalEmitExpr env b)
  | .neg a => CommRingOps.neg (evalEmitExpr env a)
  | .pow a k => ringPow (evalEmitExpr env a) k

def evalEmitAdd (env : String → Fp61) : List EmitExpr → Fp61
  | [] => CommRingOps.zero
  | e :: es => CommRingOps.add (evalEmitExpr env e) (evalEmitAdd env es)

def evalEmitMul (env : String → Fp61) : List EmitExpr → Fp61
  | [] => CommRingOps.one
  | e :: es => CommRingOps.mul (evalEmitExpr env e) (evalEmitMul env es)
end

def evalEmitTuple (env : String → Fp61) (tup : List EmitExpr) : List Fp61 :=
  tup.map (evalEmitExpr env)

instance instBEqFp61 : BEq Fp61 where
  beq a b := a.val == b.val

instance instLawfulBEqFp61 : LawfulBEq Fp61 where
  eq_of_beq h := Fp61.ext (Nat.eq_of_beq_eq_true h)
  rfl {a} := Nat.beq_refl a.val

def tupleWeightSum : List (Fp61 × List Fp61) → List Fp61 → Fp61
  | [], _ => Fp61.ofNat 0
  | (wt, t) :: rest, tup =>
    CommRingOps.add (if t == tup then wt else Fp61.ofNat 0) (tupleWeightSum rest tup)

def polyGateSat (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (g : EmitPolyGate) : Bool :=
  match d.tables.find? (fun t => t.name == g.table) with
  | none => false
  | some t =>
    (List.range (1 <<< t.logRows)).all fun r =>
      evalEmitExpr (evalEmitColAt pub w t r) g.expr == Fp61.ofNat 0

/-- The `(selector, tuple)` entries of one source term, one per row of its table; `none` if the
table is unknown. -/
def pullSourceEntries (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (s : EmitPullSource) : Option (List (Fp61 × List Fp61)) :=
  (d.tables.find? (fun t => t.name == s.table)).map fun src =>
    (List.range (1 <<< src.logRows)).map fun r =>
      let env := evalEmitColAt pub w src r
      (evalEmitExpr env s.selector, evalEmitTuple env s.tuple)

/-- `f`'s entries of every source term, concatenated in term order; `none` if any is `none`. -/
def pullSourcesEntriesWith (f : EmitPullSource → Option (List (Fp61 × List Fp61))) :
    List EmitPullSource → Option (List (Fp61 × List Fp61))
  | [] => some []
  | s :: ss =>
    match f s, pullSourcesEntriesWith f ss with
    | some e, some es => some (e ++ es)
    | _, _ => none

/-- The entries of every source term, concatenated in term order; `none` if a table is unknown.
The recursion is over `pullSourceEntries d pub w`, which reads `d` only through `d.tables`, so
two descriptors with the same tables have definitionally equal pull clauses. -/
def pullSourcesEntries (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (ss : List EmitPullSource) : Option (List (Fp61 × List Fp61)) :=
  pullSourcesEntriesWith (pullSourceEntries d pub w) ss

theorem pullSourcesEntries_nil (d : CanonicalDescriptor) (pub : PublicAssign d)
    (w : WitnessAssign d) : pullSourcesEntries d pub w [] = some [] := rfl

theorem pullSourcesEntries_cons (d : CanonicalDescriptor) (pub : PublicAssign d)
    (w : WitnessAssign d) (s : EmitPullSource) (ss : List EmitPullSource) :
    pullSourcesEntries d pub w (s :: ss) =
      match pullSourceEntries d pub w s, pullSourcesEntries d pub w ss with
      | some e, some es => some (e ++ es)
      | _, _ => none := rfl

/-- A LogUp pull holds when every source selector is `0` or `1` on every row of its table, and
for every tuple the selector-weighted count over all source terms and rows equals the
multiplicity-weighted count over the target rows. -/
def logupPullSat (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (p : EmitLogUpPull) : Bool :=
  match pullSourcesEntries d pub w p.sources, d.tables.find? (fun t => t.name == p.target) with
  | some srcEntries, some tgt =>
    let tgtEntries := (List.range (1 <<< tgt.logRows)).map fun j =>
      let env := evalEmitColAt pub w tgt j
      (evalEmitExpr env (.col p.multiplicity), evalEmitTuple env p.targetTuple)
    srcEntries.all (fun (wt, _) => wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) &&
    (srcEntries ++ tgtEntries).all (fun (_, tup) =>
      tupleWeightSum srcEntries tup == tupleWeightSum tgtEntries tup)
  | _, _ => false

def linmemTermCollect (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (term : EmitLinMemTerm) : Option (List (List Fp61)) :=
  match d.tables.find? (fun t => t.name == term.table) with
  | none => none
  | some t =>
    let rows := List.range (1 <<< t.logRows)
    if rows.all (fun r =>
        let wt := evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity
        wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) then
      some ((rows.filter (fun r =>
        evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity == Fp61.ofNat 1)).map
        (fun r => evalEmitTuple (evalEmitColAt pub w t r) term.tuple))
    else none

def collectLinMemOp (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (wantOp : String) : List EmitLinMemTerm → Option (List (List Fp61))
  | [] => some []
  | term :: rest =>
    match linmemTermCollect d pub w term, collectLinMemOp d pub w wantOp rest with
    | some tups, some restTups =>
      if term.op == wantOp then some (tups ++ restTups) else some restTups
    | _, _ => none

def linmemBusSat (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (b : EmitLinMemBus) : Bool :=
  b.terms.all (fun tm => tm.op == "push" || tm.op == "pop") &&
  match collectLinMemOp d pub w "push" b.terms, collectLinMemOp d pub w "pop" b.terms with
  | some pushes, some pops =>
    (pushes ++ pops).all (fun tup => decide (pushes.count tup = pops.count tup))
  | _, _ => false

def beforeBoundSat (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (bb : EmitBeforeBound) : Bool :=
  match d.tables.find? (fun t => t.name == bb.table), d.tables.find? (fun t => t.name == bb.rangeTable) with
  | some src, some rng =>
    let srcEntries := (List.range (1 <<< src.logRows)).map fun r =>
      let env := evalEmitColAt pub w src r
      let lo := evalEmitExpr env bb.lower
      let hi := evalEmitExpr env bb.upper
      (evalEmitExpr env bb.selector, [CommRingOps.sub (CommRingOps.sub hi lo) (Fp61.ofNat 1)])
    let tgtEntries := (List.range (1 <<< rng.logRows)).map fun j =>
      let env := evalEmitColAt pub w rng j
      (evalEmitExpr env (.col bb.multiplicity), [evalEmitExpr env (.col bb.rangeColumn)])
    srcEntries.all (fun (wt, _) => wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) &&
    (srcEntries ++ tgtEntries).all (fun (_, tup) =>
      tupleWeightSum srcEntries tup == tupleWeightSum tgtEntries tup)
  | _, _ => false

/-- Decidable finite-domain checker `checkSatBool` on `CanonicalDescriptor`. -/
def checkSatBool (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d) : Bool :=
  d.polyGates.all (polyGateSat d pub w) &&
  d.logupPulls.all (logupPullSat d pub w) &&
  d.linmemBuses.all (linmemBusSat d pub w) &&
  d.beforeBounds.all (beforeBoundSat d pub w)

/-- Declarative semantic satisfaction `Sat d pub w : Prop` directly on `CanonicalDescriptor`. -/
def Sat (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d) : Prop :=
  (∀ g ∈ d.polyGates, polyGateSat d pub w g = true) ∧
  (∀ p ∈ d.logupPulls, logupPullSat d pub w p = true) ∧
  (∀ b ∈ d.linmemBuses, linmemBusSat d pub w b = true) ∧
  (∀ bb ∈ d.beforeBounds, beforeBoundSat d pub w bb = true)

theorem checkSatBool_iff_sat (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d) :
    checkSatBool d pub w = true ↔ Sat d pub w := by
  simp only [checkSatBool, Sat, Bool.and_eq_true, List.all_eq_true, and_assoc]

instance instDecidableSat (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d) :
    Decidable (Sat d pub w) :=
  decidable_of_iff (checkSatBool d pub w = true) (checkSatBool_iff_sat d pub w)

def descriptorSatLang : Lang where
  Stmt := CanonicalDescriptor × TableAssignment
  Wit := TableAssignment
  Rel := fun (d, pub) w => Sat d pub w

/-! ## 3. Canonical `Dcbor.Cbor` Encoder / Decoder & Wire Bijection for `CanonicalDescriptor` -/

def kText (s : String) : Dcbor.Cbor := .text s.toByteArray.data.toList

def cborTextEq : Dcbor.Cbor → Dcbor.Cbor → Bool
  | .text a, .text b => a == b
  | _, _ => false

theorem cborTextEq_self (bs : List UInt8) : cborTextEq (.text bs) (.text bs) = true :=
  beq_self_eq_true bs

theorem cborTextEq_iff_text {c : Dcbor.Cbor} {bs : List UInt8} :
    cborTextEq c (.text bs) = true ↔ c = .text bs := by
  cases c <;> simp [cborTextEq, beq_iff_eq]

theorem cborTextEq_iff_kText {c : Dcbor.Cbor} {s : String} :
    cborTextEq c (kText s) = true ↔ c = kText s :=
  cborTextEq_iff_text

def encodeStr (s : String) : Dcbor.Cbor := .text s.toByteArray.data.toList

def decodeStr : Dcbor.Cbor → Option String
  | .text bs =>
    let ba : ByteArray := ⟨⟨bs⟩⟩
    if h : ba.IsValidUTF8 then some ⟨ba, h⟩ else none
  | _ => none

theorem decodeStr_encodeStr (s : String) : decodeStr (encodeStr s) = some s := by
  cases s with
  | ofByteArray ba hv =>
    cases ba with
    | mk arr =>
      cases arr with
      | mk l =>
        dsimp only [encodeStr, decodeStr]
        rw [dite_eq_left hv]

theorem encodeStr_decodeStr {c : Dcbor.Cbor} {s : String} (h : decodeStr c = some s) :
    encodeStr s = c := by
  cases c with
  | text bs =>
    dsimp only [decodeStr] at h
    split at h
    · injection h with hs; subst hs; rfl
    · cases h
  | _ => cases h

def encodeNatList : List Nat → List Dcbor.Cbor
  | [] => []
  | n :: ns => .uint n :: encodeNatList ns

def decodeNatList : List Dcbor.Cbor → Option (List Nat)
  | [] => some []
  | .uint n :: cs => (decodeNatList cs).map (n :: ·)
  | _ => none

theorem decodeNatList_encodeNatList : ∀ ns : List Nat, decodeNatList (encodeNatList ns) = some ns
  | [] => rfl
  | n :: ns => by simp [encodeNatList, decodeNatList, decodeNatList_encodeNatList ns]

theorem encodeNatList_decodeNatList :
    ∀ {cs : List Dcbor.Cbor} {ns : List Nat}, decodeNatList cs = some ns → encodeNatList ns = cs
  | [], _, h => by simp only [decodeNatList, Option.some.injEq] at h; subst h; rfl
  | .uint n :: cs, _, h => by
    simp only [decodeNatList, Option.map_eq_some_iff] at h
    obtain ⟨tl, htl, rfl⟩ := h
    simp [encodeNatList, encodeNatList_decodeNatList htl]
  | .nint _ :: _, _, h | .bytes _ :: _, _, h | .text _ :: _, _, h
  | .array _ :: _, _, h | .map _ :: _, _, h => by cases h

def mapListOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, mapListOpt f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

theorem mapListOpt_map_id {α β : Type} (encF : α → β) (decF : β → Option α)
    (hInv : ∀ a, decF (encF a) = some a) :
    ∀ xs : List α, mapListOpt decF (xs.map encF) = some xs
  | [] => rfl
  | x :: xs => by simp [mapListOpt, hInv x, mapListOpt_map_id encF decF hInv xs]

theorem map_eq_of_mapListOpt {α β : Type} (encF : α → β) (decF : β → Option α)
    (hInv : ∀ {b a}, decF b = some a → encF a = b) :
    ∀ {ys : List β} {xs : List α}, mapListOpt decF ys = some xs → xs.map encF = ys
  | [], _, h => by simp only [mapListOpt, Option.some.injEq] at h; subst h; rfl
  | y :: ys, _, h => by
    simp only [mapListOpt] at h
    cases hy : decF y <;> rw [hy] at h
    · cases h
    · cases hys : mapListOpt decF ys <;> rw [hys] at h
      · cases h
      · simp only [Option.some.injEq] at h; subst h
        simp [hInv hy, map_eq_of_mapListOpt encF decF @hInv hys]

def encodeColumn : EmitColumn → Dcbor.Cbor
  | .committed name =>
    .map [(kText "kind", kText "committed"), (kText "name", encodeStr name)]
  | .pubCol name =>
    .map [(kText "kind", kText "public"), (kText "name", encodeStr name)]
  | .preprocessedIndex name =>
    .map [(kText "kind", kText "preprocessed"), (kText "name", encodeStr name),
          (kText "values", kText "index")]
  | .preprocessedValues name vs =>
    .map [(kText "kind", kText "preprocessed"), (kText "name", encodeStr name),
          (kText "values", .array (encodeNatList vs))]

def decodeColumn : Dcbor.Cbor → Option EmitColumn
  | .map [(k1, v1), (k2, v2)] =>
    if cborTextEq k1 (kText "kind") && cborTextEq k2 (kText "name") then
      if cborTextEq v1 (kText "committed") then (decodeStr v2).map .committed
      else if cborTextEq v1 (kText "public") then (decodeStr v2).map .pubCol
      else none
    else none
  | .map [(k1, v1), (k2, v2), (k3, v3)] =>
    if cborTextEq k1 (kText "kind") && cborTextEq v1 (kText "preprocessed") &&
       cborTextEq k2 (kText "name") && cborTextEq k3 (kText "values") then
      match decodeStr v2, v3 with
      | some name, .text bs =>
        if bs == ("index").toByteArray.data.toList then some (.preprocessedIndex name) else none
      | some name, .array cs =>
        (decodeNatList cs).map (.preprocessedValues name)
      | _, _ => none
    else none
  | _ => none

def encodeTable (t : EmitTable) : Dcbor.Cbor :=
  .map [(kText "name", encodeStr t.name),
        (kText "columns", .array (t.columns.map encodeColumn)),
        (kText "log_rows", .uint t.logRows)]

def decodeTable : Dcbor.Cbor → Option EmitTable
  | .map [(k1, v1), (k2, .array cols), (k3, .uint lr)] =>
    if cborTextEq k1 (kText "name") && cborTextEq k2 (kText "columns") &&
       cborTextEq k3 (kText "log_rows") then
      match decodeStr v1, mapListOpt decodeColumn cols with
      | some name, some cs => some ⟨name, lr, cs⟩
      | _, _ => none
    else none
  | _ => none

mutual
def encodeExpr : EmitExpr → Dcbor.Cbor
  | .col name => .array [kText "col", encodeStr name]
  | .const val => .array [kText "const", .uint val]
  | .add xs => .array (kText "add" :: encodeExprList xs)
  | .mul xs => .array (kText "mul" :: encodeExprList xs)
  | .sub a b => .array [kText "sub", encodeExpr a, encodeExpr b]
  | .neg a => .array [kText "neg", encodeExpr a]
  | .pow a k => .array [kText "pow", encodeExpr a, .uint k]

def encodeExprList : List EmitExpr → List Dcbor.Cbor
  | [] => []
  | e :: es => encodeExpr e :: encodeExprList es
end

mutual
def decodeExpr : Dcbor.Cbor → Option EmitExpr
  | .array (tag :: args) =>
    if cborTextEq tag (kText "col") then
      match args with
      | [a] => (decodeStr a).map .col
      | _ => none
    else if cborTextEq tag (kText "const") then
      match args with
      | [.uint v] => some (.const v)
      | _ => none
    else if cborTextEq tag (kText "add") then
      (decodeExprList args).map .add
    else if cborTextEq tag (kText "mul") then
      (decodeExprList args).map .mul
    else if cborTextEq tag (kText "sub") then
      match decodeExprList args with
      | some [ea, eb] => some (.sub ea eb)
      | _ => none
    else if cborTextEq tag (kText "neg") then
      match decodeExprList args with
      | some [ea] => some (.neg ea)
      | _ => none
    else if cborTextEq tag (kText "pow") then
      match decodePowArgs args with
      | some (ea, k) => some (.pow ea k)
      | none => none
    else none
  | _ => none

def decodePowArgs : List Dcbor.Cbor → Option (EmitExpr × Nat)
  | [a, .uint k] => (decodeExpr a).map (·, k)
  | _ => none

def decodeExprList : List Dcbor.Cbor → Option (List EmitExpr)
  | [] => some []
  | c :: cs =>
    match decodeExpr c, decodeExprList cs with
    | some e, some es => some (e :: es)
    | _, _ => none
end

def encodePolyGate (g : EmitPolyGate) : Dcbor.Cbor :=
  .map [(kText "expr", encodeExpr g.expr),
        (kText "name", encodeStr g.name),
        (kText "table", encodeStr g.table)]

def decodePolyGate : Dcbor.Cbor → Option EmitPolyGate
  | .map [(k1, ve), (k2, vn), (k3, vt)] =>
    if cborTextEq k1 (kText "expr") && cborTextEq k2 (kText "name") &&
       cborTextEq k3 (kText "table") then
      match decodeExpr ve, decodeStr vn, decodeStr vt with
      | some e, some n, some t => some ⟨n, t, e⟩
      | _, _, _ => none
    else none
  | _ => none

def encodePullSource (s : EmitPullSource) : Dcbor.Cbor :=
  .map [(kText "table", encodeStr s.table),
        (kText "tuple", .array (encodeExprList s.tuple)),
        (kText "selector", encodeExpr s.selector)]

def decodePullSource : Dcbor.Cbor → Option EmitPullSource
  | .map [(k1, vt), (k2, .array tup), (k3, vsel)] =>
    if cborTextEq k1 (kText "table") && cborTextEq k2 (kText "tuple") &&
       cborTextEq k3 (kText "selector") then
      match decodeStr vt, decodeExprList tup, decodeExpr vsel with
      | some t, some es, some sel => some ⟨t, sel, es⟩
      | _, _, _ => none
    else none
  | _ => none

/-- The `extra_sources` entry of a pull's map: absent when there are none, so a one-source pull
encodes exactly as before the key existed. Its key sorts after every other key of the map. -/
def encodeExtraSources : List EmitPullSource → List (Dcbor.Cbor × Dcbor.Cbor)
  | [] => []
  | s :: ss => [(kText "extra_sources", .array ((s :: ss).map encodePullSource))]

/-- Inverse of `encodeExtraSources`; an `extra_sources` entry with an empty array is rejected
(it is not the encoding of anything). -/
def decodeExtraSources : List (Dcbor.Cbor × Dcbor.Cbor) → Option (List EmitPullSource)
  | [] => some []
  | [(k, .array (c :: cs))] =>
    if cborTextEq k (kText "extra_sources") then mapListOpt decodePullSource (c :: cs) else none
  | _ => none

def encodeLogUpPull (p : EmitLogUpPull) : Dcbor.Cbor :=
  .map ([(kText "name", encodeStr p.name),
        (kText "source", encodeStr p.source),
        (kText "target", encodeStr p.target),
        (kText "selector", encodeExpr p.selector),
        (kText "multiplicity", encodeStr p.multiplicity),
        (kText "source_tuple", .array (encodeExprList p.sourceTuple)),
        (kText "target_tuple", .array (encodeExprList p.targetTuple))] ++
    encodeExtraSources p.extraSources)

def decodeLogUpPull : Dcbor.Cbor → Option EmitLogUpPull
  | .map ((k1, vn) :: (k2, vs) :: (k3, vt) :: (k4, vsel) :: (k5, vm) ::
          (k6, .array st) :: (k7, .array tt) :: rest) =>
    if cborTextEq k1 (kText "name") && cborTextEq k2 (kText "source") &&
       cborTextEq k3 (kText "target") && cborTextEq k4 (kText "selector") &&
       cborTextEq k5 (kText "multiplicity") && cborTextEq k6 (kText "source_tuple") &&
       cborTextEq k7 (kText "target_tuple") then
      match decodeStr vn, decodeStr vs, decodeStr vt, decodeExpr vsel,
            decodeStr vm, decodeExprList st, decodeExprList tt, decodeExtraSources rest with
      | some n, some s, some t, some sel, some m, some sTup, some tTup, some ex =>
        some ⟨n, s, t, sel, m, sTup, tTup, ex⟩
      | _, _, _, _, _, _, _, _ => none
    else none
  | _ => none

def encodeLinMemTerm (t : EmitLinMemTerm) : Dcbor.Cbor :=
  .map [(kText "op", encodeStr t.op),
        (kText "table", encodeStr t.table),
        (kText "tuple", .array (encodeExprList t.tuple)),
        (kText "multiplicity", encodeExpr t.multiplicity)]

def decodeLinMemTerm : Dcbor.Cbor → Option EmitLinMemTerm
  | .map [(k1, vop), (k2, vt), (k3, .array tup), (k4, vm)] =>
    if cborTextEq k1 (kText "op") && cborTextEq k2 (kText "table") &&
       cborTextEq k3 (kText "tuple") && cborTextEq k4 (kText "multiplicity") then
      match decodeStr vop, decodeStr vt, decodeExprList tup, decodeExpr vm with
      | some op, some tbl, some es, some m => some ⟨op, tbl, m, es⟩
      | _, _, _, _ => none
    else none
  | _ => none

def encodeLinMemBus (b : EmitLinMemBus) : Dcbor.Cbor :=
  .map [(kText "name", encodeStr b.name),
        (kText "terms", .array (b.terms.map encodeLinMemTerm))]

def decodeLinMemBus : Dcbor.Cbor → Option EmitLinMemBus
  | .map [(k1, vn), (k2, .array ts)] =>
    if cborTextEq k1 (kText "name") && cborTextEq k2 (kText "terms") then
      match decodeStr vn, mapListOpt decodeLinMemTerm ts with
      | some n, some terms => some ⟨n, terms⟩
      | _, _ => none
    else none
  | _ => none

def encodeColPair (p : String × String) : Dcbor.Cbor :=
  .map [(kText "table", encodeStr p.1), (kText "column", encodeStr p.2)]

def decodeColPair : Dcbor.Cbor → Option (String × String)
  | .map [(k1, vt), (k2, vc)] =>
    if cborTextEq k1 (kText "table") && cborTextEq k2 (kText "column") then
      match decodeStr vt, decodeStr vc with
      | some t, some c => some (t, c)
      | _, _ => none
    else none
  | _ => none

def encodeBeforeBound (b : EmitBeforeBound) : Dcbor.Cbor :=
  .map [(kText "name", encodeStr b.name),
        (kText "lower", encodeExpr b.lower),
        (kText "range", encodeColPair (b.rangeTable, b.rangeColumn)),
        (kText "table", encodeStr b.table),
        (kText "upper", encodeExpr b.upper),
        (kText "selector", encodeExpr b.selector),
        (kText "multiplicity", encodeStr b.multiplicity)]

def decodeBeforeBound : Dcbor.Cbor → Option EmitBeforeBound
  | .map [(k1, vn), (k2, vlo), (k3, vrng), (k4, vtbl), (k5, vup), (k6, vsel), (k7, vm)] =>
    if cborTextEq k1 (kText "name") && cborTextEq k2 (kText "lower") &&
       cborTextEq k3 (kText "range") && cborTextEq k4 (kText "table") &&
       cborTextEq k5 (kText "upper") && cborTextEq k6 (kText "selector") &&
       cborTextEq k7 (kText "multiplicity") then
      match decodeStr vn, decodeStr vtbl, decodeExpr vsel, decodeExpr vlo,
            decodeExpr vup, decodeColPair vrng, decodeStr vm with
      | some n, some tbl, some sel, some lo, some up, some (rt, rc), some m =>
        some ⟨n, tbl, sel, lo, up, rt, rc, m⟩
      | _, _, _, _, _, _, _ => none
    else none
  | _ => none

def encodeMidpoint : Option (String × String) → Dcbor.Cbor
  | none => .bytes []
  | some p => encodeColPair p

def decodeMidpoint : Dcbor.Cbor → Option (Option (String × String))
  | .bytes [] => some none
  | .map kvs => (decodeColPair (.map kvs)).map some
  | _ => none

def encodeKeccakCall (k : EmitKeccakCall) : Dcbor.Cbor :=
  .map [(kText "name", encodeStr k.name),
        (kText "input", encodeColPair k.input),
        (kText "output", encodeColPair k.output),
        (kText "variant", encodeStr k.variant),
        (kText "midpoint", encodeMidpoint k.midpoint)]

def decodeKeccakCall : Dcbor.Cbor → Option EmitKeccakCall
  | .map [(k1, vn), (k2, vin), (k3, vout), (k4, vvar), (k5, vmid)] =>
    if cborTextEq k1 (kText "name") && cborTextEq k2 (kText "input") &&
       cborTextEq k3 (kText "output") && cborTextEq k4 (kText "variant") &&
       cborTextEq k5 (kText "midpoint") then
      match decodeStr vn, decodeStr vvar, decodeColPair vin,
            decodeMidpoint vmid, decodeColPair vout with
      | some n, some var, some inp, some mid, some outp =>
        some ⟨n, var, inp, mid, outp⟩
      | _, _, _, _, _ => none
    else none
  | _ => none

def encodeEvalPoly (ep : EmitEvalPoly) : Dcbor.Cbor :=
  .map [(kText "table", encodeStr ep.table),
        (kText "value", encodeExpr ep.value),
        (kText "weight", encodeStr ep.weight),
        (kText "exponent", encodeStr ep.exponent)]

def decodeEvalPoly : Dcbor.Cbor → Option EmitEvalPoly
  | .map [(k1, vt), (k2, vv), (k3, vw), (k4, ve)] =>
    if cborTextEq k1 (kText "table") && cborTextEq k2 (kText "value") &&
       cborTextEq k3 (kText "weight") && cborTextEq k4 (kText "exponent") then
      match decodeStr vt, decodeExpr vv, decodeStr vw, decodeStr ve with
      | some t, some v, some w, some e => some ⟨t, w, e, v⟩
      | _, _, _, _ => none
    else none
  | _ => none

def encodeEvalFactor : Option EmitEvalPoly → Dcbor.Cbor
  | none => .bytes []
  | some ep => encodeEvalPoly ep

def decodeEvalFactor : Dcbor.Cbor → Option (Option EmitEvalPoly)
  | .bytes [] => some none
  | .map kvs => (decodeEvalPoly (.map kvs)).map some
  | _ => none

def encodeEvalTerm (tm : EmitEvalTerm) : Dcbor.Cbor :=
  .map [(kText "poly", encodeEvalPoly tm.poly),
        (kText "coeff", .uint tm.coeff),
        (kText "shift", .uint tm.shift),
        (kText "factor", encodeEvalFactor tm.factor)]

def decodeEvalTerm : Dcbor.Cbor → Option EmitEvalTerm
  | .map [(k1, vp), (k2, .uint c), (k3, .uint sh), (k4, vf)] =>
    if cborTextEq k1 (kText "poly") && cborTextEq k2 (kText "coeff") &&
       cborTextEq k3 (kText "shift") && cborTextEq k4 (kText "factor") then
      match decodeEvalPoly vp, decodeEvalFactor vf with
      | some ep, some f => some ⟨c, sh, f, ep⟩
      | _, _ => none
    else none
  | _ => none

def encodeEvalCheck (e : EmitEvalCheck) : Dcbor.Cbor :=
  .map [(kText "name", encodeStr e.name),
        (kText "terms", .array (e.terms.map encodeEvalTerm))]

def decodeEvalCheck : Dcbor.Cbor → Option EmitEvalCheck
  | .map [(k1, vn), (k2, .array ts)] =>
    if cborTextEq k1 (kText "name") && cborTextEq k2 (kText "terms") then
      match decodeStr vn, mapListOpt decodeEvalTerm ts with
      | some n, some terms => some ⟨n, terms⟩
      | _, _ => none
    else none
  | _ => none

/-- `encodeSecondPhase`: the keys `columns` and `challenge`, in RFC 8949 §4.2.1 order. -/
def encodeSecondPhase (sp : SecondPhase) : Dcbor.Cbor :=
  .map [(kText "columns", .array (sp.columns.map encodeColPair)),
        (kText "challenge", encodeStr sp.challenge)]

def decodeSecondPhase : Dcbor.Cbor → Option SecondPhase
  | .map [(k1, .array cs), (k2, vc)] =>
    if cborTextEq k1 (kText "columns") && cborTextEq k2 (kText "challenge") then
      match mapListOpt decodeColPair cs, decodeStr vc with
      | some cols, some c => some ⟨c, cols⟩
      | _, _ => none
    else none
  | _ => none

/-- The entries of `encodeDescriptor` before the place of `second_phase`. The key `eval_checks`
    is present exactly when `evalChecks` is nonempty. -/
def descriptorHead (d : CanonicalDescriptor) : List (Dcbor.Cbor × Dcbor.Cbor) :=
  [(kText "tables", .array (d.tables.map encodeTable)),
   (kText "version", .uint 1),
   (kText "poly_gates", .array (d.polyGates.map encodePolyGate))] ++
  (match d.evalChecks with
   | [] => []
   | es => [(kText "eval_checks", .array (es.map encodeEvalCheck))]) ++
  [(kText "logup_pulls", .array (d.logupPulls.map encodeLogUpPull)),
   (kText "linmem_buses", .array (d.linmemBuses.map encodeLinMemBus))]

/-- The entries of `encodeDescriptor` after the place of `second_phase`. -/
def descriptorTail (d : CanonicalDescriptor) : List (Dcbor.Cbor × Dcbor.Cbor) :=
  [(kText "before_bounds", .array (d.beforeBounds.map encodeBeforeBound)),
   (kText "keccak_gkr_calls", .array (d.keccakCalls.map encodeKeccakCall))]

/-- The `second_phase` entry, present exactly when there is a second phase. -/
def secondPhaseEntry : Option SecondPhase → List (Dcbor.Cbor × Dcbor.Cbor)
  | none => []
  | some sp => [(kText "second_phase", encodeSecondPhase sp)]

/-- Canonical `Dcbor.Cbor` encoding of `CanonicalDescriptor` with RFC 8949 §4.2.1 pre-ordered keys.
    The keys `eval_checks` and `second_phase` are present exactly when there are eval checks and
    a second phase, so a descriptor without them encodes to the same bytes as before those
    fields existed. -/
def encodeDescriptor (d : CanonicalDescriptor) : Dcbor.Cbor :=
  .map (descriptorHead d ++ secondPhaseEntry d.secondPhase ++ descriptorTail d)

/-- The decoder of a descriptor without a second phase: `encodeDescriptor`'s map without the
    `second_phase` entry. -/
def decodeDescriptorCore : Dcbor.Cbor → Option CanonicalDescriptor
  | .map [(k1, .array tbls), (k2, .uint 1), (k3, .array gates), (k4, .array pulls),
          (k5, .array buses), (k6, .array befs), (k7, .array keccs)] =>
    if cborTextEq k1 (kText "tables") && cborTextEq k2 (kText "version") &&
       cborTextEq k3 (kText "poly_gates") && cborTextEq k4 (kText "logup_pulls") &&
       cborTextEq k5 (kText "linmem_buses") && cborTextEq k6 (kText "before_bounds") &&
       cborTextEq k7 (kText "keccak_gkr_calls") then
      match mapListOpt decodeTable tbls, mapListOpt decodePolyGate gates,
            mapListOpt decodeLogUpPull pulls, mapListOpt decodeLinMemBus buses,
            mapListOpt decodeBeforeBound befs, mapListOpt decodeKeccakCall keccs with
      | some t, some g, some p, some b, some bb, some kc =>
        some ⟨t, g, p, b, bb, kc, [], none⟩
      | _, _, _, _, _, _ => none
    else none
  | .map [(k1, .array tbls), (k2, .uint 1), (k3, .array gates), (ke, .array (ev :: evs)),
          (k4, .array pulls), (k5, .array buses), (k6, .array befs), (k7, .array keccs)] =>
    if cborTextEq k1 (kText "tables") && cborTextEq k2 (kText "version") &&
       cborTextEq k3 (kText "poly_gates") && cborTextEq ke (kText "eval_checks") &&
       cborTextEq k4 (kText "logup_pulls") &&
       cborTextEq k5 (kText "linmem_buses") && cborTextEq k6 (kText "before_bounds") &&
       cborTextEq k7 (kText "keccak_gkr_calls") then
      match mapListOpt decodeTable tbls, mapListOpt decodePolyGate gates,
            mapListOpt decodeLogUpPull pulls, mapListOpt decodeLinMemBus buses,
            mapListOpt decodeBeforeBound befs, mapListOpt decodeKeccakCall keccs,
            mapListOpt decodeEvalCheck (ev :: evs) with
      | some t, some g, some p, some b, some bb, some kc, some es =>
        some ⟨t, g, p, b, bb, kc, es, none⟩
      | _, _, _, _, _, _, _ => none
    else none
  | _ => none

/-- Canonical `Dcbor.Cbor` decoder for `CanonicalDescriptor`: the third entry from the end is
    `second_phase` when there is one, and the rest is `decodeDescriptorCore`'s. -/
def decodeDescriptor : Dcbor.Cbor → Option CanonicalDescriptor
  | .map kvs =>
    match kvs.reverse with
    | e7 :: e6 :: (k, v) :: rest =>
      if cborTextEq k (kText "second_phase") then
        match decodeSecondPhase v, decodeDescriptorCore (.map (rest.reverse ++ [e6, e7])) with
        | some sp, some d => some { d with secondPhase := some sp }
        | _, _ => none
      else decodeDescriptorCore (.map kvs)
    | _ => decodeDescriptorCore (.map kvs)
  | _ => none

def encodeDescriptorBytes (d : CanonicalDescriptor) : List UInt8 :=
  Dcbor.enc (encodeDescriptor d)

def decodeDescriptorBytes (bs : List UInt8) : Option CanonicalDescriptor :=
  (Dcbor.decode bs).bind decodeDescriptor

theorem decodeColumn_encodeColumn (c : EmitColumn) : decodeColumn (encodeColumn c) = some c := by
  cases c with
  | committed name =>
    have h1 : cborTextEq (kText "kind") (kText "kind") = true := by decide
    have h2 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h3 : cborTextEq (kText "committed") (kText "committed") = true := by decide
    simp [encodeColumn, decodeColumn, h1, h2, h3, decodeStr_encodeStr]
  | pubCol name =>
    have h1 : cborTextEq (kText "kind") (kText "kind") = true := by decide
    have h2 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h3 : cborTextEq (kText "public") (kText "committed") = false := by decide
    have h4 : cborTextEq (kText "public") (kText "public") = true := by decide
    simp [encodeColumn, decodeColumn, h1, h2, h3, h4, decodeStr_encodeStr]
  | preprocessedIndex name =>
    have h1 : cborTextEq (kText "kind") (kText "kind") = true := by decide
    have h2 : cborTextEq (kText "preprocessed") (kText "preprocessed") = true := by decide
    have h3 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h4 : cborTextEq (kText "values") (kText "values") = true := by decide
    simp only [encodeColumn, decodeColumn, h1, h2, h3, h4, Bool.and_self, ↓reduceIte, decodeStr_encodeStr]
    dsimp only [kText]
    simp
  | preprocessedValues name vs =>
    have h1 : cborTextEq (kText "kind") (kText "kind") = true := by decide
    have h2 : cborTextEq (kText "preprocessed") (kText "preprocessed") = true := by decide
    have h3 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h4 : cborTextEq (kText "values") (kText "values") = true := by decide
    simp [encodeColumn, decodeColumn, h1, h2, h3, h4, decodeStr_encodeStr, decodeNatList_encodeNatList]

theorem encodeColumn_decodeColumn {cb : Dcbor.Cbor} {col : EmitColumn}
    (h : decodeColumn cb = some col) : encodeColumn col = cb := by
  unfold decodeColumn at h
  split at h
  · rename_i k1 v1 k2 v2
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨rfl, rfl⟩
      split at h <;> rename_i hv1
      · rw [cborTextEq_iff_kText] at hv1; subst hv1
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨n, hn, rfl⟩ := h
        simp [encodeColumn, encodeStr_decodeStr hn]
      · split at h <;> rename_i hv2
        · rw [cborTextEq_iff_kText] at hv2; subst hv2
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨n, hn, rfl⟩ := h
          simp [encodeColumn, encodeStr_decodeStr hn]
        · cases h
    · cases h
  · rename_i k1 v1 k2 v2 k3 v3
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      cases hn : decodeStr v2 <;> rw [hn] at h
      · cases h
      · cases v3 with
        | text bs =>
          dsimp only at h
          split at h <;> rename_i hbs
          · simp only [beq_iff_eq] at hbs; subst hbs
            simp only [Option.some.injEq] at h; subst h
            simp [encodeColumn, kText, encodeStr_decodeStr hn]
          · cases h
        | array cs =>
          dsimp only at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨vs, hvs, rfl⟩ := h
          simp [encodeColumn, encodeStr_decodeStr hn, encodeNatList_decodeNatList hvs]
        | uint _ | nint _ | bytes _ | map _ => cases h
    · cases h
  · cases h

theorem decodeTable_encodeTable (t : EmitTable) : decodeTable (encodeTable t) = some t := by
  cases t with
  | mk name lr cols =>
    have h1 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h2 : cborTextEq (kText "columns") (kText "columns") = true := by decide
    have h3 : cborTextEq (kText "log_rows") (kText "log_rows") = true := by decide
    simp [encodeTable, decodeTable, h1, h2, h3, decodeStr_encodeStr,
      mapListOpt_map_id encodeColumn decodeColumn decodeColumn_encodeColumn]

theorem encodeTable_decodeTable {cb : Dcbor.Cbor} {t : EmitTable}
    (h : decodeTable cb = some t) : encodeTable t = cb := by
  unfold decodeTable at h
  split at h
  · rename_i k1 v1 k2 cols k3 lr
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩
      cases hn : decodeStr v1 <;> cases hcs : mapListOpt decodeColumn cols
        <;> rw [hn, hcs] at h <;> cases h
      simp [encodeTable, encodeStr_decodeStr hn,
        map_eq_of_mapListOpt encodeColumn decodeColumn @encodeColumn_decodeColumn hcs]
    · cases h
  · cases h

mutual
theorem decodeExpr_encodeExpr : ∀ e : EmitExpr, decodeExpr (encodeExpr e) = some e
  | .col name => by
    have h1 : cborTextEq (kText "col") (kText "col") = true := by decide
    simp [encodeExpr, decodeExpr, h1, decodeStr_encodeStr]
  | .const val => by
    have h1 : cborTextEq (kText "const") (kText "col") = false := by decide
    have h2 : cborTextEq (kText "const") (kText "const") = true := by decide
    simp [encodeExpr, decodeExpr, h1, h2]
  | .add xs => by
    have h1 : cborTextEq (kText "add") (kText "col") = false := by decide
    have h2 : cborTextEq (kText "add") (kText "const") = false := by decide
    have h3 : cborTextEq (kText "add") (kText "add") = true := by decide
    simp [encodeExpr, decodeExpr, h1, h2, h3, decodeExprList_encodeExprList xs]
  | .mul xs => by
    have h1 : cborTextEq (kText "mul") (kText "col") = false := by decide
    have h2 : cborTextEq (kText "mul") (kText "const") = false := by decide
    have h3 : cborTextEq (kText "mul") (kText "add") = false := by decide
    have h4 : cborTextEq (kText "mul") (kText "mul") = true := by decide
    simp [encodeExpr, decodeExpr, h1, h2, h3, h4, decodeExprList_encodeExprList xs]
  | .sub a b => by
    have h1 : cborTextEq (kText "sub") (kText "col") = false := by decide
    have h2 : cborTextEq (kText "sub") (kText "const") = false := by decide
    have h3 : cborTextEq (kText "sub") (kText "add") = false := by decide
    have h4 : cborTextEq (kText "sub") (kText "mul") = false := by decide
    have h5 : cborTextEq (kText "sub") (kText "sub") = true := by decide
    simp [encodeExpr, decodeExpr, decodeExprList, h1, h2, h3, h4, h5,
      decodeExpr_encodeExpr a, decodeExpr_encodeExpr b]
  | .neg a => by
    have h1 : cborTextEq (kText "neg") (kText "col") = false := by decide
    have h2 : cborTextEq (kText "neg") (kText "const") = false := by decide
    have h3 : cborTextEq (kText "neg") (kText "add") = false := by decide
    have h4 : cborTextEq (kText "neg") (kText "mul") = false := by decide
    have h5 : cborTextEq (kText "neg") (kText "sub") = false := by decide
    have h6 : cborTextEq (kText "neg") (kText "neg") = true := by decide
    simp [encodeExpr, decodeExpr, decodeExprList, h1, h2, h3, h4, h5, h6, decodeExpr_encodeExpr a]
  | .pow a k => by
    have h1 : cborTextEq (kText "pow") (kText "col") = false := by decide
    have h2 : cborTextEq (kText "pow") (kText "const") = false := by decide
    have h3 : cborTextEq (kText "pow") (kText "add") = false := by decide
    have h4 : cborTextEq (kText "pow") (kText "mul") = false := by decide
    have h5 : cborTextEq (kText "pow") (kText "sub") = false := by decide
    have h6 : cborTextEq (kText "pow") (kText "neg") = false := by decide
    have h7 : cborTextEq (kText "pow") (kText "pow") = true := by decide
    simp [encodeExpr, decodeExpr, decodePowArgs, h1, h2, h3, h4, h5, h6, h7, decodeExpr_encodeExpr a]

theorem decodeExprList_encodeExprList :
    ∀ es : List EmitExpr, decodeExprList (encodeExprList es) = some es
  | [] => rfl
  | e :: es => by
    simp [encodeExprList, decodeExprList, decodeExpr_encodeExpr e, decodeExprList_encodeExprList es]
end

mutual
theorem encodeExpr_decodeExpr :
    ∀ (cb : Dcbor.Cbor) (e : EmitExpr), decodeExpr cb = some e → encodeExpr e = cb
  | .array (tag :: args), e, h => by
    unfold decodeExpr at h
    by_cases c1 : cborTextEq tag (kText "col") = true
    · simp only [c1, ↓reduceIte] at h
      have hTag := cborTextEq_iff_kText.mp c1; subst hTag
      split at h <;> try cases h
      rename_i a
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨s, hs, rfl⟩ := h
      simp [encodeExpr, encodeStr_decodeStr hs]
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : cborTextEq tag (kText "const") = true
      · simp only [c2, ↓reduceIte] at h
        have hTag := cborTextEq_iff_kText.mp c2; subst hTag
        split at h
        · injection h with he; subst he; rfl
        · cases h
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases c3 : cborTextEq tag (kText "add") = true
        · simp only [c3, ↓reduceIte, Option.map_eq_some_iff] at h
          have hTag := cborTextEq_iff_kText.mp c3; subst hTag
          obtain ⟨xs, hxs, rfl⟩ := h
          simp [encodeExpr, encodeExprList_decodeExprList args xs hxs]
        · simp only [c3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases c4 : cborTextEq tag (kText "mul") = true
          · simp only [c4, ↓reduceIte, Option.map_eq_some_iff] at h
            have hTag := cborTextEq_iff_kText.mp c4; subst hTag
            obtain ⟨xs, hxs, rfl⟩ := h
            simp [encodeExpr, encodeExprList_decodeExprList args xs hxs]
          · simp only [c4, Bool.false_eq_true, ↓reduceIte] at h
            by_cases c5 : cborTextEq tag (kText "sub") = true
            · simp only [c5, ↓reduceIte] at h
              have hTag := cborTextEq_iff_kText.mp c5; subst hTag
              cases hl : decodeExprList args <;> rw [hl] at h
              · cases h
              · rename_i xs
                match xs with
                | [ea, eb] =>
                  simp only [Option.some.injEq] at h; subst h
                  have he := encodeExprList_decodeExprList args [ea, eb] hl
                  simp only [encodeExpr, encodeExprList, Dcbor.Cbor.array.injEq, List.cons.injEq, true_and] at he ⊢
                  exact he
                | [] | [_] | _ :: _ :: _ :: _ => cases h
            · simp only [c5, Bool.false_eq_true, ↓reduceIte] at h
              by_cases c6 : cborTextEq tag (kText "neg") = true
              · simp only [c6, ↓reduceIte] at h
                have hTag := cborTextEq_iff_kText.mp c6; subst hTag
                cases hl : decodeExprList args <;> rw [hl] at h
                · cases h
                · rename_i xs
                  match xs with
                  | [ea] =>
                    simp only [Option.some.injEq] at h; subst h
                    have he := encodeExprList_decodeExprList args [ea] hl
                    simp only [encodeExpr, encodeExprList, Dcbor.Cbor.array.injEq, List.cons.injEq, true_and] at he ⊢
                    exact he
                  | [] | _ :: _ :: _ => cases h
              · simp only [c6, Bool.false_eq_true, ↓reduceIte] at h
                by_cases c7 : cborTextEq tag (kText "pow") = true
                · simp only [c7, ↓reduceIte] at h
                  have hTag := cborTextEq_iff_kText.mp c7; subst hTag
                  cases hp : decodePowArgs args <;> rw [hp] at h
                  · cases h
                  · rename_i pk
                    obtain ⟨ea, k⟩ := pk
                    simp only [Option.some.injEq] at h; subst h
                    have hp' := encodePowArgs_decodePowArgs args ea k hp
                    simp [encodeExpr, hp']
                · simp [c7] at h
  | .array [], _, h | .uint _, _, h | .nint _, _, h
  | .bytes _, _, h | .text _, _, h | .map _, _, h => by cases h

theorem encodePowArgs_decodePowArgs :
    ∀ (args : List Dcbor.Cbor) (ea : EmitExpr) (k : Nat),
      decodePowArgs args = some (ea, k) → [encodeExpr ea, .uint k] = args := by
  intro args ea k h
  unfold decodePowArgs at h
  split at h
  · rename_i a k'
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨ea', hea', rfl, rfl⟩ := h
    simp [encodeExpr_decodeExpr a ea' hea']
  · cases h

theorem encodeExprList_decodeExprList :
    ∀ (cs : List Dcbor.Cbor) (es : List EmitExpr),
      decodeExprList cs = some es → encodeExprList es = cs
  | [], _, h => by simp only [decodeExprList, Option.some.injEq] at h; subst h; rfl
  | c :: cs, _, h => by
    simp only [decodeExprList] at h
    cases hc : decodeExpr c <;> rw [hc] at h
    · cases h
    · cases hcs : decodeExprList cs <;> rw [hcs] at h
      · cases h
      · simp only [Option.some.injEq] at h; subst h
        simp [encodeExprList, encodeExpr_decodeExpr c _ hc, encodeExprList_decodeExprList cs _ hcs]
end

theorem decodePolyGate_encodePolyGate (g : EmitPolyGate) :
    decodePolyGate (encodePolyGate g) = some g := by
  cases g with
  | mk n t e =>
    have h1 : cborTextEq (kText "expr") (kText "expr") = true := by decide
    have h2 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h3 : cborTextEq (kText "table") (kText "table") = true := by decide
    simp [encodePolyGate, decodePolyGate, h1, h2, h3, decodeExpr_encodeExpr, decodeStr_encodeStr]

theorem encodePolyGate_decodePolyGate {cb : Dcbor.Cbor} {g : EmitPolyGate}
    (h : decodePolyGate cb = some g) : encodePolyGate g = cb := by
  unfold decodePolyGate at h
  split at h
  · rename_i k1 ve k2 vn k3 vt
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩
      cases he : decodeExpr ve <;> cases hn : decodeStr vn <;> cases ht : decodeStr vt
        <;> rw [he, hn, ht] at h <;> cases h
      simp [encodePolyGate, encodeExpr_decodeExpr _ _ he,
        encodeStr_decodeStr hn, encodeStr_decodeStr ht]
    · cases h
  · cases h

theorem decodePullSource_encodePullSource (s : EmitPullSource) :
    decodePullSource (encodePullSource s) = some s := by
  cases s with
  | mk t sel es =>
    have h1 : cborTextEq (kText "table") (kText "table") = true := by decide
    have h2 : cborTextEq (kText "tuple") (kText "tuple") = true := by decide
    have h3 : cborTextEq (kText "selector") (kText "selector") = true := by decide
    simp [encodePullSource, decodePullSource, h1, h2, h3,
      decodeStr_encodeStr, decodeExpr_encodeExpr, decodeExprList_encodeExprList]

theorem encodePullSource_decodePullSource {cb : Dcbor.Cbor} {s : EmitPullSource}
    (h : decodePullSource cb = some s) : encodePullSource s = cb := by
  unfold decodePullSource at h
  split at h
  · rename_i k1 vt k2 tup k3 vsel
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩
      cases ht : decodeStr vt <;> cases htup : decodeExprList tup <;>
        cases hsel : decodeExpr vsel <;> rw [ht, htup, hsel] at h <;> cases h
      simp [encodePullSource, encodeStr_decodeStr ht, encodeExprList_decodeExprList _ _ htup,
        encodeExpr_decodeExpr _ _ hsel]
    · cases h
  · cases h

theorem decodeExtraSources_encodeExtraSources (ss : List EmitPullSource) :
    decodeExtraSources (encodeExtraSources ss) = some ss := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    have h1 : cborTextEq (kText "extra_sources") (kText "extra_sources") = true := by decide
    simp only [encodeExtraSources, decodeExtraSources, List.map_cons, h1, ↓reduceIte]
    rw [← List.map_cons, mapListOpt_map_id encodePullSource decodePullSource
      decodePullSource_encodePullSource]

theorem encodeExtraSources_decodeExtraSources {kvs : List (Dcbor.Cbor × Dcbor.Cbor)}
    {ss : List EmitPullSource} (h : decodeExtraSources kvs = some ss) :
    encodeExtraSources ss = kvs := by
  unfold decodeExtraSources at h
  split at h
  · cases h; rfl
  · rename_i k c cs
    split at h <;> rename_i hk
    · rw [cborTextEq_iff_kText] at hk; subst hk
      have hm := map_eq_of_mapListOpt encodePullSource decodePullSource
        @encodePullSource_decodePullSource h
      cases ss with
      | nil => cases hm
      | cons s ss => rw [encodeExtraSources, hm]
    · cases h
  · cases h

theorem decodeLogUpPull_encodeLogUpPull (p : EmitLogUpPull) :
    decodeLogUpPull (encodeLogUpPull p) = some p := by
  cases p with
  | mk n s t sel m st tt ex =>
    have h1 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h2 : cborTextEq (kText "source") (kText "source") = true := by decide
    have h3 : cborTextEq (kText "target") (kText "target") = true := by decide
    have h4 : cborTextEq (kText "selector") (kText "selector") = true := by decide
    have h5 : cborTextEq (kText "multiplicity") (kText "multiplicity") = true := by decide
    have h6 : cborTextEq (kText "source_tuple") (kText "source_tuple") = true := by decide
    have h7 : cborTextEq (kText "target_tuple") (kText "target_tuple") = true := by decide
    simp [encodeLogUpPull, decodeLogUpPull, h1, h2, h3, h4, h5, h6, h7,
      decodeStr_encodeStr, decodeExpr_encodeExpr, decodeExprList_encodeExprList,
      decodeExtraSources_encodeExtraSources]

theorem encodeLogUpPull_decodeLogUpPull {cb : Dcbor.Cbor} {p : EmitLogUpPull}
    (h : decodeLogUpPull cb = some p) : encodeLogUpPull p = cb := by
  unfold decodeLogUpPull at h
  split at h
  · rename_i k1 vn k2 vs k3 vt k4 vsel k5 vm k6 st k7 tt rest
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases hn : decodeStr vn <;> cases hs : decodeStr vs <;> cases ht : decodeStr vt <;>
        cases hsel : decodeExpr vsel <;> cases hm : decodeStr vm <;>
        cases hst : decodeExprList st <;> cases htt : decodeExprList tt <;>
        cases hex : decodeExtraSources rest <;>
        rw [hn, hs, ht, hsel, hm, hst, htt, hex] at h <;> cases h
      simp [encodeLogUpPull, encodeStr_decodeStr hn, encodeStr_decodeStr hs,
        encodeStr_decodeStr ht, encodeExpr_decodeExpr _ _ hsel, encodeStr_decodeStr hm,
        encodeExprList_decodeExprList _ _ hst, encodeExprList_decodeExprList _ _ htt,
        encodeExtraSources_decodeExtraSources hex]
    · cases h
  · cases h

theorem decodeLinMemTerm_encodeLinMemTerm (t : EmitLinMemTerm) :
    decodeLinMemTerm (encodeLinMemTerm t) = some t := by
  cases t with
  | mk op tbl m es =>
    have h1 : cborTextEq (kText "op") (kText "op") = true := by decide
    have h2 : cborTextEq (kText "table") (kText "table") = true := by decide
    have h3 : cborTextEq (kText "tuple") (kText "tuple") = true := by decide
    have h4 : cborTextEq (kText "multiplicity") (kText "multiplicity") = true := by decide
    simp [encodeLinMemTerm, decodeLinMemTerm, h1, h2, h3, h4,
      decodeStr_encodeStr, decodeExprList_encodeExprList, decodeExpr_encodeExpr]

theorem encodeLinMemTerm_decodeLinMemTerm {cb : Dcbor.Cbor} {t : EmitLinMemTerm}
    (h : decodeLinMemTerm cb = some t) : encodeLinMemTerm t = cb := by
  unfold decodeLinMemTerm at h
  split at h
  · rename_i k1 vop k2 vt k3 tup k4 vm
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      cases hop : decodeStr vop <;> cases ht : decodeStr vt <;>
        cases htup : decodeExprList tup <;> cases hm : decodeExpr vm <;>
        rw [hop, ht, htup, hm] at h <;> cases h
      simp [encodeLinMemTerm, encodeStr_decodeStr hop, encodeStr_decodeStr ht,
        encodeExprList_decodeExprList _ _ htup, encodeExpr_decodeExpr _ _ hm]
    · cases h
  · cases h

theorem decodeLinMemBus_encodeLinMemBus (b : EmitLinMemBus) :
    decodeLinMemBus (encodeLinMemBus b) = some b := by
  cases b with
  | mk n terms =>
    have h1 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h2 : cborTextEq (kText "terms") (kText "terms") = true := by decide
    simp [encodeLinMemBus, decodeLinMemBus, h1, h2, decodeStr_encodeStr,
      mapListOpt_map_id encodeLinMemTerm decodeLinMemTerm decodeLinMemTerm_encodeLinMemTerm]

theorem encodeLinMemBus_decodeLinMemBus {cb : Dcbor.Cbor} {b : EmitLinMemBus}
    (h : decodeLinMemBus cb = some b) : encodeLinMemBus b = cb := by
  unfold decodeLinMemBus at h
  split at h
  · rename_i k1 vn k2 ts
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨rfl, rfl⟩
      cases hn : decodeStr vn <;> cases hts : mapListOpt decodeLinMemTerm ts <;>
        rw [hn, hts] at h <;> cases h
      simp [encodeLinMemBus, encodeStr_decodeStr hn,
        map_eq_of_mapListOpt encodeLinMemTerm decodeLinMemTerm @encodeLinMemTerm_decodeLinMemTerm hts]
    · cases h
  · cases h

theorem decodeColPair_encodeColPair (p : String × String) :
    decodeColPair (encodeColPair p) = some p := by
  cases p with
  | mk t c =>
    have h1 : cborTextEq (kText "table") (kText "table") = true := by decide
    have h2 : cborTextEq (kText "column") (kText "column") = true := by decide
    simp [encodeColPair, decodeColPair, h1, h2, decodeStr_encodeStr]

theorem encodeColPair_decodeColPair {cb : Dcbor.Cbor} {p : String × String}
    (h : decodeColPair cb = some p) : encodeColPair p = cb := by
  unfold decodeColPair at h
  split at h
  · rename_i k1 vt k2 vc
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨rfl, rfl⟩
      cases ht : decodeStr vt <;> cases hc : decodeStr vc <;> rw [ht, hc] at h <;> cases h
      simp [encodeColPair, encodeStr_decodeStr ht, encodeStr_decodeStr hc]
    · cases h
  · cases h

theorem decodeMidpoint_encodeMidpoint (m : Option (String × String)) :
    decodeMidpoint (encodeMidpoint m) = some m := by
  cases m with
  | none => rfl
  | some p =>
    have hDec := decodeColPair_encodeColPair p
    dsimp only [encodeMidpoint, encodeColPair] at hDec ⊢
    simp [decodeMidpoint, hDec]

theorem encodeMidpoint_decodeMidpoint {cb : Dcbor.Cbor} {m : Option (String × String)}
    (h : decodeMidpoint cb = some m) : encodeMidpoint m = cb := by
  cases cb with
  | bytes bs =>
    cases bs with
    | nil =>
      simp only [decodeMidpoint, Option.some.injEq] at h
      subst h; rfl
    | cons _ _ => cases h
  | map kvs =>
    simp only [decodeMidpoint, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact encodeColPair_decodeColPair hp
  | uint _ | nint _ | text _ | array _ => cases h

theorem decodeBeforeBound_encodeBeforeBound (b : EmitBeforeBound) :
    decodeBeforeBound (encodeBeforeBound b) = some b := by
  cases b with
  | mk n tbl sel lo up rt rc m =>
    have h1 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h2 : cborTextEq (kText "lower") (kText "lower") = true := by decide
    have h3 : cborTextEq (kText "range") (kText "range") = true := by decide
    have h4 : cborTextEq (kText "table") (kText "table") = true := by decide
    have h5 : cborTextEq (kText "upper") (kText "upper") = true := by decide
    have h6 : cborTextEq (kText "selector") (kText "selector") = true := by decide
    have h7 : cborTextEq (kText "multiplicity") (kText "multiplicity") = true := by decide
    simp [encodeBeforeBound, decodeBeforeBound, h1, h2, h3, h4, h5, h6, h7,
      decodeStr_encodeStr, decodeExpr_encodeExpr, decodeColPair_encodeColPair]

theorem encodeBeforeBound_decodeBeforeBound {cb : Dcbor.Cbor} {b : EmitBeforeBound}
    (h : decodeBeforeBound cb = some b) : encodeBeforeBound b = cb := by
  unfold decodeBeforeBound at h
  split at h
  · rename_i k1 vn k2 vlo k3 vrng k4 vtbl k5 vup k6 vsel k7 vm
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases hn : decodeStr vn <;> cases htbl : decodeStr vtbl <;>
        cases hsel : decodeExpr vsel <;> cases hlo : decodeExpr vlo <;>
        cases hup : decodeExpr vup <;> cases hrng : decodeColPair vrng <;>
        cases hm : decodeStr vm <;>
        rw [hn, htbl, hsel, hlo, hup, hrng, hm] at h <;> try (cases h)
      rename_i n tbl sel lo up rngPair m
      obtain ⟨rt, rc⟩ := rngPair
      simp [encodeBeforeBound, encodeStr_decodeStr hn, encodeStr_decodeStr htbl,
        encodeExpr_decodeExpr _ _ hsel, encodeExpr_decodeExpr _ _ hlo,
        encodeExpr_decodeExpr _ _ hup, encodeColPair_decodeColPair hrng, encodeStr_decodeStr hm]
    · cases h
  · cases h

theorem decodeKeccakCall_encodeKeccakCall (k : EmitKeccakCall) :
    decodeKeccakCall (encodeKeccakCall k) = some k := by
  cases k with
  | mk n var inp mid outp =>
    have h1 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h2 : cborTextEq (kText "input") (kText "input") = true := by decide
    have h3 : cborTextEq (kText "output") (kText "output") = true := by decide
    have h4 : cborTextEq (kText "variant") (kText "variant") = true := by decide
    have h5 : cborTextEq (kText "midpoint") (kText "midpoint") = true := by decide
    simp [encodeKeccakCall, decodeKeccakCall, h1, h2, h3, h4, h5,
      decodeStr_encodeStr, decodeColPair_encodeColPair, decodeMidpoint_encodeMidpoint]

theorem encodeKeccakCall_decodeKeccakCall {cb : Dcbor.Cbor} {k : EmitKeccakCall}
    (h : decodeKeccakCall cb = some k) : encodeKeccakCall k = cb := by
  unfold decodeKeccakCall at h
  split at h
  · rename_i k1 vn k2 vin k3 vout k4 vvar k5 vmid
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases hn : decodeStr vn <;> cases hvar : decodeStr vvar <;>
        cases hin : decodeColPair vin <;> cases hmid : decodeMidpoint vmid <;>
        cases hout : decodeColPair vout <;>
        rw [hn, hvar, hin, hmid, hout] at h <;> cases h
      simp [encodeKeccakCall, encodeStr_decodeStr hn, encodeStr_decodeStr hvar,
        encodeColPair_decodeColPair hin, encodeMidpoint_decodeMidpoint hmid,
        encodeColPair_decodeColPair hout]
    · cases h
  · cases h

theorem decodeEvalPoly_encodeEvalPoly (ep : EmitEvalPoly) :
    decodeEvalPoly (encodeEvalPoly ep) = some ep := by
  cases ep with
  | mk t w e v =>
    have h1 : cborTextEq (kText "table") (kText "table") = true := by decide
    have h2 : cborTextEq (kText "value") (kText "value") = true := by decide
    have h3 : cborTextEq (kText "weight") (kText "weight") = true := by decide
    have h4 : cborTextEq (kText "exponent") (kText "exponent") = true := by decide
    simp [encodeEvalPoly, decodeEvalPoly, h1, h2, h3, h4, decodeStr_encodeStr, decodeExpr_encodeExpr]

theorem encodeEvalPoly_decodeEvalPoly {cb : Dcbor.Cbor} {ep : EmitEvalPoly}
    (h : decodeEvalPoly cb = some ep) : encodeEvalPoly ep = cb := by
  unfold decodeEvalPoly at h
  split at h
  · rename_i k1 vt k2 vv k3 vw k4 ve
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      cases ht : decodeStr vt <;> cases hv : decodeExpr vv <;> cases hw : decodeStr vw <;>
        cases he : decodeStr ve <;> rw [ht, hv, hw, he] at h <;> cases h
      simp [encodeEvalPoly, encodeStr_decodeStr ht, encodeExpr_decodeExpr _ _ hv,
        encodeStr_decodeStr hw, encodeStr_decodeStr he]
    · cases h
  · cases h

theorem decodeEvalFactor_encodeEvalFactor (f : Option EmitEvalPoly) :
    decodeEvalFactor (encodeEvalFactor f) = some f := by
  cases f with
  | none => rfl
  | some ep =>
    simp only [encodeEvalFactor, encodeEvalPoly, decodeEvalFactor]
    rw [← encodeEvalPoly, decodeEvalPoly_encodeEvalPoly]; rfl

theorem encodeEvalFactor_decodeEvalFactor {cb : Dcbor.Cbor} {f : Option EmitEvalPoly}
    (h : decodeEvalFactor cb = some f) : encodeEvalFactor f = cb := by
  cases cb with
  | bytes bs =>
    cases bs with
    | nil => simp only [decodeEvalFactor, Option.some.injEq] at h; subst h; rfl
    | cons _ _ => cases h
  | map kvs =>
    simp only [decodeEvalFactor] at h
    cases hp : decodeEvalPoly (.map kvs) <;> rw [hp] at h
    · cases h
    · simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact encodeEvalPoly_decodeEvalPoly hp
  | uint _ | nint _ | text _ | array _ => cases h

theorem decodeEvalTerm_encodeEvalTerm (tm : EmitEvalTerm) :
    decodeEvalTerm (encodeEvalTerm tm) = some tm := by
  cases tm with
  | mk c sh f ep =>
    have h1 : cborTextEq (kText "poly") (kText "poly") = true := by decide
    have h2 : cborTextEq (kText "coeff") (kText "coeff") = true := by decide
    have h3 : cborTextEq (kText "shift") (kText "shift") = true := by decide
    have h4 : cborTextEq (kText "factor") (kText "factor") = true := by decide
    simp [encodeEvalTerm, decodeEvalTerm, h1, h2, h3, h4, decodeEvalPoly_encodeEvalPoly,
      decodeEvalFactor_encodeEvalFactor]

theorem encodeEvalTerm_decodeEvalTerm {cb : Dcbor.Cbor} {tm : EmitEvalTerm}
    (h : decodeEvalTerm cb = some tm) : encodeEvalTerm tm = cb := by
  unfold decodeEvalTerm at h
  split at h
  · rename_i k1 vp k2 c k3 sh k4 vf
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      cases hp : decodeEvalPoly vp <;> cases hf : decodeEvalFactor vf <;> rw [hp, hf] at h <;> cases h
      simp [encodeEvalTerm, encodeEvalPoly_decodeEvalPoly hp, encodeEvalFactor_decodeEvalFactor hf]
    · cases h
  · cases h

theorem decodeEvalCheck_encodeEvalCheck (e : EmitEvalCheck) :
    decodeEvalCheck (encodeEvalCheck e) = some e := by
  cases e with
  | mk n ts =>
    have h1 : cborTextEq (kText "name") (kText "name") = true := by decide
    have h2 : cborTextEq (kText "terms") (kText "terms") = true := by decide
    simp [encodeEvalCheck, decodeEvalCheck, h1, h2, decodeStr_encodeStr,
      mapListOpt_map_id encodeEvalTerm decodeEvalTerm decodeEvalTerm_encodeEvalTerm]

theorem encodeEvalCheck_decodeEvalCheck {cb : Dcbor.Cbor} {e : EmitEvalCheck}
    (h : decodeEvalCheck cb = some e) : encodeEvalCheck e = cb := by
  unfold decodeEvalCheck at h
  split at h
  · rename_i k1 vn k2 ts
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨rfl, rfl⟩
      cases hn : decodeStr vn <;> cases ht : mapListOpt decodeEvalTerm ts <;> rw [hn, ht] at h <;> cases h
      simp [encodeEvalCheck, encodeStr_decodeStr hn,
        map_eq_of_mapListOpt encodeEvalTerm decodeEvalTerm @encodeEvalTerm_decodeEvalTerm ht]
    · cases h
  · cases h

/-- `decodeDescriptorCore` inverts the encoding without a second phase. -/
theorem decodeDescriptorCore_encode (d : CanonicalDescriptor) (hsp : d.secondPhase = none) :
    decodeDescriptorCore (.map (descriptorHead d ++ descriptorTail d)) = some d := by
  cases d with
  | mk t g p b bb kc es sp =>
    cases hsp
    have h1 : cborTextEq (kText "tables") (kText "tables") = true := by decide
    have h2 : cborTextEq (kText "version") (kText "version") = true := by decide
    have h3 : cborTextEq (kText "poly_gates") (kText "poly_gates") = true := by decide
    have h4 : cborTextEq (kText "logup_pulls") (kText "logup_pulls") = true := by decide
    have h5 : cborTextEq (kText "linmem_buses") (kText "linmem_buses") = true := by decide
    have h6 : cborTextEq (kText "before_bounds") (kText "before_bounds") = true := by decide
    have h7 : cborTextEq (kText "keccak_gkr_calls") (kText "keccak_gkr_calls") = true := by decide
    have he : cborTextEq (kText "eval_checks") (kText "eval_checks") = true := by decide
    cases es with
    | nil =>
      simp [descriptorHead, descriptorTail, decodeDescriptorCore, h1, h2, h3, h4, h5, h6, h7,
        mapListOpt_map_id encodeTable decodeTable decodeTable_encodeTable,
        mapListOpt_map_id encodePolyGate decodePolyGate decodePolyGate_encodePolyGate,
        mapListOpt_map_id encodeLogUpPull decodeLogUpPull decodeLogUpPull_encodeLogUpPull,
        mapListOpt_map_id encodeLinMemBus decodeLinMemBus decodeLinMemBus_encodeLinMemBus,
        mapListOpt_map_id encodeBeforeBound decodeBeforeBound decodeBeforeBound_encodeBeforeBound,
        mapListOpt_map_id encodeKeccakCall decodeKeccakCall decodeKeccakCall_encodeKeccakCall]
    | cons e es =>
      have hm := mapListOpt_map_id encodeEvalCheck decodeEvalCheck decodeEvalCheck_encodeEvalCheck (e :: es)
      simp only [List.map_cons] at hm
      simp [descriptorHead, descriptorTail, decodeDescriptorCore, h1, h2, h3, h4, h5, h6, h7, he, hm,
        mapListOpt_map_id encodeTable decodeTable decodeTable_encodeTable,
        mapListOpt_map_id encodePolyGate decodePolyGate decodePolyGate_encodePolyGate,
        mapListOpt_map_id encodeLogUpPull decodeLogUpPull decodeLogUpPull_encodeLogUpPull,
        mapListOpt_map_id encodeLinMemBus decodeLinMemBus decodeLinMemBus_encodeLinMemBus,
        mapListOpt_map_id encodeBeforeBound decodeBeforeBound decodeBeforeBound_encodeBeforeBound,
        mapListOpt_map_id encodeKeccakCall decodeKeccakCall decodeKeccakCall_encodeKeccakCall]

/-- What `decodeDescriptorCore` accepts has no second phase and is its encoding. -/
theorem decodeDescriptorCore_sound {cb : Dcbor.Cbor} {d : CanonicalDescriptor}
    (h : decodeDescriptorCore cb = some d) :
    d.secondPhase = none ∧ Dcbor.Cbor.map (descriptorHead d ++ descriptorTail d) = cb := by
  unfold decodeDescriptorCore at h
  split at h
  · rename_i k1 tbls k2 k3 gates k4 pulls k5 buses k6 befs k7 keccs
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases ht : mapListOpt decodeTable tbls <;>
        cases hg : mapListOpt decodePolyGate gates <;>
        cases hp : mapListOpt decodeLogUpPull pulls <;>
        cases hb : mapListOpt decodeLinMemBus buses <;>
        cases hbb : mapListOpt decodeBeforeBound befs <;>
        cases hkc : mapListOpt decodeKeccakCall keccs <;>
        rw [ht, hg, hp, hb, hbb, hkc] at h <;> cases h
      exact ⟨rfl, by simp [descriptorHead, descriptorTail,
        map_eq_of_mapListOpt encodeTable decodeTable @encodeTable_decodeTable ht,
        map_eq_of_mapListOpt encodePolyGate decodePolyGate @encodePolyGate_decodePolyGate hg,
        map_eq_of_mapListOpt encodeLogUpPull decodeLogUpPull @encodeLogUpPull_decodeLogUpPull hp,
        map_eq_of_mapListOpt encodeLinMemBus decodeLinMemBus @encodeLinMemBus_decodeLinMemBus hb,
        map_eq_of_mapListOpt encodeBeforeBound decodeBeforeBound @encodeBeforeBound_decodeBeforeBound hbb,
        map_eq_of_mapListOpt encodeKeccakCall decodeKeccakCall @encodeKeccakCall_decodeKeccakCall hkc]⟩
    · cases h
  · rename_i k1 tbls k2 k3 gates ke ev evs k4 pulls k5 buses k6 befs k7 keccs
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases ht : mapListOpt decodeTable tbls <;>
        cases hg : mapListOpt decodePolyGate gates <;>
        cases hp : mapListOpt decodeLogUpPull pulls <;>
        cases hb : mapListOpt decodeLinMemBus buses <;>
        cases hbb : mapListOpt decodeBeforeBound befs <;>
        cases hkc : mapListOpt decodeKeccakCall keccs <;>
        cases hes : mapListOpt decodeEvalCheck (ev :: evs) <;>
        rw [ht, hg, hp, hb, hbb, hkc, hes] at h <;> cases h
      rename_i es
      have hmap := map_eq_of_mapListOpt encodeEvalCheck decodeEvalCheck @encodeEvalCheck_decodeEvalCheck hes
      cases es with
      | nil => cases hmap
      | cons e es =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        obtain ⟨rfl, rfl⟩ := hmap
        exact ⟨rfl, by simp [descriptorHead, descriptorTail,
          map_eq_of_mapListOpt encodeTable decodeTable @encodeTable_decodeTable ht,
          map_eq_of_mapListOpt encodePolyGate decodePolyGate @encodePolyGate_decodePolyGate hg,
          map_eq_of_mapListOpt encodeLogUpPull decodeLogUpPull @encodeLogUpPull_decodeLogUpPull hp,
          map_eq_of_mapListOpt encodeLinMemBus decodeLinMemBus @encodeLinMemBus_decodeLinMemBus hb,
          map_eq_of_mapListOpt encodeBeforeBound decodeBeforeBound @encodeBeforeBound_decodeBeforeBound hbb,
          map_eq_of_mapListOpt encodeKeccakCall decodeKeccakCall @encodeKeccakCall_decodeKeccakCall hkc]⟩
    · cases h
  · cases h

theorem decodeSecondPhase_encodeSecondPhase (sp : SecondPhase) :
    decodeSecondPhase (encodeSecondPhase sp) = some sp := by
  cases sp with
  | mk c cols =>
    have h1 : cborTextEq (kText "columns") (kText "columns") = true := by decide
    have h2 : cborTextEq (kText "challenge") (kText "challenge") = true := by decide
    simp [encodeSecondPhase, decodeSecondPhase, h1, h2, decodeStr_encodeStr,
      mapListOpt_map_id encodeColPair decodeColPair decodeColPair_encodeColPair]

theorem encodeSecondPhase_decodeSecondPhase {cb : Dcbor.Cbor} {sp : SecondPhase}
    (h : decodeSecondPhase cb = some sp) : encodeSecondPhase sp = cb := by
  unfold decodeSecondPhase at h
  split at h
  · rename_i k1 cs k2 vc
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cborTextEq_iff_kText] at hk
      rcases hk with ⟨rfl, rfl⟩
      cases hc : mapListOpt decodeColPair cs <;> cases hv : decodeStr vc <;> rw [hc, hv] at h <;> cases h
      simp [encodeSecondPhase, encodeStr_decodeStr hv,
        map_eq_of_mapListOpt encodeColPair decodeColPair @encodeColPair_decodeColPair hc]
    · cases h
  · cases h

/-- The head always ends with the `linmem_buses` entry. -/
theorem descriptorHead_last (d : CanonicalDescriptor) :
    ∃ pre, descriptorHead d =
      pre ++ [(kText "linmem_buses", .array (d.linmemBuses.map encodeLinMemBus))] := by
  refine ⟨[(kText "tables", .array (d.tables.map encodeTable)),
      (kText "version", .uint 1),
      (kText "poly_gates", .array (d.polyGates.map encodePolyGate))] ++
      (match d.evalChecks with
       | [] => []
       | es => [(kText "eval_checks", .array (es.map encodeEvalCheck))]) ++
      [(kText "logup_pulls", .array (d.logupPulls.map encodeLogUpPull))], ?_⟩
  simp [descriptorHead]

/-- **AST-Level Roundtrip (`decodeDescriptor_encodeDescriptor`)**:
    Every `CanonicalDescriptor` decodes uniquely from its `Dcbor.Cbor` AST representation. -/
theorem decodeDescriptor_encodeDescriptor (d : CanonicalDescriptor) :
    decodeDescriptor (encodeDescriptor d) = some d := by
  have hlm : cborTextEq (kText "linmem_buses") (kText "second_phase") = false := by decide
  have hsp : cborTextEq (kText "second_phase") (kText "second_phase") = true := by decide
  obtain ⟨t, g, p, b, bb, kc, es, sp'⟩ := d
  cases sp' with
  | none =>
    have hcore := decodeDescriptorCore_encode ⟨t, g, p, b, bb, kc, es, none⟩ rfl
    obtain ⟨pre, hpre⟩ := descriptorHead_last ⟨t, g, p, b, bb, kc, es, none⟩
    simp only [encodeDescriptor, secondPhaseEntry, List.append_nil]
    unfold decodeDescriptor
    rw [hpre] at hcore ⊢
    simp only [descriptorTail] at hcore ⊢
    simp only [List.append_assoc, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append] at hcore ⊢
    simp only [hlm, Bool.false_eq_true, ite_false]
    exact hcore
  | some sp =>
    have hcore := decodeDescriptorCore_encode ⟨t, g, p, b, bb, kc, es, none⟩ rfl
    have hh : descriptorHead ⟨t, g, p, b, bb, kc, es, some sp⟩
        = descriptorHead ⟨t, g, p, b, bb, kc, es, none⟩ := rfl
    simp only [encodeDescriptor, secondPhaseEntry]
    unfold decodeDescriptor
    rw [hh]
    simp only [descriptorTail] at hcore ⊢
    simp only [List.append_assoc, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, hsp, ite_true, List.reverse_reverse,
      decodeSecondPhase_encodeSecondPhase, hcore]

/-- **AST-Level Canonicity (`encodeDescriptor_decodeDescriptor`)**:
    Every `Dcbor.Cbor` value accepted by `decodeDescriptor` re-encodes identically. -/
theorem encodeDescriptor_decodeDescriptor {cb : Dcbor.Cbor} {d : CanonicalDescriptor}
    (h : decodeDescriptor cb = some d) : encodeDescriptor d = cb := by
  have core : ∀ cb' d', decodeDescriptorCore cb' = some d' → encodeDescriptor d' = cb' := by
    intro cb' d' h'
    obtain ⟨hn, he⟩ := decodeDescriptorCore_sound h'
    simp [encodeDescriptor, hn, secondPhaseEntry, he]
  unfold decodeDescriptor at h
  split at h
  · rename_i kvs
    split at h
    · rename_i e7 e6 k v rest hr
      split at h
      · rename_i hk
        rw [cborTextEq_iff_kText] at hk
        subst hk
        cases hs : decodeSecondPhase v <;>
          cases hc : decodeDescriptorCore (.map (rest.reverse ++ [e6, e7])) <;> rw [hs, hc] at h <;> cases h
        rename_i sp d0
        obtain ⟨hn, he⟩ := decodeDescriptorCore_sound hc
        have hkvs : kvs = rest.reverse ++ [(kText "second_phase", v), e6, e7] := by
          rw [← List.reverse_reverse kvs, hr]; simp
        have hlen : (descriptorTail d0).length = [e6, e7].length := by simp [descriptorTail]
        have hsplit := List.append_inj' (Dcbor.Cbor.map.inj he) hlen
        rw [hkvs]
        simp only [encodeDescriptor, secondPhaseEntry, encodeSecondPhase_decodeSecondPhase hs]
        have h1 : descriptorHead { d0 with secondPhase := some sp } = descriptorHead d0 := rfl
        have h2 : descriptorTail { d0 with secondPhase := some sp } = descriptorTail d0 := rfl
        rw [h1, h2, hsplit.1, hsplit.2]
        simp
      · exact core _ _ h
    · exact core _ _ h
  · cases h


/-- **Wire-Level Roundtrip (`decodeDescriptorBytes_encodeDescriptorBytes`)**:
    Composes `Dcbor.decode_encode` with `decodeDescriptor_encodeDescriptor` directly on `.dsig.cbor` bytes! -/
theorem decodeDescriptorBytes_encodeDescriptorBytes (d : CanonicalDescriptor)
    (hWF : Dcbor.WF (encodeDescriptor d) = true) :
    decodeDescriptorBytes (encodeDescriptorBytes d) = some d := by
  unfold decodeDescriptorBytes encodeDescriptorBytes
  rw [Dcbor.decode_encode (encodeDescriptor d) hWF, Option.bind_some]
  exact decodeDescriptor_encodeDescriptor d

/-- **Wire-Level Canonicity & Injectivity (`encodeDescriptorBytes_decodeDescriptorBytes`)**:
    Composes `Dcbor.encode_decode` with `encodeDescriptor_decodeDescriptor`: any byte slice accepted
    by `decodeDescriptorBytes` is the unique RFC 8949 §4.2 canonical encoding of a well-formed descriptor. -/
theorem encodeDescriptorBytes_decodeDescriptorBytes {bs : List UInt8} {d : CanonicalDescriptor}
    (h : decodeDescriptorBytes bs = some d) :
    encodeDescriptorBytes d = bs ∧ Dcbor.WF (encodeDescriptor d) = true := by
  unfold decodeDescriptorBytes at h
  cases hDec : Dcbor.decode bs <;> rw [hDec] at h
  · cases h
  · rename_i cb
    simp only [Option.bind_some] at h
    obtain ⟨hEncCb, hWfCb⟩ := Dcbor.encode_decode bs cb hDec
    have hEqCb := encodeDescriptor_decodeDescriptor h
    unfold encodeDescriptorBytes
    rw [hEqCb]
    exact ⟨hEncCb, hWfCb⟩

set_option maxRecDepth 200000 in
/-- `theorem` (`falsifier_tampered_descriptor_cbor_rejected`):
    Swapping the first two map entries of an encoded `CanonicalDescriptor` violates RFC 8949 §4.2.1
    key order and is rejected on the wire by `decodeDescriptorBytes`! -/
theorem falsifier_tampered_descriptor_cbor_rejected :
    let d : CanonicalDescriptor := {
      tables := [{ name := "t", logRows := 1, columns := [.committed "x"] }]
      polyGates := [], logupPulls := [], linmemBuses := [], beforeBounds := [], keccakCalls := []
    }
    let tampered : Dcbor.Cbor := .map [
      (kText "version", .uint 1),
      (kText "tables", .array (d.tables.map encodeTable)),
      (kText "poly_gates", .array []),
      (kText "logup_pulls", .array []),
      (kText "linmem_buses", .array []),
      (kText "before_bounds", .array []),
      (kText "keccak_gkr_calls", .array [])
    ]
    decodeDescriptorBytes (encodeDescriptorBytes d) = some d ∧
    (decodeDescriptorBytes (Dcbor.enc tampered)).isNone = true := by
  dsimp +zetaDelta only
  exact ⟨decodeDescriptorBytes_encodeDescriptorBytes _ (by decide), by decide⟩

end Dsig.Ir
