import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Emit.DcborEmit
import Dsig.Datalog.Positive

/-! # `datalog`: a goal fact is in the least model of a positive program

`compileDatalogDescriptor c` compiles a positive Datalog program (`Dsig.Datalog.Positive`) into a
descriptor whose satisfying assignments are derivations of a public goal fact from a public EDB
(`Dsig.Emit.Datalog.Sound.compileDatalogDescriptor_sound`).

## Tables

`fact` (`2^logRows` rows): every row is either an EDB row (public `edb = 1`, with public fact
`erel`, `ea{j}`), a rule application (committed selector `r{i} = 1`), or inactive. Committed:
the variables `x{v}`, the row's fact `hr`, `h{j}`, its `rank`, and for each body slot `k` the
slot flag `b{k}`, the body fact `br{k}`, `ba{k}_{j}` and that fact's rank `q{k}`.

`goal` (2 rows, `sel = [1, 0]`): row 0 carries the public goal `grel`, `ga{j}` and the committed
inverse `inv` of `grel`.

`rng` (`2^logRange` rows): the range table of every bound.

## Checks

* `g{i}_*`: if `r{i} = 1`, the row's fact is rule `i`'s head under `x`, each of its body slots `k`
  is flagged (`b{k} = 1`) and holds body atom `k` under `x`.
* `e_*`: if `edb = 1`, the row's fact is its public EDB fact.
* `act`: `(1 - Σ_i r{i} - edb) · hr = 0`, so a row with `hr ≠ 0` is an EDB row or a rule row.
  Relation numbers are at least `1`, so every fact a body or the goal names has `hr ≠ 0`.
* `body{k}`: every flagged slot's `(br{k}, ba{k}_*, q{k})` is some row's `(hr, h*, rank)`.
* `lt{k}`: on flagged slots `q{k} < rank`, and `rank_range`: `rank < 2^logRange`. Ranks are
  therefore natural numbers below `2^logRange`, strictly decreasing along body edges.
* `goal`: the goal is some row's `(hr, h*)`; `goal_nz` forces `grel ≠ 0`.

The circuit costs `O(2^logRows · (R + slots · width))` gate terms for `R` rules. -/
namespace Dsig.Emit.Datalog

open Dsig.Ir
open Dsig.Piop
open Dsig.Datalog.Positive

set_option autoImplicit false

/-- A program and the dimensions of its circuit. -/
structure DatalogCircuit where
  prog : Program
  /-- Variables `x0 .. x{vars-1}` (rules number their variables from `0`). -/
  vars : Nat
  /-- Body atoms per rule, at most. -/
  slots : Nat
  logRows : Nat
  logRange : Nat
  deriving Repr, DecidableEq

/-- `Σ xs`, using the IR's arity rules (`add` needs two or more terms). -/
def sumE : List EmitExpr → EmitExpr
  | [] => .const 0
  | [x] => x
  | xs => .add xs

def ruleCol (i : Nat) : String := s!"r{i}"
def varCol (v : Nat) : String := s!"x{v}"
def hCol (j : Nat) : String := s!"h{j}"
def bCol (k : Nat) : String := s!"b{k}"
def brCol (k : Nat) : String := s!"br{k}"
def baCol (k j : Nat) : String := s!"ba{k}_{j}"
def qCol (k : Nat) : String := s!"q{k}"
def mCol (k : Nat) : String := s!"m{k}"
def eaCol (j : Nat) : String := s!"ea{j}"
def gaCol (j : Nat) : String := s!"ga{j}"
def nlCol (k : Nat) : String := s!"nl{k}"

def termExpr : Term → EmitExpr
  | .const c => .const c
  | .var v => .col (varCol v)

/-! ### Well-formedness -/

def termWf (vars : Nat) : Term → Bool
  | .const c => decide (c < p61)
  | .var v => decide (v < vars)

def atomWf (c : DatalogCircuit) (a : Atom) : Bool :=
  decide (1 ≤ a.rel) && decide (a.rel < p61) && decide (a.args.length ≤ c.prog.width) &&
    a.args.all (termWf c.vars)

/-- What the soundness theorem needs of the program; the parser establishes it. -/
def DatalogCircuit.wf (c : DatalogCircuit) : Bool :=
  c.prog.rules.all (fun r => atomWf c r.head && r.body.all (atomWf c) && decide (r.body.length ≤ c.slots)) &&
    decide (1 ≤ c.logRows ∧ c.logRows ≤ 24) && decide (1 ≤ c.logRange ∧ c.logRange ≤ 24)

/-! ### The descriptor -/

def hTuple (width : Nat) : List EmitExpr := (List.range width).map fun j => .col (hCol j)

def factTable (c : DatalogCircuit) : EmitTable :=
  let w := c.prog.width
  { name := "fact"
    logRows := c.logRows
    columns :=
      [.pubCol "edb", .pubCol "erel"] ++ (List.range w).map (fun j => .pubCol (eaCol j)) ++
      (List.range c.prog.rules.length).map (fun i => .committed (ruleCol i)) ++
      (List.range c.vars).map (fun v => .committed (varCol v)) ++
      [.committed "hr", .committed "rank", .committed "mg"] ++
      (List.range w).map (fun j => .committed (hCol j)) ++
      (List.range c.slots).flatMap (fun k =>
        [.committed (bCol k), .committed (brCol k), .committed (qCol k), .committed (mCol k)] ++
        (List.range w).map fun j => .committed (baCol k j)) }

def goalTable (c : DatalogCircuit) : EmitTable :=
  { name := "goal"
    logRows := 1
    columns := [.preprocessedValues "sel" [1, 0], .pubCol "grel", .committed "inv"] ++
      (List.range c.prog.width).map (fun j => .pubCol (gaCol j)) }

def rngTable (c : DatalogCircuit) : EmitTable :=
  { name := "rng"
    logRows := c.logRange
    columns := [.preprocessedIndex "v", .committed "nr"] ++
      (List.range c.slots).map (fun k => .committed (nlCol k)) }

/-- `sel · e = 0` on the fact table. -/
def guarded (name sel : String) (e : EmitExpr) : EmitPolyGate :=
  { name := name, table := "fact", expr := .mul [.col sel, e] }

def bodyGates (width i k : Nat) (a : Atom) : List EmitPolyGate :=
  [guarded s!"g{i}_b{k}" (ruleCol i) (.sub (.const 1) (.col (bCol k))),
   guarded s!"g{i}_br{k}" (ruleCol i) (.sub (.col (brCol k)) (.const a.rel))] ++
  (List.range width).map fun j =>
    guarded s!"g{i}_ba{k}_{j}" (ruleCol i) (.sub (.col (baCol k j)) (termExpr (a.termAt j)))

def ruleGates (width i : Nat) (r : Rule) : List EmitPolyGate :=
  [guarded s!"g{i}_hr" (ruleCol i) (.sub (.col "hr") (.const r.head.rel))] ++
  (List.range width).map (fun j =>
    guarded s!"g{i}_h{j}" (ruleCol i) (.sub (.col (hCol j)) (termExpr (r.head.termAt j)))) ++
  (List.finRange r.body.length).flatMap fun k => bodyGates width i k.val (r.body.get k)

def edbGates (width : Nat) : List EmitPolyGate :=
  [guarded "e_hr" "edb" (.sub (.col "hr") (.col "erel"))] ++
  (List.range width).map fun j => guarded s!"e_h{j}" "edb" (.sub (.col (hCol j)) (.col (eaCol j)))

def actGate (rules : Nat) : EmitPolyGate :=
  { name := "act", table := "fact",
    expr := .mul [.sub (.const 1) (sumE ((List.range rules).map (fun i => .col (ruleCol i)) ++ [.col "edb"])),
      .col "hr"] }

def goalGate : EmitPolyGate :=
  { name := "goal_nz", table := "goal",
    expr := .mul [.col "sel", .sub (.mul [.col "grel", .col "inv"]) (.const 1)] }

def factBoolGates (c : DatalogCircuit) : List EmitPolyGate :=
  [mkBoolGate "bool_edb" "fact" "edb"] ++
  (List.range c.prog.rules.length).map (fun i => mkBoolGate s!"bool_r{i}" "fact" (ruleCol i)) ++
  (List.range c.slots).map (fun k => mkBoolGate s!"bool_b{k}" "fact" (bCol k))

def bodyPull (width k : Nat) : EmitLogUpPull :=
  { name := s!"body{k}", source := "fact", target := "fact", selector := .col (bCol k),
    multiplicity := mCol k,
    sourceTuple := .col (brCol k) :: (List.range width).map (fun j => .col (baCol k j)) ++ [.col (qCol k)]
    targetTuple := .col "hr" :: hTuple width ++ [.col "rank"] }

def goalPull (width : Nat) : EmitLogUpPull :=
  { name := "goal", source := "goal", target := "fact", selector := .col "sel", multiplicity := "mg",
    sourceTuple := .col "grel" :: (List.range width).map (fun j => .col (gaCol j))
    targetTuple := .col "hr" :: hTuple width }

def rankBound : EmitBeforeBound :=
  { name := "rank_range", table := "fact", selector := .const 1, lower := .const 0,
    upper := .add [.col "rank", .const 1], rangeTable := "rng", rangeColumn := "v", multiplicity := "nr" }

def ltBound (k : Nat) : EmitBeforeBound :=
  { name := s!"lt{k}", table := "fact", selector := .col (bCol k), lower := .col (qCol k),
    upper := .col "rank", rangeTable := "rng", rangeColumn := "v", multiplicity := nlCol k }

def compileDatalogDescriptor (c : DatalogCircuit) : CanonicalDescriptor :=
  let w := c.prog.width
  { tables := [factTable c, goalTable c, rngTable c]
    polyGates := factBoolGates c ++ [actGate c.prog.rules.length] ++ edbGates w ++
      (List.finRange c.prog.rules.length).flatMap (fun i => ruleGates w i.val (c.prog.rules.get i)) ++
      [goalGate]
    logupPulls := (List.range c.slots).map (bodyPull w) ++ [goalPull w]
    linmemBuses := []
    beforeBounds := rankBound :: (List.range c.slots).map ltBound
    keccakCalls := [] }

/-! ### The relation's public inputs, read from an assignment -/

/-- The facts of the rows with `edb = 1`. -/
def edbFacts (c : DatalogCircuit) (pub : TableAssignment) : List Fact :=
  (List.range (1 <<< c.logRows)).filterMap fun r =>
    if (pub "fact" "edb" r).val = 1 then
      some ((pub "fact" "erel" r).val, (List.range c.prog.width).map fun j => (pub "fact" (eaCol j) r).val)
    else none

def goalFact (c : DatalogCircuit) (pub : TableAssignment) : Fact :=
  ((pub "goal" "grel" 0).val, (List.range c.prog.width).map fun j => (pub "goal" (gaCol j) 0).val)

/-! ## The `.dl` surface syntax

A subset of Soufflé:

```
// line comments with `//` or `#`
.decl edge(a: number, b: number)
.decl path(a: number, b: number)
.circuit log_rows 4 log_range 5
path(x, y) :- edge(x, y).
path(x, z) :- path(x, y), edge(y, z).
```

Relations are numbered `1, 2, ..` in declaration order. A term is a natural literal, a variable
(an identifier) or `_` (a fresh variable). Every head variable must occur in the body. Negation
(`!`), arithmetic, constraints and other directives are rejected. -/

inductive Tok where
  | ident (s : String)
  | num (n : Nat)
  | directive (s : String)
  | lparen | rparen | comma | period | colon | turnstile | bang
  deriving Repr, DecidableEq

private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Tokens with their line numbers. -/
partial def tokenize (cs : List Char) (line : Nat := 1) (acc : Array (Tok × Nat) := #[]) :
    Except String (Array (Tok × Nat)) :=
  match cs with
  | [] => pure acc
  | '\n' :: rest => tokenize rest (line + 1) acc
  | c :: rest =>
    if c == ' ' || c == '\t' || c == '\r' then tokenize rest line acc
    else if c == '#' || (c == '/' && rest.head? == some '/') then
      tokenize (rest.dropWhile (· != '\n')) line acc
    else if c == '(' then tokenize rest line (acc.push (.lparen, line))
    else if c == ')' then tokenize rest line (acc.push (.rparen, line))
    else if c == ',' then tokenize rest line (acc.push (.comma, line))
    else if c == '!' then tokenize rest line (acc.push (.bang, line))
    else if c == ':' then
      if rest.head? == some '-' then tokenize rest.tail line (acc.push (.turnstile, line))
      else tokenize rest line (acc.push (.colon, line))
    else if c == '.' then
      match rest with
      | d :: _ =>
        if isIdStart d then
          let name := rest.takeWhile isIdChar
          tokenize (rest.drop name.length) line (acc.push (.directive (String.ofList name), line))
        else tokenize rest line (acc.push (.period, line))
      | [] => tokenize rest line (acc.push (.period, line))
    else if c.isDigit then
      let ds := cs.takeWhile Char.isDigit
      tokenize (cs.drop ds.length) line
        (acc.push (.num (ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0), line))
    else if isIdStart c then
      let name := cs.takeWhile isIdChar
      tokenize (cs.drop name.length) line (acc.push (.ident (String.ofList name), line))
    else throw s!"line {line}: unexpected character '{c}'"

/-- A parsed rule before variables are numbered: atoms over named terms. -/
inductive STerm where
  | num (n : Nat)
  | name (s : String)
  | wild
  deriving Repr, DecidableEq

structure SAtom where
  rel : String
  args : List STerm
  line : Nat
  /-- Written `!rel(...)`. -/
  neg : Bool := false
  deriving Repr

structure Decl where
  name : String
  arity : Nat
  deriving Repr, Inhabited

structure Surface where
  decls : Array Decl := #[]
  rules : Array (SAtom × List SAtom) := #[]
  /-- The `.circuit key value …` pairs. -/
  circuit : Option (List (String × Nat)) := none
  deriving Repr

abbrev Toks := List (Tok × Nat)

private def lineOf : Toks → Nat
  | (_, l) :: _ => l
  | [] => 0

private def expect (t : Tok) (what : String) : Toks → Except String Toks
  | (t', _) :: rest => if t' == t then pure rest else throw s!"expected {what}"
  | [] => throw s!"expected {what} at end of input"

private def sepBy {α : Type} (item : Toks → Except String (α × Toks)) (close : Tok) :
    Nat → Toks → List α → Except String (List α × Toks)
  | 0, _, _ => throw "argument list too long"
  | fuel + 1, ts, acc => do
    let (x, ts) ← item ts
    match ts with
    | (.comma, _) :: rest => sepBy item close fuel rest (acc ++ [x])
    | (t, _) :: rest => if t == close then pure (acc ++ [x], rest) else throw s!"line {lineOf ts}: expected , or )"
    | [] => throw "unexpected end of input in a list"

private def parseTerm : Toks → Except String (STerm × Toks)
  | (.num n, _) :: rest => pure (.num n, rest)
  | (.ident "_", _) :: rest => pure (.wild, rest)
  | (.ident s, _) :: rest => pure (.name s, rest)
  | ts => throw s!"line {lineOf ts}: expected a number, variable or _"

private def parsePlainAtom : Toks → Except String (SAtom × Toks)
  | (.ident r, l) :: (.lparen, _) :: (.rparen, _) :: rest => pure (⟨r, [], l, false⟩, rest)
  | (.ident r, l) :: (.lparen, _) :: rest => do
    let (args, rest) ← sepBy parseTerm .rparen 4096 rest []
    pure (⟨r, args, l, false⟩, rest)
  | ts => throw s!"line {lineOf ts}: expected an atom `rel(...)`"

private def parseAtom : Toks → Except String (SAtom × Toks)
  | (.bang, _) :: rest => do
    let (a, rest) ← parsePlainAtom rest
    pure ({ a with neg := true }, rest)
  | ts => parsePlainAtom ts

private def parseCircuitPairs : Nat → Toks → List (String × Nat) → List (String × Nat) × Toks
  | fuel + 1, (.ident k, _) :: (.num v, _) :: rest, acc => parseCircuitPairs fuel rest (acc ++ [(k, v)])
  | _, ts, acc => (acc, ts)

private def parseParam : Toks → Except String (String × Toks)
  | (.ident n, _) :: (.colon, _) :: (.ident "number", _) :: rest => pure (n, rest)
  | (.ident _, _) :: (.colon, l) :: _ => throw s!"line {l}: only the type `number` is supported"
  | ts => throw s!"line {lineOf ts}: expected `name: number`"

private def parseItems : Nat → Toks → Surface → Except String Surface
  | 0, _, _ => throw "program too long"
  | _, [], s => pure s
  | fuel + 1, (.directive "decl", l) :: (.ident name, _) :: (.lparen, _) :: rest, s => do
    let (ps, rest) ← match rest with
      | (.rparen, _) :: rest => pure ([], rest)
      | _ => sepBy parseParam .rparen 4096 rest []
    if s.decls.any (·.name == name) then throw s!"line {l}: relation {name} declared twice"
    unless allUniqueStrings ps do throw s!"line {l}: {name} repeats a parameter name"
    parseItems fuel rest { s with decls := s.decls.push ⟨name, ps.length⟩ }
  | fuel + 1, (.directive "circuit", l) :: rest, s => do
    if s.circuit.isSome then throw s!"line {l}: .circuit given twice"
    let (pairs, rest) := parseCircuitPairs (rest.length + 1) rest []
    if pairs.isEmpty then throw s!"line {l}: expected `.circuit <key> <n> …`"
    unless allUniqueStrings (pairs.map (·.1)) do throw s!"line {l}: .circuit repeats a key"
    parseItems fuel rest { s with circuit := some pairs }
  | _, (.directive d, l) :: _, _ => throw s!"line {l}: unsupported directive .{d}"
  | fuel + 1, ts, s => do
    let (head, rest) ← parseAtom ts
    if head.neg then throw s!"line {head.line}: a head cannot be negated"
    match rest with
    | (.period, _) :: rest => parseItems fuel rest { s with rules := s.rules.push (head, []) }
    | (.turnstile, _) :: rest =>
      let (body, rest) ← sepBy parseAtom .period 4096 rest []
      parseItems fuel rest { s with rules := s.rules.push (head, body) }
    | _ => throw s!"line {head.line}: expected `.` or `:-` after the head"

/-- Number a rule's variables by first occurrence, body first; `_` gets a fresh number. -/
def numberTerms (names : List String) : List STerm → List String × List Term
  | [] => (names, [])
  | .num n :: ts => let (ns, rest) := numberTerms names ts; (ns, .const n :: rest)
  | .wild :: ts =>
    let v := names.length
    let (ns, rest) := numberTerms (names ++ ["_"]) ts
    (ns, .var v :: rest)
  | .name x :: ts =>
    match names.idxOf? x with
    | some v => let (ns, rest) := numberTerms names ts; (ns, .var v :: rest)
    | none =>
      let v := names.length
      let (ns, rest) := numberTerms (names ++ [x]) ts
      (ns, .var v :: rest)

def resolveAtom (decls : Array Decl) (names : List String) (a : SAtom) :
    Except String (List String × Atom) := do
  let some i := decls.findIdx? (·.name == a.rel) | throw s!"line {a.line}: undeclared relation {a.rel}"
  unless decls[i]!.arity == a.args.length do
    throw s!"line {a.line}: {a.rel} has arity {decls[i]!.arity}, not {a.args.length}"
  for t in a.args do
    if let .num n := t then
      unless n < p61 do throw s!"line {a.line}: constant {n} is not below the field modulus"
  let (ns, terms) := numberTerms names a.args
  pure (ns, ⟨i + 1, terms⟩)

private def resolveRule (decls : Array Decl) (head : SAtom) (body : List SAtom) :
    Except String (Rule × Nat) := do
  let mut names : List String := []
  let mut atoms : List Atom := []
  for a in body do
    if a.neg then
      throw s!"line {a.line}: negation needs the stratified certificate (`dsig-emit stratified`)"
    let (ns, atom) ← resolveAtom decls names a
    names := ns
    atoms := atoms ++ [atom]
  let bodyVars := names.length
  if head.args.contains .wild then throw s!"line {head.line}: `_` in a head"
  let (ns, h) ← resolveAtom decls names head
  unless ns.length == bodyVars do
    throw s!"line {head.line}: head variable not bound by the body (rules must be range-restricted)"
  pure (⟨h, atoms⟩, bodyVars)

structure DatalogSpec where
  circuit : DatalogCircuit
  /-- Declared relations in number order, with their arities. -/
  relations : List (String × Nat)
  deriving Repr

/-- Tokens, declarations, rules and `.circuit` pairs of a `.dl` file. -/
def parseSurface (text : String) : Except String Surface := do
  let toks ← tokenize text.toList
  let s ← parseItems (toks.size + 1) toks.toList {}
  if s.decls.isEmpty then throw "no .decl"
  pure s

/-- The value of `.circuit` key `k`, refusing keys outside `keys`. -/
def circuitKey (s : Surface) (keys : List String) (k : String) : Except String Nat := do
  let some pairs := s.circuit | throw "missing .circuit"
  for (k', _) in pairs do
    unless keys.contains k' do throw s!".circuit: unknown key {k'}"
  match pairs.find? (·.1 == k) with
  | some (_, v) => pure v
  | none => throw s!".circuit: missing {k}"

def parseDatalog (text : String) : Except String DatalogSpec := do
  let s ← parseSurface text
  let logRows ← circuitKey s ["log_rows", "log_range"] "log_rows"
  let logRange ← circuitKey s ["log_rows", "log_range"] "log_range"
  let mut rules : List Rule := []
  let mut vars := 0
  for (h, b) in s.rules do
    let (r, nv) ← resolveRule s.decls h b
    rules := rules ++ [r]
    vars := max vars nv
  if rules.isEmpty then throw "no rules"
  let c : DatalogCircuit :=
    { prog := ⟨s.decls.foldl (fun m d => max m d.arity) 0, rules⟩
      vars := vars
      slots := rules.foldl (fun m r => max m r.body.length) 0
      logRows := logRows, logRange := logRange }
  unless 1 ≤ logRows ∧ logRows ≤ 24 ∧ 1 ≤ logRange ∧ logRange ≤ 24 do
    throw "log_rows and log_range must be in 1..=24"
  unless c.wf do throw "internal: parsed program is not well-formed"
  pure ⟨c, s.decls.toList.map fun d => (d.name, d.arity)⟩

/-! ### The program manifest the Rust witness builder reads

The parser stays in Lean: `dsig-emit datalog` writes the resolved program next to the
descriptor as whitespace-separated numbers.

```
dlprog v1
width <w> vars <v> slots <s> log_rows <n> log_range <n>
rel <id> <name> <arity>          (one per relation)
rule <nbody> <atom> <atom> ...   (head first; atom = <rel> <nargs> <term>*, term = c<n> | v<n>)
``` -/

private def termText : Term → String
  | .const n => s!"c{n}"
  | .var v => s!"v{v}"

private def atomText (a : Atom) : String :=
  " ".intercalate ([toString a.rel, toString a.args.length] ++ a.args.map termText)

/-- Domain of the manifest pin (`TurboSHAKE256`), distinct from the descriptor pin's `0x21`. -/
def manifestPinDomain : UInt8 := 0x23

def DatalogSpec.manifest (s : DatalogSpec) : String :=
  let c := s.circuit
  let rels := (s.relations.zipIdx.map fun ((n, a), i) => s!"rel {i + 1} {n} {a}\n")
  let rules := c.prog.rules.map fun r =>
    s!"rule {r.body.length} " ++ " ".intercalate ((r.head :: r.body).map atomText) ++ "\n"
  s!"dlprog v1\nwidth {c.prog.width} vars {c.vars} slots {c.slots} log_rows {c.logRows} log_range {c.logRange}\n" ++
    String.join rels ++ String.join rules

/-- The manifest's pin: a loader takes it next to the descriptor's pin, so the program it reads is
the one `dsig-emit datalog` compiled from the same `.dl` file. -/
def DatalogSpec.manifestPin (s : DatalogSpec) : String :=
  byteListToHexLower (turboShake256List s.manifest.toUTF8.data.toList manifestPinDomain 32)

/-! ## The canonical witness

`buildDatalogWitness c edb goal` derives facts in rounds (round `t` fires every rule on the facts
known before it, in rule order, then body-atom order, then known-fact order, and gives new facts
rank `t`) until the goal is known, then lays out the EDB rows in input order followed by the
goal's derivation in derivation order. `crates/dsig-certs/src/datalog.rs` reproduces it. -/

structure Known where
  fact : Fact
  rank : Nat
  /-- Rule number, variable values and known-fact indices of the body; `none` for EDB facts. -/
  just : Option (Nat × List Nat × List Nat)
  deriving Repr, Inhabited

def matchAtom (width : Nat) (a : Atom) (f : Fact) (env : List (Option Nat)) : Option (List (Option Nat)) :=
  if f.1 ≠ a.rel then none else
  (List.range width).foldlM (init := env) fun env j =>
    let x := f.2.getD j 0
    match a.termAt j with
    | .const n => if x = n then some env else none
    | .var v =>
      match env.getD v none with
      | some y => if x = y then some env else none
      | none => some (env.set v (some x))

def bindings (width : Nat) (known : Array Fact) :
    List Atom → List (Option Nat) → List (List (Option Nat) × List Nat)
  | [], env => [(env, [])]
  | a :: as, env => (List.range known.size).flatMap fun idx =>
    match matchAtom width a known[idx]! env with
    | none => []
    | some env' => (bindings width known as env').map fun (e, is) => (e, idx :: is)

def deriveRound (c : DatalogCircuit) (known : Array Known) (t : Nat) : Array Known :=
  let snap := known.map (·.fact)
  c.prog.rules.zipIdx.foldl (init := known) fun acc (r, i) =>
    (bindings c.prog.width snap r.body (List.replicate c.vars none)).foldl (init := acc) fun acc (env, idxs) =>
      let vals := env.map (·.getD 0)
      let head := r.head.ground c.prog.width (fun v => vals.getD v 0)
      if acc.any (·.fact == head) then acc else acc.push ⟨head, t, some (i, vals, idxs)⟩

def deriveUntil (c : DatalogCircuit) (goal : Fact) : Nat → Nat → Array Known → Option (Array Known)
  | 0, _, _ => none
  | fuel + 1, t, known =>
    if known.any (·.fact == goal) then some known else
    let next := deriveRound c known t
    if next.size == known.size then none else deriveUntil c goal fuel (t + 1) next

/-- Known-fact indices of the goal's derivation (derived facts only), ascending. -/
def neededDerived (known : Array Known) (goalIdx : Nat) : List Nat :=
  let rec go : Nat → List Nat → Array Bool → Array Bool
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, i :: rest, seen =>
      if seen[i]! then go fuel rest seen else
      match known[i]!.just with
      | none => go fuel rest seen
      | some (_, _, body) => go fuel (body ++ rest) (seen.set! i true)
  -- every derived fact is expanded at most once, so this many steps empty the worklist
  let pops := 1 + (known.toList.map fun k => match k.just with | some (_, _, b) => b.length | none => 0).sum
  let seen := go pops [goalIdx] (Array.replicate known.size false)
  (List.range known.size).filter fun i => seen[i]!

def fpInv (x : Nat) : Nat := (Fp61.inv (Fp61.ofNat x)).val

/-- `(public, witness)` assignments, or why none exists within the circuit's dimensions. -/
def buildDatalogWitness (c : DatalogCircuit) (edb : List Fact) (goal : Fact) :
    Except String (FinAssign × FinAssign) := do
  let w := c.prog.width
  let T := 1 <<< c.logRows
  let RT := 1 <<< c.logRange
  unless edb.all (fun f => f.2.length == w) && goal.2.length == w do throw "fact width mismatch"
  -- the circuit reads every value in the field: a value at or above `p61` would denote another fact
  unless (goal :: edb).all (fun f => decide (1 ≤ f.1 ∧ f.1 < p61) && f.2.all (fun x => decide (x < p61))) do
    throw "relation numbers must be in 1 .. p61 - 1 and arguments below p61"
  let known0 : Array Known := edb.foldl (init := #[]) fun acc f =>
    if acc.any (·.fact == f) then acc else acc.push ⟨f, 0, none⟩
  let some known := deriveUntil c goal (T + 1) 1 known0 | throw "goal not derivable within the row budget"
  let some goalIdx := known.findIdx? (·.fact == goal) | throw "goal not derivable"
  let needed := neededDerived known goalIdx
  let E := edb.length
  unless E + needed.length ≤ T do throw s!"needs {E + needed.length} rows, the circuit has {T}"
  let rowOf (i : Nat) : Nat :=
    match known[i]!.just with
    | none => (edb.idxOf known[i]!.fact)
    | some _ => E + needed.idxOf i
  -- one row: (selected rule, vars, fact, rank, body slots (rel, args, rank, target row))
  let derivedRows : List (Nat × List Nat × Fact × Nat × List (Nat × List Nat × Nat × Nat)) :=
    needed.map fun i =>
      let k := known[i]!
      match k.just with
      | none => (0, [], k.fact, k.rank, [])
      | some (ri, vals, body) =>
        (ri, vals, k.fact, k.rank, body.map fun b => (known[b]!.fact.1, known[b]!.fact.2, known[b]!.rank, rowOf b))
  let rows : List (Option (Nat × List Nat × Fact × Nat × List (Nat × List Nat × Nat × Nat)) × Fact × Nat) :=
    edb.map (fun f => (none, f, 0)) ++ derivedRows.map (fun r => (some r, r.2.2.1, r.2.2.2.1))
  let rowsPadded := rows ++ (List.range (T - rows.length)).map fun _ => (none, ((0 : Nat), (List.range w).map fun _ => (0 : Nat)), 0)
  let isEdb (r : Nat) : Bool := r < E
  let col (f : Nat → Nat) : List Fp61 := (List.range T).map fun r => Fp61.ofNat (f r)
  let rowAt (r : Nat) := rowsPadded.getD r (none, (0, []), 0)
  let slotAt (r k : Nat) : Option (Nat × List Nat × Nat × Nat) :=
    match (rowAt r).1 with
    | some (_, _, _, _, body) => body[k]?
    | none => none
  let ruleAt (r : Nat) : Option Nat := (rowAt r).1.map (·.1)
  let count (p : Nat → Bool) : Nat := ((List.range T).filter p).length
  let rankOf (r : Nat) : Nat := (rowAt r).2.2
  let goalRow := rowOf goalIdx
  let pubA : FinAssign := ⟨
    [("fact", "edb", col fun r => if isEdb r then 1 else 0),
     ("fact", "erel", col fun r => if isEdb r then (rowAt r).2.1.1 else 0)] ++
    (List.range w).map (fun j => ("fact", eaCol j, col fun r => if isEdb r then (rowAt r).2.1.2.getD j 0 else 0)) ++
    [("goal", "grel", [Fp61.ofNat goal.1, Fp61.ofNat 0])] ++
    (List.range w).map (fun j => ("goal", gaCol j, [Fp61.ofNat (goal.2.getD j 0), Fp61.ofNat 0]))⟩
  let wA : FinAssign := ⟨
    (List.range c.prog.rules.length).map (fun i =>
      ("fact", ruleCol i, col fun r => if ruleAt r == some i then 1 else 0)) ++
    (List.range c.vars).map (fun v =>
      ("fact", varCol v, col fun r => match (rowAt r).1 with | some (_, vals, _) => vals.getD v 0 | none => 0)) ++
    [("fact", "hr", col fun r => (rowAt r).2.1.1),
     ("fact", "rank", col rankOf),
     ("fact", "mg", col fun r => if r == goalRow then 1 else 0)] ++
    (List.range w).map (fun j => ("fact", hCol j, col fun r => (rowAt r).2.1.2.getD j 0)) ++
    (List.range c.slots).flatMap (fun k =>
      [("fact", bCol k, col fun r => if (slotAt r k).isSome then 1 else 0),
       ("fact", brCol k, col fun r => ((slotAt r k).map (·.1)).getD 0),
       ("fact", qCol k, col fun r => ((slotAt r k).map (·.2.2.1)).getD 0),
       ("fact", mCol k, col fun t => count fun r => (slotAt r k).any (·.2.2.2 == t))] ++
      (List.range w).map fun j => ("fact", baCol k j, col fun r => ((slotAt r k).map (·.2.1.getD j 0)).getD 0)) ++
    [("goal", "inv", [Fp61.ofNat (fpInv goal.1), Fp61.ofNat 0]),
     ("rng", "nr", (List.range RT).map fun v => Fp61.ofNat (count fun r => rankOf r == v))] ++
    (List.range c.slots).map (fun k => ("rng", nlCol k, (List.range RT).map fun v =>
      Fp61.ofNat (count fun r => (slotAt r k).any fun s => rankOf r == s.2.2.1 + 1 + v)))⟩
  unless (List.range T).all (fun r => rankOf r < RT) do throw "a rank exceeds the range table"
  pure (pubA, wA)

/-! ### Fixture: graph reachability -/

def pathSpecText : String :=
  "// reachability\n.decl edge(a: number, b: number)\n.decl path(a: number, b: number)\n" ++
  ".circuit log_rows 3 log_range 4\n" ++
  "path(x, y) :- edge(x, y).\npath(x, z) :- path(x, y), edge(y, z).\n"

def pathEdb : List Fact := [(1, [1, 2]), (1, [2, 3]), (1, [3, 4]), (1, [7, 7])]
def pathGoal : Fact := (2, [1, 4])

def pathSpec : Except String DatalogSpec := parseDatalog pathSpecText

def pathCircuit : DatalogCircuit :=
  { prog := ⟨2, [⟨⟨2, [.var 0, .var 1]⟩, [⟨1, [.var 0, .var 1]⟩]⟩,
                 ⟨⟨2, [.var 0, .var 2]⟩, [⟨2, [.var 0, .var 1]⟩, ⟨1, [.var 1, .var 2]⟩]⟩]⟩
    vars := 3, slots := 2, logRows := 3, logRange := 4 }

#guard match pathSpec with
  | .ok s => s.circuit == pathCircuit
  | .error _ => false

#guard pathCircuit.wf
#guard (validateDescriptor (compileDatalogDescriptor pathCircuit)).isOk

#guard match buildDatalogWitness pathCircuit pathEdb pathGoal with
  | .ok (p, w) => checkSatBool (compileDatalogDescriptor pathCircuit) p.toAssign w.toAssign
  | .error _ => false

/-! ### Fixture: role-based access with role inheritance -/

def rbacSpecText : String :=
  "// a user may take an action if one of their roles, or a role it inherits, grants it\n" ++
  ".decl role(user: number, role: number)\n.decl inherits(child: number, parent: number)\n" ++
  ".decl grants(role: number, action: number)\n.decl has_role(user: number, role: number)\n" ++
  ".decl allow(user: number, action: number)\n.circuit log_rows 4 log_range 5\n" ++
  "has_role(u, r) :- role(u, r).\nhas_role(u, p) :- has_role(u, r), inherits(r, p).\n" ++
  "allow(u, a) :- has_role(u, r), grants(r, a).\n"

/-- `role(7, 1)`, `inherits(1, 2)`, `inherits(2, 3)`, `grants(3, 42)`, `grants(1, 5)`. -/
def rbacEdb : List Fact := [(1, [7, 1]), (2, [1, 2]), (2, [2, 3]), (3, [3, 42]), (3, [1, 5])]
/-- `allow(7, 42)`, through two inheritance steps. -/
def rbacGoal : Fact := (5, [7, 42])

#guard match parseDatalog rbacSpecText with
  | .ok s => s.circuit.wf && (validateDescriptor (compileDatalogDescriptor s.circuit)).isOk &&
      match buildDatalogWitness s.circuit rbacEdb rbacGoal with
      | .ok (p, w) => checkSatBool (compileDatalogDescriptor s.circuit) p.toAssign w.toAssign
      | .error _ => false
  | .error _ => false

/-! ### Emitted fixtures and their witness KATs

`crates/dsig-certs/tests/kat/<name>.kat.txt` holds the instance and the canonical assignment:
`edb <rel> <args>`, `goal <rel> <args>`, then `pub|wit <table> <column> <values>` for every public
and committed column. The Rust builder must reproduce every line. -/

def datalogFixtures : List (String × String × List Fact × Fact) :=
  [("datalog_path", pathSpecText, pathEdb, pathGoal), ("datalog_rbac", rbacSpecText, rbacEdb, rbacGoal)]

private def factLine (tag : String) (f : Fact) : String :=
  " ".intercalate (tag :: toString f.1 :: f.2.map toString)

private def columnLines (tag : String) (a : FinAssign) : List String :=
  a.entries.map fun (t, c, vs) => " ".intercalate (tag :: t :: c :: vs.map fun v => toString v.val)

def datalogKatLines (c : DatalogCircuit) (edb : List Fact) (goal : Fact) : Except String (List String) := do
  let (p, w) ← buildDatalogWitness c edb goal
  pure (edb.map (factLine "edb") ++ [factLine "goal" goal] ++ columnLines "pub" p ++ columnLines "wit" w)

end Dsig.Emit.Datalog
