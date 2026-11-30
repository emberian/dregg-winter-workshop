import Dsig.Emit.StratDescriptor

/-! # Agent policies: allow rules, deny rules, deny overrides

A policy file decides one request relation. It compiles to a stratified Datalog program
(`Dsig.Datalog.Strat`) and from there to the `stratified` descriptor, so a proof that the
`permitted` fact of a request holds is a proof about the policy
(`Dsig.Policy.AgentPolicySound.compilePolicy_sound`): the request is a public fact, some allow
rule's body holds and no deny rule's body holds, in the perfect model over the public facts.

```
policy v1
domain 8                                  # values range over [0, 8)
name alice 1                              # named constants
request call(agent, tool, resource)       # the decided relation; its fields are the request
input grant(agent, tool)                  # public facts
derive can(a, t) if grant(a, t)           # auxiliary relations (recursion and negation allowed)
allow if can(agent, tool)                 # a request is allowed if some allow body holds …
deny if sensitive(resource), !approved(agent, resource)   # … and no deny body holds
```

In `allow` and `deny` bodies the request's field names denote the request; every other
identifier is a rule variable, or a named constant. The compiled program has relations
`request, inputs…, derived…, allowed, denied, permitted` and the clauses

```
allowed(f…) :- request(f…), <allow body>.        (one per allow rule)
denied(f…)  :- request(f…), <deny body>.         (one per deny rule)
permitted(f…) :- request(f…), allowed(f…), !denied(f…).
```

(`denied` is omitted when there are no deny rules). `policyShape` checks the `permitted` clause on
the compiled program; the meaning theorem rests on it. -/
namespace Dsig.Policy.Agent

open Dsig.Datalog.Positive
open Dsig.Datalog.Strat
open Dsig.Emit.Strat

set_option autoImplicit false

/-! ### The combining clause -/

/-- `rel(v0, …, v(k-1))`. -/
def varsAtom (rel k : Nat) : Atom := ⟨rel, (List.range k).map Term.var⟩

/-- `permitted(f…) :- request(f…), allowed(f…), !denied(f…)` over `k` fields. -/
def combineClause (k req allowed permitted : Nat) (denied : Option Nat) : Clause :=
  ⟨varsAtom permitted k, [varsAtom req k, varsAtom allowed k], (denied.map fun d => [varsAtom d k]).getD [], k⟩

/-- The only clause of `permitted` is the combining clause. -/
def policyShape (P : Dsig.Datalog.Strat.Program) (k req allowed permitted : Nat) (denied : Option Nat) : Bool :=
  P.clauses.filter (·.head.rel == permitted) == [combineClause k req allowed permitted denied]

/-! ### Parsing -/

structure PolicySpec where
  strat : StratSpec
  /-- Named constants. -/
  names : List (String × Nat)
  /-- The request relation's fields. -/
  fields : List String
  req : Nat
  allowed : Nat
  denied : Option Nat
  permitted : Nat
  deriving Repr

/-- The compiled program is well formed and stratified, `permitted` has only the combining clause,
the request is an input relation, and `allowed` and `denied` are defined by rules. -/
def PolicySpec.ok (s : PolicySpec) : Bool :=
  let P := s.strat.circuit.prog
  s.strat.circuit.wf && P.stratOk && policyShape P s.fields.length s.req s.allowed s.permitted s.denied &&
    P.isInput s.req && !P.isInput s.allowed && s.denied.all (!P.isInput ·)

open Dsig.Emit.Datalog (Tok STerm SAtom Decl Surface tokenize)

private def lineOf : List (Tok × Nat) → Nat
  | (_, l) :: _ => l
  | [] => 0

/-- `ident ( ident, … )`. -/
private def parseHeader : List (Tok × Nat) → Except String (String × List String)
  | (.ident r, _) :: (.lparen, _) :: (.rparen, _) :: [] => pure (r, [])
  | (.ident r, l) :: (.lparen, _) :: rest => do
    let rec go : List (Tok × Nat) → List String → Except String (List String)
      | (.ident x, _) :: (.comma, _) :: rest, acc => go rest (acc ++ [x])
      | (.ident x, _) :: (.rparen, _) :: [], acc => pure (acc ++ [x])
      | _, _ => throw s!"line {l}: expected `name(field, …)`"
    pure (r, ← go rest [])
  | ts => throw s!"line {lineOf ts}: expected `name(field, …)`"

private def term (names : List (String × Nat)) : Tok → Option STerm
  | .num n => some (.num n)
  | .ident "_" => some .wild
  | .ident x => some (match names.lookup x with | some v => .num v | none => .name x)
  | _ => none

/-- `[!]rel(term, …)`, then the rest of the tokens. -/
private def parseAtom (names : List (String × Nat)) (l : Nat) : List (Tok × Nat) →
    Except String (SAtom × List (Tok × Nat))
  | (.bang, _) :: (.bang, _) :: _ => throw s!"line {l}: `!!` is not allowed; write the atom without negation"
  | (.bang, _) :: rest => do
    let (a, rest) ← parseAtom names l rest
    pure ({ a with neg := true }, rest)
  | (.ident r, _) :: (.lparen, _) :: rest => do
    let rec go : List (Tok × Nat) → List STerm → Except String (List STerm × List (Tok × Nat))
      | (.rparen, _) :: rest, [] => pure ([], rest)
      | (t, _) :: (.comma, _) :: rest, acc =>
        match term names t with
        | some x => go rest (acc ++ [x])
        | none => throw s!"line {l}: expected a term"
      | (t, _) :: (.rparen, _) :: rest, acc =>
        match term names t with
        | some x => pure (acc ++ [x], rest)
        | none => throw s!"line {l}: expected a term"
      | _, _ => throw s!"line {l}: expected `rel(term, …)`"
    let (args, rest) ← go rest []
    pure (⟨r, args, l, false⟩, rest)
  | _ => throw s!"line {l}: expected an atom"

private def parseBody (names : List (String × Nat)) (l : Nat) (ts : List (Tok × Nat)) :
    Except String (List SAtom) := do
  let rec go : Nat → List (Tok × Nat) → List SAtom → Except String (List SAtom)
    | 0, _, _ => throw s!"line {l}: body too long"
    | fuel + 1, ts, acc => do
      let (a, rest) ← parseAtom names l ts
      match rest with
      | [] => pure (acc ++ [a])
      | (.comma, _) :: rest => go fuel rest (acc ++ [a])
      | _ => throw s!"line {l}: expected `,` between body atoms"
  go (ts.length + 1) ts []

/-- Tokens grouped by line. -/
private def lines (toks : List (Tok × Nat)) : List (Nat × List (Tok × Nat)) :=
  toks.foldl (init := []) fun acc (t, l) =>
    match acc.getLast? with
    | some (l', ts) => if l' == l then acc.dropLast ++ [(l, ts ++ [(t, l)])] else acc ++ [(l, [(t, l)])]
    | none => [(l, [(t, l)])]

private structure Raw where
  domain : Option Nat := none
  names : List (String × Nat) := []
  request : Option (String × List String) := none
  inputs : List (String × Nat) := []
  derives : List (SAtom × List SAtom) := []
  allows : List (List SAtom × Nat) := []
  denies : List (List SAtom × Nat) := []

def reserved : List String := ["allowed", "denied", "permitted"]

def parsePolicy (text : String) : Except String PolicySpec := do
  let toks ← tokenize text.toList
  let ls := lines toks.toList
  let (header, body) ← match ls with
    | h :: b => pure (h, b)
    | [] => throw "empty policy"
  unless header.2.map (·.1) == [.ident "policy", .ident "v1"] do throw "first line must be `policy v1`"
  -- names first, so a rule above a `name` line still reads it as the constant
  let mut names : List (String × Nat) := []
  for (l, ts) in body do
    if let (.ident "name", _) :: (.ident x, _) :: (.num n, _) :: [] := ts then
      if (names.lookup x).isSome then throw s!"line {l}: name {x} given twice"
      names := names ++ [(x, n)]
  let mut r : Raw := { names := names }
  for (l, ts) in body do
    match ts with
    | (.ident "domain", _) :: (.num n, _) :: [] =>
      if r.domain.isSome then throw s!"line {l}: domain given twice"
      r := { r with domain := some n }
    | (.ident "name", _) :: (.ident _, _) :: (.num _, _) :: [] => pure ()
    | (.ident "request", _) :: rest =>
      if r.request.isSome then throw s!"line {l}: one request relation"
      let (rel, fs) ← parseHeader rest
      unless Dsig.Ir.allUniqueStrings fs do throw s!"line {l}: request fields must be distinct"
      r := { r with request := some (rel, fs) }
    | (.ident "input", _) :: rest =>
      let (rel, fs) ← parseHeader rest
      r := { r with inputs := r.inputs ++ [(rel, fs.length)] }
    | (.ident "derive", _) :: rest =>
      let (head, rest) ← parseAtom r.names l rest
      if head.neg then throw s!"line {l}: a derived head cannot be negated"
      match rest with
      | (.ident "if", _) :: rest => r := { r with derives := r.derives ++ [(head, ← parseBody r.names l rest)] }
      | [] => r := { r with derives := r.derives ++ [(head, [])] }
      | _ => throw s!"line {l}: expected `if` after the derived atom"
    | (.ident "allow", _) :: (.ident "if", _) :: rest =>
      r := { r with allows := r.allows ++ [(← parseBody r.names l rest, l)] }
    | (.ident "deny", _) :: (.ident "if", _) :: rest =>
      r := { r with denies := r.denies ++ [(← parseBody r.names l rest, l)] }
    | _ => throw s!"line {l}: expected domain, name, request, input, derive, allow if or deny if"
  let some domain := r.domain | throw "missing `domain`"
  let some (reqRel, fields) := r.request | throw "missing `request`"
  if r.allows.isEmpty then throw "no allow rule: nothing could be permitted"
  for (x, v) in r.names do
    unless v < domain do throw s!"name {x} = {v} is outside the domain [0, {domain})"
    -- a body term spelled like a field would read as the constant, not the request's field
    if fields.contains x then throw s!"name {x} is also a request field"
  -- relations: request, inputs, derived (first-use order), then the three decision relations
  let derived : List (String × Nat) := r.derives.foldl (init := []) fun acc (h, _) =>
    if acc.any (·.1 == h.rel) then acc else acc ++ [(h.rel, h.args.length)]
  let k := fields.length
  let decisions : List (String × Nat) :=
    [("allowed", k)] ++ (if r.denies.isEmpty then [] else [("denied", k)]) ++ [("permitted", k)]
  let declared := (reqRel, k) :: r.inputs ++ derived
  for (n, _) in declared do
    if reserved.contains n then throw s!"{n} is reserved for the policy's decision"
  let rels := declared ++ decisions
  unless Dsig.Ir.allUniqueStrings (rels.map (·.1)) do
    throw s!"relation names must be distinct, and {reserved} are reserved"
  for (h, _) in r.derives do
    if (reqRel, k) :: r.inputs |>.any (·.1 == h.rel) then
      throw s!"line {h.line}: {h.rel} is an input; it cannot be derived"
  -- a variable used once is a wildcard or a misspelt constant: require `_` or a `name` line
  let ruleVars (atoms : List SAtom) : List String :=
    atoms.flatMap fun a => a.args.filterMap fun t => match t with | .name x => some x | _ => none
  let checkSingletons (l : Nat) (atoms : List SAtom) (bound : List String) : Except String Unit := do
    let vs := ruleVars atoms
    for x in vs do
      if !bound.contains x && vs.count x == 1 then
        throw s!"line {l}: {x} occurs once; write `_` for any value, or declare `name {x} <value>`"
  for (h, b) in r.derives do checkSingletons h.line (h :: b) []
  for (b, l) in r.allows ++ r.denies do checkSingletons l b fields
  let fieldTerms := fields.map STerm.name
  let reqAtom (l : Nat) : SAtom := ⟨reqRel, fieldTerms, l, false⟩
  let decide (rel : String) (l : Nat) : SAtom := ⟨rel, fieldTerms, l, false⟩
  let rules : List (SAtom × List SAtom) :=
    r.derives ++
    r.allows.map (fun (b, l) => (decide "allowed" l, reqAtom l :: b)) ++
    r.denies.map (fun (b, l) => (decide "denied" l, reqAtom l :: b)) ++
    [(decide "permitted" 0, [reqAtom 0, decide "allowed" 0] ++
        (if r.denies.isEmpty then [] else [{ decide "denied" 0 with neg := true }]))]
  let surface : Surface :=
    { decls := (rels.map fun (n, a) => (⟨n, a⟩ : Decl)).toArray, rules := rules.toArray }
  let strat ← compileSurface surface domain
  let idx (n : String) : Nat := (rels.findIdx (·.1 == n)) + 1
  let spec : PolicySpec :=
    { strat := strat, names := r.names, fields := fields, req := 1, allowed := idx "allowed",
      denied := if r.denies.isEmpty then none else some (idx "denied"), permitted := idx "permitted" }
  unless spec.ok do throw "internal: the compiled policy does not have the policy shape"
  pure spec

/-! ### Fixture: an agent tool-call guardrail -/

def toolPolicyText : String :=
  "policy v1\n" ++
  "# an agent may call a tool on a resource if it holds the tool directly or through a team,\n" ++
  "# unless the resource is sensitive and the call is not approved, or the agent is quarantined\n" ++
  "domain 4\n" ++
  "name assistant 1\nname auditor 2\nname read_file 1\nname send_email 2\nname payroll 3\nname ops 1\n" ++
  "request call(agent, tool, resource)\n" ++
  "input grant(agent, tool)\ninput member(agent, team)\ninput team_grant(team, tool)\n" ++
  "input sensitive(resource)\ninput approved(agent, resource)\ninput quarantined(agent)\n" ++
  "derive can(a, t) if grant(a, t)\nderive can(a, t) if member(a, g), team_grant(g, t)\n" ++
  "allow if can(agent, tool)\n" ++
  "deny if sensitive(resource), !approved(agent, resource)\n" ++
  "deny if quarantined(agent)\n"

def toolPolicy : Except String PolicySpec := parsePolicy toolPolicyText

/-- Relation numbers of the fixture: `call 1, grant 2, member 3, team_grant 4, sensitive 5,
approved 6, quarantined 7, can 8, allowed 9, denied 10, permitted 11`. -/
def toolEdb : List Fact :=
  [(1, [1, 1, 3]),            -- call(assistant, read_file, payroll)
   (3, [1, 1, 0]),            -- member(assistant, ops)
   (4, [1, 1, 0]),            -- team_grant(ops, read_file)
   (5, [3, 0, 0]),            -- sensitive(payroll)
   (6, [1, 3, 0])]            -- approved(assistant, payroll)
def toolGoal : Fact := (11, [1, 1, 3])
/-- Without the approval the deny rule fires. -/
def toolEdbUnapproved : List Fact := toolEdb.take 4

#guard match toolPolicy with
  | .ok s => s.ok && (Dsig.Ir.validateDescriptor (compileStratDescriptor s.strat.circuit)).isOk &&
      s.permitted == 11 && s.denied == some 10 && s.allowed == 9
  | .error _ => false

#guard match toolPolicy with
  | .ok s => match buildStratWitness s.strat.circuit toolEdb toolGoal with
    | .ok (p, w) => Dsig.Ir.checkSatBool (compileStratDescriptor s.strat.circuit) p.toAssign w.toAssign
    | .error _ => false
  | .error _ => false

#guard match toolPolicy with
  | .ok s => (buildStratWitness s.strat.circuit toolEdbUnapproved toolGoal).toOption.isNone
  | .error _ => false

#guard (parsePolicy "policy v1\ndomain 2\nname agent 1\nrequest call(agent)\nallow if call(agent)\n").toOption.isNone
-- a `name` below its use is still the constant
#guard match parsePolicy "policy v1\ndomain 2\nrequest call(agent)\ninput grant(x)\nallow if grant(alice)\nname alice 1\n",
    parsePolicy "policy v1\ndomain 2\nname alice 1\nrequest call(agent)\ninput grant(x)\nallow if grant(alice)\n" with
  | .ok a, .ok b => a.strat.circuit == b.strat.circuit
  | _, _ => false
-- `denied` is reserved even without deny rules; `!!` is rejected
#guard (parsePolicy "policy v1\ndomain 2\nrequest call(agent)\nderive denied(a) if call(a)\nallow if call(agent)\n").toOption.isNone
#guard (parsePolicy "policy v1\ndomain 2\nrequest call(agent)\ninput b(x)\nallow if call(agent), !!b(agent)\n").toOption.isNone
-- a misspelt constant is a singleton variable
#guard (parsePolicy "policy v1\ndomain 4\nname read_file 1\nrequest call(agent, tool)\ninput grant(a, t)\nallow if grant(agent, read_fiel)\n").toOption.isNone

/-- The manifest `dsig-emit policy` writes: the stratified manifest and the named constants. -/
def PolicySpec.manifest (s : PolicySpec) : String := s.strat.manifestWith s.names
def PolicySpec.manifestPin (s : PolicySpec) : String := pinOf s.manifest

def policyFixtures : List (String × String × List Fact × Fact) :=
  [("policy_tool", toolPolicyText, toolEdb, toolGoal)]

end Dsig.Policy.Agent
