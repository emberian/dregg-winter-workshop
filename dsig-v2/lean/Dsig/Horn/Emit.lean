import Dsig.Horn.CtlDescriptor
import Dsig.Horn.CtlNuFixture
import Dsig.Horn.ParityDescriptor
import Dsig.Horn.CfgDescriptor
import Dsig.Horn.CongruenceDescriptor

/-! # `dsig-emit` kinds of the Horn layer: `parity`, `ctl`, `ctl-nu`, `cfg`, `egraph`

Each spec names the circuit its soundness theorem is about, and `hornSpec` returns that circuit's
descriptor and manifest:

| kind | descriptor | theorem |
|---|---|---|
| `parity` | `gfpDescriptor (parityCircuit d …)` | `Dsig.Horn.Parity.parityDescriptor_sound` |
| `ctl` | `compileDatalogDescriptor (ctlCircuit φ …)` | `Dsig.Horn.Ctl.ctlDescriptor_sound` |
| `ctl-nu` | `gfpDescriptor (nuCircuit φ …)` | `Dsig.Horn.CtlNu.nuCtlDescriptor_sound` |
| `cfg` | `compileDatalogDescriptor (cfgCircuit G …)` | `Dsig.Horn.Cfg.cfgDescriptor_sound` |
| `egraph` | `compileDatalogDescriptor (eqCircuit R …)` | `Dsig.Horn.Congruence.egraphDescriptor_sound` |

Specs:

```
parity v1            ctl v1                        ctl-nu v1
d 2                  log_rows 6                    log_rows 6
log_rows 7           log_range 6                   log_range 6
log_range 6          formula (eu (p 0) (p 1))      formula (ag (or (p 0) (p 1)))
```

```
cfg v1                      egraph v1
log_rows 6                  log_rows 7
log_range 6                 log_range 6
start 0                     rule (1 ?0 (leaf 0)) = ?0
rule 0 ->                   rule (1 ?0 ?1) = (1 ?1 ?0)
rule 0 -> t1 n0 t2 n0
```

A `cfg` rule is `rule A -> X…` with `tN` a terminal letter and `nN` a nonterminal. An `egraph` rule is
an equation `rule LHS = RHS`, used in both directions, over patterns `?N` (variable), `(leaf c)` and
`(op a b)` with `op` a number. Every variable of an equation must occur under an operator on some
side (otherwise the rule equates everything and the circuit would read it for every value). An
`egraph` spec may have no rules: congruence closure alone. Lines starting with `#` are comments.

Formulas are s-expressions: `tt`, `(p n)`, `(np n)` (proposition `n` holds / fails), `(and a b)`,
`(or a b)`, `(ex a)`, `(ax a)`, and for `ctl` `(eu a b)`, `(au a b)`, for `ctl-nu` `(eg a)`,
`(ag a)`. A `ctl` formula with `eg`/`ag`, or a `ctl-nu` formula with `eu`/`au`, is refused: the
two descriptors certify least and greatest fixpoints respectively
(`gfp_reading_of_eu_rules_accepts_unfounded_eu`). The parser is not verified; the theorem is about
the formula it returns, which `hornSpec` also reports, with the relation `s{i}` each subformula's
certificate is the goal of. -/
namespace Dsig.Horn.Emit

open Dsig.Ir Dsig.Emit.Datalog

set_option autoImplicit false

inductive SExp where
  | atom (s : String)
  | list (xs : List SExp)
  deriving Repr, Inhabited

private def spaced (c : Char) : List Char :=
  if c == '(' || c == ')' then [' ', c, ' '] else [c]

private def tokens (s : String) : List String :=
  ((String.ofList (s.toList.flatMap spaced)).splitOn " ").filter fun t => t != ""

private def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- `partial`: the recursion depth is the formula's nesting depth, bounded only by the input. A
deeply nested spec exhausts the stack of `dsig-emit` and nothing else. -/
private partial def parseSExp : List String → Except String (SExp × List String)
  | [] => throw "unexpected end of formula"
  | "(" :: rest => do
    let mut xs : Array SExp := #[]
    let mut ts := rest
    repeat
      match ts with
      | ")" :: r => return (.list xs.toList, r)
      | [] => throw "missing )"
      | _ =>
        let (x, r) ← parseSExp ts
        xs := xs.push x
        ts := r
    throw "unreachable"
  | ")" :: _ => throw "unexpected )"
  | a :: rest => pure (.atom a, rest)

/-- A non-empty string of ASCII digits (`String.toNat?` also accepts `_` separators). -/
private def nat (s : String) : Except String Nat :=
  if s.isEmpty || !s.all Char.isDigit then throw s!"expected a number, got {s}"
  else pure (s.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)

private partial def toCtl : SExp → Except String Dsig.Horn.Ctl.Ctl
  | .atom "tt" => pure .tt
  | .list [.atom "p", .atom n] => return .prop (← nat n)
  | .list [.atom "np", .atom n] => return .nprop (← nat n)
  | .list [.atom "and", a, b] => return .and (← toCtl a) (← toCtl b)
  | .list [.atom "or", a, b] => return .or (← toCtl a) (← toCtl b)
  | .list [.atom "ex", a] => return .ex (← toCtl a)
  | .list [.atom "ax", a] => return .ax (← toCtl a)
  | .list [.atom "eu", a, b] => return .eu (← toCtl a) (← toCtl b)
  | .list [.atom "au", a, b] => return .au (← toCtl a) (← toCtl b)
  | .list (.atom "eg" :: _) | .list (.atom "ag" :: _) =>
    throw "eg/ag are greatest fixpoints: use the ctl-nu kind"
  | e => throw s!"not a ctl formula: {repr e}"

private partial def toNu : SExp → Except String Dsig.Horn.CtlNu.NuCtl
  | .atom "tt" => pure .tt
  | .list [.atom "p", .atom n] => return .prop (← nat n)
  | .list [.atom "np", .atom n] => return .nprop (← nat n)
  | .list [.atom "and", a, b] => return .and (← toNu a) (← toNu b)
  | .list [.atom "or", a, b] => return .or (← toNu a) (← toNu b)
  | .list [.atom "ex", a] => return .ex (← toNu a)
  | .list [.atom "ax", a] => return .ax (← toNu a)
  | .list [.atom "eg", a] => return .eg (← toNu a)
  | .list [.atom "ag", a] => return .ag (← toNu a)
  | .list (.atom "eu" :: _) | .list (.atom "au" :: _) =>
    throw "eu/au are least fixpoints: use the ctl kind (a gfp reading of them is unsound)"
  | e => throw s!"not a ctl-nu formula: {repr e}"

/-- `key value` lines after the header; refuses unknown, repeated or missing keys. -/
private def keyed (text header : String) (keys : List String) : Except String (List (String × String)) := do
  let lines := (text.splitOn "\n").map trim |>.filter fun l => l != "" && !l.startsWith "#"
  match lines with
  | [] => throw "empty spec"
  | h :: rest =>
    unless h == header do throw s!"first line must be `{header}`"
    let mut kv : List (String × String) := []
    for l in rest do
      let (k, v) := match l.splitOn " " with
        | k :: vs => (k, " ".intercalate vs)
        | [] => ("", "")
      unless keys.contains k do throw s!"unknown key {k}"
      if kv.any (·.1 == k) then throw s!"repeated key {k}"
      kv := kv ++ [(k, trim v)]
    for k in keys do
      unless kv.any (·.1 == k) do throw s!"missing key {k}"
    pure kv

private def get (kv : List (String × String)) (k : String) : String :=
  (kv.find? (·.1 == k)).map (·.2) |>.getD ""

/-- The header, `key value` lines for `keys` (each exactly once) and any number of `rule` lines. -/
private def keyedRules (text header : String) (keys : List String) :
    Except String (List (String × String) × List String) := do
  let lines := (text.splitOn "\n").map trim |>.filter fun l => l != "" && !l.startsWith "#"
  match lines with
  | [] => throw "empty spec"
  | h :: rest =>
    unless h == header do throw s!"first line must be `{header}`"
    let mut kv : List (String × String) := []
    let mut rules : List String := []
    for l in rest do
      let (k, v) := match l.splitOn " " with
        | k :: vs => (k, trim (" ".intercalate vs))
        | [] => ("", "")
      if k == "rule" then rules := rules ++ [v]
      else
        unless keys.contains k do throw s!"unknown key {k}"
        if kv.any (·.1 == k) then throw s!"repeated key {k}"
        kv := kv ++ [(k, v)]
    for k in keys do
      unless kv.any (·.1 == k) do throw s!"missing key {k}"
    pure (kv, rules)

private def sym (t : String) : Except String Dsig.Horn.Cfg.Sym :=
  match t.toList with
  | 't' :: ds => return .t (← nat (String.ofList ds))
  | 'n' :: ds => return .n (← nat (String.ofList ds))
  | _ => throw s!"a symbol is tN or nN, not {t}"

private def cfgRule (v : String) : Except String (Nat × List Dsig.Horn.Cfg.Sym) := do
  match (v.splitOn " ").filter (· != "") with
  | a :: "->" :: rhs => return (← nat a, ← rhs.mapM sym)
  | _ => throw s!"a cfg rule is `A -> X…`, not {v}"

private partial def toPat : SExp → Except String Dsig.Horn.Congruence.Pat
  | .atom a => match a.toList with
    | '?' :: ds => return .var (← nat (String.ofList ds))
    | _ => throw s!"a pattern atom is ?N, not {a}"
  | .list [.atom "leaf", .atom c] => return .leaf (← nat c)
  | .list [.atom op, a, b] => return .node (← nat op) (← toPat a) (← toPat b)
  | e => throw s!"not a pattern: {repr e}"

private def egraphRule (v : String) : Except String (Dsig.Horn.Congruence.Pat × Dsig.Horn.Congruence.Pat) := do
  let (l, rest) ← parseSExp (tokens v)
  match rest with
  | "=" :: rest =>
    let (r, rest) ← parseSExp rest
    unless rest.isEmpty do throw "trailing tokens after the rule"
    return (← toPat l, ← toPat r)
  | _ => throw s!"an egraph rule is `LHS = RHS`, not {v}"

/-- What `dsig-emit` writes for a Horn spec. -/
structure HornArtifact where
  descriptor : CanonicalDescriptor
  spec : DatalogSpec
  /-- What the theorem is about, for the user: the parsed formula and its subformula relations. -/
  report : String

private def dims (kv : List (String × String)) : Except String (Nat × Nat) := do
  let lr ← nat (get kv "log_rows")
  let lg ← nat (get kv "log_range")
  unless 1 ≤ lr ∧ lr ≤ 24 ∧ 1 ≤ lg ∧ lg ≤ 24 do throw "log_rows and log_range must be in 1..=24"
  pure (lr, lg)

def hornSpec (kind text : String) : Except String HornArtifact := do
  match kind with
  | "parity" =>
    let kv ← keyed text "parity v1" ["d", "log_rows", "log_range"]
    let d ← nat (get kv "d")
    unless 1 ≤ d ∧ d ≤ 3 do throw "d must be in 1..=3"
    let (lr, lg) ← dims kv
    let c := Dsig.Horn.Parity.parityCircuit d lr lg
    unless c.wf do throw "internal: circuit not well formed"
    pure ⟨Dsig.Horn.gfpDescriptor c, ⟨c, Dsig.Horn.Parity.parityNames d⟩,
      s!"parity d={d}: priorities 0..{2 * d}; goal eve_wins(v)"⟩
  | "ctl" =>
    let kv ← keyed text "ctl v1" ["log_rows", "log_range", "formula"]
    let (lr, lg) ← dims kv
    let (e, rest) ← parseSExp (tokens (get kv "formula"))
    unless rest.isEmpty do throw "trailing tokens after the formula"
    let φ ← toCtl e
    let c := Dsig.Horn.Ctl.ctlCircuit φ lr lg
    unless c.wf do throw "circuit not well formed (a constant at or above p61?)"
    let subs := (Dsig.Horn.Ctl.subs φ).eraseDups.map fun ψ =>
      s!"s{(Dsig.Horn.Ctl.subs φ).idxOf ψ} {repr ψ}"
    pure ⟨compileDatalogDescriptor c, ⟨c, Dsig.Horn.Ctl.ctlNames φ⟩,
      s!"ctl {repr φ}; goal s{(Dsig.Horn.Ctl.subs φ).idxOf φ}(w)\n" ++ "\n".intercalate subs⟩
  | "ctl-nu" =>
    let kv ← keyed text "ctl-nu v1" ["log_rows", "log_range", "formula"]
    let (lr, lg) ← dims kv
    let (e, rest) ← parseSExp (tokens (get kv "formula"))
    unless rest.isEmpty do throw "trailing tokens after the formula"
    let φ ← toNu e
    let c := Dsig.Horn.CtlNu.nuCircuit φ lr lg
    unless c.wf do throw "circuit not well formed (a constant at or above p61?)"
    let subs := (Dsig.Horn.CtlNu.subs φ).eraseDups.map fun ψ =>
      s!"s{(Dsig.Horn.CtlNu.subs φ).idxOf ψ} {repr ψ}"
    pure ⟨Dsig.Horn.gfpDescriptor c, ⟨c, Dsig.Horn.CtlNu.nuNames φ⟩,
      s!"ctl-nu {repr φ}; goal s{(Dsig.Horn.CtlNu.subs φ).idxOf φ}(w)\n" ++ "\n".intercalate subs⟩
  | "cfg" =>
    let (kv, rules) ← keyedRules text "cfg v1" ["log_rows", "log_range", "start"]
    if rules.isEmpty then throw "no rule lines"
    let (lr, lg) ← dims kv
    let G : Dsig.Horn.Cfg.Grammar := ⟨← nat (get kv "start"), ← rules.mapM cfgRule⟩
    let c := Dsig.Horn.Cfg.cfgCircuit G lr lg
    unless c.wf do throw "circuit not well formed (a letter or nonterminal at or above p61?)"
    pure ⟨compileDatalogDescriptor c, ⟨c, Dsig.Horn.Cfg.cfgNames G⟩,
      s!"cfg {repr G}; goal n{G.start}(0, |w|)"⟩
  | "egraph" =>
    let (kv, rules) ← keyedRules text "egraph v1" ["log_rows", "log_range"]
    let (lr, lg) ← dims kv
    let R ← rules.mapM egraphRule
    for r in (Dsig.Horn.Congruence.eqProgram R).rules do
      let bound := r.body.flatMap Dsig.Datalog.Positive.Atom.vars
      unless r.head.vars.all bound.contains do
        throw "an equation has a variable that occurs under no operator; it would equate everything"
    let c := Dsig.Horn.Congruence.eqCircuit R lr lg
    unless c.wf do throw "circuit not well formed (an operator or constant at or above p61?)"
    pure ⟨compileDatalogDescriptor c, ⟨c, Dsig.Horn.Congruence.eqNames⟩, s!"egraph {repr R}; goal eq(x, y)"⟩
  | k => throw s!"unknown Horn kind {k}"

/-! The specs of the committed fixtures produce the fixtures' circuits. -/

#guard match hornSpec "parity" "parity v1\nd 2\nlog_rows 7\nlog_range 6\n" with
  | .ok a => a.spec.circuit == Dsig.Horn.Parity.parityCircuit 2 7 6 &&
      a.descriptor == Dsig.Horn.gfpDescriptor (Dsig.Horn.Parity.parityCircuit 2 7 6)
  | .error _ => false

#guard match hornSpec "ctl-nu" "ctl-nu v1\nlog_rows 6\nlog_range 6\nformula (and (ag (or (p 0) (p 1))) (and (eg (p 0)) (ax tt)))\n" with
  | .ok a => a.spec.circuit == Dsig.Horn.CtlNu.nuCircuit Dsig.Horn.CtlNu.nuFixture 6 6 &&
      a.descriptor == Dsig.Horn.gfpDescriptor (Dsig.Horn.CtlNu.nuCircuit Dsig.Horn.CtlNu.nuFixture 6 6)
  | .error _ => false

#guard match hornSpec "ctl" "ctl v1\nlog_rows 6\nlog_range 6\nformula (or (and (eu (p 0) (p 1)) (and (ax (np 1)) (ex tt))) (au (p 0) (p 1)))\n" with
  | .ok a => a.spec.circuit == Dsig.Horn.Ctl.ctlCircuit Dsig.Horn.Ctl.ctlFixture 6 6 &&
      a.descriptor == compileDatalogDescriptor (Dsig.Horn.Ctl.ctlCircuit Dsig.Horn.Ctl.ctlFixture 6 6)
  | .error _ => false

#guard match hornSpec "parity" "parity v1\nd 1\nlog_rows 7\nlog_range 6\n" with
  | .ok a => a.descriptor == Dsig.Horn.gfpDescriptor (Dsig.Horn.Parity.parityCircuit 1 7 6)
  | .error _ => false

#guard match hornSpec "cfg" "cfg v1\nlog_rows 6\nlog_range 6\nstart 0\nrule 0 ->\nrule 0 -> t1 n0 t2 n0\n" with
  | .ok a => a.descriptor == compileDatalogDescriptor (Dsig.Horn.Cfg.cfgCircuit Dsig.Horn.Cfg.bracketGrammar 6 6)
  | .error _ => false

#guard match hornSpec "egraph" ("egraph v1\nlog_rows 7\nlog_range 6\nrule (1 ?0 (leaf 0)) = ?0\n" ++
    "rule (2 ?0 (leaf 1)) = ?0\nrule (1 ?0 ?1) = (1 ?1 ?0)\n" ++
    "rule (2 ?0 (1 ?1 ?2)) = (1 (2 ?0 ?1) (2 ?0 ?2))\n") with
  | .ok a => a.descriptor == compileDatalogDescriptor
      (Dsig.Horn.Congruence.eqCircuit Dsig.Horn.Congruence.ringRules 7 6)
  | .error _ => false

-- refusals
#guard (hornSpec "cfg" "cfg v1\nlog_rows 6\nlog_range 6\nstart 0\nrule 0 -> x1\n").toOption.isNone
#guard (hornSpec "egraph" "egraph v1\nlog_rows 7\nlog_range 6\nrule (1 ?0) = ?0\n").toOption.isNone
#guard (hornSpec "egraph" "egraph v1\nlog_rows 7\nlog_range 6\nrule (1 ?0 (leaf 0)) = ?1\n").toOption.isNone
#guard (hornSpec "egraph" "egraph v1\nlog_rows 7\nlog_range 6\nrule ?0 = ?1\n").toOption.isNone
#guard (hornSpec "cfg" "cfg v1\nlog_rows 6\nlog_range 6\nstart 0\n").toOption.isNone
#guard (hornSpec "cfg" "cfg v1\nlog_rows 6\nlog_range 6\nstart 0\nrule 0 t1\n").toOption.isNone
#guard match hornSpec "egraph" "egraph v1\nlog_rows 7\nlog_range 6\n" with
  | .ok a => a.descriptor == compileDatalogDescriptor (Dsig.Horn.Congruence.eqCircuit [] 7 6)
  | .error _ => false
#guard (hornSpec "ctl" "ctl v1\nlog_rows 6\nlog_range 6\nformula (p 1_0)\n").toOption.isNone
#guard (hornSpec "parity" "parity v1\nd 2\nlog_rows 2_4\nlog_range 6\n").toOption.isNone
#guard (hornSpec "ctl" "ctl v1\nlog_rows 6\nlog_range 6\nformula (eg (p 0))\n").toOption.isNone
#guard (hornSpec "ctl-nu" "ctl-nu v1\nlog_rows 6\nlog_range 6\nformula (eu (p 0) (p 1))\n").toOption.isNone
#guard (hornSpec "parity" "parity v1\nd 2\nlog_rows 7\n").toOption.isNone
#guard (hornSpec "parity" "parity v1\nd 2\nlog_rows 7\nlog_range 6\nlog_range 6\n").toOption.isNone

end Dsig.Horn.Emit
