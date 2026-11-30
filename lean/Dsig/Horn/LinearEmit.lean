import Dsig.Horn.HeapDescriptor

/-! # `dsig-emit linear SPEC OUT`

A linear spec is the manifest text itself (`linearManifest`): header lines `linear v1`,
`width W`, `vars V`, `slots P C D`, `logs S IO E R`, then for each rule a `rule` line followed by
its atoms as `pers|cons|prod REL TERM…` with terms `vN` (variable) or `cN` (constant).

`parseLinearSpec` reads it, refuses unless the circuit is well formed (`LinearCircuit.wf`, what
`linearDescriptor_sound` needs) and unless the text is exactly `linearManifest` of what it parsed
to, so the manifest written next to the descriptor, and pinned by the Rust loader, is the program
the descriptor was compiled from. -/
namespace Dsig.Horn.Linear

open Dsig.Datalog.Positive

set_option autoImplicit false

/-- A natural written in decimal digits only. -/
def digits (s : String) : Except String Nat :=
  if !s.isEmpty && s.all Char.isDigit then pure s.toNat! else throw s!"not a number: {s}"

def parseTerm (s : String) : Except String Term :=
  match s.toList with
  | 'v' :: rest => Term.var <$> digits (String.ofList rest)
  | 'c' :: rest => Term.const <$> digits (String.ofList rest)
  | _ => throw s!"not a term: {s}"

def header (name : String) (n : Nat) : List String → Except String (List Nat)
  | l :: _ =>
    match l.splitOn " " with
    | w :: ws => if w == name && ws.length == n then ws.mapM digits else throw s!"expected {name} with {n} numbers"
    | [] => throw s!"expected {name}"
  | [] => throw s!"missing {name}"

def addAtom (rules : List LRule) (line : String) : Except String (List LRule) := do
  if line == "rule" then return rules ++ [⟨[], [], []⟩]
  match rules.getLast?, line.splitOn " " with
  | some r, kind :: rel :: ts =>
    let atom : Atom := ⟨← digits rel, ← ts.mapM parseTerm⟩
    let r ← match kind with
      | "pers" => pure { r with pers := r.pers ++ [atom] }
      | "cons" => pure { r with cons := r.cons ++ [atom] }
      | "prod" => pure { r with prod := r.prod ++ [atom] }
      | _ => throw s!"unknown atom kind {kind}"
    return rules.dropLast ++ [r]
  | none, _ => throw "an atom before any rule"
  | _, _ => throw s!"bad line {line}"

def parseRules (lines : List String) : Except String (List LRule) := lines.foldlM addAtom []

def parseLinearSpec (text : String) : Except String LinearCircuit := do
  let lines := (text.splitOn "\n").filter (· != "")
  unless lines.head? == some "linear v1" do throw "expected linear v1"
  let ls := lines.drop 1
  let w ← header "width" 1 ls
  let v ← header "vars" 1 (ls.drop 1)
  let sl ← header "slots" 3 (ls.drop 2)
  let lg ← header "logs" 4 (ls.drop 3)
  let rules ← parseRules (ls.drop 4)
  let c : LinearCircuit :=
    { prog := ⟨w.headD 0, rules⟩, vars := v.headD 0,
      persSlots := sl.getD 0 0, consSlots := sl.getD 1 0, prodSlots := sl.getD 2 0,
      logSteps := lg.getD 0 0, logIo := lg.getD 1 0, logEdb := lg.getD 2 0, logRange := lg.getD 3 0 }
  unless c.wf do throw "the program is not well formed for the circuit"
  unless linearManifest c == text do throw "the spec is not in canonical form"
  pure c

#guard (parseLinearSpec (linearManifest Dsig.Horn.Heap.heapCircuit)).toOption == some Dsig.Horn.Heap.heapCircuit
#guard (parseLinearSpec (linearManifest Dsig.Horn.Heap.cycleCircuit)).toOption == some Dsig.Horn.Heap.cycleCircuit
-- a variable past `vars`
#guard (parseLinearSpec "linear v1\nwidth 1\nvars 0\nslots 0 1 1\nlogs 1 1 1 1\nrule\ncons 1 v0\nprod 2\n").toOption.isNone
-- more consumed atoms than slots
#guard (parseLinearSpec "linear v1\nwidth 1\nvars 0\nslots 0 1 1\nlogs 1 1 1 1\nrule\ncons 1\ncons 2\nprod 2\n").toOption.isNone
-- a table too large
#guard (parseLinearSpec "linear v1\nwidth 1\nvars 0\nslots 0 1 1\nlogs 25 1 1 1\nrule\ncons 1\nprod 2\n").toOption.isNone
-- an extra space (refused by the parser)
#guard (parseLinearSpec "linear v1\nwidth 1\nvars 0\nslots 0 1 1\nlogs 1 1 1 1\nrule\ncons  1\nprod 2\n").toOption.isNone
-- a leading zero: parses to relation 1, but the text is not `linearManifest` of the circuit
#guard (parseLinearSpec "linear v1\nwidth 1\nvars 0\nslots 0 1 1\nlogs 1 1 1 1\nrule\ncons 01\nprod 2\n").toOption.isNone
#guard (match parseLinearSpec "linear v1\nwidth 1\nvars 0\nslots 0 1 1\nlogs 1 1 1 1\nrule\ncons 01\nprod 2\n" with
  | .error e => e == "the spec is not in canonical form"
  | .ok _ => false)
-- accepted
#guard (parseLinearSpec "linear v1\nwidth 1\nvars 0\nslots 0 1 1\nlogs 1 1 1 1\nrule\ncons 1\nprod 2\n").toOption.isSome

end Dsig.Horn.Linear
