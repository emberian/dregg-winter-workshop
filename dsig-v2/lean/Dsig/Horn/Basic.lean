import Dsig.Emit.DatalogSound

/-! # The Horn layer: one descriptor theorem for every logic that compiles to positive Datalog

A logic enters dsigc through this layer by giving

1. a translation `T : Spec → Program` into positive Datalog, and
2. a *semantic* soundness lemma: a derivation of the goal from (a subset of) the honest EDB of
   the instance means the spec relation. No field, table or gate appears in it.

`hornDescriptor_sound` is the only circuit theorem: a satisfying assignment of the `datalog`
descriptor of `canonProgram P` is a derivation in `P` of the public goal from the public EDB. It
is `compileDatalogDescriptor_sound` plus `derives_rename`. The logics so far:
`Dsig.Horn.CfgDescriptor` (context-free parsing), `Dsig.Horn.CtlDescriptor` (CTL, least-fixpoint
fragment), `Dsig.Horn.CongruenceDescriptor` (e-graph equalities modulo a rewrite system).

The public EDB and goal are read as field elements (`edbFacts`, `goalFact` take `.val`), so every
number in them is below `p61`. An honest encoding with a larger value (a word of length `p61`, a
world id or operator at or above `p61`) is not equal to anything `edbFacts` returns, and the
translations' `hedb` and goal hypotheses cannot hold for it. The theorems then say nothing about
such an instance rather than something wrong. `dsig_certs::horn` refuses such values before
proving.

`canonProgram P` renumbers each rule's variables by first occurrence, body first, which is how
`Dsig.Emit.Datalog.parseDatalog` numbers them; `programDlText` writes `P` as `.dl`, so for a
fixture `#guard (parseDatalog (programDlText …)).circuit == circuitOf (canonProgram P) …`
checks that `dsig-emit datalog` compiles the circuit the theorem is about. -/
namespace Dsig.Datalog.Positive

set_option autoImplicit false

/-! ## Renaming the variables of a rule -/

def Term.rename (ρ : Nat → Nat) : Term → Term
  | .const c => .const c
  | .var v => .var (ρ v)

def Atom.rename (ρ : Nat → Nat) (a : Atom) : Atom := ⟨a.rel, a.args.map (Term.rename ρ)⟩

def Rule.rename (ρ : Nat → Nat) (r : Rule) : Rule :=
  ⟨r.head.rename ρ, r.body.map (Atom.rename ρ)⟩

theorem Term.eval_rename (ρ : Nat → Nat) (env : Nat → Nat) (t : Term) :
    (t.rename ρ).eval env = t.eval (env ∘ ρ) := by
  cases t <;> rfl

theorem Atom.ground_rename (width : Nat) (ρ : Nat → Nat) (env : Nat → Nat) (a : Atom) :
    (a.rename ρ).ground width env = a.ground width (env ∘ ρ) := by
  unfold Atom.ground Atom.rename Atom.termAt
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a.args[j]? with
  | none => rfl
  | some t => exact Term.eval_rename ρ env t

/-! ## First-occurrence numbering -/

def Term.vars : Term → List Nat
  | .const _ => []
  | .var v => [v]

def Atom.vars (a : Atom) : List Nat := a.args.flatMap Term.vars

/-- The variables of a rule in first-occurrence order, body first, then the head. -/
def Rule.order (r : Rule) : List Nat :=
  ((r.body.flatMap Atom.vars) ++ r.head.vars).eraseDups

/-- The variables a rule's body binds (the parser's count). -/
def Rule.bodyVars (r : Rule) : Nat := (r.body.flatMap Atom.vars).eraseDups.length

end Dsig.Datalog.Positive

namespace Dsig.Horn

open Dsig.Datalog.Positive Dsig.Emit.Datalog Dsig.Ir Dsig.Piop

set_option autoImplicit false

/-- Renaming each rule's variables (by any map, per rule) derives nothing new. -/
theorem derives_rename (P : Program) (ρ : Rule → Nat → Nat) {edb : List Fact} {f : Fact}
    (h : Derives ⟨P.width, P.rules.map fun r => r.rename (ρ r)⟩ edb f) : Derives P edb f := by
  induction h with
  | edb hf => exact .edb hf
  | @fire r' env hr _ ih =>
    obtain ⟨r, hmem, hrr⟩ := List.mem_map.1 hr
    subst hrr
    have := Derives.fire (P := P) (edb := edb) (env ∘ ρ r) hmem fun a ha => by
      have := ih (a.rename (ρ r)) (List.mem_map_of_mem ha)
      rwa [Atom.ground_rename] at this
    simpa [Rule.rename, Atom.ground_rename] using this

def canonRule (r : Rule) : Rule := r.rename fun v => r.order.idxOf v

def canonProgram (P : Program) : Program := ⟨P.width, P.rules.map canonRule⟩

theorem derives_of_canon (P : Program) {edb : List Fact} {f : Fact}
    (h : Derives (canonProgram P) edb f) : Derives P edb f :=
  derives_rename P (fun r v => r.order.idxOf v) h

/-! ## The circuit of a program -/

/-- `vars` and `slots` as `parseDatalog` computes them. -/
def circuitOf (P : Program) (logRows logRange : Nat) : DatalogCircuit :=
  { prog := P
    vars := P.rules.foldl (fun m r => max m r.bodyVars) 0
    slots := P.rules.foldl (fun m r => max m r.body.length) 0
    logRows := logRows, logRange := logRange }

/-- **The descriptor theorem of the Horn layer.** -/
theorem hornDescriptor_sound (P : Program) (logRows logRange : Nat)
    (hwf : (circuitOf (canonProgram P) logRows logRange).wf = true) (pub w : TableAssignment)
    (h : Sat (compileDatalogDescriptor (circuitOf (canonProgram P) logRows logRange)) pub w) :
    Derives P (edbFacts (circuitOf (canonProgram P) logRows logRange) pub)
      (goalFact (circuitOf (canonProgram P) logRows logRange) pub) :=
  derives_of_canon P (Dsig.Emit.Datalog.Sound.compileDatalogDescriptor_sound _ hwf pub w h)

/-! ## `.dl` text -/

private def termText : Term → String
  | .const c => toString c
  | .var v => s!"v{v}"

private def atomText (names : List (String × Nat)) (a : Atom) : String :=
  let name := (names[a.rel - 1]?.map (·.1)).getD s!"undeclared{a.rel}"
  s!"{name}(" ++ ", ".intercalate (a.args.map termText) ++ ")"

private def ruleText (names : List (String × Nat)) (r : Rule) : String :=
  atomText names r.head ++ " :- " ++ ", ".intercalate (r.body.map (atomText names)) ++ ".\n"

/-- `P` as `.dl`. `names[i]` is relation `i + 1` with its arity, declared in that order. -/
def programDlText (names : List (String × Nat)) (P : Program) (logRows logRange : Nat) : String :=
  String.join (names.map fun (n, k) =>
    s!".decl {n}(" ++ ", ".intercalate ((List.range k).map fun j => s!"a{j}: number") ++ ")\n") ++
  s!".circuit log_rows {logRows} log_range {logRange}\n" ++
  String.join (P.rules.map (ruleText names))

end Dsig.Horn
