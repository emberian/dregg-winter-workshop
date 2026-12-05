import Dsig.Emit.StratSound

/-! # Falsifiers of the `stratified` descriptor

Each falsifier is a concrete assignment that a descriptor missing one check (or a program missing
stratification) accepts, while the stated relation fails; the acceptance and the failure are both
kernel evaluations.

* `falsifier_strat_misstratified`: `p :- !q.  q :- !p.` under the layering `p : 0, q : 1`, which
  `Program.stratOk` rejects. The descriptor (which does not depend on the strata) accepts the
  stable model `{q}` with goal `q`, while the stratified evaluation under that layering gives
  `{p}`. Without the stratification hypothesis `compileStratDescriptor_sound` would be false;
  `parseStratified` rejects the program.
* `falsifier_strat_drop_close`: allow-unless-denied with `blocked(1)` and `request(1)`. Without
  `close`, a model that omits the firing `deny(1)` proves `allow(1)`.
* `falsifier_strat_drop_need`: without `need`, a model with the unsupported fact `deny(0)` proves it.
* `falsifier_strat_drop_lt`: `p(x) :- p(x).` Without the `lt*` bounds, `p(0)` supports itself.
* `falsifier_strat_drop_edbok`: without `h_edbok`, the public EDB may hold `allow(1)` itself, so the
  goal holds with no allow rule firing; `perfect_derived_iff`, which policies rest on, needs the
  gate. -/
namespace Dsig.Emit.Strat.Falsifiers

open Dsig.Piop Dsig.Ir Dsig.Datalog.Positive Dsig.Datalog.Strat Dsig.Datalog.SccStratification
  Dsig.Emit.Strat Dsig.Emit.Strat.Sound

set_option autoImplicit false

private def col (xs : List Nat) : List Fp61 := xs.map Fp61.ofNat

def dropPull (c : StratCircuit) (nm : String) : CanonicalDescriptor :=
  { compileStratDescriptor c with logupPulls := (compileStratDescriptor c).logupPulls.filter (·.name != nm) }

def dropGate (c : StratCircuit) (nm : String) : CanonicalDescriptor :=
  { compileStratDescriptor c with polyGates := (compileStratDescriptor c).polyGates.filter (·.name != nm) }

def dropLt (c : StratCircuit) : CanonicalDescriptor :=
  { compileStratDescriptor c with beforeBounds := [rankBound] }

/-! ### Mis-stratification -/

/-- `p :- !q.  q :- !p.` with the layering `p : 0, q : 1`. -/
def cycCircuit : StratCircuit :=
  { prog := { width := 0, arity := [0, 0], domain := 1, stratum := [0, 1],
              clauses := [⟨⟨1, []⟩, [], [⟨2, []⟩], 0⟩, ⟨⟨2, []⟩, [], [⟨1, []⟩], 0⟩] }
    pslots := 0, nslots := 1, logH := 1, logG := 1, logRange := 1 }

def cycPub : FinAssign := ⟨[("h", "e", col [0, 0]), ("goal", "gk", col [1, 0])]⟩

/-- The stable model `{q}`: `q` is supported by `q :- !p`, and `p :- !q` does not fire. -/
def cycWit : FinAssign :=
  ⟨[("h", "m", col [0, 1]), ("h", "rank", col [0, 1]), ("h", "need", col [0, 1]),
    ("h", "hc", col [0, 1]), ("h", "hg", col [0, 1]), ("h", "hn0", col [1, 1]),
    ("g", "fire", col [0, 1]), ("g", "sup", col [0, 1]), ("g", "hrank", col [0, 1]), ("g", "ms", col [0, 1]),
    ("g", "nb0", col [1, 0]), ("g", "cj0", col [0, 1]), ("rng", "nr", col [1, 1])]⟩

theorem falsifier_strat_misstratified :
    cycCircuit.wf = true ∧ cycCircuit.prog.stratOk = false ∧
    checkSatBool (compileStratDescriptor cycCircuit) cycPub.toAssign cycWit.toAssign = true ∧
    goalFact cycCircuit cycPub.toAssign = (2, []) ∧
    perfectModel cycCircuit.prog (edbFacts cycCircuit cycPub.toAssign) (2, []) = false :=
  ⟨by decide, by decide, by rfl, by rfl, by decide⟩

#guard (parseStratified ".decl p()\n.decl q()\n.circuit domain 1\np() :- !q().\nq() :- !p().\n").toOption.isNone

/-! ### Allow unless denied -/

/-- `deny(u) :- blocked(u).  allow(u) :- request(u), !deny(u).` over `[0, 2)`; relations
`blocked = 1`, `request = 2`, `deny = 3`, `allow = 4`, so the fact `r(x)` has key `2 (r - 1) + x`. -/
def guardCircuit : StratCircuit :=
  { prog := { width := 1, arity := [1, 1, 1, 1], domain := 2, stratum := [0, 0, 0, 1],
              clauses := [⟨⟨3, [.var 0]⟩, [⟨1, [.var 0]⟩], [], 1⟩,
                          ⟨⟨4, [.var 0]⟩, [⟨2, [.var 0]⟩], [⟨3, [.var 0]⟩], 1⟩] }
    pslots := 1, nslots := 1, logH := 3, logG := 2, logRange := 2 }

/-- EDB `blocked(1)` (key 1), `request(1)` (key 3); goal `allow(1)` (key 7). -/
def guardPub : FinAssign := ⟨[("h", "e", col [0, 1, 0, 1, 0, 0, 0, 0]), ("goal", "gk", col [7, 0])]⟩

/-- The model `{blocked(1), request(1), allow(1)}`: `deny(1)` is omitted, so `allow(1)`'s
negated premise reads false. -/
def omitDenyWit : FinAssign :=
  ⟨[("h", "m", col [0, 1, 0, 1, 0, 0, 0, 1]), ("h", "rank", col [0, 0, 0, 0, 0, 0, 0, 1]),
    ("h", "need", col [0, 0, 0, 0, 0, 0, 0, 1]), ("h", "hg", col [0, 0, 0, 0, 0, 0, 0, 1]),
    ("h", "hp0", col [1, 1, 1, 1, 0, 0, 0, 0]), ("h", "hn0", col [0, 0, 0, 0, 1, 1, 0, 0]),
    ("g", "fire", col [0, 1, 0, 1]), ("g", "sup", col [0, 0, 0, 1]), ("g", "hrank", col [0, 0, 0, 1]),
    ("g", "ms", col [0, 0, 0, 1]), ("g", "mb0", col [0, 1, 0, 1]), ("g", "sp0", col [0, 0, 0, 1]),
    ("g", "cj0", col [0, 1, 0, 1]), ("g", "cj1", col [0, 1, 0, 1]),
    ("rng", "nr", col [7, 1, 0, 0]), ("rng", "nl0", col [1, 0, 0, 0])]⟩

theorem guard_public :
    edbFacts guardCircuit guardPub.toAssign = [(1, [1]), (2, [1])] ∧ goalFact guardCircuit guardPub.toAssign = (4, [1]) := by
  constructor <;> rfl

theorem guard_allow_denied : perfectModel guardCircuit.prog [(1, [1]), (2, [1])] (4, [1]) = false := by decide

theorem falsifier_strat_drop_close :
    checkSatBool (dropPull guardCircuit "close") guardPub.toAssign omitDenyWit.toAssign = true ∧
    checkSatBool (compileStratDescriptor guardCircuit) guardPub.toAssign omitDenyWit.toAssign = false ∧
    ¬ Sat (compileStratDescriptor guardCircuit) guardPub.toAssign omitDenyWit.toAssign :=
  ⟨by rfl, by rfl, fun h => by
    have := compileStratDescriptor_sound guardCircuit (by decide) (by decide) _ _ h
    rw [guard_public.1, guard_public.2, guard_allow_denied] at this
    cases this⟩

/-- Goal `deny(0)` (key 4). -/
def guardPub0 : FinAssign := ⟨[("h", "e", col [0, 1, 0, 1, 0, 0, 0, 0]), ("goal", "gk", col [4, 0])]⟩

/-- The perfect model plus the unsupported `deny(0)`. -/
def extraDenyWit : FinAssign :=
  ⟨[("h", "m", col [0, 1, 0, 1, 1, 1, 0, 0]), ("h", "rank", col [0, 0, 0, 0, 0, 1, 0, 0]),
    ("h", "need", col [0, 0, 0, 0, 1, 1, 0, 0]), ("h", "hc", col [0, 0, 0, 0, 0, 1, 0, 0]),
    ("h", "hg", col [0, 0, 0, 0, 1, 0, 0, 0]),
    ("h", "hp0", col [1, 1, 1, 1, 0, 0, 0, 0]), ("h", "hn0", col [0, 0, 0, 0, 1, 1, 0, 0]),
    ("g", "fire", col [0, 1, 0, 0]), ("g", "sup", col [0, 1, 0, 0]), ("g", "hrank", col [0, 1, 0, 0]),
    ("g", "ms", col [0, 1, 0, 0]), ("g", "mb0", col [0, 1, 0, 1]), ("g", "nb0", col [0, 0, 1, 1]),
    ("g", "sp0", col [0, 1, 0, 0]), ("g", "cj0", col [0, 1, 0, 1]), ("g", "cj1", col [0, 1, 0, 0]),
    ("rng", "nr", col [7, 1, 0, 0]), ("rng", "nl0", col [1, 0, 0, 0])]⟩

theorem guard_public0 :
    edbFacts guardCircuit guardPub0.toAssign = [(1, [1]), (2, [1])] ∧ goalFact guardCircuit guardPub0.toAssign = (3, [0]) := by
  constructor <;> rfl

theorem guard_deny0 : perfectModel guardCircuit.prog [(1, [1]), (2, [1])] (3, [0]) = false := by decide

theorem falsifier_strat_drop_need :
    checkSatBool (dropPull guardCircuit "need") guardPub0.toAssign extraDenyWit.toAssign = true ∧
    checkSatBool (compileStratDescriptor guardCircuit) guardPub0.toAssign extraDenyWit.toAssign = false ∧
    ¬ Sat (compileStratDescriptor guardCircuit) guardPub0.toAssign extraDenyWit.toAssign :=
  ⟨by rfl, by rfl, fun h => by
    have := compileStratDescriptor_sound guardCircuit (by decide) (by decide) _ _ h
    rw [guard_public0.1, guard_public0.2, guard_deny0] at this
    cases this⟩

/-! ### Rank order -/

/-- `p(x) :- p(x).` over `[0, 1)`. -/
def loopCircuit : StratCircuit :=
  { prog := { width := 1, arity := [1], domain := 1, stratum := [0],
              clauses := [⟨⟨1, [.var 0]⟩, [⟨1, [.var 0]⟩], [], 1⟩] }
    pslots := 1, nslots := 0, logH := 1, logG := 1, logRange := 1 }

def loopPub : FinAssign := ⟨[("h", "e", col [0, 0]), ("goal", "gk", col [0, 0])]⟩

/-- `p(0)` supported by itself at rank `0`. -/
def selfWit : FinAssign :=
  ⟨[("h", "m", col [1, 0]), ("h", "need", col [1, 0]), ("h", "hc", col [1, 0]), ("h", "hg", col [1, 0]),
    ("h", "hp0", col [1, 0]), ("g", "fire", col [1, 0]), ("g", "sup", col [1, 0]), ("g", "ms", col [1, 0]),
    ("g", "mb0", col [1, 0]), ("g", "sp0", col [1, 0]), ("g", "cj0", col [1, 0]), ("rng", "nr", col [2, 0])]⟩

theorem loop_public :
    edbFacts loopCircuit loopPub.toAssign = [] ∧ goalFact loopCircuit loopPub.toAssign = (1, [0]) := by
  constructor <;> rfl

theorem loop_underivable : perfectModel loopCircuit.prog [] (1, [0]) = false := by decide

theorem falsifier_strat_drop_lt :
    checkSatBool (dropLt loopCircuit) loopPub.toAssign selfWit.toAssign = true ∧
    checkSatBool (compileStratDescriptor loopCircuit) loopPub.toAssign selfWit.toAssign = false ∧
    ¬ Sat (compileStratDescriptor loopCircuit) loopPub.toAssign selfWit.toAssign :=
  ⟨by rfl, by rfl, fun h => by
    have := compileStratDescriptor_sound loopCircuit (by decide) (by decide) _ _ h
    rw [loop_public.1, loop_public.2, loop_underivable] at this
    cases this⟩

/-! ### EDB facts of defined relations -/

/-- EDB `blocked(1)`, `request(1)` and `allow(1)` itself; goal `allow(1)`. -/
def edbAllowPub : FinAssign := ⟨[("h", "e", col [0, 1, 0, 1, 0, 0, 0, 1]), ("goal", "gk", col [7, 0])]⟩

/-- The perfect model over that EDB: `deny(1)` fires, the allow rule does not, `allow(1)` is a fact. -/
def edbAllowWit : FinAssign :=
  ⟨[("h", "m", col [0, 1, 0, 1, 0, 1, 0, 1]), ("h", "rank", col [0, 0, 0, 0, 0, 1, 0, 0]),
    ("h", "need", col [0, 0, 0, 0, 0, 1, 0, 0]), ("h", "hc", col [0, 0, 0, 0, 0, 1, 0, 0]),
    ("h", "hg", col [0, 0, 0, 0, 0, 0, 0, 1]),
    ("h", "hp0", col [1, 1, 1, 1, 0, 0, 0, 0]), ("h", "hn0", col [0, 0, 0, 0, 1, 1, 0, 0]),
    ("g", "fire", col [0, 1, 0, 0]), ("g", "sup", col [0, 1, 0, 0]), ("g", "hrank", col [0, 1, 0, 0]),
    ("g", "ms", col [0, 1, 0, 0]), ("g", "mb0", col [0, 1, 0, 1]), ("g", "nb0", col [0, 0, 0, 1]),
    ("g", "sp0", col [0, 1, 0, 0]), ("g", "cj0", col [0, 1, 0, 1]), ("g", "cj1", col [0, 1, 0, 0]),
    ("rng", "nr", col [7, 1, 0, 0]), ("rng", "nl0", col [1, 0, 0, 0])]⟩

theorem edbAllow_public : edbFacts guardCircuit edbAllowPub.toAssign = [(1, [1]), (2, [1]), (4, [1])] := rfl

/-- `allow(1)` holds with no allow instance firing. -/
theorem edbAllow_unexplained :
    perfectModel guardCircuit.prog [(1, [1]), (2, [1]), (4, [1])] (4, [1]) = true ∧
    ¬ ∃ ie ∈ instances guardCircuit.prog, (instRule guardCircuit.prog ie).head = (4, [1]) ∧
      fires (instRule guardCircuit.prog ie) (perfectModel guardCircuit.prog [(1, [1]), (2, [1]), (4, [1])]) = true := by
  decide

theorem falsifier_strat_drop_edbok :
    checkSatBool (dropGate guardCircuit "h_edbok") edbAllowPub.toAssign edbAllowWit.toAssign = true ∧
    checkSatBool (compileStratDescriptor guardCircuit) edbAllowPub.toAssign edbAllowWit.toAssign = false ∧
    edbFacts guardCircuit edbAllowPub.toAssign = [(1, [1]), (2, [1]), (4, [1])] ∧
    ¬ ∃ ie ∈ instances guardCircuit.prog, (instRule guardCircuit.prog ie).head = (4, [1]) ∧
      fires (instRule guardCircuit.prog ie) (perfectModel guardCircuit.prog [(1, [1]), (2, [1]), (4, [1])]) = true :=
  ⟨by rfl, by rfl, edbAllow_public, edbAllow_unexplained.2⟩

end Dsig.Emit.Strat.Falsifiers
