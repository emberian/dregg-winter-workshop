# Programmable logic certificates (`dsig-emit <kind> SPEC OUT`)

A user writes a spec, `dsig-emit` (Lean) compiles it to a pinned dCBOR descriptor, and Rust
builds a witness and proves against the descriptor under its pin. Every kind below has a Lean
theorem of the form *a satisfying assignment of the compiled descriptor makes the spec relation
hold*, plus at least one tooth: a concrete assignment that a descriptor missing one check
accepts and the real one rejects, both checked by kernel evaluation of `checkSatBool`.

| kind | spec | relation proved (Lean) | soundness theorem | teeth |
|---|---|---|---|---|
| `nfa` | `nfa v1` automaton | word ∉ L(A) | `compileNfaAbsenceDescriptor_sound` | `tooth_nfa_missing_close_forges_absence` |
| `datalog` | `.dl` program (Soufflé subset) | goal ∈ least model of the program over the public EDB (`Dsig.Datalog.Positive.Derives`) | `Dsig.Emit.Datalog.Sound.compileDatalogDescriptor_sound` | `tooth_datalog_drop_lt`, `tooth_datalog_drop_act` |
| `farkas` | dimensions | the public integer system `A x ≤ b` is infeasible | `Dsig.Emit.Certs.FarkasSound.compileFarkasDescriptor_sound` (`FarkasSpec.sound` for every accepted spec) | `tooth_farkas_drop_y_range` |
| `stratified` | `.dl` with `!negation`, `.circuit domain N` | goal ∈ perfect model of the stratified program over the public EDB (`Dsig.Datalog.Strat.perfectModel`) | `Dsig.Emit.Strat.Sound.compileStratDescriptor_sound` | `tooth_strat_misstratified`, `tooth_strat_drop_close`, `tooth_strat_drop_need`, `tooth_strat_drop_lt`, `tooth_strat_drop_edbok` |
| `linear` | `linear v1` rules (persistent, consumed, produced atoms) | a run takes the public initial multiset of facts to exactly the public final one, reading persistent facts from the public EDB (`Dsig.Horn.Linear.Reaches`) | `Dsig.Horn.Linear.linearDescriptor_sound` (names the run `firings c w`); for the heap machine `Dsig.Horn.Heap.heapDescriptor_sound` | `balance_without_births_admits_cycle` (Lean) and the circuit test `cycle_balances_without_births_and_is_rejected_with_them` |
| `policy` | agent policy (`allow if` / `deny if`) | the request is a public fact, some allow rule fires, no deny rule fires (in the perfect model) | `Dsig.Policy.AgentPolicySound.compilePolicy_sound` | `tooth_policy_shape` and the stratified teeth |

Not yet programmable (see *Open* below): LRAT, register automata, ATL/tropical and parity.

`dsig-emit` below means `lean/.lake/build/bin/dsig-emit` (`lake build dsig-emit` in `lean/`).
Proving runs belong on a build box, not a laptop.

## `datalog`: a guardrail policy

`policy.dl` (this is `crates/dsig-certs/tests/kat/datalog_rbac.dl`):

```
.decl role(user: number, role: number)
.decl inherits(child: number, parent: number)
.decl grants(role: number, action: number)
.decl has_role(user: number, role: number)
.decl allow(user: number, action: number)
.circuit log_rows 4 log_range 5
has_role(u, r) :- role(u, r).
has_role(u, p) :- has_role(u, r), inherits(r, p).
allow(u, a) :- has_role(u, r), grants(r, a).
```

**Spec → descriptor.**

```
$ dsig-emit datalog policy.dl policy.dsig.cbor
policy.dsig.cbor  cbor_bytes=4538  cbor_pin=40fb78ac…4910  manifest_pin=e172152e…dbf5
```

This writes `policy.dsig.cbor` and `policy.dsig.cbor.dlprog`, the resolved program the Rust
builder reads (the `.dl` parser exists only in Lean). The descriptor pin fixes the circuit; the
manifest pin fixes the program names and numbering a caller reads statements through. Rejected
with a line number: negation (`!p(x)`), a head variable the body does not bind, an undeclared
relation, an arity mismatch, a repeated `.decl` parameter, a constant at or above `p61`, any
other directive.

**Prove and verify.** `facts.txt` is the public EDB:

```
role(7, 1).
inherits(1, 2).
inherits(2, 3).
grants(3, 42).
grants(1, 5).
```

```
$ cargo run --release -p dsig-certs --example datalog_prove -- \
    policy.dsig.cbor <cbor_pin> <manifest_pin> facts.txt 'allow(7, 42)'
proved and verified allow(7, 42)
tampered goal Fact { rel: 5, args: [7, 43] } rejected: Proof(…)
```

In code (`dsig_certs::datalog`):

```rust
let desc = dsig_certs::pinned::load_user(&bytes, &cbor_pin)?;
let c = DatalogCircuit::load(desc, &manifest, &manifest_pin)?;
let p = c.program();
let edb = vec![p.fact("role", &[7, 1])?, /* … */];
let goal = p.fact("allow", &[7, 42])?;
let proof = c.prove(&edb, &goal, &mut XofRng::from_os()?)?;
c.verify(&edb, &goal, &proof)?;
```

The EDB and the goal are public; the derivation (which roles, which inheritance steps) stays
private.

**Tamper.** `prove_rbac_round_trip_and_tamper` (`crates/dsig-certs/tests/datalog.rs`) checks that
the same proof fails for another goal, for an EDB with one fact changed, and for the EDB without
`inherits(2, 3)`. The builder refuses goals that are not derivable (`allow(7, 43)`,
`allow(8, 42)`, or `allow(7, 42)` once `inherits(2, 3)` is removed), and refuses facts whose
values the field would reduce.

**What the theorem says.** For a well-formed circuit (`DatalogCircuit.wf`, which the parser
establishes),

```lean
theorem compileDatalogDescriptor_sound (c : DatalogCircuit) (hwf : c.wf = true) (pub w)
    (h : Sat (compileDatalogDescriptor c) pub w) :
    Derives c.prog (edbFacts c pub) (goalFact c pub)
```

`edbFacts`/`goalFact` read exactly the public columns `DatalogCircuit::verify` sets, and
`derives_iff_least_model` shows `Derives` is membership in every rule-closed set containing the
EDB. The circuit: one fact table whose rows are EDB rows, rule applications (degree-2 gates bind
head and body slots to the rule's atoms under the row's variables) or inactive rows; body slots
are LogUp pulls into the same table at a strictly smaller range-checked rank.

**Witness agreement.** `kat_path_matches_lean` and `kat_rbac_matches_lean` compare every public
and committed column of the Rust builder with the Lean emitter's canonical witness
(`buildDatalogWitness`, written to `tests/kat/<name>.kat.txt`).

## `policy`: an agent tool-call guardrail

`tool.policy` (this is `crates/dsig-certs/tests/kat/policy_tool.policy`):

```
policy v1
domain 4
name assistant 1
name auditor 2
name read_file 1
name send_email 2
name payroll 3
name ops 1
request call(agent, tool, resource)
input grant(agent, tool)
input member(agent, team)
input team_grant(team, tool)
input sensitive(resource)
input approved(agent, resource)
input quarantined(agent)
derive can(a, t) if grant(a, t)
derive can(a, t) if member(a, g), team_grant(g, t)
allow if can(agent, tool)
deny if sensitive(resource), !approved(agent, resource)
deny if quarantined(agent)
```

The request's field names (`agent`, `tool`, `resource`) denote the request inside `allow` and
`deny` bodies; other identifiers are rule variables or named constants. Deny overrides allow. The
file compiles to stratified Datalog (`allowed`, `denied` and
`permitted(f…) :- call(f…), allowed(f…), !denied(f…)`), and from there to the `stratified`
descriptor.

```
$ dsig-emit policy tool.policy tool.dsig.cbor
tool.dsig.cbor  cbor_bytes=10218  cbor_pin=4ca64503…1972  manifest_pin=ea2eee49…a3a7
```

**Prove, verify, tamper** (`crates/dsig-certs/tests/stratified.rs`):

```rust
let c = StratCircuit::load(load_user(&bytes, &cbor_pin)?, &manifest, &manifest_pin)?;
let p = c.program();
let k = |n: &str| p.constant(n).unwrap();
let edb = vec![
    p.fact("call", &[k("assistant"), k("read_file"), k("payroll")])?,
    p.fact("member", &[k("assistant"), k("ops")])?,
    p.fact("team_grant", &[k("ops"), k("read_file")])?,
    p.fact("sensitive", &[k("payroll")])?,
    p.fact("approved", &[k("assistant"), k("payroll")])?,
];
let goal = p.fact("permitted", &[k("assistant"), k("read_file"), k("payroll")])?;
let proof = c.prove(&edb, &goal, &mut XofRng::from_os()?)?;
c.verify(&edb, &goal, &proof)?;
```

The same proof fails without `approved(assistant, payroll)` (the sensitive-resource deny fires),
with `quarantined(assistant)` added, and for `send_email`. The builder refuses those requests
outright. The public facts and the request are public; which rule allowed the call, and the
derived `can` facts, stay private.

**What the theorem says.** For a policy `parsePolicy` accepts (`PolicySpec.ok`), a satisfying
assignment whose public goal is `permitted(x)` certifies, in the perfect model over the public
facts: `request(x)` is a public fact; some allow rule fires for `x`; no deny rule fires for `x`.

```lean
theorem compilePolicy_sound (s : PolicySpec) (hok : s.ok = true) (pub w)
    (h : Sat (compileStratDescriptor s.strat.circuit) pub w) {xs} (hxs : xs ∈ tuples domain k)
    (hgoal : goalFact s.strat.circuit pub = (s.permitted, padTo width xs)) :
    (s.req, x) ∈ edbFacts … ∧ (∃ allow instance with head allowed(x) firing) ∧
      (∀ d, s.denied = some d → ¬ ∃ deny instance with head denied(x) firing)
```

## `stratified`: Datalog with negation

`.dl` as for `datalog`, with negated body atoms and a finite domain:

```
.decl request(user: number, action: number)
.decl blocked(user: number)
…
.circuit domain 4
deny(u, a) :- request(u, a), blocked(u).
allow(u, a) :- request(u, a), role(u, r), grants(r, a), !deny(u, a).
```

`dsig-emit stratified SPEC OUT` writes `OUT` and `OUT.slprog` and prints both pins. Every head
variable and negated variable must be bound by a positive atom; `_` inside a negation, a cycle
through negation, and constants outside the domain are rejected. The circuit commits one model bit
per fact of the Herbrand base and checks closure (every firing ground instance's head is in the
model) and well-founded support (every non-EDB fact has a firing instance whose positive premises
have smaller ranks); `compileStratDescriptor_sound` shows the committed model is then the perfect
model. EDB facts must belong to relations no rule defines (`h_edbok`). Cost: one row per fact of
the Herbrand base and one per ground instance, so the domain and the variable counts must stay
small (each table at most `2^24` rows; the parser counts before enumerating).

## `farkas`: infeasibility of a linear system

`dims.farkas`:

```
farkas v1
log_rows 3
vars 3
log_range 10
```

```
$ dsig-emit farkas dims.farkas farkas.dsig.cbor
farkas.dsig.cbor  cbor_bytes=2275  cbor_pin=3b7f2047…6a58
```

(These dimensions give the pinned `farkas_r8_v3`, byte for byte.) Accepted dimensions are
exactly those the theorem covers: `1 ≤ log_rows ≤ 24`, `1 ≤ vars ≤ 62`, `1 ≤ log_range ≤ 24`,
`log_rows + 2 · log_range ≤ 60`.

```rust
let c = FarkasCircuit::from_user(dsig_certs::pinned::load_user(&bytes, &pin)?)?;
let system = vec![Inequality { coeff: vec![2, -1], bound: 0 },
                  Inequality { coeff: vec![-1, 1], bound: -1 },
                  Inequality { coeff: vec![-1], bound: 0 }];
let y = c.synthesize(&system).expect("infeasible, certificate fits");
let proof = c.prove(&system, &y, &mut XofRng::from_os()?);
c.verify(&system, &proof)?;
```

The system is public; the multipliers stay private. **Tamper:** `lp_circuits.rs` checks that
forged multipliers fail with the specific verifier error; `tooth_farkas_drop_y_range` shows that
without the multiplier range check the multiplier `-1` "proves" the feasible system `0 · x ≤ 1`.

```lean
theorem compileFarkasDescriptor_sound (hR : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    (hsz : logRows + 2 * logRange ≤ 60) (pub w)
    (h : Sat (compileFarkasDescriptor logRows vars logRange) pub w) :
    ¬ ∃ x : List Int, ∀ r ∈ farkasSystem logRows vars pub, dot r.coeff x ≤ r.bound
```

The conclusion has the shape of `Dsig.CertCheckers.farkasUnsat_implies_infeasible`.
`kat_farkas_witness_matches_lean` checks the Rust witness against `farkasAssign` column for
column.

## `linear`: multiset rewriting (linear Horn clauses)

Positive Datalog never uses a fact up, so it cannot say "this cell is freed" or "this token was
spent". A linear rule reads persistent facts from the public EDB, consumes linear facts from the
state and produces new ones:

```
linear v1
width 5
vars 7
slots 1 4 4
logs 3 3 3 3
rule
pers 5 v0 c1 v2 c0 v1
cons 1 v0
cons 4 v4
cons 2 v2 v6
prod 1 v1
prod 3 v4 c0
prod 2 v2 v4
…
```

(`pers|cons|prod REL TERM…`, terms `vN` / `cN`; facts are padded to `width`; `slots` bounds the
persistent, consumed and produced atoms per rule; `logs` are the log sizes of the step, initial and
final, EDB and range tables.) `dsig-emit linear SPEC OUT` writes `OUT` and `OUT.lprog` and prints
both pins; it refuses a spec that is not well formed or not in canonical form
(`Dsig.Horn.Linear.parseLinearSpec`). The circuit is one LinMem bus of `(fact, birth)` tokens:
initial facts pushed at birth `0`, step `t`'s products at `t + 1`, each consumed fact popped with
the birth it names, final facts popped. A before-bound keeps each consumed birth at most its
step, which is what makes balance a run (`lrun_of_balanced`); without it a cycle balances from
nothing (`balance_without_births_admits_cycle`). The run stays private; the initial, final and
EDB facts are public.

`dsig_certs::linear::HeapCertificate` uses it for memory safety of heap programs
(`lean/Dsig/Horn/Heap.lean`): states are encoded one fact per register and per cell (`pt(l, v)`
or `free(l)`), instructions are separation-logic small axioms, and `heap_sound` turns a linear run
into a run of the machine, every access on an allocated cell. Read as positive Datalog, the same
rules accept a load from a freed cell (`datalog_reading_accepts_use_after_free`); read linearly
they do not (`linear_rejects_use_after_free`).

## `lp_bound`: a lower bound on a linear objective over a committed right-hand side

Pinned only: `lp_bound_r16_v3` is `compileLpBoundDescriptor 4 3 10` (16 constraint rows, 3
variables, entries in `[-512, 512)`). The constraint matrix `A`, the objective `c` and the claim
`L` are public; the right-hand side `b` is committed. The certificate is a scaled dual solution:
row multipliers `y ≥ 0` and an objective multiplier `y0 ≥ 1` with `yᵀA + y0 c = 0` and
`yᵀb + y0 L ≤ 0`, so an optimal dual point proves the optimum itself.

```rust
let c = LpBoundCircuit::r16_v3();
let s = LpBoundStatement { a, c: cost, claim: 22 };           // public
let w = LpBoundWitness { b: limits_and_loads, y, y0: 1 };     // private
assert!(check_lp_bound(&s, &w));
let proof = c.prove(&s, &w, &mut XofRng::from_os()?);
c.verify(&s, &proof)?;
```

```lean
theorem compileLpBoundDescriptor_sound (hR : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    (hsz : logRows + 2 * logRange ≤ 60) (pub w)
    (h : Sat (compileLpBoundDescriptor logRows vars logRange) pub w) (x : List Rat)
    (hx : ∀ i < 1 <<< logRows,
      dotRat ((List.range vars).map fun j => readInt (pub "row" s!"a{j}" i)) x ≤ (readInt (w "row" "b" i) : Rat)) :
    (readInt (pub "bnd" "claim" 0) : Rat) ≤ dotRat ((List.range vars).map fun j => readInt (pub "bnd" s!"c{j}" 0)) x
```

`b` is read from the committed column, so the bound is about whatever `b` the proof committed;
the proof does not show that `A x ≤ b` has a solution, and nothing here ties `b` to a commitment
the verifier already holds. `compileLpBoundDescriptor_objective_bounded`: `c · x` is also bounded
below on `A x ≤ β` for every `β`. **Tamper:** `lpBound_rejects_zero_objective_multiplier` shows
that without `y0_range` the multipliers `y = 0, y0 = 0` prove the false claim `1 ≤ x₀` over
`0 · x ≤ 0`; `tests/lp_bound.rs` checks a flipped dual sign, a claim above the optimum, a
different committed `b` and the zero multipliers against the verifier, and
`kat_lp_bound_witness_matches_lean` the Rust witness against `lpBoundAssign`.

## `nfa`

See `Dsig.Emit.NfaSpec` and `crates/dsig-certs/examples/regex_spec.rs`. The regex-to-NFA step
runs in Rust and is not verified: the theorem is about the NFA that was compiled.

## Open

* **Infinite domains for negation.** `stratified` and `policy` ground over a declared domain
  `[0, N)`; values outside it cannot be named. For safe programs this is the standard perfect
  model on that Herbrand universe, but there is no theorem yet that it agrees with the perfect
  model over all naturals when the domain contains the active domain. The positive `datalog`
  kind has no domain limit.
* **Builder cost.** The Rust datalog builder's rule matching is `O(|facts of a relation|^body)`
  per rule per round; the Lean canonical witness counts multiplicities in `O(T²)` and is only
  meant for fixtures and KATs.
* **The legacy policy surface** (`Dsig.Policy.SurfaceRoundtrip`, four propositional commands) is
  not compiled through `policy`; it keeps its own descriptor.
* **LRAT**, **register automata**: Lean checkers exist (`Dsig.CertCheckers.checkLratUnsat`,
  `Dsig.Automata.checkRegAutRun`) but no descriptor generator or soundness-through-`Sat` theorem.
* **ATL/tropical, parity**: in progress in another lane. `compileTropicalDualDescriptor` is
  emitted and loaded by pin but has no `Sat` soundness theorem yet.
