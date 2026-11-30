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

## `nfa`

See `Dsig.Emit.NfaSpec` and `crates/dsig-certs/examples/regex_spec.rs`. The regex-to-NFA step
runs in Rust and is not verified: the theorem is about the NFA that was compiled.

## Open

* **Negation in Datalog.** Only positive programs are accepted. Negating an EDB relation
  (semipositive Datalog) needs an in-circuit non-membership proof against the public EDB;
  negating an IDB relation (general stratified negation) needs a completeness certificate for
  the lower stratum's model. Neither exists yet, and the parser rejects `!`.
* **Builder cost.** The Rust datalog builder's rule matching is `O(|facts of a relation|^body)`
  per rule per round; the Lean canonical witness counts multiplicities in `O(T²)` and is only
  meant for fixtures and KATs.
* **LRAT**, **register automata**: Lean checkers exist (`Dsig.CertCheckers.checkLratUnsat`,
  `Dsig.Automata.checkRegAutRun`) but no descriptor generator or soundness-through-`Sat` theorem.
* **ATL/tropical, parity**: in progress in another lane. `compileTropicalDualDescriptor` is
  emitted and loaded by pin but has no `Sat` soundness theorem yet.
