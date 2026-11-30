# Semantic arithmetization: logics, rewrites and automata to proofs

Lane `explore-arith`, 2026-11-29/30. The question: what should dsigc's semantic layer be? The
aim is to prove things directly about programs, rewrites and logics, not about hand-built circuits.
The answer built here is the **Horn layer** (`lean/Dsig/Horn/`). A logic enters dsigc by a
translation into positive Datalog and a *semantic* soundness lemma, with no field, table or gate
in it. The circuit soundness is two theorems proved once:

* `Dsig.Horn.hornDescriptor_sound` (least fixpoints, ranked rows), and
* `Dsig.Horn.hornGfpDescriptor_sound` (greatest fixpoints, unranked rows).

Both are statements about the existing `datalog` descriptor and its rank-free variant. The Rust
prover for every logic is the existing generic one (`dsig_certs::datalog`), plus a gfp witness
builder.

## 1. What existed (inventory)

**In dsig-v2.** The programmable kinds (`docs/dsigc.md`) each carry their own circuit soundness
proof: `nfa`, `datalog` (`Emit/DatalogSound.lean`, 709 lines), `stratified`, `policy`, `farkas`.
The islands in `lean/Dsig/{Kripke,Automata,Rewrite,Coalgebra,Compiler}` are bespoke compilers
onto the older `Dsig.Piop.Ir` layer, each with its own soundness proof:

* `Kripke/ModalFixpoint.lean`, 3083 lines: a μ-calculus PIOP compiler, ranks for μ and
  post-fixpoints for ν.
* `Automata/Compositional.lean`, 2474 lines: DFA, VPA and tree-automaton compilers.
* `Rewrite/InteractionNet.lean`, 716 lines.
* `Compiler/SlottedEgraph.lean`, 1932 lines: a Bool checker `checkEqSatCert`; no circuit.
* `Hypergraph/Extract.lean`: an extracted e-graph term as a netlist (translation validation of
  the extraction, not of the equalities).

Each new logic has cost a new compiler and a new circuit proof of 700 to 3000 lines.

**In the prior repos** (two read-only inventories; paths under `metatheory/` in breadstuffs and
`lean/Obend/` in obend):

* breadstuffs `Dregg2/Crypto/Chain.lean`: `Chain.bridge`, one relation-parametric certificate
  theorem for DFA, VPA, CFG, pushdown replay and graph rewriting. It works at the relation level
  only, with no constraints.
* breadstuffs `Dregg2/Datalog/{FixpointCert,StratifiedCert,JoinClosure}.lean`: Datalog fixpoint
  certificates as checked Lean programs over an MMR-committed EDB. They are not arithmetized; one
  rule firing has an AIR, in `Circuit/Emit/DerivationEmit.lean`.
* breadstuffs `Dregg2/Proof/{CTL,MuCalculus}.lean`: CTL and μ-calculus semantics only.
* breadstuffs `Dregg2/Crypto/{Cfg,CfgCompact}.lean`: CFG replay certificates. Only the Dyck
  grammar `S → [S] | ε` is in a circuit (`DyckStackRefine.lean`, finite language), and CYK and
  Earley exist only as proposals.
* breadstuffs `Logic/FiniteSignatureFOLDescriptorIR2.lean`: first-order logic compiled by grounding
  the quantifiers. Exponential in nesting.
* obend `SymbolicZk/RankedFixpointArith.lean`: rank certificates for least models and the
  well-founded semantics, and the one fixpoint gate that was arithmetized.
* obend `SymbolicZk/CamUnifyArith.lean`: a Bool checker for a union-find proof forest, the
  closest thing to egg explanations.
* obend `SemanticKG/SlottedEGraph.lean` and `Analysis/EqSatHypergraph.lean`: Bool checkers only.
* minidregg `Compiler/Emit.lean`: `emit_accepts_iff`, the one generic arithmetization with a
  single theorem, for arithmetic expressions only.
* minidregg `Compiler/Tower256AlgebraicCert.lean`: a DFA run as a zerocheck plus LogUp.

Nothing in any repo compiles a logic to Datalog and Datalog to a circuit under one theorem, and
no e-graph or CTL certificate was ever put in a circuit. dsig-v2's `datalog` descriptor is the
only fixpoint circuit with a `Sat`-soundness theorem, so it is the join the inventories were
missing.

## 2. Literature (`~/paperbin`)

* `flatt2022-small-proofs-congruence-closure.txt`: an e-graph explanation is a proof DAG of
  axiom instances and congruence edges, and greedy minimization gives `O(n log n)` proofs about
  73% the size of Z3's. In our translation each derived `eq` fact is one row, so explanation size
  is row count.
* `2022-zhang-relational-e-matching-popl22-2108.02290.txt`: e-matching is conjunctive-query
  evaluation. A rewrite rule's left side is a join over e-node atoms, which is exactly `flat` in
  `Dsig.Horn.Congruence`.
* `2026-rossel-koehler-goens-grosser-steuwer-lean-egg-popl26.txt`: egg explanations reconstructed
  as Lean proofs (no ZK); the explanation is the certificate, and egg is untrusted.
* `2025-schneider-slotted-e-graphs-bound-variables-pldi25.txt`: binders; not covered here
  (`Compiler/SlottedEgraph.lean` has the checker).
* `2024-luick-zksmt-vm-smt-zero-knowledge-usenix24.txt` (fetched): ZKSMT, a VM whose
  instructions are proof rules, over a committed expression DAG with RAM-style memory checks. It
  reports no per-step constraint counts.
* `2021-fang-darais-zero-knowledge-static-analysis-ccs21.txt` (fetched): fixpoints of abstract
  interpretation checked as post-fixpoints in a circuit, `O(mv + m log m)`; it notes that checking
  a post-fixpoint needs no iteration. That is the gfp half here.
* `2026-zero-knowledge-model-checking-2605.00487.txt` (fetched): ZK model checking with a
  *private* system and a public ranking-function certificate (explicit `2^12` states, or a
  symbolic scheme with Farkas certificates). It proves a different statement from ours, where
  the system is public and the witness private. A private system needs a private EDB (§8).
* `2026-flowlog-rethinking-datalog-differential-dataflow-static-analysis-2607.23971.txt`: Datalog
  as the analysis IR; supports Datalog as the semantic layer.

## 3. Alternatives, compared on our own construction

Notation: `R` rules, `V` variables per rule, `S` body slots (largest body), `w` width (largest
arity), `T = 2^logRows` rows.

| design | soundness per new logic | circuit cost per derived fact | status |
|---|---|---|---|
| A. bespoke descriptor per logic (status quo) | new compiler and 700 to 3000 lines of circuit proof | tightest: only the columns the logic needs | `nfa`, `farkas`, `Kripke/*`, `Automata/*` |
| **B. Horn layer, least fixpoint** | translation plus a semantic lemma (230 to 420 lines, no circuit) | one row; `R + V + 3 + w + S(w + 4)` committed columns, `S + 1` lookups, `S + 1` range bounds | **built** |
| **B'. Horn layer, greatest fixpoint** | same | B without the range bounds | **built** |
| C. Lean-verified Bool checker run in a zkVM | VM correctness composed with the checker's soundness | about 10² VM cycles per certificate step (hashing or lookups and control) against one row | no zkVM with a soundness theorem in dsig-v2 (`semantic-zkvm` lane) |
| D. proof-rule VM (ZKSMT) | per instruction, plus the RAM argument | one VM step per inference, plus memory consistency | B is its relational special case: no program counter, LogUp into the fact table in place of RAM |
| E. grounding (breadstuffs FOL, our `stratified`) | one compiler | one row per Herbrand-base fact | exponential in variables; `stratified` already is this, bounded |
| F. ranking-function ZK model checking | per scheme | public certificate, private system | different statement; needs a private EDB |

Measured on the fixtures (columns from the emitted descriptors; times on a build box,
`-C target-cpu=native`, `--release`; proof bytes from `ZkPiopProof::to_bytes`):

Run on a 32-core build box at `77f78a6` (load 4 to 7, two repetitions; numbers are from the second):

| fixture | R | V | S | w | committed cols (fact table) | rows | EDB facts | prove | verify | proof |
|---|---|---|---|---|---|---|---|---|---|---|
| `horn_cfg_brackets`: `(()())` with `S → ε \| ( S ) S` | 2 | 5 | 4 | 3 | 41 | 64 | 13 | 496 ms | 18.6 ms | 967 KB |
| `horn_ctl` root (`EU`, `AX`, `EX`, `AU` likewise) | 18 | 4 | 3 | 4 | 53 | 64 | 17 | 471 ms | 18.9 ms | 968 KB |
| `horn_ctl_nu` root (gfp descriptor) | 14 | 4 | 3 | 4 | 49 | 64 | 17 | 441 ms | 18.7 ms | 921 KB |
| `horn_egraph_ring`: `a(b+0) ≈ ab` | 9 | 8 | 5 | 4 | 64 | 128 | 6 | 696 ms | 18.7 ms | 1111 KB |
| `horn_egraph_ring`: `a(b+c) ≈ ac+ab` | 9 | 8 | 5 | 4 | 64 | 128 | 9 | 655 ms | 19.5 ms | 1118 KB |
| reference `datalog_rbac` (hand-written, same descriptor) | 3 | 3 | 2 | 2 | 23 | 16 | 5 | 651 ms | 14.9 ms | 650 KB |

The column counts match `R + V + 3 + w + S(w + 4)`. With only congruence (`R = []`) the e-graph
circuit has 51 columns (5 rules, 7 variables, 4 slots); the distributivity rule's 5 body atoms
set `S = 5` for every rule.

The 16-row reference proves no faster than the 64-row parse, so at these sizes prover time is
fixed overhead, not columns or rows.

The proof size is about 1 MB at 64 to 128 rows whatever the logic. It is the PIOP's
per-commitment and per-column opening cost (`notes/explore-pcs.md`). The 23-column, 16-row
reference is 650 KB; the fixtures' extra columns and rows add 0.27 to 0.47 MB, and at these
sizes the two cannot be separated. The fixtures are correctness instances, not a benchmark.

B wins on everything except columns per row, where A is 2 to 3 times leaner for a fixed logic
(an e-graph step needs about 20 columns bespoke, against 64 here). That is the price of one
theorem, and it can be paid down inside the layer rather than per logic: split the fact table by
body arity, so that a rule with 2 body atoms does not pay for 5 slots. That is a change to one
descriptor and one proof.

## 4. What was built

All files are in `lean/Dsig/Horn/`. There is no `sorry`, no `admit` and no new axiom; every
theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

| file | theorem | statement |
|---|---|---|
| `Basic.lean` | `hornDescriptor_sound` | `Sat (compileDatalogDescriptor (circuitOf (canonProgram P) …)) pub w → Derives P (edbFacts …) (goalFact …)` |
| | `derives_rename` | per-rule variable renaming derives nothing new (`canonProgram` is how the `.dl` parser numbers variables) |
| `Gfp.lean` | `gfpDescriptor_sound`, `hornGfpDescriptor_sound` | `Sat (gfpDescriptor c) pub w → GfpDerives …`: the goal lies in a post-fixpoint of the immediate-consequence operator |
| `Cfg.lean` | `cfgProgram_sound` | a derivation of `n_S(0, |w|)` from any subset of `wordEdb w` is a parse: `G.Language w`; any CFG, ε-productions included, no normal form |
| `CfgDescriptor.lean` | `cfgDescriptor_sound` | descriptor to parse |
| `Ctl.lean` | `ctlProgram_sound` | ⊤, literals, ∧, ∨, EX, AX, EU, AU over `kripkeEdb M` (universal steps walk an indexed successor list that must start at `deg`) |
| `CtlDescriptor.lean` | `ctlDescriptor_sound` | descriptor to `Holds M φ w` |
| `CtlNu.lean` | `nuProgram_sound`, `nuCtlDescriptor_sound` | EX, AX, EG, AG through the gfp descriptor, against path semantics (EG: an infinite path; AG: every reachable world) |
| `Congruence.lean` | `eqProgram_sound`, `dagEqProgram_sound` | the explanation calculus (refl, symm, trans, congruence, rule instances) over e-nodes; `eq(x, y)` means `I x ≈_R I y` for every interpretation satisfying the e-nodes, and for the decoding of a DAG whose children precede their parents |
| | `Equiv.eval_eq` | `≈_R` holds only between terms equal in every algebra satisfying `R` (the relation is not trivial) |
| `CongruenceDescriptor.lean` | `egraphDescriptor_sound` | descriptor to `Equiv R (decode nodes x) (decode nodes y)`, given the verifier's check `egraphStatementOk nodes x y` (DAG well formed, both ids inside it) |

**Negative results.** Each is a weakened translation or verifier that accepts something false, while the
real one provably rejects it:

* CFG: `cfg_forged_tok_fact_parses_nonmember`, `cfg_letterless_terminal_parses_nonmember`, `cfg_unchained_positions_parse_aabb` (`aabb` with `S → ab`).
* CTL: `ctl_ax_lowered_as_ex_accepts_false_ax`, `ctl_walk_from_any_edge_skips_a_successor`, `ctl_au_without_first_edge_accepts_deadlock`, `ctl_forged_lab_fact_proves_false_prop`.
* E-graph, each with an algebra that satisfies `R` and separates the terms:
  `egraph_cong_ignoring_op_equates_sum_and_product`, `egraph_unmatched_rule_rhs_equates_unrelated_terms`, `egraph_forged_eq_fact_equates_distinct_leaves`.
* gfp:
  * `gfp_reading_of_eu_rules_accepts_unfounded_eu`: least-fixpoint rules read coinductively accept `E[p U q]` at
    a `p`-loop.
  * `eg_without_successor_accepts_deadlock`.
  * `gfp_needed_for_eg`: `EG p` holds and is in the greatest model but not in the least, so the
    lfp descriptor cannot certify it.

**Rust** (`crates/dsig-certs/src/horn.rs`, `tests/horn.rs`). `CfgCertificate`, `CtlCertificate`,
`NuCtlCertificate` and `EgraphCertificate` build the public EDB themselves from the word, the
Kripke structure or the DAG. That is the theorems' `hedb` hypothesis, discharged by
construction. They refuse values at or above `p61`, malformed DAGs and ids outside the DAG.

`greatest_model` and `build_gfp_witness` produce invariant witnesses. The tests prove and verify
every fixture and every CTL operator separately. Each negative case is a transfer (another
statement), a forgery (an honest witness with a false goal, through `prove_zk`, rejected by the
verifier) or an underivability (the builder refuses, and an independent naive evaluator confirms
the goal is outside the least model).

`rank_free_descriptor_accepts_unfounded_eu_rank_bounded_rejects` is the circuit-level counterpart. A
self-justifying `E[p U q]` witness verifies against the rank-free descriptor and is rejected by
the real one.

**KAT link.** `lean/scripts/HornFixtures.lean` emits each fixture's descriptor from the circuit
the theorem names. It refuses unless the fixture's `.dl` text parses back to that circuit, so
`dsig-emit datalog` compiles the same object. For gfp fixtures, `dsig-emit datalog` would compile
the lfp descriptor; there is no gfp kind yet.

**Which link of the chain this closes.** `notes/theorem-chain.md` runs PIOP verifier → `Sat` →
statement. This lane closes `Sat` → statement for every logic that compiles to Horn clauses. Its
input is exactly `compileDatalogDescriptor_sound`'s `Sat (compileDatalogDescriptor c) pub w`, the
same object `notes/piop-soundness.md`'s `piop_sound` produces, so no conversion sits between them.

## 5. Checked claims from the literature

* "e-matching is a join" (Zhang et al.): `flat_sound` proves it for our pattern flattening. A
  pattern's atoms, true under an interpretation, name the pattern's instance.
* "a post-fixpoint certifies a greatest fixpoint, a ranked derivation a least one" (Fang et al.;
  Fang–Darais): `gfpDescriptor_sound` and `hornDescriptor_sound`. The converse failure is
  mechanized at both levels: `gfp_reading_of_eu_rules_accepts_unfounded_eu` in Lean and
  `rank_free_descriptor_accepts_unfounded_eu_rank_bounded_rejects` in the circuit.
* Rank range: the lfp descriptor bounds ranks by `2^logRange`, so a derivation deeper than that
  is not provable. That is a completeness limit, not a soundness one (`row_derives` needs only
  that ranks descend).

## 6. Alternation: parity games as greatest fixpoints (2026-11-30)

The outside suggestion was "alternation needs no new descriptor: an alternation-depth-`d`
μ-calculus formula becomes one greatest fixpoint (`hornGfpDescriptor_sound`) with `d`-tuple ranks
packed into one rank column". Half of it is right.

* **Right:** one greatest fixpoint suffices. Jurdziński's progress measures turn "Eve wins a
  parity game" into a post-fixpoint condition. Each position carries a rank, and every move
  compares ranks lexicographically on the components of priority at least the position's,
  strictly at odd priorities.
* **Wrong:** "packed into one rank column". `gfpDescriptor` has no rank bounds and no arithmetic,
  so a rank column there constrains nothing. Packing would need truncation (a division by
  `B^j`) inside the circuit, which is a new descriptor.

What works with no new descriptor puts the ranks in fact arguments and makes the comparisons
Horn atoms over a public `lt(a, b)` / `num(a)` table up to `N`, with one rule per disjunct of the
truncated comparison. The cost is `N(N - 1)/2 + N` public rows.

Built (`lean/Dsig/Horn/{Lex,Parity,ParityDescriptor}.lean`):

* `parityProgram_sound`: a post-fixpoint containing `eveWins(v₀)` gives Eve a positional strategy,
  legal at every reachable Eve position. Every consistent play satisfies the standard parity
  condition: some even priority recurs and no larger one does. The proof has three steps:
  * lex-least ranks per position (`Lex.exists_lex_min`) make the strategy positional;
  * pigeonhole gives a largest recurring priority;
  * no infinite descent on the truncated rank prefix (`Lex.no_lex_descent`) makes it even.

  Rank components are unbounded; `N` only limits which certificates exist.
* `parityDescriptor_sound` composes it with `hornGfpDescriptor_sound`.
* `fairEG_of_eveWins` (fair `EG p`, Büchi non-emptiness) and `allFair_of_eveWins` (`AGF F`) are the
  one-player instances, stated with path semantics.
* Negative results: `parityProgramWith` adds only the non-strict disjunct at odd priorities, and
  the real program gets an EDB with a forged `lt(0, 0)`. Each accepts a priority-1 self-loop that
  Eve loses, and the real program over the honest EDB rejects it.
* Rust: `ParityCertificate` (d = 1, 2) proves through the existing gfp builder, whose greatest
  model contains a progress measure whenever one exists below `N`. Winners are checked against
  an independent Zielonka solver in the tests.

**ω-regular properties** (`lean/Dsig/Horn/Omega.lean`): LTL and CTL\* reach this layer through
automata, with the formula-to-automaton translation kept outside.
* `allPaths_accepted_of_eveWins` (`A φ`): the product of the structure and a deterministic parity
  automaton, owned by Adam.
* `somePath_accepted_of_eveWins` (`E φ`): the product with a nondeterministic Büchi automaton,
  owned by Eve.

`eve_owned_dpa_product_accepts_false_universal` shows the universal case must be Adam-owned.
`dsig_certs::horn::{dpa_product, nba_product}` build the same products, and the tests check A GF
and E GF claims against Zielonka.

This covers Büchi and parity conditions on public game graphs. Not covered: the translation from
μ-calculus formulas (or LTL via automata, CTL\*) to parity games, with its correctness theorem.
That theorem connects game winning to formula truth, and it is the large one; only the
one-player fairness instances are stated directly against path semantics.
`Dsig/Kripke/ParityProgress.lean` (another lane) has a bespoke progress-measure PIOP on the older
IR. This layer's certificate goes through the shared Horn descriptor instead.

## 7. `dsig-emit` kinds

`dsig-emit parity|ctl|ctl-nu SPEC OUT` (`Dsig.Horn.Emit.hornSpec`) emits the descriptor each
soundness theorem names, with its manifest and the parsed formula (`OUT.horn`). The specs of the
committed fixtures are in `crates/dsig-certs/tests/kat/*.{parity,ctl,ctl-nu}`. `#guard`s check
that they produce the fixtures' circuits, and a box job checks the emitted pins. `cfg` and
`egraph` have no surface syntax yet.

## 8. Open (not done)

* **Private EDB.** The word, Kripke structure or e-graph is public, and the verifier's work is
  linear in it. Hiding the system (the ZK model-checking statement) or the e-graph needs committed
  EDB rows bound to a public commitment. E-graphs also need a functional key: an id names one
  e-node. A sound design: an e-node table with `id` the preprocessed row index (keys unique by
  construction), children below `id` by a before-bound, body atoms pulling from it. This is a new
  descriptor and a new proof, and it is not built.
* **Alternation from formulas.** Parity games are certified (§6). The μ-calculus → parity game
  translation and its correctness theorem (game winning ⇔ formula truth) are not built, so
  `AG EF p`-style formulas still have no theorem. `NuCtl` excludes μ by type, `Ctl` excludes ν.
* **dsig-emit kinds for `cfg` and `egraph`.** `parity`, `ctl` and `ctl-nu` exist (§7).
* **Semiring provenance (weighted Horn).** Exact `⊕` over all derivations needs every derivation
  enumerated, as the `stratified` kind does. The useful idempotent cases (min-cost, budgets: "a
  derivation of cost `≤ B`") need arithmetic in rule heads. The design: a `Term.add` whose
  results are range-checked like ranks. This changes `Dsig.Datalog.Positive`, which several
  proofs share, and the descriptor and its proof. Not built. A public `add(a, b, c)` table would
  avoid the descriptor change at `O(N²)` rows. It is the natural fix for aikwua's open
  "cumulative budget" gap.
* **Prover from egg explanations.** The Rust builder finds derivations by naive saturation,
  `O(|facts|^body)` per round. A builder taking egg's explanation (Flatt) as the derivation is not
  written.
* **Completeness.** Only soundness is proved. That an honest instance has a satisfying assignment
  rests on the Rust builders and the tests, not on a Lean theorem.
* **Binders.** Slotted e-graphs are not translated.
* **Cost.** The `R + V + S(w + 4)` row width; per-arity fact tables (§3) are not done.
* **Greatest-model search.** `greatest_model` works over a finite domain: EDB values, constants
  and the goal's values. For programs where a fact supports itself through rules with no EDB
  atom it can miss true goals; it is incomplete, never unsound. The ν translations here are not
  affected.
* **Pin binding of gfp circuits.** `NuCtlCertificate::new` checks that the descriptor is rank-free
  but cannot check that the manifest is a ν-program. Least-fixpoint rules read coinductively mean
  weak until, and the `horn_ctl_lfp_rules_rank_free` circuit passes both checks, so the constructor is crate-private and
  only pinned circuits (`nu_fixture`) are offered. A public constructor needs a Rust `nuProgram`
  to compare the manifest against.
* **A leaner gfp descriptor.** `gfpDescriptor` only drops the bounds. The rank columns, the `rng`
  table and the rank component of the body pulls remain, unconstrained (harmless: no gate reads
  them). A descriptor without them saves `S + 1` columns and a table, but needs its own row
  lemmas.
