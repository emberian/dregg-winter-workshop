# Survey lane: degg-research (Dark Egg Research)

Repo: `/Users/ember/dev/degg-research`, HEAD `8af679e` (2026-11-06), 113 commits in two bursts:
2026-08-18..27 (market relations, CFTC filings; 88 commits) and 2026-11-05..06 (governance claim
lattice, choke-point device, HOL4/Lean bridge, MMA probes; 25 commits). Read whole: README,
AGENTS, CLAUDE_HANDOFF, paper/CLAIM_LEDGER, docs/{VERDICTS, RESEARCH_STANCE, ARCHITECTURE,
DARK_RELATION_IR, PRIVACY_MODES, LOCAL_LINEAGE, GUARDED_HOLES_DOSSIER, ROADMAP, FHE_FRONTIER},
docs/research/{DARK_FBA_RELATION, DARK_RELATION_THREAT_MODEL, GUARDED_EVENT_FOUNDATIONS,
SETTLEMENT_RELATION, CONFIDENTIAL_ENERGY_DISPATCH_RELATION}, research/{GOVERNANCE-CLAIM-LATTICE,
governance-codex-synthesis, governance-astra-response, CHOKEPOINT-VEHICLE-DECISION}, relations/
CLEARING_V0, notes/, swarm/. Read in large part: INCLUSION_AVAILABILITY, SHIELDED_BASELINE,
ATTESTATION_POSTING_PATH, governance-foundations-critique, BRIDGE-KNOT (§0-4), BRIDGE-SURVEY (§0),
OPERATORLESS_AGENTS (§1). Code read for the cited points: `experiments/leakage-lab/leakage_lab.py`,
`experiments/relation-ir/ir/src/{ty,lower,receipt}.rs`, `experiments/shielded-baseline/src/seal.rs`,
`tests/residual_trust.rs`, all nine Lean files' declaration lists and key statements. The
regulatory Typst drafts (16 editions x 5 filings) were not read; they restate the same results
for a regulator audience. Nothing was built or run. Every Lean statement below is quoted from
source and **unchecked by me**.

Tags: [R] read in the source; [I] my inference.

---

## 1. Inventory

### 1.1 The thesis and its vocabulary

- **The nine relations** (README.md:5-10): "aggregation, monotone crossing, physical feasibility,
  canonical optimization, allocation, conservation, policy activation, net settlement, and
  selective release — that can be compiled into several execution and privacy backends without
  changing their meaning." [R] "Selective release" appears by that name **only in the README**;
  its substance lives in the IR's visibility transitions (below), the regulator plane of the
  leakage lab, and PRIVACY_MODES §4 "Due-process selective disclosure". "Policy activation" and
  "net settlement" have no dedicated artifact; the nearest are guarded holes and the netted
  surface of the settlement model. [R]
- **Compiler picture** (README.md:21-29): `market semantics -> specialized Dark Relation IR ->
  clear / shielded / dark backends -> proof, receipt, availability, and settlement adapters`. [R]
- **Three privacy modes, defined epistemically** (AGENTS.md "Privacy modes"; PRIVACY_MODES.md
  §1-3): Clear = "the specified state and computation are public"; Shielded = "a named executor,
  committee, or auditor may learn private inputs"; Dark (PRIVACY_MODES.md:44-55): "No actor learns
  more than: the frozen public leakage function; its own submitted input; its own authorized local
  output; information logically implied by those values. The claim is relative to a corruption
  model, topology, cryptographic assumptions, and availability model. A Dark design needs a
  simulator or comparable noninterference statement." Line 40: "Threshold FHE is usually Shielded
  unless the protocol constrains decryption and the security definition proves that permitted
  parties cannot reconstruct more than authorized outputs." Claim C009: the modes "are distinct
  modes, not a maturity ladder" (PROPOSED). [R]
- **Regulatory observability is "a separate axis"** (PRIVACY_MODES.md §4): due-process
  selective disclosure ("Encrypted records are available to a threshold of independently governed
  custodians under a frozen authorization process. Every request and disclosure is committed to an
  append-only public receipt"), encrypted compliance queries ("reveals only bounded flags or
  aggregates"), privacy-preserving eligibility credentials. Each is "Shielded with a narrow
  disclosure policy unless a stronger cryptographic definition proves otherwise." [R]
- **Claim discipline** (AGENTS.md): every material claim is VERIFIED / SOURCED / INFERRED /
  PROPOSED / CHAT-REPORTED / REJECTED; `docs/VERDICTS.md` is "the only current status page";
  paper/CLAIM_LEDGER.md rule: "When prose is stronger than this table, the prose is wrong until
  the ledger is updated with evidence." RESEARCH_STANCE.md "Evidence hierarchy" ranks 13 rungs
  from "Idea" to "Production claim" and adds: "A high rung in one dimension does not upgrade
  another. A fast cipher is not a privacy proof. A Lean theorem is not an SBF artifact proof." [R]

### 1.2 The Dark Relation IR (frame ingredient 9: meaning; ingredient 4: knowledge)

`docs/DARK_RELATION_IR.md` (status line 3: "PROPOSED semantic interface. No parser, compiler, or
backend exists", superseded in part by the 2026-08-18 addendum):

- **Types carry visibility and ownership** (§3): `Secret(owner, T)`, `SharedSecret(threshold_profile,
  T)`, `LocalOutput(owner, T)`, `PublicCommitment(T)`; "No implicit coercion changes width, sign,
  unit, visibility, or owner." [R]
- **Visibility labels and transitions** (§6, lines 173-195): labels `Public`, `Secret(owner)`,
  `SharedSecret(profile)`, `LocalOutput(owner)`, `Committed`, `Erased`. "Visibility changes require
  explicit operators: Commit. RevealPublic. RevealLocal. ThresholdDisclose. Prove(predicate).
  EraseAfter(commitment, retention_receipt). A backend that cannot realize a visibility transition
  must refuse compilation. It may not widen visibility silently." **This is the repo's concrete
  definition of selective release.** [R]
- **Monotone crossing** (§5, lines 122-126): "Given nondecreasing A and nonincreasing B, choose a
  canonical tick satisfying the relation's crossing rule, or a named no-cross/refusal output. The
  module carries monotonicity obligations; a backend cannot merely return an index." [R]
- **Candidate-set map** (§5, line 166ff): "Apply a deterministic function over correlated
  candidate worlds while preserving provenance and correlations. Collapsing a candidate set to one
  enforceable value is a distinct Finalize operation with an explicit stability or authority
  proof." [R]
- **Receipt domains** (§10): source/admission, computation, proof verification, output delivery,
  settlement, **disclosure**, **retention/destruction**. "Do not compare digests from different
  preimages." [R]
- **The meaning-preservation statement** (§11, lines 278-292): "For canonical input x:
  `clear_relation(x) = y`. Every backend must produce an admitted artifact a such that:
  `verify_backend(relation_id, input_root(x), a) = accepted(y_commitment)` and the settlement
  adapter must prove: `settle(pre_state, y, settlement_inputs) = post_state`. The proof system may
  vary. The y semantics may not." [R]
- **Refusal as product** (§12): the first compiler refuses secret-dependent loops, dynamic vectors,
  floating point, "unspecified remainder", "Dark mode without a local-output and proof story";
  "That refusal surface is part of the product." [R]

**What exists in code** (`experiments/relation-ir`, 3,294 lines Rust): the module as a data value
with canonical bytes `degg-cbe/v1` and a SHA-256 identity digest; one lowering.
- `ir/src/ty.rs:11-18`: `pub enum Visibility { Public, PrivateToOwner, Executor }` — three labels,
  not the design's six; **no visibility-transition operator is implemented.** [R]
- `ir/src/lower.rs:27-28`: `CLEAR_VISIBILITY_DISCLOSURE = "clear lowering: the executing process
  learns every input and every output, including every port annotated private-to-owner or
  executor"`; `lower.rs:303-312`: `ShieldedCommittee => Err(ShieldedBackendAbsent)`,
  `DarkTarget => Err(DarkBackendAbsent)`. [R]
- `ir/src/receipt.rs:16-31`: seven `ReceiptDomain`s including `Disclosure` and `Retention`; only
  computation and output-delivery receipts are emitted, the others are `DeclaredOnly`, and
  "Nothing signs or verifies any receipt" (DARK_RELATION_IR addendum). [R]
- VERIFIED (VERDICTS V9): the Clear lowering agrees with both independent oracles on 2,116,916
  enumerated batches, zero divergences. [R]

### 1.3 The first exact relation and its two oracles

- `relations/CLEARING_V0.md` and `docs/research/DARK_FBA_RELATION.md` (`dark-fba/n4-k4-q15/v0`):
  4 padded slots, 4 ticks, quantity 1..15, `Demand[k] = sum(q_i for buys with limit_i >= k)`,
  `Supply[k] = sum(q_i for sells with limit_i <= k)`, `Volume[k] = min(...)`, smallest tick at
  max volume, exact largest-remainder pro-rata, residual ties by committed log position. [R]
- **Frozen admission-check order** (§4.1): 18 numbered rules in three tiers. Rationale, verbatim:
  "Section 8 makes the refusal class a public typed output. A witness that violates several
  admission rules therefore publishes a choice ... It exists so that the public failure output is
  a function of the witness rather than of the implementation." Found by a 300M-case differential
  (§13.3: 11,587 divergences, all refusal-class priority). [R]
- **Frozen leakage table** (§8) and **corruption target** `static-active-1-of-4` (§9), both
  PROPOSED with no implementation. [R]
- **Claim C024** (VERIFIED): two implementations agree on 300,436,169 enumerated batches;
  "allocation/clearing agreement is independent, refusal-class agreement is conformance to the
  frozen §4.1 order." [R]

### 1.4 Leakage as observer projection (the closest thing to a Kripke model in the repo)

`experiments/leakage-lab/leakage_lab.py` (308 lines) and `DARK_RELATION_THREAT_MODEL.md`:
- `observe(trace, mode, observer)` (line 206) projects one synthetic trace onto the view of
  `public`, `executor`, `owner:<name>`, or `regulator`, for modes Clear/Shielded/Dark. A Dark
  executor "receives only the declared public surface" (line 211-214); a Dark regulator gets
  `requests: min(..,2)`, `match_count: min(..,4)`, `record_receipts[:4]` (lines 222-227); a
  Shielded regulator gets every order row (228-232). [R]
- `infer(surface, mode)` (line 237) is a **hand-listed** set of deductions kept separate from
  "mechanically revealed" fields: "Keeping these maps separate prevents an inferred fact from
  being mistaken for a wire-level disclosure" (threat model, "Actors and observations"). It does
  not compute indistinguishability classes. [R]
- Disclosure budget (threat model lines 140-170): capacity 8, epoch-only timing, fixed 64-byte
  shape, one root, one typed status, price/volume; "The regulator plane allows at most 2 requests
  per batch and at most 4 opaque record receipts." "This is a disclosure accounting contract, not
  differential privacy, a simulator proof, or a cryptographic security definition." REJECTED:
  "Dark because encrypted", "Dark because threshold", "Dark because a root is public", "Dark
  because a proof is verified", "Dark except for a master audit key". [R]

### 1.5 Residual trust as a count of undistinguished worlds

`docs/research/SHIELDED_BASELINE.md` §6.2 (line 217ff) and `experiments/shielded-baseline/tests/
residual_trust.rs:246,252`:
- "Over one fixed admitted set ... the suite enumerates 1,125 alternative published runs ... **377
  of 1,125** alternative runs are accepted by every check in the model; all 33 well-formed public
  results are among them ... the composed verifier constrains the executor's fill vector and
  constrains the published clearing price and aggregate volume not at all." [R]
- Landed 2026-11-06: `assert_eq!(arms, [1, 377, 1, 1])` — quote+sound custody, quote+broken
  custody, validity/sound, validity/broken. The honest run is one of the 377 (critique W5). [R]
- §9 promotion path: "a committee is a confidentiality mechanism and a proof is a correctness
  mechanism, and a design that ships the first and calls the result trustworthy has not moved
  section 6.2 at all." [R]
- The one *enforced* visibility boundary in the repo: `src/seal.rs:203-218, 301-308`,
  `compile_fail` doctests: a public-role function reading `SealedPayload.ciphertext` or
  `SealedLocalOutput.output` fails with E0616; `sealed.open()` without the executor key fails with
  E0061. Restricted knowledge as a capability in the type system, inside one process. [R]

### 1.6 Inclusion, availability, equivocation, abort (ingredients 3, 5)

`docs/research/INCLUSION_AVAILABILITY.md`, `experiments/inclusion-availability` (131 tests):
- MMR admission log; `leaf_count` and a `domain_digest` (relation, batch, market, cutoff, capacity,
  payload length, share count, threshold) inside the root; records are envelopes (`seq`,
  submitter credential commitment, payload commitment, length, shares, epoch, nullifier) so "the
  log cannot price, filter, or reorder on order content, because it does not have it". [R]
- Four equivocation classes with content-addressed verdicts, including (line 274)
  "`acknowledged-prefix-abandoned` — the holder acknowledged a record, then sealed a root whose
  prefix at the acknowledged size is a different root ... detected with a consistency proof
  rather than with an accusation." [R]
- Typed abort machine `Open -> Sealed -> Computing -> Settled` with seven abort classes; exact
  refund conservation on every terminal path. [R]
- Named absences (§7, lines 400-447): "No signatures, and therefore no attribution" (line 411);
  "No consensus. Nothing makes one cutoff root canonical. The model detects a second root; it does
  not prevent one"; "No data-availability layer. An availability report is an integer share count
  someone asserts" (line 420). [R]

### 1.7 Settlement (ingredient 3/8; "net settlement")

`docs/research/SETTLEMENT_RELATION.md`, `experiments/settlement-model` (56 tests):
- Custody states `Reserved -> Obligated -> Settled | Refunded`; derived settlement nullifier;
  idempotent retry (`AlreadyExecuted`). [R]
- Line 131: "Pre-funding is what makes per-position, any-order settlement solvent without
  coordination." Verified over all 24 execution orders and every prefix. [R]
- §7: a wrong-but-consistent result "settles and conserves"; a batch-imbalanced forgery "is caught
  only as terminal insolvency, and lands on the wrong party"; an omitted owner holds "the
  transferable `OmissionProof` verdict, and this relation has no adjudication rule that turns a
  verdict into funds." [R]
- §8 measured leakage: per-claim public transfers reconstruct "every settled position's owner,
  side, and exact fill"; "Deposits leak the side before the batch runs"; netting publishes "the
  very numbers the computation's leakage table marks 'owner-local only'"; §8.4 Dark settlement
  refuses (`DarkSettlementAbsent`). C007 (REJECTED): "A dark computation followed by ordinary
  public SPL transfers is fully dark." [R]

### 1.8 Physical feasibility: confidential energy dispatch (ingredient 7, in a different sense)

`docs/research/CONFIDENTIAL_ENERGY_DISPATCH_RELATION.md`, `research/confidential-energy-dispatch`
(25 tests), relation `confidential-energy-dispatch/p3-t3-b2-q4/v0`:
- 3 providers, 3 periods, 2 buses, one lossless line, integer output 0..4, two-segment costs,
  minimum output, ramps, forced outages, reserve; "exact nodal balance, lossless line capacity
  ... global minimum modeled production cost ... a load debit exactly equal to provider credits
  and objective cost" (VERDICTS V11). [R]
- §6: "Feasibility checks prove that one proposed schedule satisfies constraints. Settlement
  checks prove that its exact credits and debit conserve. Global optimality requires comparison
  with every admissible alternative or a sound replacement certificate/proof." A feasible,
  conserving, cost-60 plan is rejected as `NotCanonicalOptimum`. Two counterexamples show per-period
  merit order is not the relation (minimum output; ramps). [R]
- §8: every result is 176 bytes; "Public `Infeasible` itself is an intentional one-bit-or-more
  disclosure about the joint private state." [R]
- §10 splits operators into additive/linear (aggregation, conservation) vs
  comparison/selection/argmin, the "likely cost center" for any FHE/MPC backend. [R]

### 1.9 Guarded events: shape eager, witness lazy, finality licensed

`docs/GUARDED_HOLES_DOSSIER.md` and `docs/research/GUARDED_EVENT_FOUNDATIONS.md` (an exposition
over Breadstuffs, Minidregg, Leanuweave and Dragon's Clutch artifacts, with claim table C-01..C-25
and inspection commits). Three layers, "deliberately owned by different artifacts in different
repositories": (1) shape fixed early, (2) "truth is honestly partial until a licensed cut", (3)
"economic exposure is bounded by prefunding, not by the calculus." Five-milestone taxonomy
(§5): **Publication, Funding, Close, Finality, Settlement**. "Finality is a licensed act, not an
observation" (§3.2). C-23 (INFERRED): "The three layers are separate research artifacts that do
not presently compose." [R]

Leanuweave statements the exposition rests on (quoted from `/Users/ember/dev/leanuweave` HEAD
`6168516`; line numbers still match the exposition's 2026-08-18 citations; unchecked by me):

```lean
-- Uwueave/Holes.lean:555
theorem evalSet_hom {α : Type u} (f : World → α) (W₁ W₂ : GSet World) :
    evalSet f (W₁ ⊔ W₂) = evalSet f W₁ ⊔ evalSet f W₂
-- :856
theorem determinacy_not_iconfluent :
    ¬ IConfluent (S := Partial Nat) Determinate
-- :937, :949
def SealsTo {α : Type u} (P : Partial α) (a : α) : Prop := ∀ b, P b = true → b = a
def Stable {α : Type u} (Arriving : Partial α → Prop) (P : Partial α) : Prop :=
  ∀ Q, Arriving Q → P ⊔ Q = P
-- :956
theorem seal_survives_stable {α : Type u} {Arriving : Partial α → Prop}
    {P : Partial α} {a : α} (hst : Stable Arriving P) (hs : SealsTo P a) :
    ∀ Q, Arriving Q → SealsTo (P ⊔ Q) a
-- :968
theorem unstable_seal_clash :
    ∃ (P Q : Partial Nat) (a : Nat), SealsTo P a ∧ ¬ SealsTo (P ⊔ Q) a
-- :993
theorem stable_inputs_seal_the_result {α : Type u} (f : World → α)
    (W : GSet World) (A : GSet World → Prop) (h : ∀ V, A V → W ⊔ V = W) :
    Stable (fun Q => ∃ V, A V ∧ Q = evalSet f V) (evalSet f W)
-- Gluing.lean:250
theorem guardGluing_iff_iconfluent (h : GuardedHole S) (hsp : Spanning h) :
    Glues h ↔ IConfluent h.guard
-- Segmented.lean:76
theorem budget_not_iconfluent : ¬ IConfluent (BudgetInv 10)
```

### 1.10 The governance claim lattice (2026-11-05; AI training/inference provision)

`research/GOVERNANCE-CLAIM-LATTICE.md`. Structural claim (line 16): "governance claims form a
lattice indexed by their assumption sets, not a list indexed by topic." The first draft's order on
(predicate, assumptions, ε, tier) tuples was attacked by Codex (round 2) as **not a lattice**
("antisymmetry fails ...; conjunction with summed error is neither the meet nor an upper bound;
composing a receipt with itself doubles its error, so idempotence fails"). The repaired object
(§0, lines 32-75), verbatim:

> **(i) The semantic lattice.** Fix a subject, a window and a world space Ω (executions together
> with physical facts). Claims are predicates `P : Ω → Prop`, quotiented by logical equivalence
> and ordered by implication. Meet is `∧` and join is `∨`. That is a Boolean lattice ...
>
> **(ii) Evidence judgments.** Evidence is a judgment, not a lattice element:
> `A ⊢ V : P [ε]  -- "for every adversary in the experiment permitted by assumptions A,
> Pr[V accepts ∧ ¬P] ≤ ε"`. ... Tier records *how* `V` was produced ... It is provenance, not order.

Composition rule (lines 50-55): from `A₁ ⊢ V₁ : P₁ [ε₁]`, `A₂ ⊢ V₂ : P₂ [ε₂]` (both valid in one
common experiment under `A₁ ∪ A₂`) and `B ⊢ Bind : V₁ and V₂ concern the same projected subject
[ε_b]` infer `A₁ ∪ A₂ ∪ B ⊢ (V₁ ∧ V₂ ∧ Bind) : P₁ ∧ P₂ [min(1, ε₁ + ε₂ + ε_b)]`. Side rules:
"The binding leg" (co-location in one log is not conjunction), "Quantifiers do not upgrade",
"Assumptions model capabilities and behaviour separately", "`A` is sufficient, never minimal."
Tiers T0 assertion, T1 attested, T2 proved, T2\* proved-and-verified-verifier, T3 audited-sampled,
T4 physically-audited (plus a proposed T5 "institutional"). Exactness is a separate axis (§0.2).
The `Judgment` structure is a Lean **sketch in markdown**, not a file. Corrections absorbed from
the Astra audit (`governance-astra-response.md`): G07 tolerance ≠ T3 ("the receipt must carry the
tolerance relation itself ... as its predicate. It must never convert δ into ε"), G08 "false accept
is not posterior truth", G09 "Deduplicating by evidence identity is unsound." [R]

Claim tables W-/H-/M-/A-/N-/Q-/O-/L-/I-/C-/S-/X- (location, class, model identity, agent mandate,
absence, eval, occurrence, lineage, confidentiality lifecycle, service, meta). Key meta-claims:
X-2 non-omission, X-3 equivocation, X-4 fail-closed, **X-6 coverage** ("the log is written at a
choke point every action crosses"), X-8 assumption disclosure. Critique W10
(`research/governance-foundations-critique.md:376`):
"Non-omission is a property of logs. Completeness is a property of *where the log is written*." [R]

### 1.11 The choke-point device (9 Lean files, `experiments/chokepoint-step`)

`CommitStep.lean` (428 lines), `CommitBytes.lean` (545), `AriadneStep.lean` (841),
`GrayCounter.lean` (93), `capdl/*.lean` (generated CapDL spec of `breadstuffs/sel4/chokepoint.system`
plus a mutant). Bare Lean 4.33.1, no Mathlib; README says axioms "at most `propext` and
`Quot.sound`". Quoted, unchecked by me:

```lean
-- CommitStep.lean:95
def CommitBeforeForward (H : List UInt8 → D) (outs : List (Output D)) : Prop :=
  ∀ pre occ p post, outs = pre ++ Output.forward occ p :: post →
    ∃ pre' l, pre = pre' ++ [Output.persist l] ∧ l.occ = occ ∧ l.digest = H p
-- :168
theorem commit_before_forward (H : List UInt8 → D) :
    ∀ (es : List Event) (st : DevState D),
      CommitBeforeForward H (run H st es).2 ∧ NoLeadForward (run H st es).2
-- AriadneStep.lean:175 (adversary keeps every package, may crash, may bump the counter)
inductive Reach (H : List UInt8 → D) : World D → Prop where
  | init : Reach H world0
  | step {w : World D} {e : WEvent D} : Reach H w → Admissible w e → Reach H (wstep H w e)
-- :416
theorem non_omission {w : World D} (h : Reach H w) (hrun : w.dev.pc = .run) :
    ∀ p ∈ w.fwd, p.1 ∈ w.dev.log
-- :422
theorem restore_accepts_only_current (d : Dev D) (q : Pkg D) (hd : d.halted = false)
    (hpc : d.pc = .down) :
    (step H d (.restore (some q))).1.pc = .rec1 ↔ q.ctr = d.hw
-- :766
theorem occ_binds {w : World D} (h : Reach H w) :
    ∀ p₁ ∈ w.fwd, ∀ p₂ ∈ w.fwd, p₁.1.occ = p₂.1.occ → p₁.1 = p₂.1
-- capdl/ChokepointCapTheorems.lean:33, :37
theorem chokepoint_caps : chokepointCaps chokepoint nicLo nicHi 79 = true := by decide +kernel
theorem mutant_fails : chokepointCaps chokepointMutant nicLo nicHi 79 = false := by decide +kernel
```

`chokepointCaps` (`capdl/SystemCaps.lean:148-163`) checks over the Microkit tool's own CapDL
output that only `tcb_commit` touches the NIC frames or holds IRQ 79, only `tcb_persist` writes the
durable-log frames, and only commit/persist hold the persist endpoint. Falsifiers by `decide`:
`mutant_violates`, `tolerateOne_omits`, `singleInc_omits`. Exports `dregg_chokepoint_arrive` and
`dregg_chokepoint_ariadne_step` (`String → String`). Named residuals (README): the hex layer, "the
host must execute the outputs in order, persisting before forwarding", snapshot integrity (a MAC
assumption), delivery. The CapDL file's own residuals: Grant-right cap passing after init, DMA
devices, "a second NIC, a management port or a cable around the box." [R]

### 1.12 The HOL4 ⇄ Lean bridge (ingredient 10)

`research/BRIDGE-KNOT.md`, `BRIDGE-SURVEY.md`, `BRIDGE-CODEX.md` (code in DreggNet `p3-bridge`).
Forward: CakeML panLang/panSem exported into Lean on a stated fragment (24 datatypes, 92
constructors, 73 equations re-proved in Lean, 42 two-kernel vectors). Reverse: the chokepoint
`step`/`run`/`enc`/`stepS` exported into HOL4, HOL4 re-proves commit-before-forward and
`stepS_refines`, CakeML's translator certifies them. §0 item 5: "Proofs never cross the bridge;
only definitions do." §1: a loader is "a definitional reflection with checkers, not proof
transport". Measured weakness of checkers 1-2: mapping `word_lt` to unsigned `BitVec.ult` passes
both and fails exactly two vectors. "So the round trip is fault detection, not a soundness
argument." Repair: **row contracts** — a HOL theorem per mapped constant, printed through the same
row table and re-proved in Lean (40 forward, 24 reverse). The "≡" step in the composed ladder "is
not a proof step in either kernel" but a uniqueness argument "not mechanised" (§4). [R]

### 1.13 Economics corpora and filings (ingredient 8, lightly)

VERDICTS V10: `bundling-invariance` (16,320 payoff objects, 683,232 decompositions; four of eight
classification criteria exhibit "a zero-cost classification arbitrage") and `manipulation-cost`
(1,080 rows, exact integers; "window length does not enter the cost at all, requiring a longer hold
makes the attack cheaper rather than dearer"). Filings: CFTC IAC statement filed 2026-08-27
(commit `03d1ee6` "Crib: 1717 filed"). OPERATORLESS_AGENTS §1: an AI agent "whose 'operator' is a
public document"; "Acceptance is where authority lives — in the verification relation, not in the
executor." ATTESTATION_POSTING_PATH §1.6: "An onchain verifier would move *who checks* the proof,
not *what the proof is worth*"; §3.4: re-verification "establishes everything *except* that the
transport happened, which is precisely the notary's contribution." [R]

### 1.14 What the claim ledger says is established, and what not

`paper/CLAIM_LEDGER.md` (C001-C024, last touched 2026-08-19):
- **VERIFIED**: C002 Breadstuffs has a real FHE uniform-price clearing kernel; C004 Minidregg
  proves guarded late-fill semantics with eager shape; C006 no local TPU FHE; C024 the 300M-case
  two-oracle agreement; plus regulatory facts C013, C021-C023.
- **REJECTED**: C003 Breadstuffs is a composed permissionless dark venue; C005 Minidregg implements
  FHE/vFHE; C007 dark computation + public SPL transfers is fully dark; C008 "Threshold FHE alone
  proves nobody can see the book"; C010 guarded holes are always event contracts; C012 formal
  soundness exempts from regulation; C017 "FHE output correctness is automatically trustless";
  C018 allocation/remainder is mere implementation detail; C019 a production backend is selected;
  C020 contact/filing (later superseded in fact by the 08-27 filing, ledger not updated).
- **INFERRED / PROPOSED**: C001 specialized relations beat generic encrypted computation; C009 the
  three modes are distinct not a ladder; C011 some guarded holes have event-contract substance;
  C016 the first honest private prototype is a small Shielded batch.

VERDICTS V3 rungs: 1 (Clear oracle) and 2 (Shielded single executor) VERIFIED at stated bounds;
3 (threshold Shielded), 4 (Dark candidate), 5 (verifiable dark computation), 6 (permissionless
availability) PROPOSED. **No rung reached claims, measures, or approximates any privacy
property.** [R] The entire November body (lattice, chokepoint, bridge, MMA probes) is absent from
VERDICTS, the ledger and the README (grep: no hits); VERDICTS says "Last reviewed: 2026-08-18".
The repo's own "single truth page" rule is therefore not holding for its last 25 commits. [R]

---

## 2. Map onto the frame

### 2.1 Modalities

| Frame modality | degg-research realization | Depth |
|---|---|---|
| **K_a φ, proof transfers knowledge** | `verify_backend(...) = accepted(y_commitment)` (IR §11); direct-recomputation verifiers (energy, batch); evidence judgment `A ⊢ V : P [ε]` | spec + executable recompute verifiers; no proof system in repo; judgment is a markdown sketch [R] |
| **Restricted knowledge** | Clear/Shielded/Dark; visibility labels; `compile_fail` seals; leakage tables; role views in leakage-lab | definitions + measured projections; enforced only as Rust module privacy in one process [R] |
| **D_G φ (thresholds)** | `SharedSecret(threshold_profile, T)`; `ThresholdDisclose`; "What can key holders infer alone and in coalition?" (EXPERIMENT_PROGRAM E3); `static-active-1-of-4` | named, never modelled; ShieldedCommittee lowering refuses [R] |
| **C φ / finality** | "Finality is a licensed act, not an observation"; `Stable`/`seal_survives_stable`; cutoff root; equivocation verdicts | Lean theorems (Leanuweave, not this repo) + an executable equivocation detector without signatures or consensus [R] |
| **Knowledge at a time** | cutoff epochs, Close vs Finality milestones, deadlines, `restore_accepts_only_current` counter freshness | milestones are prose; counter freshness is proved for the device [R]. No time-locks, VDFs or commit-reveal anywhere (grep) [R] |
| **DEL: actions change knowledge** | visibility-transition operators (§6); disclosure/retention receipts; refusal-class publication; settlement claims as announcements | design vocabulary only; no update semantics [R] |

**Dark is a knowledge-based noninterference definition** [I]. "No actor learns more than L(x),
x_a, y_a and what is logically implied" is exactly the attacker-knowledge formulation of
Askarov–Sabelfeld gradual release ("We model an attacker's knowledge by the sets of possible
secret inputs as functions of publicly observable outputs", S&P 2007; saved to
`~/paperbin/2007-askarov-sabelfeld-gradual-release.pdf`) and of Balliu–Dam–Le Guernic's epistemic
temporal logic for information flow (PLAS 2011, `~/paperbin/2011-balliu-dam-leguernic-epistemic-
temporal-logic-information-flow.pdf`). Written in the frame's notation: for every corruption set C
within the model and every φ about the inputs, `K_C φ` holds after the run only if it already
holds after the public announcement of L(x) plus the private announcements of each corrupted
party's own (x_a, y_a). The repo never writes this; R8 "formal leakage/noninterference theorem" is
queued P3/long horizon (swarm/OPEN_QUEUE.md). The leakage lab's `observe` is the observation
function that would induce the indistinguishability relation `t ~_a t' iff observe(t,m,a) =
observe(t',m,a)`. The lab does not compute that relation; `infer` lists deductions by hand. [R/I]

**Residual trust is an epistemic measurement** [I]. "377 of 1,125 published runs accepted by every
check" is the size of the set of worlds that the public and the four owners together cannot rule
out after the run. The `[1, 377, 1, 1]` arms show which assumption collapses that set to the
singleton (knowledge of the true result): a validity statement does, attested custody does only
while the TEE holds, and a committee does not. This is the cleanest executable instance anywhere
in this survey's scope of "a proof manufactures K φ", and it is measured, not argued. It also
shows a distributed-knowledge point: pooling all four owners' views (their D_G) still leaves 377,
so the owners' distributed knowledge does not determine the public result.

### 2.2 Selective release mapped onto DEL action models [I]

The IR's six visibility operators are a small action-model vocabulary. The mapping:

| IR operator (DARK_RELATION_IR §6) | DEL reading | Notes |
|---|---|---|
| `RevealPublic(v)` | public announcement of the value: `[!(v = c)]` | fully public event |
| `Prove(predicate)` | public announcement of truth only: `[!P]` | the ZK case; the frame's "announcement that reveals only its truth" |
| `RevealLocal(owner)` | semi-private announcement: owner sees which event; everyone else sees "owner received its output" | the delivery receipt is public, so others learn *that* a release happened, not what (action model with two events that others cannot tell apart) |
| `ThresholdDisclose` | converts D_G φ into K_a φ for the requester, conditioned on a G-action | PRIVACY_MODES §4 adds: the request and disclosure go to an append-only public receipt, so the *occurrence* of the release is public even when its content is not |
| `Commit` | no epistemic change about the value; makes the future reveal binding | in DEL terms it fixes the world-to-reveal map, so a later reveal carries information about the past |
| `EraseAfter(commitment, retention_receipt)` | forgetting / knowledge retraction | not part of standard public-announcement logic, which only removes worlds; forgetting needs a separate operator (studied as "epistemic forgetting"). The frame has no slot for it |

Four further release events are not named as operators but are present and load-bearing:
1. **The refusal class is an announcement.** §4.1 froze the check order because a published
   refusal class "publishes a choice"; freezing it makes the announcement a function of the world
   (the witness), which is what any epistemic update needs to be well defined. [R/I]
2. **`Infeasible` is a deliberate one-bit release** about the joint private state of all
   providers (energy §8). [R]
3. **Claiming in settlement is an announcement**: "claiming is the notification" (SETTLEMENT
   §9); per-claim transfers reconstruct the book; deposits announce the side *before* the batch
   runs. [R]
4. **The regulator plane is a rate-limited query channel**: at most 2 requests and 4 receipts per
   batch in Dark, every row in Shielded. That makes "how much may be announced to whom" a budget,
   not a yes/no. [R]

The deepest DEL-shaped result in the area is Leanuweave's, consumed here: `Stable Arriving P :=
∀ Q, Arriving Q → P ⊔ Q = P` and `seal_survives_stable` say that a determinacy claim survives every
admissible future update. That is the dynamic-epistemic notion of a **stable (persistent) formula
under a class of announcements**, and `unstable_seal_clash` is the classic unsuccessful update: a
claim asserted with confidence that a later announcement falsifies. "Finality is a licensed act"
is the repo's statement that C φ is never observed, only licensed by a premise about which
announcements can still come. This agrees with the frame's Halpern–Moses reading, with one
refinement: the license is about the future *announcement set* (`Arriving`), not about
message delivery. [I]

### 2.3 Structural rules

- **Exchange (commutativity) = coordination-free** [R/I]. `evalSet_hom` (compute-then-merge =
  merge-then-compute) is the CALM statement for deterministic evaluation over a join-semilattice of
  candidate sets. Aggregation (Demand/Supply sums) is a commutative-monoid fold, E∞, and needs no
  order.
- **"Monotone crossing" is NOT the CALM rung** [I, contradiction with the frame's framing]. The
  curves are monotone *in price* (Demand nonincreasing in k, Supply nondecreasing), which is what
  makes the crossing unique and scannable without a secret-dependent sort (DARK_FBA §6 INFERRED
  note). As a function of the *order set*, the crossing is not monotone: adding an order can move
  the price in either direction. `determinacy_not_iconfluent` prices it: a single clearing price
  is a determinacy demand, which needs the cutoff (Close) as a coordination point
  (GUARDED_EVENT_FOUNDATIONS §3.4 says exactly this). So the relation splits at the frame's CALM
  line: aggregation is below it, crossing and argmin are above it, and the cutoff seal is the
  coordination act between them. Energy §10's "additive vs comparison/selection/argmin" split is
  the same line seen from the backend-cost side.
- **Conservation / balance = the non-commutative side** [R]. `budget_not_iconfluent`; "balance-type
  conditions are exactly the ones the gluing theorem predicts will not merge coordination-free"
  (§3.3). The settlement model's repair is **prefunding as a seam**: within a fixed allocation
  (the escrowed pool), per-position settlement in any order is solvent (verified over 24 orders);
  only changing the allocation coordinates. That is the `guardGluingSeam_iff_segmented` budget
  instance turned into a mechanism.
- **Contraction forbidden** [R]: nullifiers (batch-scoped, pairwise distinct), one-shot guarded
  fills by replay key, derived settlement nullifiers, `occ_binds` and `forwarded_ids_nodup` on the
  device. **Weakening forbidden**: "An unavailable payload is converted to an empty slot" is a
  named falsifier; "a transport error cannot be reinterpreted as a no-trade result" (IR §8);
  refund conservation on every abort path; `non_omission`.
- **Physical bottom** [I]: energy dispatch's nodal balance `sum(credits) = load debit` and
  `generation = demand` per period is a linear-resource law supplied by physics itself (energy
  can be neither copied nor dropped at a bus). The repo does not say this; it treats physical
  feasibility as a constraint set, not as a structural rule.

### 2.4 The ten ingredients

| # | Ingredient | Realization | Depth |
|---|---|---|---|
| 1 | Representation | MMR with count+domain in root; content-addressed canonical bytes (`degg-cbe/v1`); delivery MMR; domain-separated `tagged` hashing | executable, tested; no polynomial/proximity openings [R] |
| 2 | Checking | direct recomputation; exhaustive enumeration differentials (300M, 2.1M cases); T3 audit sampling cited from minidregg `AuditSampling.lean` | executable; no late-randomness argument in this repo [R] |
| 3 | State and time | Publication/Funding/Close/Finality/Settlement; `BatchMachine`; custody state machine; Ariadne counter continuity | executable models + Lean device theorems [R] |
| 4 | Knowledge | Clear/Shielded/Dark; leakage tables; role projections; residual-trust count | definitions + measurements; no epistemic semantics, no simulator, no noninterference theorem [R] |
| 5 | Availability | declared share counts; `payload-unavailable` refusal; "validity ≠ availability" stated repeatedly ("A public chain is not an availability proof for withheld encrypted orders") | bookkeeping only; no coding/sampling [R] |
| 6 | Authority | guarded-hole authority demand; "Acceptance is where authority lives"; `dregg_deleg_admit` cited; CapDL capability theorem; "The record is never an authority" | the CapDL theorem is a real capability-distribution check over a generated spec; the rest is design [R] |
| 7 | Physics | (a) energy dispatch as physical feasibility of the coordinated world; (b) MMA accumulator probes and "We have no physics" (lattice §2.1) for the substrate | (a) Clear oracle; (b) measurements of hardware arithmetic [R] |
| 8 | Economics | prefunding, prepaid liveness, manipulation-cost lower bounds, "no adjudication rule that turns a verdict into funds" | corpora + designs [R] |
| 9 | Meaning | the IR's "y semantics may not" vary; module digest as relation identity; frozen check order; claim discipline; "a proved claim about the wrong object is a T0 claim about the right one" | the strongest ingredient here; executable for one relation [R] |
| 10 | Trust roots / federation | HOL4⇄Lean definitional bridge with row contracts; TCB tables per route; T2 vs T2\* (verified verifier) | real two-kernel artifacts (in DreggNet); "proofs never cross" [R] |

---

## 3. Fits and starts

**Recurring, half-built in several places:**

1. **Selective release as a typed transition.** IR §6 operators (design), `Visibility` enum with 3
   of 6 labels and no operators (code), `Disclosure`/`Retention` receipt domains (DeclaredOnly),
   leakage-lab regulator budget (projection only), PRIVACY_MODES §4 due-process disclosure (prose),
   FHE_FRONTIER §3 "Is decryption constrained to relation-authorized local outputs?" (open
   question), energy §7 "does not demonstrate selective decryption, output authorization, fair
   delivery". Five places, no semantics. [R]
2. **Occurrence vs validity.** Governance O-1 ("a proof of a valid trajectory is not evidence it
   happened then, there, on that hardware"), ATTESTATION_POSTING_PATH §3.4 ("everything except that
   the transport happened"), SHIELDED_BASELINE §6.5 ("Non-delivery has no positive object"),
   critique W10 (coverage vs non-omission). The same split recurs four times without a shared
   definition. [R]
3. **Detection without attribution.** Inclusion §7 ("No signatures, and therefore no
   attribution"), shielded §6.5, settlement §7 (insolvency "lands on the wrong party") and §10
   item 3. Every verdict object "establishes a contradiction between published objects and never an
   attribution to a party." Named as promotion rung 2 and never built. [R]
4. **Refusal as public observable.** DARK_FBA §4.1, IR §8, energy §9, settlement's frozen
   authorization order, attestation §2.6 refusal taxonomy. Consistently treated as part of the
   leakage function. [R]
5. **"The relation becomes data."** Module digest = relation identity (IR addendum), AIR descriptors
   as Lean-emitted data (critique W8), the bridge's "definitions cross, proofs don't". [R]
6. **Candidate worlds and licensed collapse.** IR §5 "Candidate-set map"/"Finalize", Leanuweave
   Layer 2, the Close/Finality milestones. In this repo only prose; the theorems live in
   Leanuweave. [R]

**Abandoned or reversed (from git log and the documents' own amendments):**

- **The first governance "lattice"** (product order on tuples) was withdrawn after Codex showed it
  was not a lattice; replaced by Boolean predicate lattice + judgments. "Exactly A" withdrawn as
  overclaim; dedup by evidence identity withdrawn as unsound (G09). Four of twelve proposed
  theorems were false, two trivial (codex-synthesis round 2 table). [R]
- **The Pancake orb as device vehicle** was retired on 2026-11-05 and re-scored the next day as
  "the verified-compilation path *into* the seL4 vehicle" once the bridge landed
  (CHOKEPOINT-VEHICLE-DECISION, amendment). [R]
- **Backend bakeoff (R4) and all FHE work never started here**: FHE_FRONTIER is a SOURCED reading
  list; C019 REJECTED "selected a production backend". The repo deliberately stopped at the
  Clear/Shielded boundary. [R]
- **Two-phase drift**: the August program (markets, privacy modes, CFTC) and the November program
  (AI governance claims, choke-point device, bridge) share the claim discipline but not the truth
  page; the November work never entered VERDICTS or the ledger. notes/archive is empty and no file
  was ever deleted (git `--diff-filter=D` returns nothing), so abandonment is recorded as in-place
  amendments, not archives. [R]

**Contradictions with the frame:**

- **Candidate sets grow with information; possible-world sets shrink.** In Leanuweave "'I know
  nothing yet' is the empty candidate set" and merge is union (GUARDED_EVENT_FOUNDATIONS §3.1). In
  Kripke/DEL, knowing nothing is *all* worlds and announcements remove worlds. The candidate set is
  the set of worlds *witnessed so far* (an evidence semilattice), and "Determinate" means "at most
  one witnessed". A DEL synthesis must dualize: the epistemic state is the set of completions
  consistent with what arrived, and `Stable` is the condition under which those two pictures
  coincide on the derived value. [I]
- **"Monotone crossing" is not a CALM rung** (§2.3). [I]
- **"Physics" means two things.** The frame's ingredient 7 is which structural rules the
  substrate grants. degg-research's "physical feasibility" is the physics of the *world being
  coordinated* (grid balance, ramps, line limits), plus a hardware-arithmetic sense (MMA
  accumulator width as a premise, critique W2). The frame has no slot for "the computer
  coordinates physical resources whose own laws are linear". [I]
- **The governance lattice is not an authority lattice.** It is a Boolean lattice of predicates
  plus a justification-logic-like judgment `A ⊢ V : P [ε]` (evidence term V for proposition P,
  indexed by assumptions and error). That is epistemic (who may *believe* what, on what evidence),
  close to Artemov's justification logic `t : φ` with a probabilistic soundness bound, and the
  repo never cites justification logic. Authority shows up separately (mandates, capabilities,
  CapDL). [I]
- **Committee ≠ trust reduction.** The frame lists thresholds under D_G; the shielded baseline
  measures that a threshold committee changes confidentiality trust and leaves correctness trust
  "exactly where the measurement finds it". The frame should keep D_G (who can jointly *learn*)
  separate from correctness (who can make a false result *accepted*). [R]

---

## 4. Gaps

**What the frame predicts and the area lacks:**

1. **Any epistemic semantics.** No Kripke structure, no indistinguishability relation, no
   simulator, no noninterference theorem, for any relation. Dark is defined in English and refused
   everywhere in code. The leakage lab is the natural place to start (it already has `observe`).
2. **Selective release with an update semantics.** Six IR operators, zero implementations; no
   rule for composing two releases (gradual release's "knowledge constant between releases" is
   the missing invariant); no treatment of erasure as forgetting.
3. **Distributed knowledge modelled at all.** `SharedSecret`, `ThresholdDisclose`, `1-of-4`
   corruption, "coalition" questions: all named, none modelled.
4. **Common-knowledge manufacture.** Equivocation is detected, never prevented; "Nothing makes one
   cutoff root canonical"; no signatures, consensus, or witness gossip.
5. **Availability.** Declared integers only, in every packet.
6. **Knowledge at a time.** No time-lock, VDF, commit-reveal, or sealed-bid timing; "Retries or abort
   timing reveal whether a batch crossed" is listed as "Open, and widened."
7. **A cheap optimality certificate.** Energy's verifier repeats exhaustive search; primal/dual or
   branch-and-bound certificates are named, not built. Verify-not-find, the repo's own preferred
   path (ARCHITECTURE §3), is not instantiated for any non-trivial relation.
8. **The `Judgment` receipt and its composition rule as a theorem** (lattice §4 item 5): a sketch.

**What the area has that the frame lacks:**

1. **Leakage of failure.** The refusal class, `Infeasible`, abort timing and the
   settled-vs-refunded shape are announcements. The frame's knowledge ingredient talks about what
   proofs reveal, not about what *refusals* reveal.
2. **Occurrence vs validity** (§3 item 2): a proof gives K(φ is a valid trajectory), not K(it
   happened here, now). The frame's "knowledge at a time" needs this split.
3. **Coverage vs non-omission.** "Non-omission is a property of logs. Completeness is a property of
   *where the log is written*." The choke-point theorem plus the CapDL capability check is the only
   artifact that turns a physical installation premise into a checked configuration fact. The
   frame's availability and authority ingredients both need a "choke point" notion.
4. **Detection vs attribution vs adjudication.** Three separate obligations; the repo has the first
   and lacks the other two everywhere. The frame's economics ingredient assumes attribution.
5. **Correctness trust and confidentiality trust are independent axes**, measured (`[1,377,1,1]`).
6. **Evidence judgments with assumption sets and ε** as the composable unit, with the binding leg
   ("co-location is not conjunction") and "quantifiers do not upgrade". The frame's K_a φ has no ε,
   no assumption index, no binding requirement.
7. **Exactness as a separate axis**: a tolerance check is a steering channel whose capacity grows
   with the tolerance, and "δ never becomes ε without a separate game" (G07).
8. **The claim discipline itself** (VERIFIED/SOURCED/INFERRED/PROPOSED/REJECTED; evidence
   hierarchy of 13 rungs; "a high rung in one dimension does not upgrade another"). It is a
   practised meta-epistemics for the research record, and the frame has nothing like it for its
   own claims.
9. **Definitions cross, proofs don't** (bridge): federation between two kernels as definitional
   reflection plus per-row contracts, with the round trip demoted to fault detection. This is a
   concrete answer to the frame's "translation between machines' logics", narrower and more honest
   than proof transport.

---

## 5. The three most important things a synthesis should take from this area

1. **"Dark" is already a knowledge-based security definition, and the repo has the measurement
   machinery for it but not the logic.** PRIVACY_MODES defines Dark as "no actor learns more than
   the leakage function, its own input, its own authorized output, and what is logically implied",
   relative to a corruption model. That is attacker-knowledge noninterference (Askarov–Sabelfeld
   gradual release; Balliu–Dam epistemic temporal logic). The IR's six visibility operators
   (`Commit`, `RevealPublic`, `RevealLocal`, `ThresholdDisclose`, `Prove(predicate)`, `EraseAfter`)
   are a ready-made DEL action-model vocabulary: public announcement, announcement of truth only,
   semi-private announcement, distributed-to-individual knowledge, binding, and forgetting. Two
   artifacts already compute epistemic quantities without saying so: the leakage lab's
   `observe(trace, mode, observer)` (an observation function that induces ~_a) and the residual-trust
   count (377 of 1,125 worlds undistinguished by every check, collapsing to 1 only under a validity
   statement). A synthesis can make "selective release" the DEL of the world computer by giving these
   operators update semantics and stating Dark as an invariant over them. It must add what the repo
   found that standard DEL lacks: refusals, `Infeasible`, abort timing and settlement claims are
   announcements too, and erasure is forgetting.

2. **The relation splits exactly at the CALM line, and the cutoff seal is the coordination act;
   "monotone crossing" names the wrong monotonicity.** Aggregation is a commutative fold (`evalSet_hom`:
   compute-then-merge = merge-then-compute). A single clearing price is a determinacy demand, which
   `determinacy_not_iconfluent` proves is not coordination-free. Finality is "a licensed act, not an
   observation": `seal_survives_stable` says a sealed claim survives every admissible future update,
   the DEL notion of a stable formula. Balance-type guards do not glue (`budget_not_iconfluent`), and
   prefunding is the seam that makes any-order settlement solvent without coordination (verified over
   all 24 orders). Read together: structural rules (exchange below the line, conservation above it),
   finality (licensed by a premise about future announcements) and economics (prefunding buys back
   commutativity inside a seam) are one picture. The frame should carry it whole, and should dualize
   Leanuweave's grow-only candidate sets (evidence seen) against shrinking possible-world sets
   (knowledge) when it does.

3. **Knowledge comes with an evidence judgment, and four splits keep it honest: correctness vs
   confidentiality, occurrence vs validity, coverage vs non-omission, detection vs attribution.**
   The governance lattice's repaired form, `A ⊢ V : P [ε]` with a mandatory binding leg and
   tier-as-provenance, is the composable unit the frame's K_a φ lacks: an assumption-indexed, ε-bounded
   justification that composes only when both legs survive one common experiment and provably concern
   one subject. Around it, the repo has measured or named four splits. A threshold committee moves
   confidentiality and leaves correctness untouched (`[1, 377, 1, 1]`). A valid proof is not evidence the
   computation happened there and then. A non-omission theorem says nothing about what bypassed the log
   (the choke-point device and its CapDL capability theorem discharge that into a checked configuration
   fact). A verdict names a contradiction, not a party. A world-computer logic that treats "proof ⇒
   knowledge" as one arrow will reintroduce each of these four failures. The claim discipline is the
   same idea applied to the research record itself, so the synthesis should adopt it for its own claims.
