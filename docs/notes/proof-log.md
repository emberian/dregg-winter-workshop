# PanZK proof log · 16 December 2026

A contributor finds a better proof or implementation. Can a stranger
reuse it inside a larger proof, can a Lair decide whether it justifies a
change, and can the contributor get paid once? We have exercised those
operations separately. The next work is to connect them without replaying
every dependency or delegating the receiver's choice of authority.

## Current work

[Registered link accumulation](matrix-accumulator.md) turns the real
copy and XOR weights into carried MLE claims. Six evaluations across
three siblings became two. All twelve layers had distinct matrices.
[HOL compaction](hol-kernel-sharing.md) eliminated 33,301 memo rows
from seven articles. [Retention trees](proof-retention/README.md) now
distinguish two histories that end at the same configuration. The
[recorder](guest-privacy.md) has an exact conditional joint criterion.

[Projected layers and payment trees](recursive-trees.md) exercised
12 nested receipts, a shared evidence edge and three independent
children under one opening. Five Lean modules cover the induction,
conditional privacy, affine fold, matrix accumulator and multi-view
mixing. Receiver work and query bytes still grow.

[SCY1](fixed-cycle.md) closed a fixed registration over one complete
projected payment statement. Fresh receivers accepted a base proof and
13 successors under one 27-variable Step key. The public vector stayed
at 3,230 words, and every complete receipt fits a 334,184-byte frame.
A false quotient survives local issuance but fails the terminal scalar
test, including after another successor. `CycleSound.lean` proves the
conditional finite induction and 32-bit no-wrap bound.

[SCW1](fixed-cycle.md#changing-payment-state-under-the-same-step-key)
executes four public payments per edge. The base constrains the original
balances and history to the SFQ1 graph tip. A fixed Step key linked 13
changing successors and 64 total calls. Fourteen cold receivers accepted
the raw receipts at 321,312–328,288 bytes under one 27-bit, 3,163-word
shape. The graph-specific raw ceiling is 334,624 bytes. Wrong anchors,
detached history, zero mandatory payments and same-balance reordered
operations were independently reproved and distinguished.

[SFJ1](forest-wrap.md) proves real two- and three-leaf SFT2 arithmetic
inside a new Slab receipt. Fresh receivers accepted 607,296 and
661,920-byte complete wraps, including the retained PCS. Reproved
false source arithmetic failed the new outer final equation. Query
coordinates and native PCS verification remain in the receiver.

[SFQ1](projected-successor.md) consumes the complete SFR2 verifier
messages. The two-key receipt measured 308,624 bytes. A separately
registered projected journal advanced payments 4 to 12 with 306,464
bytes and one local Anchorcall. The receiver computes two public
matrix responses at 207 proof-bound coordinates. SCY1 now folds those
responses through one recurring Step key for this fixed graph, within
a nonwrapping 32-bit count.

The [ThreeStage opening](authenticated-opening.md) remains the
control with a native prefix.

[Resumed journal and successor](folded-successor.md) connects SFR2 to
one local Anchorcall at payment 12. The next terminal verifier consumes
the actual SFR2 opening messages with one shared FFT and tuple lookup.
The [Lean lemma](../../panzk/lean/PanZk/Zkvm/FoldedWeight.lean) covers
the packed terminal equation.

The [folded join](folded-join.md) now checks the original two-key
SDW1 reductions and opening inside one proof. A cold reader accepted
428,696 bytes by default, 374,560 for the shorter receipt and
380,368 for fewer authentication paths. All three profiles share one
Keccak table across the entire transcript and both authentication trees.
The earlier [compact join](compact-join.md) still provides a native
prefix control. The new recursion target is a bounded public query frontier and a reusable tree parent.

Use the [proof queue](proof-queue.md) for the current work split and
acceptance tests. The [public observation runner](observation-replay.md)
checks a complete 136-entry environment in 17 receipts. The [Lean
upgrade check](lean-judgments.md) now compares the regenerated private
witnesses against what the Rust consumer actually reads.

## Integrated results

[Judgments and alternative evidence](judgment-plans.md) compares eight
separate OpenTheory observations to their interleaved proof, shows
where physical ordering determines registration, and connects the Lean
and HOL experiments to Powercall authority and recursion. The two
[SDW1 folds are linked](wrap-selector.md) on a real opening. The surrounding verifier now runs in the folded join.

The [swarm integration](proof-swarm.md) measures a two-key SDW1 receipt,
the two-stage fold on real openings, whole call receipts, the expanded
compiler census and its limits. The original census below is retained
as the baseline. The leading acceptance test is a join of prior joins
with no access to their input receipts.

## Forelog

The most important distinction this week is **width versus depth**.
We can fold siblings with identical wiring. The twelve-level audit found
no identical full link matrices across levels. Enlarging the pin arena
would buy more layers while preserving the growing verifier bill.

The table below records the original priorities. SCY1 and SCW1 have
since closed the fixed registration and changing-payment case under a
32-bit count. SFJ1 proves real tree arithmetic but its parent cannot
yet consume another SFJ1. Public Arena routes now let a four-activation
HOL substitution call read its predecessor's allocation with a
constrained alias, while whole-theorem verification remains open.
[Certificate search](hol-certificate-search.md) now chooses checked
derivations in Rust across all 221 exports. The [real opening probe](guest-opening.md)
extends joint coverage through ClaimBatch at fixed tapes, while honest
recorder transport, roots and later PCS remain to be proved.

| Priority | Work | Decisive experiment |
|---|---|---|
| 1 | Stabilize recursive registration and fold outstanding queries | Isolate the header, embedded key digest and growing pins. Compile twice under different authorized instances and show the same fixed matrix is reused, with substituted digests refused. Compare a [public-polynomial fold](incremental-fold-research.md) to the [link accumulator](matrix-accumulator.md). Measure through depth 13 with unchanged public width and bounded decision work. |
| 1 | Make tree parents reusable | Consume two [forest receipts](recursive-trees.md) under an ordered parent. Repeat with three real branches, a shared dependency, a detached history and no earlier files. Preserve checkpoint and Lair policy. |
| 1 | Put full mathematical work through SemVM | Combine [calls](ivc-calls.md) and [allocation](ivc-arena.md) in one ordered trace. Verify HOL substitution on a compacted real export and Lean conversion under the same requested theorem. Require altered argument, pointer, fuel and return failures. |
| 2 | Let the computation choose the certificate | Give the [linker](judgment-plans.md) direct, shared, sealed-import, rewrite and unification candidates. Price complete prover and reader work after padding. Preserve the exact theorem, imports and assumptions. |
| 2 | Close implementation and hiding obligations | Relate the actual Rust recorder and mask maps to [the Lean criteria](guest-privacy.md). Account for all correlated opening, batch, root, challenge and retry observations. Give explicit composition and Fiat–Shamir bounds. |
| 2 | Authenticate changing policy | Replace the local update oracle of [retention trees](proof-retention/README.md) with a finalized no-skips cursor. Exercise policy decreases, omitted same-slot writes and receiver recovery. |
| 3 | Make a proofbody upgrade survive independent controllers | Replace an assumption with a proved export, propagate only affected dependencies, and let two Lairs judge the upgrade under distinct policies. Recover the signed publication after loss of its publisher. |
| 3 | Tie proof cost to delivery and recovery | Recover the exact proof objects after contributor exit and independently verify and pay once. Use the workshop's 97-projection and compact payout work as controls. Charge key setup, retransmission, retention and settlement. |

### Original census before wiring and scheduling changes

The [region census](../../panzk/crates/panzk-zkvm/examples/endpoint_census.rs)
decodes every tracked SemVM book, measures raw dimensions, compiles a
one-lane Sheetpan key for each eligible word system, then independently
tries a complete endpoint registration. A word-only registration uses the
region's enabled flag, arguments and fuel as inputs and its identifier,
return, remaining fuel and status as outputs. This is a cost probe. It
does not authenticate any oracle response.

| Sample | Regions | Raw words and rows fit | Word-only key fits | Carry or effects still to bind |
|---|---:|---:|---:|---|
| All 75 files | 604 | 572 | 447 | 569 touch the Arena and 513 have calls |
| Excluding 36 files named vp_* or tx_* | 181 | 181 | 159 | 146 touch the Arena and 148 have calls |
| zkLean | 24 | 24 | 15 | 560 read sites and 209 ordinary calls |
| zkHOL | 12 | 12 | 8 | 260 read sites and 19 ordinary calls |
| Reflective tactics | 15 | 15 | 15 | Every region uses memory and calls |
| Fixed-point verifier | 13 | 13 | 12 | The child-plan row overflows the XOR bank |

The 13 failed zkLean and zkHOL regions contain **9,940 of 13,289**
static rows. A 185-row ChaCha region also overflowed the FMA bank. Raw
row count misses the cost of irregular wiring and register placement.
Across the full sample, the first exhausted instruction banks were Fma2
in 72 cases, Mul2 in 30 and Xor7 in 23. Another 32 exceeded the initial
geometry. The counts are static sites across artifacts, including related
variants. They are neither independent workloads nor dynamic frequencies.

Only the [defeasible policy](../../panzk/lean/PanZk/Bushel/DefeasibleReasonsAndIntention.lean)
registered with the original settings. Its output is a salted bus
commitment over inputs and a decision. Interpreting its last hash as an
account change would be wrong. Both payment entries registered with the
explicit TurboSHAKE12 override. Specialization needs an authenticated
output interpretation for each family of consumers.

```sh
DSIG_THREADS=2 cargo build --offline --locked -j2 --profile test -p panzk-zkvm --example endpoint_census
git ls-files -z '*.sembook' | xargs -0 target/debug/examples/endpoint_census > /tmp/endpoint-census.tsv
```

### Shared experiments with other windows

* **Compute and market.** A paid generation has many projections of
  one model, separate activations, payment ticks and retry boundaries.
  Compare a shared public weight opening against individual checks.
  Charge replay and recovery of a worker handoff. Preserve the distinction
  between a checked projection and the complete generated token.
* **Consensus, PanZK and Solana.** Trace the [bank and account binding](solana-bank-binding.md)
  from authenticated data to the exact settlement record. Distinguish
  a common historical prefix from the per-request account lookup.
* **Personal and settlement.** Take a [Powercall](solana/COMPILATION.md)
  through revocation, restart and one successful delivery. Price the
  receiver's evidence separately from [public byte transport](receipt-parts.md).

## Horizonlog

| Frontier | Evidence required to close it |
|---|---|
| General induction | From acceptance of the serialized parent derive the registered local rule for each reachable vertex, with ordered child imports and quantified failure bounds. Connect the [ranked DAG theorem](guest-induction.md) and [journal theorem](semvm-journal.md) to that derivation. |
| Recursive capacity | Produce a registration closed under its own successor calculation for every admitted shape. Include the transcript, sparse queries, bank, routes, matrix groups and terminal verifier. Bound public proof size and decision cost independently of depth within a declared budget. |
| Joint hiding | State what shape, lengths, reuse and public claims reveal. Account for all parent and child observations together, including repeated openings and shared masks. Supply a joint argument before relying on privacy. |
| Proof linking | Let independent producers change the realization of a shared theorem. Reuse it in two branches, discharge both imports and deliver a recursively checked conclusion to a cold consumer. Pin the theory and remaining assumptions. |
| Certificate search | Search across direct execution, shared terms, verified rewrite or unification witnesses, sealed imports and recursive wrapping. Rank complete feasible plans under the recipient's requirements and distinguish measured cost from a proved bound. |
| Sovereign upgrades | Two Lairs use independently evolving proof libraries to evaluate one proposal. Require a checked bridge for each imported meaning, continuity for live work, and a separate argument for any promised cost reduction. |
| Availability and settlement | Recover after publisher exit, check the exact requested conclusion under local policy, and price settlement of that result. A committed release identifies bytes. It cannot supply a missing premise, promise retention, or authorize a payment by itself. |

The [transparent Sheetpan construction](general-induction.md) already
recurses over a registered flat word relation. The hiding SemVM path
covers richer programs and still carries native obligations. A 36-byte
application head and a repeated q32 width do not establish the
history-independent verification criterion in the
[Mina technical whitepaper](https://docs.minaprotocol.com/assets/technicalWhitepaper.pdf).
We have no basis for claiming superiority over Mina.

## Aftlog

* **What packed.** [SDG2](wrap-shapes.md) brought the same four-seal
  diamond down to 590,304 bytes, with little change in decision time.
  A pair now ends with one 29-round inner reduction and one PCS claim.
  This does not yet make the resulting proof recursively consumable.

* **What merged.** A fork, shared ancestor, ordered join and consuming
  fourth application went from 2,100,448 to 770,624 bytes. The receiver
  rejected a detached origin and an altered canopy via proof equations.
  Local [Osaka delivery](receipt-parts.md) recovered the exact SDG1
  bytes for an independent native verifier.

* **What closed recursively.** The registered [SemVM endpoint compiler](endpoint-recursion.md)
  embeds both payment entries, the Arena layout, state links and all
  hash ports in one recursively checked relation. Across 32 invocations
  the last proof occupied 525,240 bytes including canopies, with a
  616,960-byte fixed frame. A fresh verifier took 20 ms after setup.
  [Lean](EndpointInduction.lean) derives the ordered suffix from the
  registered hash ports under explicit lowering and local assumptions.

* **What consumed the proof.** The [Lair payment run](endpoint-journal.md)
  signed two Anchorcalls for 100 → 82 → 58. The one-call alternative
  reached the same account root with a different head. Both the resumed
  receiver and a stale replica on the same portal refused its publication.
  The connected recursive parent measured 1,795,952 bytes. Native leaf
  checks still guard the effect.
* **What the math covers.** The [checkpoint proof](journal-checkpoint.md)
  composes suffixes. Lean evaluates the actual payment arithmetic slices
  and derives totals over mixed single and double operations with explicit
  extraction premises and collision alternatives.
* **What can be reused.** The [zkLean theorem DAG](theorem-parents.md)
  kept 96 digest bytes per checked export and admitted two dependents
  after dropping the parents. The separate SemVM resource DAG still
  serves the CapTP pipeline. A theorem digest carries no balance.

* **What moved into recursion.** The [reflected zkLean upgrade](fp-pcs.md)
  produced a 1,484,312-byte parent. The two independently produced HOL
  proofs used two guest opening checks and folded 44 matrix claims into
  22 groups. The [positional compiler](guest-routes.md) reduced dynamic
  call sites from 53 to 17. Its 1,869,032-byte HOL parent still costs
  more to transmit than the 1,106,400-byte sealed inputs. With both
  derivations available, a direct 607,784-byte bundle was cheaper.
  Availability of private derivations changes the best plan.
* **What generalized.** The [successor calculation](successor.md) takes
  verifier-owned program, statement, shape and profile. A shared
  [journal checker](semvm-journal.md) handled eight independent cases
  across four applications. A separate two-entry registration checked
  the payment predecessor and next leaf inside the guest. The latest
  receipt reopened across machines using a 36-byte expected head.
  Reversing the statements failed. This route remains experimental.
* **What induction gives us.** The [five-step control](fp-pcs.md#five-steps-with-factored-slot-arithmetic)
  reached 33,169,142 words and 29,335 masks on both final steps. Receipt
  bytes still differed. Lean checks arbitrary finite history arguments
  with explicit local-failure and collision alternatives.
  [Counter refinement](guest-refinement.md) connects actual evaluation
  and projected descriptor checks under extraction hypotheses.
* **Who decides.** [Three Lairs](funded-upgrade.md) admitted the same
  replacement under different Lean, HOL and local bridge requirements.
  One waited for a reservation, installed the replacement and paid 25
  units. Recovery after payment delivered the parked answer once and
  allowed one spend. Local [Live Image ML](live-image-cut.md) forks
  produced identical updates with different permission histories. A
  receiver needed that history to decide delivery.
* **Where sharing helped.** [Seven HOL articles](hol-support.md) gave
  18,907 substitution requests. Sharing across environments cut rows
  from 94,692 to 58,044 and saved 612,188 live bytes after summaries.
  Host checking slowed from 0.499 to 0.851 ms. The experiment has yet
  to earn a place in the proof kernel.
* **What already composes outside recursion.** A [repository](proof-repository.md)
  admits multiple realizations, a [HOL linker](math-linker.md) consumes
  sealed conclusions and a [diamond](hol-diamond.md) reuses one parent.
  [Local paid pickup](proof-delivery.md) separated the theorem award
  from the recovery award. These were separate runs. They did not settle
  a recursively linked mathematical proof.

## Backlog

| Work item | Decisive check |
|---|---|
| Remove reference-dependent public framing | Derive each run header and omitted public zero check from the registered SemVM layout. Compare every offset against all eight recorded inputs and both payment parents. |
| Close bank and matrix derivation | Cover ragged regions, pointer links, channels and remaining producers. Derive absolute predecessor ordinals and compare every source and coefficient to native verification, including zero challenges. |
| Select routes before issuance | Compute the [complete successor budget](successor.md) before spending prover time. Refuse a same-width substitution with the wrong layout, query schedule or slot capacity. |
| Compile proof sharing | Connect [spine certificates](math-unification.md), [rewrite chains](math-rewrite.md) and projected substitutions to a real article. Measure whether crossing a padding boundary repays the extra checked lookups. |
| Keep setup deferral honest | [Akita setup deferral](akita-setup-deferral.md) shifted work but lost on native time. Count the final exact decision and retained state. Different challenge weights and witnesses forbid simply summing both sides. |
| Test receiver economics | Compare a direct bundle, downloaded sealed inputs, one recursive result and cached dependencies for the same deliverables. Include recovery traffic, registry reuse and settlement costs. Keep [direct payment settlement](direct-p3-payment.md) as a separate control. |
| Replace assumptions with proven exports | Pin elaborated types, dependency closure, theory and selected policy across releases. Recheck affected dependents when an assumption is discharged or a bridge changes. |

Keep a counter for width regressions. Judge new mechanisms on a named
consumer and a case where that consumer must decline the result.
