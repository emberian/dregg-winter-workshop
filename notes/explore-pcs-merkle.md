# Grinding, a Merkle cap and wide folds in WHIR

Lane `pcs-merkle`, 2026-11-30. The question came from an outside model's proposal for the
opening floor:

> Above 2^20: rate 2^-3 at Johnson (1.5 bits/query), plus 20 bits of PoW grinding per WHIR round:
> queries 265 -> 72 per round. A Merkle cap at depth 7 (128 hashes, 4 KiB once), fold 16
> variables per round: 2 rounds instead of 4 at 2^20, 9 siblings per query minus ~28% multipath
> dedup, ~18 KiB of siblings per round instead of >80 KiB.

Each lever was measured with our own calculator (`Schedule::proof_bytes_bound`, exact apart
from worst-case Merkle siblings) on the shipped hiding plans (`crates/dsig-whir/src/plans.rs`).
There are no outside comparisons. The study design was argued with Grok before any lever was
dropped, and the answers are on the board (#4605).

## 1. Proof-of-work grinding: built

**Accounting.** Grinding `g` bits on a round's query challenge is the protocol whose challenge
is `(w, queries)`. Here `w` is a uniform `g`-bit word, and the verifier rejects unless `w = 0`.
Conjoining `w = 0` with WHIR's round-by-round state function gives a state function for the new
protocol. The fraction of challenges that move it from 0 to 1 is the old fraction times `2^-g`.

That fraction is absolute, as CDHZ25 Definition 3.4 requires. It is a probability over the
verifier's coins, not conditioned on the challenge continuing. So Theorem 6.9 (`80 (t+k+1)(w+k)
eps_RBR`) applies unchanged, and a quantum search for a nonce is already inside its `t^2`. The
target stays 264.35 round-by-round bits.

`g` bits remove `g / per_query_bits` queries per round. The proposal's "72" is
`(128 - 20) / 1.5`, a classical 128-bit count, which does not apply to us. Soundness needs no
completeness, and the non-interactive prover retries nonces. Only the query part of the Shift
and Final terms gains `g`; the field-size terms do not move, and the nonce adds no challenge
round.

**Proved in Lean.** The counting step behind the `2^-g` factor is a theorem, not a citation:
`Dsig.ConcreteSecurity.Whir.groundChallenges_fraction`. Over the challenges `range (2^g) × C`
with `w = 0 ∧ bad c`, a bad fraction of at most `theta` becomes at most `theta 2^-g`.

**Hypotheses.** The composition with WHIR's state function stays a named hypothesis,
`ProofOfWork_RbrTerms_AsAnalysed`. Its pair version is `PairProofOfWork_RbrTerms_AsAnalysed`.
`ACFY24_Thm5_2_RbrTerms` is now stated for `grind = 0` only, which is plain WHIR, the case the
paper covers. Every shipped-row theorem in `WhirShipped`, `lean-real` and `lean-arklib` takes
both hypotheses.

**Code.**
- `Schedule::from_plan_grinding` and `PairSchedule::with_grinding` build ground schedules.
- `verifier::check_grinding` is the one step both prover and verifier run: absorb the nonce
  under `whir/pow`, then require the low `g` bits of the next squeezed word to be zero. The
  queries come from the rest of that squeeze.
- `find_grinding_nonce` returns the smallest passing nonce, so seeded proofs stay deterministic.
- Nonces travel in a trailing section that is absent when empty. Proofs without grinding are
  byte-identical, and the seeded digests of `zk_piop` are unchanged.
- The descriptor binds every round's bits when any round grinds.
- Plan rows carry `grind_bits`.
- `dsig-dark-coord`'s own WHIR verifier, which has no proof-of-work step, refuses nonces and
  grinding schedules.

**Negative tests.** Each was checked to fail on the weakened code:
- `unground_nonce_is_refused_and_accepted_without_the_check` (single and pair): a prover that
  skips the search sends nonce 0 and derives its queries from it. The real verifier refuses it
  with `ProofOfWork`; a verifier without the zero-bits comparison accepts it.
- `changed_missing_or_extra_nonce_is_refused`: a changed nonce fails at its own round's zero-bits
  check (`ProofOfWork { round }`), not later through the queries it moves.
- `grinding_buys_its_bits_on_the_query_term_only`: one query fewer in any round, or the same
  count without the round's grinding bits, falls below the target.

**Measured, same domain and folds** (`examples/opening_levers.rs`), bound relative to no grinding:

| bits | n = 14 single | n = 25 single | n = 25 pair |
|---|---|---|---|
| 20 | 0.928 | 0.930 | 0.932 |
| 24 | 0.913 | 0.916 | 0.917 |

Round 0 dominates. Under zero knowledge it sits at rate about 1/2, where a query buys about half
a bit, so 20 bits remove about 40 of about 580 round-0 queries. Each attempt costs about two
`Keccak-p[1600,12]` permutations, so 20 bits is about 2^21 permutations a round, spread over the
prover's threads. The shipped choice is 20 bits; 24 bits buy another 1.3% for 16 times the work.

## 2. Merkle cap: does not shrink a single opening

The narrow claim: for **one Steiner-deduplicated multi-opening**, the kind `MerkleTree::open`
produces, a cap at depth `c` never shrinks the proof. Such an opening sends at most one sibling
per node pair, so at most `2^(d-1)` at depth `d` and at most `2^c - 1` above the cap, while the
cap sends `2^c` digests. Measured: a net loss at every `c` in {1, 3, 5, 7, 9}, worst case and
mean, at every shipped size.

The proposal's "9 siblings/query minus 28%" is per-path accounting, which our openings never pay.

Not claimed:
- A cap amortised over more than `2^c / saved` proofs of one commitment.
- Several openings of one tree.

Neither case exists here today, since `dsig-piop` opens each tree once.

## 3. Folding 16 variables per round: does not fit our leaf layout

A query sends its whole fiber. Round 0's leaves alone would be `72 * 2^16 * 8` B = 37.7 MB at
the proposal's own 72 queries, against whole proofs of 0.2-0.87 MB.

Grok's alternative, "an outer sumcheck drops 16 variables", does not cut the committed oracle.
Sumcheck reduces evaluation claims, while a smaller oracle needs a committed fold plus a
proximity test, which is a WHIR round. The one open variant is a nested opening of the 2^16
symbol per query. By Grok's own estimate (~261 KiB per query for a nested WHIR) it is far
larger.

## 4. Open

- **The shipped table at 20 bits** (`plan_table 1 30 20`, queued on bb2): regenerate it, re-pin
  `WhirShipped`, `Audit` and the gate lines, and move the `zk_piop` digests and the PIOP KAT. This
  is a digest change, announced on the board before the push.
- **The joint search** over domain, folds and regime with grinding (`examples/grinding_search.rs`):
  Grok's decisive experiment for "rate 2^-3 plus grinding together". It was running on hbox when
  that disk filled. No result yet.
- **Not mechanised:** the composition of the grinding step with WHIR's state function (the named
  hypothesis above), and ACFY24 Theorem 5.2 itself.
