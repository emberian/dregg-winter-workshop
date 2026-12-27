# Clearing Flow without publishing the book

**Keep this experimental.** Seven threshold comparisons do identify the exact keeper tick. For a public integer opening, use seven signed gaps, two totals at the winning tick, and on a venue with a reserve at most one more total for fees. This takes eight dependent quorum exchanges. I would prototype private comparisons next and keep the existing release protocol until we can verify that computation and price its latency. A smaller share alone gives neither a proof of correct release nor price-only disclosure.

## What a watcher sees now

On main after 99fcae37b4, follow `inputs::admitted_flow`, the committee's `open_locked` and `give_share`, the sequencer's `opens_sum` and `shielded_amm::AdmittedFlow::open`. Members check the locked inputs, including the order proofs, and sum the compressed ciphertexts. At least two distinct orders are required. The release log binds a sequence and its orders to one context. Seats give signed masked partial decryptions, with a share proof in the committed window. A receiver interpolates the sum, subtracts it from W, centers and rounds all 256 slots, and forms both cumulative curves.

A watcher with the inputs and `PublicPart.flow_shares_hex` can replay that opening even if nothing clears. The full `FlowClearedSummary` on success stores both arrays. Its page view can omit them without making them private. Write D(i) for bids at or above i, S(i) for asks at or below i, D(128) = S(−1) = 0. Adjacent differences recover the lot totals at **each limit on each side**. This measures submitted depth, including unfilled orders. It does not imply an order remains live. Over many batches one can track concentrations of limits, repeated sizes and timing, relate them to price moves and compare with public deposits and withdrawals. Those are clues to identity. With two orders a participant can subtract its own schedule exactly. A keeper with an escrow capability already reads that order. Owner settlement addresses that separate observer.

## Which seven questions

`flow_keeper::clearing_tick` picks the **first** t with D(t+1) ≤ S(t). Asking for D(i) − S(i) gets the tie rule wrong. For example, three lots bid at 20 against two offered at 10 clear at 20, while the first nonpositive ordinary excess is at 21.

1. Start with [0,127]. At the floor midpoint m open **G(m) = D(m+1) − S(m)**. This uses exactly 128 signed slots. If positive, save it as the lower boundary and advance lo to m+1. Otherwise save it as the upper boundary and set hi to m. Equality goes left. Never stop early.
2. After seven halvings lo = hi = t. Open D(t) and S(t) together. For t > 0 the saved positive value is G(t−1), so S(t−1) = D(t) − G(t−1). For t < 127 the saved nonpositive value is G(t), so D(t+1) = S(t) + G(t). At either outside endpoint use the known zero. No extra probe of the neighbor is needed.
3. Include D(0) in that last response where `OpenedFlow::fee` needs it, reusing D(t) at zero. A reserve-bearing venue charges 5,000 lamports per **submitted buy lot** on settlement. `lends` also reads that fee. On L1 this fee is zero. Opening this value even on a failed batch is an additional disclosure.

The four numbers at t give the matched lots, net excess and marginal quantities. If the shorter side is empty, the keeper returns no candidates. Since 99fcae37b4, a reserve venue uses `FlowClear::clearings` so the owner can collect a refund. With an empty list it records a zero-ration clearing if the ladder is valid and both strictly better totals are zero. This needs no further openings.

When both sides are nonempty, the short side gets 256 grains per lot. On the long side use the floor then distinct ceiling of 256 × (short − strictly better long) / (long − strictly better long), or 256 for zero denominator. Ties put buys on the long side. Strictly better orders get 256, worse get zero. These numbers are the clearing inputs to `book::pay_flow`. Given the same external state, order set and deterministic choice policy, the same inputs should reproduce the venue choice or refusal. The prototype stops at the inputs. A deployment test must replay both choices through the actual venues and compare refusal, crossed grains, payer proofs, fee and spend sets on L1 and reserve venues.

**Why two terminal totals?** Even all G values plus ordinary excess at the winner can miss a match. Compare two one-lot asks at 1 to a two-lot bid at 1 and a two-lot ask at 0. Both have G(0) = 0, subsequent G = −2, t = 0 and ordinary excess zero there. Matched lots are 0 and 2. The fee-free clearing rule must distinguish them.

[FlowClearingSearch.lean](../../panzk/lean/PanZk/Pool/FlowClearingSearch.lean) starts with `prefix_sum_excess_demand_exact_and_monotone`. It proves the first-hit specification for a full scan and replays the seven answers with no access to the schedule. `read_exact` recovers all four quantities. `same_clearing_and_fills` covers every order and both candidate grain totals for a valid ladder. The price and size come from that same ladder. `no_match_refund` checks the two different outcomes on the same unmatched book. `fee_input` shows that reusing the terminal demand at tick zero gives the same fee input. `two_rations_and_fee` exhibits both grain roundings and a bid below every probe that changes only the fee reading in this tape. This is an integer theorem, conditional on correct openings. It does not formalize the node or authorize a venue trade.

## Exactly which depth remains visible

For the **rounded search tape**, `same_view_iff` gives a two-way test. Two books give the same tape iff they agree on G at the first book's seven probes and on both totals at its winner. Agreement forces the same adaptive path. In fee mode require equality of D(0) as well. For any two probes i < j,

    G(i) − G(j) = sum of bid lots and ask lots with limits in (i,j].

Thus the tape measures two-sided mass between sampled boundaries, sometimes at a single tick. At t it separates the sides, including both marginal bins. At tick zero an extra buy lot can escape every gap, since all questions exclude bids at zero. D(0) records that lot. Quantities are constrained by positivity, bounds, count and any known orders. There is no uniform anonymity set. A watcher can track these interval totals across batches with similar prices. Independent batches are different unknowns and cannot simply be stacked as equations for a single book.

For example a bid for 2 at 125 or 126 against an ask for 3 at 1 gives the same readings, the same nontrivial ration and different books. Move that bid to 31. The winner and fill stay the same but the probe at 63 changes. The seven **bits** [G(m)>0] and probe indices, in contrast, are computable from t alone by branching on m < t (`bits_from_tick`). A three-way sign that distinguishes equality would disclose more.

### What gets published in the proposed public-gap mode

Assume a watcher sees every released reply, including replies on a batch that fails. A completed search always uses the terminal round. The node would retain its current public settlement terms on success. This is a proposed policy for costing, pending a decision on disclosure.

| Outcome | Additional view beyond locked inputs, timing and participation |
|---|---|
| Settled | All seven gaps and tick, D(t), S(t), fee input if needed, matched volume, public rations, fees and residual trade |
| No match | Same search through terminal totals, hence zero matched volume. No keeper clearing on L1. A reserve venue records the tick, zero rations and refundable escrows |
| Venue refuses or payment fails | Same search through terminal totals and candidate rations. A failure can also reveal attempted public venue operations |
| Interrupted | Every available signed projection, even below threshold. Each completed probe narrows the interval. Seven complete probes give the tick even if terminal totals never arrive |

These are minimum observations from completed rounds. The exact residuals and share data below also belong to the raw view. Recomputing a price only for successfully paid trades in an explorer would not hide earlier messages. A private computation could instead withhold even the comparison bits until its final output.

## Can today's members do this?

Algebraically yes, under tighter input bounds. Keep the existing coefficient-domain masked vector dᵢ = INTT(⟨NTT(U), ŝᵢ⟩) + padᵢ local. For each query L send just the two residues of L(dᵢ). Apply the same signed sums to public W. Each prime's scalar Lagrange weights commute with L, so the receiver obtains L(W) − Σ λᵢ L(dᵢ). This is a projection of the same masked decryption. There is no polynomial multiplication of the plaintext or inverse transform on individual scalars.

* A response is one evaluation of a projected sharing polynomial per prime. Interpolating a quorum gives the noisy projected plaintext after subtraction. The receiver sees the exact residual too. With enough evaluations it sees the polynomial for that projection, beyond the rounded integer. Within a batch all replies are deterministic projections of the old share, including the same pad. Their linear combinations give the span of the requested rows (at most ten dimensions per prime), including interval differences. They do not linearly specify the other 256 coordinates of an arbitrary vector. Restricted books can be unique. This dimension argument says nothing about computational privacy of the ciphertexts.
* For a fixed batch these messages can be made from the old vector shares and public inputs. This bounds their information by the old release. It does **not** simulate raw shares from the price or even from the rounded tape. `flow_2f_collusion_view_hiding_bijection` concerns dealer randomness and a pad model. A joint, adaptive, many-batch view with the real pad distribution, proof messages and corrupt seats needs a separate argument. Keep the original trust and single-use conditions. Never export even a single full reply in this mode.
* Use a verified fresh-deal key bound K ≤ 8192 for secret and public key error, at most 48 admitted single-limit orders of at most 2³⁰ lots, and at most 252 combined flood summands of magnitude below 2⁶⁴ per coefficient. These are explicit preconditions for this design, not inferred from a serialized aggregate. The node's current `flow_ceremony::local` uses `flow_handover::ceremony` with at most ten seats. Honest fresh dealers use short coefficients of magnitude ≤ 4. There are at most 252 PRSS zero sets and one combined seed per set. The slot path in `flow_share_proof::slot_share` applies the common signed reindexing to the pad, preserving the bound. The timed experiment uses the ordinary small-committee PRSS branch of `deal_seeded`, also capped at 252 subsets. Each contributes one difference of two u64s at interpolation point zero. A fresh slab with one such flood also fits. Do not infer these bounds for transferred keys or quorum-folded flooding.
* `FlowOrderNoise` bounds packed witness error per order by C = 6400 K (8 + 2¹⁶) + 2¹⁸. The **combined** flood counts once per coefficient. For any of our rows the absolute error is at most 128 (48 C + 252 × 2⁶⁴) < 2⁸⁰ < Δ/2, with Δ = 2⁸². Signed message magnitude ≤ 48 × 2³⁰ leaves 2 |Δm + error| < Q. `projected_exact` checks centering headroom and signed rounding, including negative gaps. Merely multiplying today's allowed 2⁸⁰ residual by 128 fails. Even the more general 2048 × 2⁶⁴ combined flood bound alone gives 2⁸² after projection. Recheck the bound or use private per-slot rounding outside this profile.
* A successful short decode cannot substitute for the current checks of all 256 slots. Require every admission and its ciphertext binding, count, key and pad provenance before release. The admission noise theorem concerns the ciphertext constructed from the witness. Relating drawn equations to that ciphertext still relies on admission soundness. Verify the projected share relation too. Signatures authenticate the sender, and extra evaluations can check degree consistency, but a threshold alone cannot certify the right polynomial.

## What a protocol change would cost

Today one lock releases a `Gave` with a full share, optional proof and independent ticket material. The lock and final settlement are common costs. Count an exchange as a request and enough replies for one decision.

| Per responder per batch | Full | Search | Search with extra fee total |
|---|---:|---:|---:|
| Dependent release exchanges | 1 | 8 | 8 |
| CRT pairs | 256 | 9 | 10 |
| Raw response bytes | 4,096 | 144 | 160 |
| Signatures issued by the seat | 1 | 8 | 8 |
| Signed bytes with 114 bytes of framing per response | 4,210 | 1,056 | 1,072 |

The first signed size is real. The others budget the same magic, seat, sequence, venue and 64-byte signature as today, deriving round, query and prior transcript digest from context. Add 32 bytes per response if that digest travels explicitly. For h replies per exchange a single collector checks h or 8h signatures. With exactly three of four seats, framed reply totals are 12,630 / 3,168 / 3,216 bytes respectively. With nine of twelve they are 37,890 / 9,504 / 9,648 bytes. That makes the new signed replies about **25%** of the old total under this framing assumption. If h seats each recheck the preceding quorum for seven transitions, budget another 7h² verifications without caching or aggregation. Excluded are requests, quorum certificates forwarded to the next responders, retries, fanout, proofs, hex encoding, tickets and the unchanged order ciphertexts. Sending every reply to every seat can cost quadratic traffic. With one collector and no overlap the incremental delay is roughly seven quorum round trips plus verification. All eight exchanges use one locked batch. Whether they fit the current consensus timeout remains unmeasured.

Each seat still reserves one release, computes the 25 forward transforms over both primes, the 6,400 pointwise product pairs, one inverse transform pair and one set of pads. Cache the masked vector locally. Direct sums touch 7 × 128 + 129 = 1,025 coefficients, plus 128 for D(0) if required. Alternatively compute prefix and suffix tables once. With h base seats the receiver uses h products per prime per projected value after computing weights, plus consistency checks on extra seats. Proof generation and extra signature checks can dominate the saving.

A deployment needs all of the following.

* Domain-separate from full release. Bind the seat, key, venue, sequence, locked batch context, exact sum, mode, query and prior certified answers. Verify a quorum on the same branch before advancing. Derive the path locally. Persist the unique release mode, transcript and spent-order set before responding, with deterministic retries and view-change recovery. Block conflicting paths across restarts. Resume a partial transcript or abort without reopening its orders. Never fall back to a full release.
* Replace the current single cached answer, WAL record and any escrow containing a full reply. Retain seat identity, signer weight, threshold, canonical residues, codeword and proof checks. Prove the **projection** of the committed share equations. `flow_share_proof.rs` opens its blinded rows once. Reusing the current proof eight times on the same rows has no such guarantee. Budget fresh proof randomness and a joint proof design or independently blinded commitments linked to the same mask. A final proof alone cannot authorize earlier adaptive branches.
* Replace `flow_shares_hex`, receiver `OpenedFlow`, summary arrays and the digest over `demand().to_bytes()` in `solana-squared.opened-sum/v1` together. Bind a versioned certificate to the same admitted spends. Preserve reserve, fee and payer checks. A synthetic full curve must never feed the old commitment.

A single noninteractive message containing every possible branch would expose all 127 internal boundaries, and all terminal answers expose the book. Encrypting those branches needs a separate conditional release mechanism. A one-round alternative when a proposer **already knows** the answer is to certify a proposed t by checking only the neighboring inequalities and totals. The proposal must be unique and locked before any release, including on failure. It gives a proposer with private inputs a refusal option and cannot discover an unknown t for owner-only orders.

## Toward just the price

Only the comparison transcript is determined by the price. Publishing even two final totals, the public rations, or matched lots can reveal more. For example at tick 1 against 2 lots bid above it, 3 versus 4 lots offered there changes the seller ration from 170 or 171 to 128. Keeping existing settlement exposes those rations. True price-only **search** still needs private settlement arithmetic and a new output policy.

### Authenticated multiparty computation (MPC), first choice

Keep the native order encryption. Privately input each seat's projected replies bound to its committed key and pad. Interpolate modulo both primes in the computation. Reconstruct the canonical 122-bit integer r privately. Under the stated bounds a positive rounded gap is exactly Δ/2 ≤ r ≤ floor(Q/2). Release that bit alone. Seven adaptive stages cost seven private CRT reconstructions and fourteen public-constant comparisons on secret words, plus input verification and bit conversions. Keep the two boundary values secret-shared for settlement, since the public bits alone cannot supply them. For h responders this path needs 14h private 61-bit residue inputs before authentication, then 4h to 6h more for the terminal quantities. In a bit circuit each comparison can use a carry tree of linear size and logarithmic depth. Count multiplication layers as interactive with preprocessed triples.

An alternative does 127 comparisons of gaps in parallel (254 word comparisons) and counts positives for t. It saves dependent stages at about 18 times the gap work. Starting with 256 shared slots instead of 127 independently shared gaps lets the parties form every comparison locally by linear combinations before the nonlinear tests. For broader noise profiles, privately round and validate all 256 original slots first. Then all 127 gap tests are on small signed lot totals. This also supports a fixed access pattern.

[MP-SPDZ mixed circuits](https://mp-spdz.readthedocs.io/en/latest/readme.html#mixed-circuits) describes the conversion options. The repository's `dsig-dark-coord::dark_fba` has private roles and active evaluation for a **different** price and allocation rule. Adapting it would require new inputs and clearing logic.

### Threshold homomorphic evaluation

Use a separately dealt exact integer or Boolean evaluation scheme. For compatibility, have seats verifiably encrypt their masked contributions to that key, evaluate interpolation, CRT, rounding and the comparisons as a circuit, then threshold-decrypt only approved outputs. Or change admission to bind a second, computation-friendly encryption of each order. A fixed circuit can do all 127 tests, a population count and an oblivious terminal selection, with input and output quorum phases independent of the seven branches. The first variant needs up to 256 encrypted residue pairs per responding seat before packing. The second adds a ciphertext and equality proof per order. Both need evaluation keys, depth/noise accounting, possible bootstrapping, verifiable evaluation and robust output decryption. [OpenFHE's scheme list](https://openfhe-development.readthedocs.io/en/latest/) distinguishes threshold BFV/BGV from Boolean evaluation. Neither is a drop-in operation on these Hint-MLWE ciphertexts.

### Settlement under either construction

Compute zero-match, the two possible rations (one bounded division and remainder), gross totals, allowed fee and residual privately. Deliver the approved clear to the people settling it and prove its relation to the locked orders. If even rations must stay private, change the public settlement inputs and give owners authenticated private fill advice. An owner may infer a ration from its own payout. Keep the signed **price path**, whether a batch traded, net trade and price against public liquidity, visible fees, batch timing and count, deposits and exits in the privacy budget. Hiding the fee-derived size would need different accounting. Publishing a tick even for a failed batch is a policy choice. Releasing partial comparison bits before an abort also reveals a price interval.

I would benchmark the parallel private circuit against seven adaptive comparisons, first checking exact equality against the existing keeper. Require private authenticated channels, explicit corruption thresholds and setup, verified inputs, preprocessing, abort/recovery rules, and a publicly verifiable result for replay. Today's decryption quorum does not by itself supply active MPC security or availability. Both private constructions remain unmeasured.

## Local experiment

`panzk-zkvm` exposes `solana_squared::flow_curve::clearing_search::clear` only with the off-by-default `flow-clearing-search` feature or in full library unit tests. It takes a seeded test deal and exactly a threshold of distinct sorted seat IDs. Each seat reserves the mode and sum, computes the usual masked coefficients once, keeps them in a local zeroizing buffer and signs only the requested projections. A separate digest binds the key, aggregate, sequence, fee mode and roster. Each round chains the queries and previous reconstructed residue pairs. The local collector checks signatures, interpolates scalar residues and decodes signed answers. It never reconstructs the full vector. The return value is the rounded trace, terminal depths, optional fee input and ordered candidates with grain totals.

All seats run inside **one trusted process** with test keys. There is no release endpoint, durable lock, share proof, independent member verification of the previous quorum, or protection from a dishonest caller supplying a false aggregate or key provenance. The code shares the normal masked-decryption step. The full mode keeps its prior reservation digest and signature format. The experiment has a disjoint reservation digest, so the same seat object refuses a full release after a projected one and vice versa.

The differential test uses separate identically seeded fixtures for the two modes. It encrypts single-limit orders and sums the compressed ciphertexts. Cases include all 128 leaves, both sides rationed in separate examples, zero trade versus a match with identical gaps, exact and inexact division, zero ration, maximum positive and negative gaps, and 64 deterministic randomized batches. The test rotates all four 3-of-4 PRSS subsets and exercises two 9-of-12 predealt subsets. It compares the exact tick, each probe, both neighboring depths, the fee input, the fee and the entire candidate list with `reconstruct_excess_demand` and either `FlowClear::candidates` or `FlowClear::clearings`. It independently sums fills on each side for each candidate. It also exercises deterministic retries, conflicting releases and invalid rosters. The existing `flow-keeper` gate includes this unit test.

Run the one test on the build pool with the repository's `lb run` wrapper around this command.

```sh
RUST_MIN_STACK=16777216 cargo test --locked --profile measure -j8 -p panzk-zkvm \
  --features flow-clearing-search --lib solana_squared::flow_curve::tests::projected_openings_match_full_clearing \
  -- --exact --nocapture --test-threads=1
```

### Measurements on the build pool

The **202-batch** run on 2026-12-26 passed all 128 ticks with six rosters. It produced 2 empty, 6 singleton and 194 two-choice candidate lists. Three former empty results became zero-grain refunds under the owner rule in `99fcae37b4`. Median time grew by about **2.26×** on both paths. Each row below covers 32 randomized batches, with three seats out of four. Each cell gives the median and p95 in milliseconds. The last column measures the difference within each pair.

| Rule | Full | Projected | Extra time per pair |
|---|---:|---:|---:|
| L1 keeper | 1.675 / 2.996 | 3.778 / 6.411 | 2.128 / 3.457 |
| Reserve and owner refunds | 1.674 / 2.997 | 3.782 / 6.405 | 2.114 / 3.472 |

This run used dregg-burst-5 (AMD EPYC-Milan VM, rustc 1.99.1, base 7d17ef62a). To isolate the two modules, a small Cargo library built checksum-verified copies of `flow_curve.rs` and `flow_keeper.rs` with their direct dependencies, feature enabled and `measure` inheriting release with overflow checks. It ran the same exact test filter as above. The two predealt 9-of-12 batches were correctness checks only. Log `/srv/ws/dww/logs/astra-flow-clearing-fewer-openings-run-005943.log`.

On 2026-12-26 the initial 196-batch keeper test at `d89c2808fc` (before the refund extension) passed inside `panzk-zkvm` on dregg-burst-1 (AMD EPYC-Milan VM, rustc 1.99.1, base 7d17ef62a plus the feature and source, command above). Log `/srv/ws/dww/logs/astra-flow-clearing-fewer-openings-run-233010.log`. The comparison included 3 empty candidate lists, 1 singleton and 192 two-choice lists. After 132 directed batches, 64 random batches used seats 0, 2 and 3 with alternating fee mode. Full opening took **1.487 ms median, 1.734 ms p95**. Projected opening took **3.426 ms median, 3.894 ms p95**. That is about 2.30 times the local median time at 3.5–3.9% of the raw response bytes.

Both runs measure single-thread wall time on shared machines. Within a pair the two paths use the same encrypted aggregate. The first path alternates by pairs of batches. The timer covers all three local seats in series, reservation, pad and transform work, signing, checking, reconstruction and candidate arithmetic. It excludes key setup, encryption, summation, admission proofs, share proofs, consensus, network, venue execution and note settlement. In particular the seven additional quorum delays are **on top** of this cost. The test measures ordinary PRSS openings. The node’s proof-bearing slot path needs its own measurement.
