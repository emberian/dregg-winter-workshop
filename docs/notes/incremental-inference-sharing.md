# What survives when the next token changes every input?

**An auditor holding the model can check many claims exactly in one traversal.** On one M2 Max CPU thread, a synthetic 6,144 × 2,048 projection took 266.05 ms to check on 64 independent rows. Transposing the token axis and sharing the unpacked weights brought that to 16.50 ms. That 16.1× speedup includes transposition. At width eight, eight separate traversals of eight rows each still took only 24.55 ms total.

A different design matters when the rows arrive over time. A running randomized check retained 196,680 bytes, took 9.61 ms to absorb all 64 rows and 20.34 ms to close against the matrix. The measured combined time was 30.03 ms. An immediate private check took 0.0464 ms per row after 33.24 ms of verifier setup. These three services have different disclosure, timing and failure semantics.

This is a [single-thread arithmetic experiment](../../dreggference/scripts/incremental_inference.rs) on 15 December 2026. It requires authenticated model weights and clear quantized inputs and outputs at the checker. It does not produce a transferable proof, verify a whole token, or authorize a payment.

## Where sharing starts

The [PTQ1 projection code](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck.rs#L894-L957) packs four output trits in one byte and uses one dyadic scale per output per 128 input coordinates. For each token, in field or integer arithmetic as appropriate,

    W[i,j] = trit[i,j] × scale[i,floor(j/128)]
    y[t,i] = sum_j W[i,j] × x[t,j].

The [WHIR prefill prover](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs#L549) already binds the block before drawing token and output points. It already amortizes a weight evaluation over the token axis. The [open replay cost study](replay-costs.md) shows why reusing a compiled model table does not make the opening at a new challenge reusable. The [node](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L5841) also derives the exact product separately from the worker. A different checker should make that computation cheaper or move it to a better boundary.

The strongest exact control here transposes x into contiguous runs of tokens. Unpack one weight byte, keep its four trits across all the tokens, form four vectors of 128-term integer partial sums, widen, multiply by the four scales and accumulate. At signed inputs in [-127,127] the group sum magnitude is at most 16,256. This fits i16 without any modular reduction. At these widths and scales the final accumulation fits i64 and stays strictly inside half of the [actual base field](../../dsig-v2/crates/dsig-field/src/fp.rs). The experiment checks that inequality at setup. Keep the production i128 accumulator or prove the corresponding wider range when the input profile changes.

| Exact control, milliseconds for the same 64 rows | 1,024 × 256 | 6,144 × 2,048 |
|---|---:|---:|
| Separate grouped products | 5.615 | 266.05 |
| Width 4 | 5.183 | 252.37 |
| Width 8 | 0.560 | 24.55 |
| Width 16 | 0.517 | 21.40 |
| Width 32 | 6.182 | 295.07 |
| Width 64 | 0.435 | 16.50 |

The width-32 regression repeated in a second process. The loop shape matters. On this build two 16-row tiles are a better choice for 32 rows. The cause of the code generation difference has not been isolated. This is a one-thread comparison to a fresh scalar implementation of the grouped traversal on the same data. The workshop's multithreaded node, GPU and WHIR paths were not benchmarked by this harness.

A second exact path retains a trusted last pair and updates y by summing only changed columns of W times the changed x values. It compares the resulting entire vector with the worker's claim. At the larger shape it took 0.016, 0.302, 2.150 and 18.009 ms for 1, 32, 256 and 2,048 changed coordinates respectively. The fresh row cost 4.157 ms. An implementation can count changes first and fall back to the dense path. A small edit to the prompt does not imply sparse changes after rotation, max-based quantization and attention.

## A running equation with a delayed decision

Hold one state per matrix and authorized execution domain. Let p = 2^61 − 2^54 + 1. Initialize three pairs of vectors A, B to zero. For each row in order, fix the canonical x and y before choosing the new three field coefficients. For coordinate h,

    A[h] += rho[t,h] × x[t]
    B[h] += rho[t,h] × y[t]
    E[h]  = B[h] − W A[h].

Each update touches only the incoming vectors. At close, one packed traversal evaluates all three right-hand products together. The checker requires all E to vanish. It may discard old rows while updating, provided replay and diagnosis do not require those rows elsewhere. A copied state after 17 rows plus another 47 produced exactly the same state as one uninterrupted run. The state size is 3 × 8 × (K + N) + 72 bytes for the algebraic arrays, sequence, transcript digest and model digest. It excludes allocation overhead, weights and any retained log. The larger packed model uses 3,932,160 bytes in this experiment. Its canonical rows use 51,200 bytes each. By the fourth row, the three-lane state is smaller than the observed row log. At 64 rows, 3,276,800 bytes of canonical vectors reduce to 196,680 bytes of retained verifier state. This buys no reduction in the bytes already observed. The harness keeps the fixtures for differential checks.

**Why late challenges matter.** For a fixed bad history take any coordinate where a residual is nonzero. Conditioning on all other coefficients, cancellation determines one coefficient in each lane. Three independent uniform draws give probability at most 1/p³. In a stepwise interactive stream with a fresh independent challenge after each row, any false close must have hidden a nonzero residual at some update. The last nonzero residual before that close needed the same cancellation. A union bound over at most T attempts gives T/p³. This argument is conditional on challenge independence. The test uses a domain-separated Keccak hash chain over the model, index, predecessor and current row, then derives three base-field coordinates by rejection sampling. Fiat–Shamir retries, adaptive grinding, chosen prefixes and quantum queries need their own analysis. No deployment profile follows from the interactive count.

Checking an ordered list also requires an independently expected tip and count. Reversing a list of true equalities passed the algebra and changed the tip. A self-reported state from an untrusted worker is insufficient. A verifier must observe each row, replay it, or verify a proof linking the state to the authenticated history. Pin the request, program, role, input derivation, model, shape, scales, quantization, lane count and expiry policy. Authenticate checkpoints and enforce freshness for resumption.

### Find one bad row without binary search

One extra lane accumulates (t + 1) × rho[t,0] as its multiplier. For exactly one bad row i with nonzero first coefficient, every output coordinate obeys E[3] = (i + 1) × E[0]. One nonzero coordinate identifies a candidate index. Recompute that row exactly, then check whether its error explains **every** coordinate of all four lanes. A missing first syndrome, inconsistent answers or ambiguous result gives no diagnosis. The fourth lane is deterministic given the first and contributes no independent soundness bits.

The larger four-lane fold took 37.90 ms, with 262,216 bytes of state. The full diagnostic run took 42.16 ms including rebuilding that fold, locating index 37 and recomputing that row. It required the private local row log plus 32 bytes of coefficients per row. The diagnosis worked with two erroneous outputs in that row. A second bad row failed the consistency test. Other controls covered equal and opposite errors in two rows, one changed input, a changed aggregate coordinate, a mismatched private cache pin and an incorrect output on the exact path. Diagnosis is a repair hint only. Recompute affected state and replay dependent tokens before any settlement decision.

## Immediate checks with verifier-private preprocessing

A checker can choose three independent secret vectors s and precompute Wᵀs once. Every row only needs the equality

    dot(s,y) = dot(Wᵀs,x).

The authenticated model owner computes the setup locally. The two arrays occupy 196,608 bytes for the larger shape plus a 32-byte model pin. For a fixed false response, the same independent-lane argument applies. Reuse requires a protected verifier, no leakage of the vectors or partial results, and a bounded session. End the session and retire the state on failure. The cost control uses an intentionally public deterministic seed, so it **cannot** supply that assurance. A third party cannot verify a prior private verdict from this cache.

| One thread, 64 rows, milliseconds | 1,024 × 256 | 6,144 × 2,048 |
|---|---:|---:|
| Public rolling update including row hash | 1.576 | 9.614 |
| Public closure | 0.413 | 20.335 |
| Whole public run | 2.019 | 30.029 |
| Private setup, once | 0.924 | 33.243 |
| Private checks, all rows | 0.465 | 2.969 |
| Position-tagged run | 2.194 | 37.899 |
| Position-tagged run including diagnosis | 2.241 | 42.162 |

Against separate scalar checks the linear crossover estimate is six rows for the public rolling relation and nine for the private setup at the larger shape. These are throughput estimates. The private checker can answer after each row. The public aggregate remains pending until closure. Waiting for 64 autoregressive tokens changes latency and the amount a worker may have earned while a verdict is pending.

## Integration decision

First test 8- and 16-row exact kernels inside the existing [grouped GEMM](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck.rs#L946) on prefill and on independent requests with the same model. Keep each user's state and authorization separate. For streaming decode compare protected client checks with a delayed aggregate on the same registered model. The client still derives the expected projection inputs, dequantizes the exact outputs, checks nonlinear transitions and sampling, and ties payment to the verified result. See [projection versus generation](public-inference-equations.md). A verifier without the model needs a separately authenticated weight evaluation or proof. This experiment grants no new public receipt, privacy of activations, or worker payment authority.

Potential disclosure is substantial. The streaming state consists of linear combinations of clear x and y. The first nonzero-weight row is recoverable from its aggregate and coefficient. Consecutive states reveal each update. Keep the state local or separately prove a hidden transition. A public chain observing only commitments cannot independently update clear vectors. Distinct W require separate checks unless the protocol proves an additional structural relation.

## Exact checks near the activation limits

The [packed window control](packed-window.rs) compares tiled arithmetic against the production `cleartext_gemm_i128` on synthetic packed weights. A signed 16-bit lane can sum 128 trits times activations up to magnitude 255 because 128 × 255 = 32,640. At magnitude 511 the same sum could reach 65,408. Split the group in two and widen each half before scaling. Each partial sum is at most 64 × 511 = 32,704. Larger inputs, trailing token rows and unscaled matrices use the reference path.

The probe passed 56 comparisons with overflow checks enabled. It covers widths 4, 8, 16 and 32, both signs at the thresholds, a partial output strip, adjacent signed scales and a trailing token. To reproduce, set `BONSAI` to a warm `bonsai_model` rlib with the Four Russians module enabled.

```sh
out=$(mktemp -d)
rustc --edition 2021 -C codegen-units=1 -C overflow-checks=yes \
  -L "dependency=$(dirname "$BONSAI")" --extern "bonsai_model=$BONSAI" \
  docs/notes/packed-window.rs -o "$out/compare"
DSIG_THREADS=2 "$out/compare"
```

This checks exactness only. Production dispatch remains unchanged. Time registered-model prefill, independent requests and sequential decode separately before choosing a default width.

## A possible certificate boundary

For a batch of independent users, use separate canonical token logs and bind their ordered roots, matrix identity, row counts and proposed effects before combining anything. Each locally checked fold for the same W is another pair A, B. Given trusted derivations of those pairs, a fresh random linear combination of A and B across users yields one more equation of exactly the same shape. The same applies to disjoint time intervals if the predecessor chain and cut state are checked. This preserves a single model scan at the root. A network verifier unable to observe the private logs would need a proof of their derivations and links to the folded values. Retain per-user authority checks and distinct consumption keys. The benchmark implements only the local, one-matrix fold and its checkpoint control.

## Sources and reproduction

- [Slalom, §3.2 and Lemma 3.1](https://arxiv.org/abs/1806.03287) gives the reusable private Freivalds check and states the protected-randomness premise.
- [Maverick, §§1.1 and 4.3](https://arxiv.org/abs/2609.10264) studies transparent preprocessing by encoding the fixed matrix and sampling sparse checks. It also describes delegating stacked work across distinct matrices. That alternative pays for public encoding and distance tests.
- [LAMP](https://eprint.iacr.org/2026/1571) moves native products outside its proof and links encoded values by proximity checks. Any hidden use of our aggregate also owes a commitment link.
- [Sketching the Error, related work and §II](https://arxiv.org/abs/2609.19758) discusses the position-weighted checksum and earlier work of Jou and Abraham. Here the coordinate is an arrival index in a field. We do not import a floating-point fault model or claim that the checksum technique is new.

Run from the workshop root. No shared Cargo build is needed.

```sh
export DSIG_THREADS=2
rustc --edition 2021 -O -C codegen-units=1 dreggference/scripts/incremental_inference.rs -o /tmp/dww-incremental-inference
/tmp/dww-incremental-inference
```

Apple M2 Max, arm64, rustc 1.99.1. Five timed repetitions per main path, three for setup and intermediate widths. Table entries are medians. Fresh inputs are independent synthetic signed bytes excluding −128. The grouped scales come from positive finite half-precision exponents 4 through 8 in exact dyadic units. Timing excludes fixture generation, common model pinning, storage I/O, fetching rows, proof wrappers, network and lifecycle work. The rolling path includes its own row hashes. The private and exact controls measure local checks alone.
