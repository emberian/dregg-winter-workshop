# Can the receipt reveal only the winning ID?

[Runnable PanZK example](../../panzk/crates/panzk-voleith/examples/sealed_decision.rs) · [Proof measurements](sealed-decision.json) · [Bonsai decision arithmetic](band-head.md)

A closed-weight service can publish a randomized model pin and prove an entire batch of decisions against that pin. The client supplies the ordered inputs and fresh job identifiers. It learns the winning IDs and the proof. Publishing an exact winner row, a coarse score vector, a threshold, an access trace or a refinement count would enlarge this disclosure. This experiment makes those values internal to a fixed Boolean computation.

## How much information is in the earlier protocol?

The [readout control](head-anchor.md) authenticated 24 distinct opened PTQ1_0 rows in 33,924 bytes. Its coarse responses included 17,879,040 signed integers, 71,516,160 bytes. That is an open-model interface. To quantify what is at stake for a hidden model, we ran a [second control](../../scripts/epoch27/release_observables.rs) on the 72 captured decisions. [Aggregate counts](release-observables.json)

Freeze the 49 vocabulary rows that ever attained the maximum, including tied maxima. Permute the other 248,271 rows of the separate output matrix, carrying their scales along. Each recorded decision remains the same. The input embedding is independent of the readout, so induction preserves the greedy prefixes on all three prompts. This argument fixes this particular observation set. Further queries may distinguish those permutations.

A row's signature consists of its signed high-part scores on the first t captured inputs. One draw gives 218,008 distinct signatures, including 190,834 singletons. Two draws give **248,271 singletons**. For a party already holding the labeled signature dictionary, observing the scores identifies the entire assignment of those rows. The number of distinguishable assignments is n! divided by the product of the factorials of the signature multiplicities. At two draws its base-two logarithm is 4,091,233.6. This is a conditional permutation experiment. Actual uncertainty depends on the observer's prior knowledge.

Independently, the 72 high-part inputs have rank 72 modulo 65,521. A nonzero minor modulo this prime also has a nonzero integer determinant. Given these inputs, disclosing the outputs fixes 72 independent linear constraints per integer weight column. The remaining affine dimension over the rationals before imposing the ternary constraints is 5,048 per column. Neither this rank nor the assignment count measures recovery of an unknown dense head. The observation model differs from [Carlini et al.](https://arxiv.org/abs/2403.06634).

## Same relation, two existing backends

The small network uses a public sequence of 64 bytes, eight binary state units, one shared 8 × 8 ternary transition and one 8 × 8 ternary head. Each step XORs the state with the next byte, maps the resulting bits to signs, computes all eight signed dot products and thresholds at zero with zero mapping to +1. The initial eight bits are zero. The last head computes eight scores and chooses the earliest maximum. The network is a synthetic test of a closed computation. Its numerical semantics and sizes differ from the 27B model.

Weights use two bits with codes 00, 01, 10 for zero, +1 and −1. The circuit rejects 11. For a sign times a trit use positive and negative indicators p,n after the possible sign swap. The unsigned sum of p and 1−n over eight coordinates gives 8 + dot in [0,16], so five bits suffice. Each tournament step compares most significant differing bits and replaces the earlier ID only on strict improvement. All eight rows are evaluated in every request. Circuit shape depends only on the public batch size.

The same 256 private weight bits enter both inference and the SHA-256 compression circuit. The release is SHA-256 of a seven-byte domain, a private 16-byte salt and the 32 packed weight bytes, padded to one standard block. The verifier fixes the initial state, format, padding, public query bits, job ID, expected digest, validity bit and claimed token bits. It reconstructs its own circuit. The model owner keeps the salt and weights private and reuses them for that release. The setup assumes an authentic external pin and a stable arithmetic specification. A random salt limits dictionary comparison under a hash assumption. It does not make the pin statistically hiding.

* [PanZK VOLE-in-the-head](../../panzk/crates/panzk-voleith/src/lib.rs) uses `Params::qrom_f()` and a complete masked QuickSilver check on the XOR-AND rows. Its statement digest includes the fixed bits, claims and circuit. [VOLE-in-the-head](https://opencryptology.org/2023/996.pdf) · [QuickSilver](https://opencryptology.org/2021/076/versions/20210518T174137Z.pdf)
* [dsig-slab](../../dsig-v2/crates/dsig-slab/src/zk.rs) uses `Standard128`, `commit_uniform`, one hidden XOR-AND coprocessor and one hidden wiring coprocessor. Both draw pads from one fresh committed mask bank and close in one opening. The public transcript also includes the graph digest and ordered request claims. This follows the repository's [hidden arithmetic](../../dsig-v2/crates/dsig-slab/src/hidden.rs) and [VEIL analysis](veil-hiding.md).

Every issuance draws new proof randomness from the OS. A batch reads the same committed weights on the same wires, charging one release hash for the batch. Replaying the same receipt for the same statement remains possible. A caller must manage job freshness. New sessions must use fresh witness commitments and masks, even for an unchanged model. The [PanZK guest experiment](guest-privacy.md) shows why merely issuing another opening on an old masked table requires analysis of the joint equations.

## Measurements

Apple M2 Max, Rust 1.99.1, two worker threads. Medians over three fresh proofs of each fixed statement. The verifier receives serialized proof bytes. Proving includes cloning the existing wire assignment and encoding. Clear time averages 512 direct passes. Building the circuit, computing the reference answer and preparing the wire assignment are outside the proof timer. Exact data and sample variation are in the [run record](sealed-decision.json).

| Batch | Backend | Proof bytes | Prove ms | Verify ms |
|---:|---|---:|---:|---:|
| 1 | VOLE-in-the-head | 189,292 | 194.23 | 185.02 |
| 1 | Hiding slab | 76,392 | 40.89 | 6.67 |
| 8 | VOLE-in-the-head | 716,007 | 795.96 | 723.36 |
| 8 | Hiding slab | 136,392 | 72.31 | 9.77 |

The eight-request slab amortized to 17,049 bytes per request. The clear eight-request program took 19.97 microseconds and witness generation 695 microseconds. Even the faster prover is expensive compared with clear execution. Proof sizes exclude the public query and job fields. Slab byte lengths varied over the repetitions. A constant circuit shape by itself gives no proof of the distribution of length, timing or memory accesses.

## Privacy controls and their limits

Two test releases differ by adding one to the same readout column across all classes. Every score shifts by the same +1 or −1 at a given state. All eight scores change at **every one of 256 states**, and all winners agree. The control checks all 512 circuit evaluations for the two readouts with an identity recurrence, directed threshold and tie cases, and an illegal trit under a matching digest. For the measured random recurrence, both backends accept the authorized model's proofs and reject substitution of the other model's pin. The single-job run also issues and verifies a fresh proof for the other model and rejects its use under the original pin. Changed query, nonce, winner, request order, truncated, extended and modified proofs were rejected.

In a second synthetic family only one readout row varies across 256 possible eight-sign settings. The transition is identity on the mixed signs. The other seven scores are zero. On the ordered suite of inputs, **the winners alone distinguish all 256 functions by query 72**. This is an exhaustive test of a tiny family on authorized outputs. A proof can hide its witness while the permitted function still discloses information.

The privacy target is simulation of the joint extra transcript given the pinned public statement and all authorized answers under adaptive use. Changed proofs, equal winners, a salted hash and backend profile names do not prove that target. The controls exercise the actual hiding modes. They do not establish composed zero knowledge, protect inputs from this provider, or address timing and output-dependent retries.

## Moving toward a full readout

For Bonsai, hashing all weights inside every Boolean proof would be prohibitive. The [shared rounding band](band-head.md) instead gives a relation over a committed score polynomial. A promising design would certify the arithmetic-specific model commitment once against the release pin, then use a fresh hiding proof for each batch. The secret score evaluations, digit histogram, inverses, slack limbs, band endpoints, row scales, and input to the head all belong inside that proof. A fresh blinded port must identify the exact state used by the preceding trunk computation. [Blinded port composition](../../dsig-v2/crates/dsig-slab/src/blinded_port.rs) and [chained training](../../dsig-v2/crates/dsig-hypergraph/src/chained_training.rs) give two local precedents. The missing piece is an efficient, hiding equality link from a long-lived certified model to a sequence of freshly blinded applications. Admitting a transparent repeated weight evaluation would reintroduce the exposure.

For a separate randomized output policy, a committed secret sampling key can constrain the draw only if the request ID, commitment timing and retry behavior are fixed. Differential privacy needs a neighboring-model relation, sensitivity and an accounting of repeated requests. For ideal independent continuous Gumbels at temperature τ the log probability ratio of one ID across two score vectors is bounded by the spread of their difference divided by τ. This follows directly by bounding the log ratio of the normalizers between the smallest and largest score change divided by τ. The bound concerns a single ideal draw. A public seed, a finite sampler, a model-dependent release pin and an adaptive sequence require additional analysis. See [Durfee and Rogers](https://arxiv.org/abs/1905.04273) and the [stock sampler test](certified-sample.md).

## Reproduce

```sh
CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=8 \
  cargo build --offline --locked -j2 --release -p panzk-voleith --example sealed_decision
DSIG_THREADS=2 RAYON_NUM_THREADS=2 target/release/examples/sealed_decision
rustc --edition=2021 -O -C overflow-checks=yes scripts/epoch27/release_observables.rs
./release_observables "$capture" "$coarse"
```

Use the original private [72-decision capture](cox-decision.md) and `p.i32` from the [grouped energy export](energy-fold.md). The observation control emits only aggregate counts. Keep the capture and model openings private.
