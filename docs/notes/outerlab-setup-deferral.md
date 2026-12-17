# Moving Ring71 setup work out of the inner verifier

Use ordinary `verify_open` for native verification. The opt-in
[`verify_open_deferred`](../../dsig-v2/crates/dsig-lattice-pcs/src/verifier.rs)
isolates a cost that may be disproportionately expensive inside a proof.
It returns an incomplete decision. Acceptance requires
[`pending.decide()?`](../../dsig-v2/crates/dsig-lattice-pcs/src/verifier/setup.rs).
The caller supplies the same trusted parameters, statement and proof as before.
This experiment covers ordinary MLE openings only.

## Why the split works

Write the linear lane as D + S. D has the evaluation duals, sign and
radix terms, and JL contributions. S starts with three matrix projections
in witness order A, B and Bv. At a nonterminal fold with challenges c,

    S' = (fold_c(S) + Aᵀ w_a) || B_tᵀ w_t || B_hᵀ w_h

where a missing digit commitment contributes an empty block. Padding is
zero and the previous equation has weight one. Each fresh projection uses
the actual weights computed in the verifier. No intermediate projection
is absorbed or used to pick a new challenge. All right-hand sides, proof
messages, norms and transcript checks remain in the inner pass. At the
last round it computes r = rhs_final − ⟨fold_c(D), z⟩ and the folded target t.
The decision checks both

    ⟨fold_c(S), z⟩ = r
    A_final z = t

The private Rust state retains the fold challenges, weights and targets.
It borrows the checked packed witness from the immutable proof, then
decodes it again at decision time. This trades a second decode and transform
for less retained memory. The caller must keep the proof and parameters alive.
The setup is still expanded by the caller. There is no serialization,
untrusted residual import, fresh randomness, proof change or extra message.
The matrix-free test removes the actual matrix entries before running only
the inner pass. The other controls compare the next transcript squeeze,
change each pending equality independently and check all three column kinds.

## Paired native measurements

The [benchmark](../../dsig-v2/crates/dsig-lattice-pcs/examples/bench_setup_deferral.rs)
uses dense bits, norm-one parameters, two threads and one warmup per path.
It alternates order over nine pairs. Times are medians in milliseconds.
Total takes the median of paired sums. Setup, proving and instrumentation
are excluded. Matrix bytes count referenced NTT entries by shape, including
the last commitment. They are neither measured DRAM traffic nor proof bytes.
Owned state counts inline bytes and vector capacities. Packed bytes are
already in the proof. Root plus proof excludes the public point and claim.
These are local arm64 measurements with concurrent workshop activity.

| Tier | log₂ N | Folds | Root + proof B | Packed B | Matrix B | Owned B | Direct | Inner | Decide | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Everyday80 | 14 | 1 | 31,062 | 13,083 | 2,262,528 | 20,912 | 3.762 | 3.614 | 1.045 | 4.666 |
| Everyday80 | 16 | 1 | 37,749 | 14,836 | 3,681,792 | 22,064 | 6.115 | 6.118 | 1.860 | 8.043 |
| Everyday80 | 20 | 3 | 59,118 | 19,041 | 20,456,064 | 64,912 | 26.550 | 25.690 | 8.809 | 34.499 |
| Standard128 | 20 | 3 | 73,900 | 23,113 | 35,142,912 | 82,720 | 49.727 | 45.936 | 13.457 | 59.609 |

At Everyday80 and 20 variables the initial implementation retained 193,944 B
including expanded z. Borrowing the packed witness cuts owned state by 66.5%.
The ordinary verifier fuses matrix terms with other products before reduction.
Replay pays for extra transforms and folds. No native total improved here.

## What would make this pay?

[Setup deferral for Akita](https://opencryptology.org/2026/3289) reports
7.23× fewer guest cycles for an Akita Jolt parent checking two SHA-256
children. The baseline exceeded the supported proving domain. Our OuterLab
protocol lacks that fold-zero setup-product sumcheck. Its exact replay
still scales per child. The existing binary PCS matrix carry is separate.

For two children under one pinned setup, pull each final z back through
the transpose of its own folds. Each matrix then contributes a bilinear
form wᵢᵀ M vᵢ. Combining w and v separately introduces cross terms.
First benchmark one tiled pass over M evaluating both exact forms. Then
price a sumcheck over the sum of paired products, retaining child indices
until the diagonal condition is enforced. Include final commitments and
the cost of binding every residual to its child and setup. Compare complete
parent receipts against two direct verifications in the same guest.
This still needs a recursive verifier, a sound batching argument and
joint hiding analysis across children, updates and adaptive disclosures.
No fixed-size history or hiding guarantee follows from the local split.

Reproduce with the Cargo equivalents of the scoped rustc runs against warm
field artifacts. The test profile uses optimization level three.

```sh
export DSIG_THREADS=2
cargo test --offline --locked -j2 -p dsig-lattice-pcs --lib -- verifier::setup regression_expected_kind linear_form_opening_and_blinded sparse_one_hot_matches general_fp61_simd outer_lab_quad_completeness_and_tamper_three_rounds outer_lab_quad_standard128_roundtrip --test-threads=1
cargo run --offline --locked -j2 --profile test -p dsig-lattice-pcs --example bench_setup_deferral
```
