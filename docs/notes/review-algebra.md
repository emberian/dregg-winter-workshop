# A differential check for sharing Frobenius evaluations

The 30 algebra review leads repeatedly expose the gap between a mathematical identity, a supported shape and a complete participant operation. Use one differential test per **change of representation**. Keep a small independent definition, the current implementation, and the candidate. Capture the first divergence at the admission decision, round message, transcript draw, final obligation, encoded bytes or next state. Measure cost only on accepted, equal results. When two wire formats intentionally differ, compare decoded statements and application effects under the explicitly pinned formats.

## Pilot for R026-2

The [production verifier](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L3109) already prepares a single table of 320 coefficients, then calls `RingFrobCoeffs::eval` for each claim. The [isolated probe](review-algebra.rs) compares the exact aggregate of those calls with a factorization using one final dot product. The input here is the already bound list of evaluation points and weights. Changing that list or coalescing the original transcript messages would change the verifier.

For a fixed exponent t each claim contributes

    c[t] × wᵢ^(2^t) × ∏ⱼ (1 + rⱼ + zᵢⱼ^(2^t)).

Pull the product for every coordinate j common to all claims outside the XOR across i. Keep each claim's own weight and varying coordinates together. If all coordinates coincide, XOR the weights and call the existing evaluator once, since squaring distributes over XOR. It is generally incorrect to take the weight **outside** the Frobenius operation. The probe demonstrates this even with zero coordinates.

For dimensions 0, 1, 2, 4 and 6 the independent definition expands the full Boolean cube and applies the linear map by summing its literal basis powers. Larger dimensions 14 and 22 compare to the existing verifier. In each dimension sweep 0, 1, 2 and 16 claims and every common prefix length. All 224 cases passed. Additional zero-weight and identical pair cancellation controls also passed. This compares terminal scalar evaluations on deterministic synthetic inputs. The caller's optional word correction, full proof replay and end-to-end time remain outside the experiment.

| Shared coordinates out of 22 | Current 16 calls, ms | Combined, ms |
|---:|---:|---:|
| 0 | 2.680 | 2.620 |
| 1 | 2.677 | 2.480 |
| 8 | 2.678 | 1.712 |
| 16 | 2.678 | 0.856 |
| 21 | 2.681 | 0.321 |
| 22 | 2.678 | 0.169 |

First run of nine-call medians on hbox with shared coefficient preparation excluded from both. A second run with reversed-coordinate controls and explicit cancellation against the surviving list also passed. At 16 shared coordinates that run measured 2.718 ms direct and 0.883 ms combined. The common-coordinate search is included. Record the *actual* histogram of shared coordinates across a verifier's claims before changing the production path. Independent random points offer little leverage. The all-identical case can already disappear upstream when requests are deduplicated.

## Reproduce

Use a matching warm `dsig_binfield` rlib. This run used `libdsig_binfield-b34e7cd74839be74.rlib` on hbox.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
out=$(mktemp -d)
rustc +1.99.1 --edition 2021 -C codegen-units=1 -C opt-level=3 \
  -L "dependency=$(dirname "$BINFIELD")" --extern "dsig_binfield=$BINFIELD" \
  docs/notes/review-algebra.rs -o "$out/probe"
"$out/probe"
```

## Next three applications

- R038-1. Pair each [ragged deferred replay](../../dsig-v2/crates/dsig-slab/src/word_ops.rs#L5515) with an eager verifier and the final public decider. Bind the ordered mapping from registered regions to matrix IDs. Check a changed assignment even when the length is unchanged.
- R054-1. Enumerate host plans around each [cursor limit](../../dsig-v2/crates/dsig-lattice-pcs/src/outer_lab_nostd.rs). Require either explicit host-only classification or a successful cursor round trip. A valid equation does not imply an encodable schedule.
- R012-1. Follow the [periodic first step](../../dsig-v2/crates/dsig-lattice-pcs/src/pikkufold.rs#L2935) with a dense second step in a small fixture. The first advances the serialized state without populating the private accumulated witness. Test the exact state needed by the next operation, including explicit refusal when that capability is unavailable.

R013-2 illustrates why this must include real callers. The private shared verifier indexes the first host, but its [caller](../../dsig-v2/crates/dsig-slab/src/pointer_link.rs#L2076) first binds a checked nonempty host list and compares its length to the proof. A standalone empty-list complaint would have led to an unnecessary change.
