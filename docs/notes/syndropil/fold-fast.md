# Faster public verification of private readouts

Run the [driver](../../../scripts/epoch27/syndropil/fold_fast.py) with
`python3 -B scripts/epoch27/syndropil/fold_fast.py --large`. It needs
libsodium, nightly Cargo and the locally cached crates pinned by
[fold_fast.rs](../../../scripts/epoch27/syndropil/fold_fast.rs) and
[consumer_bridge.rs](../../../scripts/epoch27/consumer_bridge.rs).
Without the flag it runs the arithmetic and rejection checks and a small
eight-decision comparison.

One local verifier can now check the original [trit registration](trit-registration.md)
and [folded readout](private-readout-fold.md) packets with a shared cache
of public generator points. The provider and proof formats are unchanged.
The [baseline](../../../scripts/epoch27/private_block.py) also has access to
the faster column sum. The two readouts use the **same** enrolled private
trit rows, scales, commitments, public prompt and job. All 64 first-max
decisions matched in order, with counts 22, 24 and 18. The verifier
reconstructs the inputs from the public prompt and earlier IDs on each call.

## What changed

The original Python verification used one libsodium scalar multiplication
per term of each multiscalar multiplication (MSM). The attached Rust child
uses Dalek's variable-time multiscalar multiplication over locally generated
Ristretto bases. It accepts a generator family and count followed by
canonical public field coefficients and returns a compressed point.
The child rebuilds the fixed generators from precisely the original
SHA-512 domains, lengths and indices. It keeps an in-memory prefix per
family. The verifier must trust its own local arithmetic implementation.
No new party, setup secret or remote service participates.

The [opening verifier](../../../scripts/epoch27/log_opening.py) can replace
the sum of the public column bases with the helper's column operation.
The [bit verifier](../../../scripts/epoch27/syndropil/private_readout_fold.py)
separates the fixed G and J terms of its final equation from the short
proof-dependent MSM and adds their points back together before comparison.
Batch inversion replaces one modular inverse per nonzero public challenge
with a prefix-product pass, one inverse and a reverse pass.
All transcript construction, input and encoding checks, score-opening
knowledge tests, final equations and scale-link verification remain in
the same code paths. There is no random batching of separate verification
equations. Neither the secret coefficients nor the prover's bit vector
are sent to the helper.

For d = 5,120 and three rows the folded readout uses 5,120 column terms
and two vectors of 8,192 bit terms. The trit proof uses the same columns
and two vectors of 32,768 bit terms. These are still linear-size operations.
The local pipe carries 688,128 coefficient bytes per readout and 2,260,992
per enrollment, plus two five-byte headers and two 32-byte replies. The
provider transmits only the original proofs. A full-vocabulary implementation
would still have to address the [generator count](private-readout-fold.md#scaling-and-controls).

## Measurement

Apple M2 Max, Python 3.15.2, Rust 1.98.0-nightly, release optimization.
Each empty-cache column measures one call with a new child, including
generator construction and local data transfer. Compilation and process
launch are outside the timers. Warm calls reuse generator prefixes.
The same proof bytes are rechecked each time. No decision, result or
transcript is cached. Reference enrollment ran once. The other steady
timings are medians of four calls, rotating the order of the four readout
paths. The reference uses its ordinary Python generator caches in the
same process as proof generation. The baseline's range helper still
runs per check. The times concern verification only.

| Check | Proof bytes | Reference ms | Empty cache ms | Warm ms |
|---|---:|---:|---:|---:|
| Trit and scale enrollment | 3,488 | 5,501.05 | 953.48 | 453.63 |
| Readout with one point per score | 10,304 | 776.70 | 483.91 | 449.58 |
| Folded readout | 2,080 | 1,484.45 | 399.64 | 230.70 |

The warm folded verifier used **49% less time** than the warm baseline
with the same optimized column sum. The warm folded calls took 229.07,
231.71, 229.69 and 232.44 ms. The baseline took 446.08, 444.28, 453.08
and 478.71 ms. Generator construction narrows the advantage on first use.
The readout times exclude the one-time enrollment.

## Using the local verifier

From the script directory, the optional backend can serve both checks
in one serial session. The caller selects the expected release, verifies
its enrollment and derives the job context and public inputs as in the
[driver](../../../scripts/epoch27/syndropil/fold_fast.py).

```python
with fold_fast.verifier() as sums:
    registered = trit_registration.enrolled(
        root, width, raw, scales, effective, link, trits, backend=sums)
    accepted = registered and private_readout_fold.verify(
        g.release_id(effective, width), context, effective, public_inputs,
        labels, packet, backend=sums)
```

The driver compares generated column and bit sums to libsodium over
growing and shrinking generator prefixes, including zero and signed
coefficients. The checks compare batch inversion to individual inverses.
Both verifier paths accept the same rounded tie decision and reject a
changed winner, request, malformed encodings and a change to each 32-byte
slot of the small packet. Fresh proofs using compensating non-bits and a
false trit fail. The large run also checks an altered last ID and damaged
baseline proof. These checks exercise arithmetic compatibility. They do
not resolve the underlying proofs' joint security assumptions.
