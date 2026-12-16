# A Z transform of 64 decisions

On the [27B precision trace](trajectory-precision.md), a single
post-commitment point let us check an exact identity for **all
3,899,392 output coordinates** of 256 projections. The weighted sum
preserves the linear map. It can lose most of the independent evidence
available to a randomized scalar check.

[Executable](../../scripts/epoch27/trajectory_frequency.rs) ·
[Runs and challenges](trajectory-frequency.json) ·
[Comparison with row checks](trajectory.md#what-a-repeated-operator-reveals)

## Two orders of evaluation

For each projection, A contains the original 64 signed 10-bit input
rows. W′ truncates the low bit of every group scale in the nominal
integer matrix W. The local pre-rounding discrepancy is E = A(W − W′).
Rows start with the last prompt position. Only the nominal state
advances, and the harness checked all 64 original greedy decisions.

The harness hashes the full tables before drawing a fresh 32-byte
verifier salt. A domain-separated BLAKE3 XOF on the digest and salt
supplies z uniformly by rejection sampling from M31 excluding 0 and
1, then a separate output-column vector u per projection. M31 is the
field with p = 2³¹ − 1 elements. With q = 1/z, define
v(q) = (1, q, …, q⁶³)ᵀ. The one-sided finite Z transform satisfies

    E(z) = v(q)ᵀ E = (v(q)ᵀ A) (W − W′)
    E(z) u = v(q)ᵀ (E u).

The left side reads all stored integer defects. The right side of the
first identity independently decodes the weights from raw GGUF, derives
the group parity and multiplies each matrix by one field row. We
compared every output coordinate. The second identity compares a
column challenge on the folded output against folding 64 separate
row checks using that same challenge. Both identities held throughout.

At z = 201694722, the transform had 3,899,392 nonzero coordinates.
At z = 1, summation lost eight coordinates to exact cancellation.
Every one of the 16,384 row checks detected a discrepancy, as did all
256 folded scalars. An alternating unit error over the same 64 steps
has transform 0 at z = 1, 64 at z = −1 and 825780358 at the sampled
point. An adversary learning the point first could choose coefficients
(1, −z, 0, …) to make the evaluation vanish. The executable checks this
control outside the committed trace.

## What the compression costs

For one fixed nonzero error matrix of rank r, all row checks on a
uniform u miss together with probability p⁻ʳ. If B of the p−2 allowed
points make the entire transformed vector zero, one scalar after a
time fold misses with probability

    B/(p−2) + (1 − B/(p−2))/p.

These probabilities use ideal independent field draws. They refer to
one matrix at a time. Sharing z across matrices correlates the events.

**B ≤ 64 − r.** Every bad point puts v(q) in the left nullspace,
which has dimension 64 − r. Any 64 distinct such vectors form an
invertible Vandermonde matrix. The same independence holds for
smaller sets by restricting to their first rows. Thus the 255
full-rank matrices have no bad point. Matrix 0 has rank 48. Its
48 distinct rows are independent. At least one occurs exactly once,
so its coefficient cannot vanish at any allowed point either.

For an arbitrary field error this bound is sharp. A single faulty
column can have polynomial ∏ᵢ(X − aᵢ) for 63 distinct allowed points.
Those coefficients need not be realizable by the scale change here.
Conversely, the alternating control has no allowed root. The only
64th roots of unity in M31 are ±1 since gcd(64, p−1) = 2. The
alternating polynomial vanishes at 1 and evaluates to 64 at −1.

The experiment also counts bad points exactly for errors restricted
to the first one or four output columns. Each column is a polynomial
in q. Taking its GCD with X^(p−1) − 1 keeps each distinct nonzero
root once. The code removes the factor X − 1, intersects the resulting
roots with the other columns by GCD and takes the union across
matrices by LCM. This avoids relying on a random hit in a large field.

| Bad points B for column 0 alone | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Matrices | 99 | 86 | 51 | 16 | 3 | 1 |

There were 253 distinct bad points across these 256 one-column
examples. The first **four** columns had zero common bad points in
every matrix. This independently checks the dense case, since an
evaluation killing all columns would have to kill the first four.

Keeping all coordinates of the transformed output therefore detects
these particular four-column and dense errors deterministically.
Compressing that vector again with u gives a miss probability of 1/p.
Keeping the 64 entries of Eu instead gives 1/p⁶⁴ on 255 dense examples
and 1/p⁴⁸ on the first. On the one-column controls, keeping Eu gives
1/p and the extra time fold can only make it worse. These conclusions
depend on the actual error pattern.

## Cost and trust boundary

In the first run, tracing and recording took 30.99 s. The first table
hash took 1.14 s. Folding the stored errors took 255 ms and folding
the original activations took 137 ms. Rebuilding the full transformed
error from the raw GGUF took another 4.98 s. The two sides of the
scalar comparison together took 177 ms. These measurements are
diagnostics on a six-thread CPU, with different kernels on different
sides. There is one dense field row per operator on the transformed
side, but forming it still reads the full activation history. The
harness computes both sides and records the entire trajectory.

The digest binds a table inside this local experiment. It includes a
model identifier, the 64 public answer IDs, ordered projection indices
and shapes, activation integers and defects. The model file is checked
externally. The harness emits and flushes the digest before reading
fresh OS randomness, and hashes the table again after the checks.
The same digest recurred under two fresh salts. A unit test changed
the order, an activation, a final defect and the claimed IDs separately.
Each changed the digest. This exercises ordering
and algebra. A remote claim would still need authenticated openings,
the intended prompt and initial state, and a link to the actual
nonlinear transitions. There is no proof of the hash or model execution.

## Reproduction

Use the [replay setup](trajectory-replay.md#reproduction) and the same
public answer file. The following uses the same dependency directory
and a fresh challenge on each invocation.

```bash
export SWARM_MEM_MAX=16G RAYON_NUM_THREADS=6
build=(swarm-build taskset -c 0-5 rustc +1.99.1 -O -C strip=debuginfo
  --edition=2021 -L dependency="$deps"
  --extern dreggference_node="$deps/libdreggference_node-3c6870c2eba177a2.rlib"
  --extern dark_3pc_core="$deps/libdark_3pc_core-50ec665d351e6f5d.rlib"
  --extern bonsai_model="$deps/libbonsai_model-88dec517af79aba5.rlib"
  --extern blake3="$deps/libblake3-229f9d8ba3a3f5c1.rlib"
  scripts/epoch27/trajectory_frequency.rs)
"${build[@]}" --test -o "$private/frequency-tests"
swarm-build taskset -c 0-5 "$private/frequency-tests" --test-threads=1
"${build[@]}" -o "$private/frequency"
swarm-build taskset -c 0-5 "$private/frequency" "$model" < "$private/good"
```
