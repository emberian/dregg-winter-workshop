# Greedy selection from authenticated group energies

[Data](epoch27-head-certificate.json) · [27B experiment](../../scripts/epoch27/head_certificate.rs) · [Report script](../../scripts/epoch27/head_certificate.py) · [Byte-wide head](cox-decision.md)

The previous coarse head returned one signed 32-bit score for each of 248,320 tokens. Can the verifier safely skip a large fraction of the vocabulary using **one number for a group of alternatives**? A sum of squares bounds every group member and admits a private quadratic check.

On the same coffee, garden and ice trajectories, groups of 32 reduced the response from 993,280 to **62,080 bytes per draw**. The verifier needed a median of 375 exact local row dots to decide the original ten-bit greedy winner. Every omitted row's bound was checked against the actual portable logit in the experiment.

| Group size | Response bytes | Reduction | Median exact rows | Maximum | Fraction of all rows opened |
|---:|---:|---:|---:|---:|---:|
| 8 | 248,320 | 4× | 8 | 101 | 0.0065% |
| 16 | 124,160 | 8× | 32 | 716 | 0.0338% |
| 32 | 62,080 | 16× | 375 | 6,972 | 0.473% |
| 64 | 31,040 | 32× | 4,220 | 48,054 | 3.362% |

Response size counts one unsigned 64-bit word per group. The verifier has authenticated local access to the head. Charging a download of weights for every opened row changes the economics considerably. Even the median 375 rows need 1.92 MB of expanded bytes. Group membership and scale order are public. Energy values leak statistics of the hidden row. Revealing the refinement set leaks more. This is an open-weight, designated-verifier experiment. No transmission or private inference is implied.

## Decision certificate

Fix the ten-bit hidden input x, position, prefix, scale, rounding and tie rule as in the [earlier experiment](cox-decision.md). Let A be the 248,320 × 5,120 signed byte weight matrix, including integer group scales. Define

    h = floor(x / 4)       p = A h       Sⱼ = ∑ᵢ max(Aⱼᵢ, 0)
    m = floor(1ᵀ p / N) = floor((1ᵀ A) h / N).

All floors use Euclidean division. Both sides know m from h and a precomputed vector of column sums. Stably sort the output IDs by increasing column scale, breaking ties by smaller token ID. Consecutive groups of B members have energy

    E_g = ∑_{j in g} (pⱼ − m)².

Each coarse score is at most m + floor(√E_g). The exact ten-bit integer score for token j is therefore at most

    Uⱼ = 4 (m + floor(√E_g)) + 3 Sⱼ.

The second term accounts for every omitted low bit, even if all align with the positive weights. The first bound follows from nonnegativity of every term in the sum over the integers. Check range and authenticate energies before applying the integer square root. Use the same monotone output conversion as in the original head, with nonnegative finite scales and finite output. Recompute the claimed winner exactly. Reopen any remaining row whose upper bound beats it or ties it with a lower ID. Reject if any such row wins exactly. At worst every row must be opened. The original activation must be independently authenticated. A wrong prefix with internally consistent bounds can pass.

## Why an unweighted total fails

Take the **exact runner-up** as the proposed winner. Move all the true winner group's energy to the following group, wrapping at the end. The total stays unchanged. On **72/72 draws in each of four configurations**, accepting that total alone allowed the runner-up to win. Checking only a global energy identity leaves a real steering channel. Every reallocation was rejected by the private weighted check.

## Binding every group

Let z=(h,−m) and append a 1 to each row of A, yielding C. For each of three independent private vectors r sampled uniformly over the prime field of order Q = 2⁶¹−1, precompute

    G = ∑_g r_g C_gᵀ C_g.

Check the proposed energies by requiring ∑ r_g E_g = zᵀ G z in each field lane. A valid coarse score and m lie within ±83,230,720. Require exactly N/B energies and

    0 ≤ E_g ≤ B × (2 × 83,230,720)² < Q     for B ≤ 64.

Thus a changed admissible integer differs modulo Q. For any fixed wrong energy vector independent of r, conditioning on all but one affected r_g gives miss probability Q⁻¹ per lane, Q⁻³ overall. No independence between groups of actual logits is assumed. On 72 such attempted forgeries a union bound is 72/Q³. These claims assume secret authentic G and r. The experiment keeps all verifier secrets local and gives no online feedback. It does not justify adaptive reuse after disclosing checks, or public verifiability. All field multiplications are reduced via signed i128 intermediates.

## Where the cost went

For arbitrary future inputs the three symmetric 5,121-square matrices require **314,757,144 bytes** if packed by triangle at eight bytes per element. A direct setup forms 3,256,687,249,920 triangular products before applying the three private group weights. Each verification reads the private matrices and evaluates three quadratic forms. The 62 KB response alone does not establish an acceleration.

The executable **materializes the check on the span of the 72 known augmented inputs**. It uses consecutive differences Dᵢ=zᵢ−zᵢ₋₁, with z₋₁=0. The verifier independently multiplies the entire model head by those differences and builds Dᵀ G D using each group's inner products. For query i, zᵢ is the sum of D₀ through Dᵢ. Summing the associated principal block, counting off-diagonal terms twice, evaluates its quadratic form. This tests the algebra of the private check without consuming the provider's scores during verifier setup. It also requires knowing all requests up front. The 72-coordinate result carries no measured generic setup or latency claim.

The provider independently computes 72 sets of full-width coarse scores using nine AVX512 VNNI batches. A single four-core trial took 0.454 s for those products, 3.821 s for the verifier's independent projected inputs and 0.234 s for the size-32 reduced matrices. Additional checks and refinements are outside those timers. For the reduced setup, each difference score has magnitude at most 4 × 83,230,720. Group inner products fit signed i64 at B ≤ 64. Field-weighted terms fit signed i128.

## Reproduction

Follow the [earlier experiment](cox-decision.md) to generate a private capture on Linux. The transcript uses the full 64-layer portable teacher-forced run on each prescribed trajectory. The comparison holds these inputs fixed after each diagnostic error.

```sh
swarm-build taskset -c 10-13 rustc +1.99.1 --edition=2021 -O -C target-cpu=native \
  -L dependency="$deps" --extern dreggference_node="$node" \
  "$s/head_certificate.rs" -o head_certificate
set -e
swarm-build taskset -c 10-13 ./head_certificate "$model" <capture >energy.csv 2>run.log
python3 -B "$s/head_certificate.py" energy.csv run.log >summary.json
```
