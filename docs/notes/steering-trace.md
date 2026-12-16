# Can a whole block reveal activation steering?

[Measurements](steering-trace.json) · [Engine probe](../../scripts/epoch27/steering_trace.rs) · [Analysis](../../scripts/epoch27/steering_trace.py) · [Serial fixtures](epoch27-teacher-exact.json)

On the pinned Bonsai 2.5 27B, **the same twelve winners concealed different trajectories**. On “List four things found in a garden.” a small sustained displacement changed 2,979,813 of 2,979,840 binary32 logits. All winners survived. Concentrating the same energy into the second draw changed its winner from 248068 to 8160. Adding a correction over later draws kept that flip and almost erased the displacement of the block centroid.

These are paired measurements against an honest replay. They can help diagnose a discrepancy or prioritize inspection. They require access to internal states. A provider could invent these summaries, an exact replay already answers the correctness question, and this experiment establishes no cheaper verification protocol or private-weight guarantee.

## Move the same feature in two held-out blocks

Take the first twelve draws from each of three public portable trajectories. Fit one unit vector `d` on coffee alone, using the layer 55 hidden row predicting draw 1 minus the mean of the other eleven rows. Indices start at zero. This position precedes a token shared by coffee and garden but absent at that position in ice. The contrast can encode position or response format. We have no evidence of a semantic concept.

Let `s = ||H||_F / sqrt(12)` for the twelve clean residual rows at layer 55. Add a multiple of `s d` to the FFN down projection **before** its residual addition at that layer. The clean block sets the scale, so this experiment uses the entire reference in advance. The next eight layers and the full head run normally. Use the clean input prefix everywhere, including after a changed winner. Only the first divergence is a demonstrated change to autoregressive generation. Later results compare two computations on the same supplied tokens.

| Intervention | Garden gap | Ice gap | Garden winners changed |
|---|---:|---:|---:|
| Clean | 0.03981 | 3.89931 | 0 |
| −1% on each row | 0.01260 | 3.94295 | 0 |
| +1% on each row | 0.07716 | 3.83802 | 0 |
| 1% on each row along one fixed random sign vector | 0.03816 | 3.90063 | 0 |
| −1% × √12 at draw 1 | −0.05932 | 4.03273 | 1 |
| −20% on each row | −0.78743 | 5.02395 | 1 |

The gap uses the clean draw 1 winner minus its original runner-up. The runner-up on ice was 248068, the winner on garden. Every alternate winner was separately scanned over all 248,320 logits. The equal-energy pulse on ice changed 2,731,476 logits yet left all twelve winners unchanged. Even the 20% arm left all ice winners intact. These prompts were selected from prior experiments, including a known narrow garden margin. This is a small set of causal controls. It supplies no prevalence or error-rate estimate.

## What the block contributes

Let `E = H' − H` on matching positions. For nonzero displacement define coherence `C = 12 ||mean(E)||² / ||E||²_F`. This measures the energy fraction in a constant translation. The remaining fraction is exactly `||E − mean(E)||²_F / ||E||²_F`. A constant change gives 1, a single row gives 1/12, and a balanced change gives 0 in real arithmetic. Coherence needs only the sum of rows and sum of squared norms of the paired differences. It has no direction information. One random sustained vector produced greater final coherence than the fitted one.

| Garden intervention | C at 55 | C at 59 | C at 63 | Final energy after draw 1 |
|---|---:|---:|---:|---:|
| Sustained −1% | 1 | .801 | .481 | 80.4% |
| Single −1% at draw 1 | .083 | .086 | .099 | 59.1% |
| Equal-energy pulse | .083 | .087 | .097 | 14.0% |
| Compensated pulse | <1e−12 | .037 | .087 | 21.5% |
| Sustained random | 1 | .836 | .631 | 81.5% |

The first two rows have identical output IDs and identical intended amplitude at draw 1. The distinction survives to layer 63. A local perturbation can nevertheless spread substantial energy into the ten subsequent positions. A large tail alone is weak evidence of a sustained intervention.

Three failures delimit which checks are useful.

* **Shape alone.** Translating every row by the same vector preserves all pairwise Euclidean distances and the centered Gram matrix exactly over the reals. The relative L2 drift of the 66 distances at layer 55 on garden was 3.85e−9 for −1% and 3.48e−9 even for −20%, where one winner changed. Binary32 arithmetic slightly breaks translation symmetry.
* **Mean alone.** Keep the equal-energy pulse at draw 1. Add the opposite of one tenth of it at each draw 2 through 11. The intended sum is zero, with 10% extra squared energy. The normalized mean projection on `d` measured +1.19e−9 at layer 55 on garden. The maximum absolute row projection was .03464. The flip and its gap survived unchanged because later rows cannot affect the earlier prediction. Downstream the mean need no longer vanish.
* **A clean template as reference.** Score an individual trace by `mean(H)·d / s` using its own scale. Clean coffee scored .10825, clean garden .01577, clean ice .12420. Sustained −1% yielded .00577 and .11433 on garden and ice. Any common low-score threshold catching both steered traces must also flag clean garden. A threshold of .10 misses steered ice and flags clean garden. The same-prompt clean comparison removed this confound here.

For an authenticated block check, keep the per-position decision constraints. A future proof could compute a directional mean and maximum on committed values with fixed arithmetic. Any claim about deviation from honest computation additionally needs an authenticated reference or a proved relation to the model. Mean cancellation and translation invariance survive even perfectly authenticated summaries. The [rounding experiment](epoch27-dynamics.md) separately shows how much internal change a single tied rounding decision can cause.

## What a field probe would see

For the [four-strip experiment](trajectory-literature.md), record two 12 × 5,120 matrices at the insertion layer. First compare the FFN down projection delivered to the residual addition against its unmodified value on the **identical rotated inputs**. This is the first wrong output. Second compare the hidden rows immediately after the residual addition. These are downstream differences. The additions themselves followed the engine's arithmetic.

Encode every finite binary32 word as its exact signed dyadic value in the prime field of order `q = 2^31 − 1`, reducing powers of two by field arithmetic, then subtract. This avoids rounding a float difference a second time. Numerical zeros of both signs coincide. Reduction can in principle hide changes, for example 1 and 2³¹ represent the same field element. We checked the support entry by entry against numerical inequality on these matrices. No observed nonzero difference vanished. The analysis independently reconstructs every edited FFN output using binary32 and checks the recorded values before computing ranks by modular elimination.

The intended change uses the actual binary32 direction after scaling as the shared spatial vector and the ideal time coefficients, including exact −1/10 for the balanced correction. Every nonzero intervention has intended rank one. The four strips are contiguous groups of 1,280 columns. Garden and ice gave the same ranks and counts on the arms below. The FFN and residual differences also agreed on these statistics. The single-coordinate row is an algebraic control only.

| Arm | Nonzero rows | Nonzero entries | Intended rank | Observed rank | Observed ranks per strip |
|---|---:|---:|---:|---:|---|
| Zero | 0 | 0 | 0 | 0 | 0, 0, 0, 0 |
| Sustained −1% | 12 | 61,440 | 1 | 12 | 12, 12, 12, 12 |
| Equal-energy pulse | 1 | 5,120 | 1 | 1 | 1, 1, 1, 1 |
| Compensated pulse | 11 | 56,320 | 1 | 11 | 11, 11, 11, 11 |
| Synthetic single coordinate | 1 | 1 | 1 | 1 | 1, 0, 0, 0 |

All four strips see the intended direction. The apparent full rank for sustained steering is a consequence of adding the same vector to different binary32 numbers, each rounded separately. It coexists with near-perfect geometric coherence. It offers no worst-case rank guarantee. A fixed additive field error in one coordinate still defeats any hoped-for amplification from strips.

If the exact defect were bound before independent uniform right-hand probes, the dense one-row pulse would give a miss probability of `q^−1` ordinarily and `q^−4` with separate checks on these strips. The scalar control stays at `q^−1`. This calculation is conditional. The probe uses an honest reference to form the defect. The actual FFN includes quantization and scaling, so checking a bare field matrix product would fail to authenticate the measured boundary.

## Reproduce

Use a fresh private directory outside Git, the linked [portable baseline](epoch27-teacher-exact.json) GGUF and matching node library. The Rust experiment ran on persvati. The summarizer ran separately with NumPy 2.5.4 on a copy of the private binary32 files and `probes.tsv`.

```sh
src="$PWD/scripts/epoch27"
private=$(mktemp -d)
export SWARM_MEM_MAX=14G RAYON_NUM_THREADS=5
D=$HOME/mdpool/dww-shared-target/debug/deps
node=$D/libdreggference_node-3c6870c2eba177a2.rlib
gguf=$HOME/models/Ternary-Bonsai-2.5-27B-PTQ1_0-mtp.gguf
test "$(sha256sum "$gguf" | cut -d' ' -f1)" = e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431 || exit 1
test "$(sha256sum "$node" | cut -d' ' -f1)" = 7333ab5838e372a90a818000347700fd5663177e219cebe8f447627dffb496dd || exit 1
swarm-build taskset -c 6-10 rustc +1.99.1 --edition=2021 -O -C strip=debuginfo \
  -L dependency="$D" --extern dreggference_node="$node" \
  "$src/steering_trace.rs" -o "$private/steering_trace"
(cd "$private" && swarm-build taskset -c 6-10 ./steering_trace "$gguf" > probes.tsv)
python3 "$src/steering_trace.py" "$private" > "$private/report.json"
```

Each baseline runs the 64-layer portable ten-bit ColMaxNorm7 trunk from empty state with ChunkBuf width eight and checks all twelve winners against prior serial results. All passes check zero GDN wraps, the final position, projection order and the final hidden row by bits. Alternate passes use fresh state and reuse cached projection results through call 223 only after checking each corresponding rotated input bit for bit. A zero arm checks the engine activation digest, captured rows, logits and complete non-MTP final state against the uncached run. Both zero arms passed. The alternate passes are causal batches, with no independent serial intervention run.

In the JSON, layer records follow 55, 59, 63. Relative norm divides the Frobenius norm of the difference by that of the reference at the sampled layer. Both projected differences use the reference RMS row norm at that layer. Tail and peak shares divide squared energy after draw 1 and on the largest row respectively by total displacement energy. Undefined shares are null. Changed draws list the index and old and new IDs. Changes to logits count unequal binary32 words.
