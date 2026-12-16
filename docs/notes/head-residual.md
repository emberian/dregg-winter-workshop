# Exact greedy decisions from partial ternary rows

The [two-sided Catena certificate](bonsai-catena.md) narrows the 72 fixed decisions to 54 singletons and 18 ambiguous contests involving 42 vocabulary rows. Reading all 42 rows again would cost 1,680 PTQ1_0 blocks. [This control](../../scripts/epoch27/head_residual.cpp) required **886 blocks** with a fixed 1,872-byte lookup table. Only two rows needed all forty blocks. The same coarse scan of all vocabulary scores remains.

## The shared correction

Write each signed ten-bit input as x = 4h+r with h=floor(x/4), r in {0,1,2,3}. Each weight is w = g t with trit t and integer scale g from 0 to 127. For coarse score p = h·w, initialize

    L = 4p + 3 Σ min(0,w)
    U = 4p + 3 Σ max(0,w).

When opening a block, add g Σ(tr + 3 max(0,−t)) to L and subtract g Σ(3 max(0,t) − tr) from U. Here tr denotes t times its corresponding residual digit r. Each correction replaces the extreme contribution of that coordinate with its exact value. Every intermediate interval contains the true score. The update is monotone, and after 40 distinct blocks it is exact. Convert both bounds using the original order of binary64 multiplications followed by binary32 rounding. Nonnegative finite scales preserve ordering. Prefer the smaller ID on equality.

Both corrections before scaling lie in [0,15] per packed byte of at most five trits. They fit in two nibbles. Split a byte with five trits into its first two and remaining three. For four trits, use two and two. For byte b, the first rank is floor(9b/256). The remaining rank is floor(((9b) mod 256) × 3ⁿ/256) for the n remaining trits. Joint tables over the two or three trits and their base-four residual digits need 9×16 + 27×64 = **1,872 bytes**. Adding the two table outputs cannot carry between nibbles. Exhaustive checks against the direct recurrence covered every byte and every residual pattern for both lengths, 327,680 cases. The residual indexes cost 2,080 bytes per active draw when stored as u16. All possible vocabulary rows for that draw share them.

## Scheduling cost over all 72 draws

| Mode | Draws refined | Blocks corrected | Rows touched | Fully refined rows | Local row copies |
|---|---:|---:|---:|---:|---:|
| 0, lockstep contenders | 18 | 1,049 | 42 | 2 | 0 |
| 1, wider of leader and strongest challenger | 18 | 886 | 38 | 2 | 0 |
| 2, also sort by decreasing block scale | 18 | 857 | 38 | 2 | 0 |
| Stream, 1 retained row | 70 | 19,350 | 826 | 36 | 482 |
| Stream, 2 retained rows | 67 | 13,464 | 704 | 10 | 749 |
| Stream, 4 retained rows | 52 | 6,464 | 430 | 4 | 1,006 |
| Stream, 8 retained rows | 28 | 2,285 | 168 | 2 | 1,122 |

Take the highest lower endpoint as the leader. End when no other upper endpoint outranks it. Otherwise tighten one or more live intervals. Mode 1 corrects 26 bytes per block with 52 table lookups, for 46,072 lookups and **24,808 logical packed bytes** versus 47,040 for the full contenders. At 28 bytes per block the read reduction is 47.3%. Mode 2 saves 29 blocks, but sorting the 42 rows needs scales from up to 3,360 more logical bytes even with optimally packed scale-only access. The straightforward comparator can read these repeatedly. Physical cache lines, page loads and requests for openings may cost much more. No whole-head time ratio follows.

The streaming variants retain up to k full columns locally during the coarse scan. When an arriving column overflows the cache, compare the leader to the weakest remaining challenger. Refine the wider until one or more candidates leave. Close the last k contenders the same way. Later candidates cannot rescue an eliminated row because a surviving lower endpoint already beats its upper endpoint. No discarded column is requested again. At k=8 this uses 8,960 bytes of retained weights per active draw plus keys and descriptors, 118,820 lookups, and 1,256,640 bytes copied locally over the run. Locality would matter more than the saved follow-up bytes. This C++ loop measures logical dataflow. It does not establish hardware cache residency.

## Limits and reproduction

All seven schedules matched the 72 known greedy decisions. The control checked every initial interval and all 17,879,040 full logits bitwise against the independently recorded portable 27B [trajectories](epoch27-teacher-exact.json), then checked containment after every refinement. Oracle logits enter assertions only. Counts are fixture-specific. In the worst case every overlapping row needs every block.

This needs a trusted or authenticated head, hidden input, coarse scores, bound offsets and block openings. The same [private projection check](cox-decision.md) could authenticate coarse scores. It is separate from the lookup. Adaptive requests can leak the likely answer and add latency. The read saving concerns only the small refinement portion of this workload.

Use a private Linux AVX512-VNNI host and the same capture as [the original head comparison](cox-decision.md#reproduction). No Catena compiler is required for the C++ mutation. It checks the same PTQ1_0 offset, scale rules and arithmetic against real operands. The file digest check below pins that offset.

```sh
set -eu
test "$(sha256sum "$model" | cut -d' ' -f1)" = e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431
export SWARM_MEM_MAX=4G
swarm-build taskset -c 14-15 c++ -std=c++17 -O3 -march=native -ffp-contract=off \
  scripts/epoch27/head_residual.cpp -o "$work/head_residual"
swarm-build taskset -c 14-15 "$work/head_residual"
swarm-build taskset -c 14-15 "$work/head_residual" "$model" "$capture" > "$work/counts.csv"
```
