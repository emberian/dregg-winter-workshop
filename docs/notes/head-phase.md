# Where the winner changes and where certificate work changes

The [counterfactual slice](head-phase.json) starts at the second garden draw, record 25 in the zero-based order of [the portable whole-model experiment](epoch27-teacher-exact.json). The origin's winning ID is 248068. On the 257 × 257 integer grid, **1,417 of 1,427 neighboring pairs with different survivor counts had the same exact winner**. Of 686 neighboring pairs with different winners, 676 had the same survivor count. These counts include horizontal and vertical edges once each. The computational boundary differs from the decision boundary.

## A smaller certificate using one advice bit

Take independently authenticated score intervals [Lⱼ,Uⱼ] from the [two-sided head](bonsai-catena.md). All comparisons order scores descending, breaking ties by smaller token ID. A verifier has a proposed winner c. The prover supplies one bit selecting either strategy.

* Open c and use its exact score as the threshold.
* Keep c sealed and use its lower endpoint as the threshold.

The verifier itself opens every *other* row whose upper endpoint outranks the threshold at c. It rejects if any opened opponent still outranks that threshold. A malicious advice bit can waste effort or cause rejection. On valid intervals and authentic exact openings, *either* acceptance implies the same true greedy ID. With no budget cap, opening c always works for a true winner.

This is minimal when any unopened score may independently attain either endpoint and an opening reveals exactly one score. Condition on whether c is opened. If an opponent's upper endpoint beats c's guaranteed threshold, leaving it sealed admits a losing assignment for c. Every such opponent must therefore be opened. If an actual opposing score still beats c's lower endpoint, the sealed-c strategy is impossible. Taking the cheaper feasible strategy proves minimality. Algebraic correlations between scores or a different notion of an opening could change that minimum.

Across the three original 24-draw portable fixtures the two-sided method would open all 42 rows in ambiguous cases. The minimum with informed advice was **29**. Counts of 0, 1, 2 and 3 exact dots occurred on 54, 8, 9 and 1 decisions respectively. For each draw both choices failed for the exact runner-up. The [program](../../scripts/epoch27/phase_map.rs) computes the minimum with access to the reference scores. It prices verifier row openings only. The provider may need extra evaluation to choose the cheapest successful bit. The dense 8-bit pass, authentication and interval construction remain. There is no claim of 29 dots for fresh token generation, a timing reduction, or hidden opening indices.

The exhaustive small control checked 1,000 three-row configurations including ties, with each interval and true value chosen from −1, 0 and 1. It searched every subset of rows to open and agreed with the two-strategy minimum.

## Geometry of the slice

Let x be the recorded signed ten-bit vector. Vary it as x + s u + t v, for s,t in [−128,128]. On even channels u is the sign of the effective scaled weight difference between runner-up 8160 and 248068. On odd channels v uses third-place 26108 versus 248068. The two directions have disjoint support. Coordinates with |xᵢ| > 383 stay fixed, including the saturated anchor. Thus the score scale remains fixed and all activations remain in [−511,511]. The directions were chosen to induce competition. These are head interventions, with no evidence that the upstream model actually reaches the perturbed points.

Exact integer dots vary affinely. The coarse term 4⌊xᵢ/4⌋ varies affinely inside each residue class of s,t modulo four. For each vocabulary entry, the program computes exact slopes plus the four periodic corrections on each axis. Extrema of the coarse bounds occur at an endpoint in each residue class, with the monotone portable floating cast applied last. The strongest global lower bound removes any token whose maximum upper bound loses everywhere. That exact screen kept 98 of 248,320 rows. It leaves all winners, survivors and opening counts unchanged. An excluded row always loses to the fixed floor token, which must itself be retained. If the true winner's lower endpoint is below that floor, keeping it sealed is already impossible because of the floor token.

All 248,320 unmodified logits were rechecked bitwise. Ten points including corners and negative coordinates agreed with unscreened evaluation. At these points direct integer dots on the retained rows independently reproduced the affine and periodic calculations.

| Half-width around the origin | Points | Zero exact dots | At most one exact dot | Coarse winner wrong |
|---:|---:|---:|---:|---:|
| 4 | 81 | 11 | 43 | 0 |
| 8 | 289 | 109 | 207 | 0 |
| 16 | 1,089 | 592 | 828 | 3 |
| 32 | 4,225 | 2,948 | 3,582 | 8 |
| 64 | 16,641 | 13,854 | 15,245 | 22 |
| 128 | 66,049 | 60,325 | 63,231 | 41 |

The outer box had 2,790 points requiring two exact openings and 28 requiring three. The grid had no exact top ties. These are finite, deliberately selected quantization boundaries. Neither fractality nor chaotic dynamics follows. Extending a fixed certificate budget can turn abstentions into decisions without relaxing the greedy relation.

## Reproduction

Use the same private capture, authenticated checkpoint and Rust dependency paths as [the readout control](cox-decision.md#reproduction). On the measured Linux host, with resource wrappers as usual:

```sh
s="$PWD/scripts/epoch27"
rustc +1.99.1 --edition=2021 -O -C target-cpu=native -L dependency="$deps" \
  --extern dreggference_node="$node" "$s/phase_map.rs" -o "$private/phase"
cd "$private"
export SWARM_MEM_MAX=10G
swarm-build taskset -c 6-7 ./phase "$model" 25 <capture >map.json
swarm-build taskset -c 6-7 ./phase "$model" fixtures <capture
```

Build again with `--test` for the exhaustive control. The JSON `runs` list contains one row per increasing t. Starting at s = −128, each run contains length, exact winner ID, coarse winner ID, survivor count, minimum exact openings and exact top-tie indicator. The five edge counts record winner changes, survivor-count changes, survivor-count changes alone, winner changes alone and minimum-opening changes. The `coordinates` field identifies the two opposing token IDs used for the directions.
