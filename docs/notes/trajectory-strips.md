# Four checks in one pass over the 27B head

For 24 successive score rows, checking four disjoint parts of the vocabulary cost about as much as checking one full random projection. **Swapping two genuine rows changed two greedy answers and registered in all four parts.** The swap leaves the sum of the rows exactly unchanged. A change confined to one vocabulary entry gets only one check.

[Experiment](../../scripts/epoch27/trajectory_strips.rs) · [Rank argument and literature](trajectory-literature.md) · [Exact head arithmetic](band-head.md) · [Whole-model replay](trajectory-replay.md)

## What ran

Use the three private 24-draw portable captures from [the head experiment](cox-decision.md) and the [pinned public GGUF](whole-bonsai.md). For each answer form X from its 24 signed ten-bit inputs. W is the 5,120 × 248,320 integer head operator including the group scales and the column scales multiplied by 2³⁸. Compute Y = XW using the byte-plane VNNI kernel. Applying each input's scale and the specified floating-point conversions recovered **17,879,040 logit words bit for bit** and all 72 greedy IDs. This is the reference for the experiment.

For each contiguous strip g, sample an independent uniform field element per column and compare every row of Y_g r_g with X(W_g r_g). The four-strip run uses 62,080 columns per strip. The four-full control fuses its four independent probes into the same weight traversal, maintaining four accumulator pairs. Every method uses fresh randomness after fixing the tables.

| Per 24 draws | Median wall time | Min–max | Time over 18 runs |
|---|---:|---:|---:|
| One full probe | 330 ms | 220–366 ms | 5.534 s |
| Four disjoint strips | 316 ms | 221–374 ms | 5.493 s |
| Four full probes, fused | 1,234 ms | 820–1,350 ms | 20.312 s |

One Ryzen AI 9 HX PRO 370 logical CPU, one execution of all six method orders per answer. Timing includes sampling, the scaled weight projection, reading and range checking the complete integer score table, contracting the hidden inputs and comparing both sides. Generating the three score tables took 817, 845 and 1,008 ms separately. Checking the reference conversions and greedy IDs added 39, 56 and 80 ms. Timings exclude loading, unpacking the model, trunk inference and negative controls. The clock varied enough that the small difference between the first two methods is inconclusive.

## What changes the miss probability

For fixed E = Y − XW over the [base field](../../dsig-v2/crates/dsig-field/src/fp.rs) of order q = 2⁶¹ − 2⁵⁴ + 1, the exact ideal miss probability is q raised to minus the sum of the strip ranks. Each independent uniform vector must fall into the corresponding kernel. Four independent full probes give q raised to minus four times the full rank.

| Fixed difference in Y | One full | Four strips | Four full |
|---|---:|---:|---:|
| Exchange two rows differing in every strip | q⁻¹ | q⁻⁴ | q⁻⁴ |
| Add one tick to every score at even times and subtract one at odd times | q⁻¹ | q⁻⁴ | q⁻⁴ |
| Change one score by one tick | q⁻¹ | q⁻¹ | q⁻⁴ |

All 54 trials detected each control. The row exchange used the first row and the first later row with a distinct winner. Applying the destination scales confirmed that each winner became the other's. Both changed rows failed every applicable check. The dense alternating change failed all 24 rows in every strip. These controls exercise the implementation. The exponents follow from algebra and cannot be estimated from 54 trials. The sparse case rules out replacing independent repetitions when the worst-case error budget matters.

This direct check requires access to all three tables. Y alone occupies 47,677,440 bytes per answer. Exposing it would defeat the closed-weight objective. A private version still needs to prove the contractions against hidden bound tables, link X to the ordered trunk and verify the winner relation. The rank argument here assumes independent uniform column coefficients. A multilinear evaluation at one random point has correlated coefficients and would need its own bound.

## Reproduction

Use the same private capture, pinned node and field libraries as [the band experiment](band-head.md). The executable prints aggregate counts and seconds only.

```sh
export SWARM_MEM_MAX=10G RAYON_NUM_THREADS=1
swarm-build taskset -c 12 rustc +1.99.1 -O -C strip=debuginfo \
  -C target-cpu=native -C overflow-checks=yes --edition=2021 \
  -L dependency="$deps" -L dependency="$release_deps" \
  --extern dreggference_node="$node" --extern dsig_field="$field" \
  scripts/epoch27/trajectory_strips.rs -o "$private/strips"
swarm-build taskset -c 12 "$private/strips" "$model" < "$capture"
```
