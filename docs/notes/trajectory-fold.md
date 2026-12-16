# One score-band reduction for an answer

[One-draw derivation](band-head.md) · [Joint implementation](../../scripts/epoch27/trajectory_fold.rs) · [Driver](../../scripts/epoch27/band_head.rs)

The two hidden endpoints and first-ID tie rule of the exact 27B readout work across an entire answer. On each of the three real 24-draw trajectories, one 23-round cubic sumcheck replaces 24 separate 18-round sumchecks. That reduces the raw round messages per lane from 1,296 field elements to 69. Independent checks could run in 18 lockstep rounds, so this can **increase latency**. The result counts arithmetic messages. Proofs of commitment openings, masking, range constraints on the endpoints and linkage to the trunk are outside this experiment.

## Binding time

Use the one-draw notation. Position i has ID cᵢ, thresholds Lᵢ,Uᵢ, ticks Zᵢ and reconstructed gap Dᵢ. Bind the digit columns of all positions and their joint histogram before drawing the pole. Bind the inverses before the independent constraint coefficients, row challenge ρ and time weights uᵢ. Weight each position's gap, candidate and inverse-consistency constraints by uᵢ. Leave the sum of inverses unweighted because the histogram is global. The one lower-bound sentinel in every row still matters. Padded time positions extend every table by zero, including inverse and verifier weight tables. A binding implementation has to fix this padding.

Fold the 18 vocabulary dimensions first. Unused time positions contribute the zero polynomial to those rounds, so 24 live rows suffice. Then pad to 32 and fold five time dimensions. At terminal time basis weights τᵢ and vocabulary point r, the candidate indicator contributes

    Σᵢ τᵢ uᵢ eq(r, cᵢ).

Extending the weight and the candidate separately and multiplying the two extensions would mix candidates from different times. The terminal score uses the unweighted time interpolation Σᵢ τᵢ xᵢ against the single common image of the head at r. Ten digit and inverse evaluations remain per lane. The relation has 31,457,280 real digit occurrences in each answer. Its rational lookup numerator degree bound increases to 31,461,375. A base-field lookup test alone is consequently weaker than the one-draw test. All statements sharing the image must be fixed before the shared challenges.

The local control changed two legal losing gaps by +1 and −1 at the same vocabulary coordinate on different draws and regenerated their histogram. Constant time weights accepted. Independent time weights rejected in both field modes. This checks whether the identity is sensitive to the time coordinate. The reduction has direct access to witnesses and pre-sampled points. A deployed prover must commit to each round polynomial before learning its point.

## Same binaries, two schedules

Single runs on logical CPU 11 of the shared Ryzen machine. Both schedules checked 17,879,040 logit words and the same 72 decisions. The driver also performs the earlier runner-up and malformed digit controls. These timings exclude GGUF preparation, trunk execution, ordinary dense generation of the score table, negative controls, commitments, masking and protocol transport. The block timer includes finding its endpoints again. RSS includes the model and table allocations.

| Field | Grouping | Setup s | Fold s | Maximum RSS KiB |
|---|---|---:|---:|---:|
| Four base lanes | Separate | 3.910 | 33.427 | 7,597,680 |
| Four base lanes | Joint | 4.057 | 34.238 | 8,210,008 |
| One degree-five lane | Separate | 4.693 | 78.522 | 7,712,308 |
| One degree-five lane | Joint | 4.780 | 78.495 | 10,774,320 |

Both schedules already share the projected weight image over all 72 draws. Neither gets 24 independent weight scans charged against it. The joint reduction gives a large reduction in messages with higher peak live memory. These timings show no useful CPU saving from the joint reduction alone.

To reproduce, use the [head recipe](band-head.md#reproduce) with and without the trailing argument `--block` after the GGUF name. The base build used the published native flags. Compiling the new extension variant with native LLVM optimization hit SIGILL on that host. For **both** extension schedules we used `-C opt-level=2 -C target-cpu=x86-64-v3 -C target-feature=-avx512ifma` in place of `-O -C target-cpu=native`. The VNNI head function has explicit runtime feature guards.
