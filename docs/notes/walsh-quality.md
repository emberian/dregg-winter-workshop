# Can the 27B gate absorb fourteen Walsh constraints?

16 December 2026 · [Measurements](walsh-quality.json) · [Rust experiment](../../scripts/epoch27/walsh_quality.rs) · [Aggregator](../../scripts/epoch27/walsh_quality.py)

**The erased float bits cannot absorb these constraints.** At the input to every FFN down projection on six short texts, each of 322,048 original 128-lane tiles lay outside all 64 tested Walsh subspaces. Even allowing a different real representative of every unchanged quantized integer leaves no intersection. Moving the parity equations to the field of three elements let us satisfy them with far less distortion. This changes the arithmetic contract and the errors the checks can detect.

## Scope and observations

We ran the pinned Ternary Bonsai 2.5 27B PTQ1_0 MTP GGUF through all 64 trunk layers and the 248,320-way head. No draft block. We used portable ColMaxNorm7 with signed ten-bit activations and ChunkBuf width eight. We intervened after the stock gated FFN and its input rotation, before the down projection. Each later layer consumed the intervention’s output. This tests the parity restriction from [the coded gate](cox-codes.md) on a real checkpoint. The trained projections, SwiGLU and Hadamard rotation remain in place. Training an XOR-convolution architecture would be a separate experiment.

The first ID of each text is supplied. All later IDs are scored from their true prefixes. The [prompt list](epoch27-vulkan-varied.json) supplies two calibration texts (0 and 1) and six other texts (2, 10, 8, 4, 6 and 3). KL is the mean over 37 matched prefixes of KL(baseline ‖ intervention), in nats, computed across the whole vocabulary at unit temperature. Perplexity is the exponential of average negative log likelihood of the actual next IDs. The sample is small and deliberately selected. A near-baseline perplexity can hide large changes to the output distribution.

| Constraint | Mean KL | Maximum KL | Changed argmax | Perplexity | Changed input integers |
|---|---:|---:|---:|---:|---:|
| Baseline | 0 | 0 | 0/37 | 72.357 | — |
| Fixed, integer equality | 0.101828 | 0.897932 | 8/37 | 72.650 | 98.76% |
| Calibrated, integer equality | 0.046495 | 0.198976 | 4/37 | 77.607 | 98.61% |
| Adaptive, integer equality | 0.007301 | 0.029467 | 3/37 | 74.045 | 97.55% |
| Fixed, equality modulo 3 | 0.00002359 | 0.00011322 | 0/37 | 72.373 | 7.29% |

Each intervention achieved zero failed parity tests **after** the engine requantized the modified inputs. Percentage changed compares the new integers to ordinary rounding on that arm's current incoming activations. The three integer-equality arms re-estimate each row scale after projection, so even small changes in direction can move most integers. The modular arm held all those incoming scales bit-identical. Matching argmax on these texts cannot establish identical generation on other inputs or any cryptographic property.

## Geometry and the negative result

Let H be the unnormalized 128-way Walsh transform. The 14 excluded labels are 62, 63, 94, 95, 110, 111, 118, 119, 122, 123, 124, 125, 126 and 127. Translate this set by XOR with an even mask from 0 to 126. Odd masks only exchange pairs. Multiplying each input coordinate by the Walsh character indexed by 126 XOR mask turns the equations into zero total and six zero first moments on each of two 64-lane cubes (even and odd). Each first moment sums the coordinates whose corresponding cube bit is one. This decomposition also works in any odd characteristic.

For the original quantized tile q, write h = Hq. On each half the seven excluded 64-way moments are (hⱼ ± hⱼ₊₁)/2 for the translated adjacent pairs. A representative in the same cells can perturb a coordinate by at most 0.5001 quantizer units relative to q, allowing for normal binary32 multiplication and division at magnitude at most 511. Hence Parseval bounds the sum of squared changes of these seven moments by (64 × 0.5001)². For **every** baseline tile and every mask at least one half exceeds this bound. This excludes even a continuous zero-syndrome representative within the rounding cells. The [rank payloads](epoch27-slack.json) encode many bits of choice in tiny intervals. Their cardinality alone provides no lower bound on accessible displacement.

## Two different repairs

For integer equality, zero the selected 14 float coefficients, invert the transform and renormalize the entire row. After nearest integer rounding, correct the total on each signed cube, then balance each first moment by transferring units along edges parallel to that bit. Such transfers preserve the other marginals and the total. We choose low squared-cost legal moves while retaining saturated coordinates. The code fails closed if there is no free move. This is a feasible lattice point on every measured tile, with no nearest-point optimality claim.

The fixed arm uses mask zero. Calibration picks a separate mask per layer and tile index minimizing total excluded energy on 13 calibration positions. The adaptive arm minimizes that energy afresh for each current tile. The measured fractions of input energy projected away were 11.44%, 5.48% and 1.29%. Adaptive selection would require independently checking the selector or binding a six-bit choice per tile. A choice supplied by an untrusted party weakens a fixed-code guarantee.

For modulo-three equality leave the ordinary quantizer in place. Within each signed cube choose the first center and six neighbors all with magnitude below 510. Each neighbor toggles one bit. Correct those six bit sums relative to the center with balanced residues −1, 0 or 1, then use the center to correct the total. At most 14 coordinates change by a unit per tile. The measured total was 3,006,833 of 41,222,144. There is no failure fallback when the basis is unavailable.

This last method tests the code on residues. The Rust controls detect single-coordinate increments of one and two and accept an increment of three. Even perfect membership in the residue code does not bind the quotient, projection, hidden state or weights. The result motivates a separate authenticated check on the lifted values and their transitions.

## Reproduction

Use the same Linux resource wrapper, model SHA-256 and Rust library arguments as [slack.rs](../../scripts/epoch27/slack.rs). Build the file here in place of slack.rs and also compile with `--test`. Run `./walsh_quality MODEL.gguf > run.jsonl` followed by `python3 -B scripts/epoch27/walsh_quality.py run.jsonl > report.json`. The recorded data combine the initial equality arms with a baseline-only geometry run (`--cells`) and a separate baseline plus modular run (`--mod3`). The aggregator checks all duplicate baseline rows for identical recorded scores, decisions, IDs and energy. This is a quality experiment. Its overlapping processes and diagnostic instrumentation are unsuitable for throughput comparisons.
