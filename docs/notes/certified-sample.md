# Exact seeded sampling and ordered top-k from score bounds

[Probe](../../scripts/epoch27/certified_sample.rs) · [Counts](epoch27-certified-sample.json) · [Report](../../scripts/epoch27/certified_sample.py) · [Workshop sampler](../../dreggference/crates/dreggference-node/src/verifiable_math.rs#L282)

At temperature 1 the [byte-wide head](cox-decision.md) needed **31 exact ten-bit row dots for 72 decisions**. Fifty-four decisions needed none. Sampling used the workshop's original DRGVTOK2 seed domain, step index, portable Gumbel function, temperature and tie order. At each of six temperatures the full-vocabulary winner matched `sample_verifiable_token` on every input. A separate extension truncates the clean ranking to k before applying that same random draw.

The experiment holds the prefix fixed. It uses the 72 readout inputs from [three 24-token portable 27B trajectories](epoch27-teacher-exact.json). Under different samplers the subsequent prefixes would change. Counts describe counterfactual next-token choices on the recorded prefixes only. The experiment assumes trusted hidden inputs and authenticated [coarse scores](cox-decision.md) or [size-32 energies](head-certificate.md). Its CSV counts exact row openings after those prerequisites. There is no measured speedup here. Every draw still incurs a dense coarse head, score bounds, randomness and a selection data structure.

## Bound the same arithmetic the sampler uses

Let x be the signed ten-bit input and h = floor(x/4). For each token j, write pⱼ = h·wⱼ. Take lower and upper bounds lⱼ,uⱼ both equal to pⱼ, or m ± floor(√E_g) for the energy construction. The exact integer score belongs to

    [4 lⱼ + 3 ∑ᵢ min(0,wⱼᵢ),  4 uⱼ + 3 ∑ᵢ max(0,wⱼᵢ)].

Apply the original monotone dequantization to both endpoints, multiplying by the row scale then column scale in binary64 and casting to binary32. The assumptions are finite nonnegative scales and finite endpoints. Every measured reference logit was inside its interval.

Generate word j from the BLAKE3-XOF stream keyed by the DRGVTOK2 domain, seed and little-endian step. Compute the identical binary64 shift (temperature_q16 × 2⁻¹⁶) × gumbel_from_u64(word j) and add it to each endpoint after widening from binary32. The addition is monotone even when rounding creates ties. At zero temperature the unshifted ranking suffices. Use the higher score first and lower token ID first on equal scores. This also covers signed zeros. Never assign words by heap order or rank.

Put all IDs in a max-heap ordered by upper key. Pop the leader. If its lower key beats the largest remaining upper key, the leader is the true winner even without its exact score. Otherwise open that row exactly and reinsert it at its true key. Distinct IDs make keys totally ordered. An opened row at the heap root must win the next comparison, so each row can be opened at most once. Continuing after each certified winner yields the original ordered top-k IDs by induction. Returning exact score *values* would require opening any selected rows still known only by bounds.

The probe tests an adversarial lower-ID tie where the provisional higher-ID winner has a larger upper bound. It also checks signed zeros, equal noise, equal boundary scores, and all six temperatures. Ordered first 100 IDs on each input matched `topk_f32`.

## Full vocabulary

Temperature uses an integer Q16 value. All 72 decisions in a column share the same 72 reference prefixes and the same seed of 32 bytes each equal to 7. Steps run from 0 through 23 separately per prompt.

| Temperature (Q16) | Different from greedy | Dense exact rows | Dense decisions with zero opens | Energy-32 exact rows |
|---|---:|---:|---:|---:|
| 0 (0) | 0 | 30 | 54 | 84,509 |
| 0.25 (16,384) | 3 | 33 | 54 | 87,786 |
| ≈0.70 (45,875) | 9 | 33 | 52 | 91,968 |
| 1 (65,536) | 10 | 31 | 54 | 92,611 |
| 2 (131,072) | 37 | 50 | 42 | 57,523 |
| 4 (262,144) | 72 | 79 | 29 | 2,187 |

At high temperature, the known random shift can distinguish candidates even with broad energy bounds. No claim of monotonicity follows. The per-draw response cost before refinement remains 993,280 bytes for dense scores or 62,080 bytes for group energies, excluding auxiliary protocol messages. The dense method needs signed lower and upper offset metadata, which can be stored in two 32-bit words per ID.

## An extension for truncated sampling

First rank by clean logit, breaking ties by ID. Keep exactly k IDs. Then select the shifted winner among them, keeping each token's original noise word. The independent reference masks all excluded logits to negative infinity before invoking the original sampler. This defines a specific truncation policy. It changes the full-vocabulary draw. Stock full-vocabulary sampling and this extension are tested separately.

**Skip the list when membership is already certain.** Find the global shifted winner j, retaining exact scores learned along the way. Under the *clean* scores, its worst possible rank is at most one plus the number of other upper keys beating its lower key. If that count including j is ≤ k then j is in the clean top-k and necessarily wins there too. Otherwise restart with the ordered top-k method. Counts below charge both passes on a restart, without reusing openings. The shortcut saves only work when the output is the sampled ID. A request for the actual ordered list still requires the list.

| Input, temperature 1 | k | Exact rows for ordered IDs plus draw | Global winner certified inside k | Exact rows with shortcut |
|---|---:|---:|---:|---:|
| Dense | 5 | 442 | 71/72 | 37 |
| Dense | 40 | 4,777 | 71/72 | 105 |
| Dense | 100 | 12,937 | 71/72 | 206 |
| Energy-32 | 5 | 1,092,426 | 25/72 | 783,281 |
| Energy-32 | 40 | 4,402,597 | 38/72 | 2,088,930 |
| Energy-32 | 100 | 7,855,150 | 48/72 | 2,425,032 |

At temperature 4, top-40 truncation changed all 72 decisions. No shortcut succeeded. Dense exact rows rose from 4,779 to 4,858. A proof of the actual truncation rule must retain this fallback. In total 432 full-vocabulary and 1,296 truncated cases matched their respective references under both interval methods.

## Grinding and leakage

Letting a prover choose the seed gives it discretion even when every score is exact. At temperature 1, trying 16 repeated-byte seeds (00 through 0f) on coffee draw 20 yielded token 11190 twelve times and token 46368 four times. Garden draw 2 yielded seven distinct IDs. Bind the seed independently, the release, exact arithmetic, ordered token vocabulary, prefix, step, temperature, tie rule and truncation policy. Charge aborts and retries in any randomness protocol. A fixed-seed test establishes reproducibility only.

A verifier can run the heap locally given authenticated bounds and local weight access. A provider-supplied shortlist alone is insufficient. If exact openings are remote, their IDs, counts, ordering and stopping time can reveal near-winners, information about the hidden activations and the effect of the seed. Concealing these requires additional machinery.

## Reproduce

Use the [head experiment](head-certificate.md) to prepare the trusted `capture` and `head_certificate` executable inside a fresh mode-0700 private directory. Its export mode writes `p.i32`, `E32.u64` and `m.i64`. These are 72 little-endian records in teacher fixture order, respectively the [captured rows](../../scripts/epoch27/refine_head.rs), 248,320 signed coarse scores in token order, 7,760 unsigned energies grouped by stable scale order, and the signed floor of the mean coarse score. The probe cross-checks means and energies. It assumes local trusted files and performs no online authentication.

```sh
set -e
umask 077
export SWARM_MEM_MAX=14G RAYON_NUM_THREADS=2
swarm-build taskset -c 10-11 ./head_certificate "$model" export <capture
swarm-build taskset -c 10-11 rustc +1.99.1 --edition=2021 -O -C target-cpu=native \
  -L dependency="$deps" --extern dreggference_node="$node" --extern blake3="$blake" \
  "$s/certified_sample.rs" -o certified_sample
swarm-build taskset -c 10-11 ./certified_sample "$model" >sample.csv
python3 -B "$s/certified_sample.py" sample.csv >result.json
```
