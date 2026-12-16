# How far can one rounding tie travel?

[Runnable probe](../../scripts/epoch27/dynamics.rs) · [All measured layers and draws](epoch27-dynamics.json) · [Original portable control](epoch27-teacher-exact.json)

The signed ten-bit quantizer in the portable engine rounds halfway values away from zero. Giving an evaluator the option to round just one exact tie toward zero would change that arithmetic contract. This experiment asks how much variation that freedom could introduce.

## The early tie

The reference contained 527 exact scaled half-ties. The first eligible tie was in `blk.0.ffn_down.weight`, at position 5 and coordinate 13,064. Choosing −222 instead of −223 for −222.5 changed 3,405 hidden words at that one position. One layer later **133,113 of 133,120 reachable words** differed across all 26 remaining positions. At the terminal layer only one reachable word still matched. The final cached state differed too.

| Layer index | Maximum absolute hidden difference | RMS over all 31 × 5,120 entries |
|---:|---:|---:|
| 0 | 3.338e−6 | 7.513e−8 |
| 1 | 2.985e−4 | 3.279e−5 |
| 7 | 0.00979 | 0.000351 |
| 15 | 0.02098 | 0.000973 |
| 31 | 0.03966 | 0.002642 |
| 47 | 0.06122 | 0.005132 |
| 63 | 0.78000 | 0.020836 |

All 24 greedy choices still agreed even though **5,959,569 of 5,959,680 logits** differed bitwise. The maximum absolute logit shift ranged from 0.02919 to 0.08196 across draws. In 22 decisions the original top-two gap exceeded twice that draw's measured maximum shift. The other two, at indices 1 and 7, needed finer inspection under this criterion. At index 1 the gap between IDs 248068 and 8160 actually widened from 0.03981 to 0.05548. This separates the instability of intermediate bits from decision changes and from uncertainty in a sufficient certificate.

The margin criterion here uses *observed* discrepancies. It gives no a priori bound over other trajectories or all permitted rounding choices. Different layers operate at different scales and the network is finite. Growth of the measured residual discrepancy does not establish chaos, a Lyapunov exponent, or a failure probability. Bit changes are literal binary32 comparisons and may include very small differences.

## The late tie

The last eligible tie was in `blk.63.ffn_down.weight` at position 29 and coordinate 17,289. Choosing 136 instead of 137 for 136.5 changed 3,406 hidden words at that one position and 248,008 logits at draw index 22. The maximum logit shift was 0.0006294. The following draw matched bit for bit, as did the entire final cached state. This perturbation occurred downstream of the last mixer update. There was no remaining path through a stored recurrent or attention state, and the greedy token also stayed unchanged. The 24 decisions still satisfied the measured maximum-shift margin criterion.

In both arms the greedy continuation therefore also matches by induction on the supplied prefix, assuming causal batch equivalence. The [independent serial comparison](epoch27-teacher-exact.json) tested batch equivalence for the unmodified reference. The probe executes the counterfactuals in one batch only.

## What was held fixed

Use the pinned Ternary Bonsai 2.5 27B PTQ1_0 MTP GGUF. Run all 64 trunk layers and the complete 248,320-way head in portable ColMaxNorm7 ten-bit arithmetic, with no drafter. The input is the eight-token prompt “List four things found in a garden.” and the first 23 known reference draws. This makes 31 input positions predicting 24 draws. Feed every position in one causal pass. Each arm starts at an empty recurrent and attention state. The baseline must reproduce all 24 reference decisions. Every arm must be free of GDN wrap and end at the expected position.

The intervention is one exact half-integer in the *binary32 scaled* input of a trunk projection. Only the integer choice changes. To exercise the unmodified matrix kernel the probe passes a representative from the neighboring quantizer cell, then checks every quantized integer and every row scale against the original projection input. It requires one unit of total absolute integer difference and bitwise equality of all scales. Earlier positions and layers are checked for zero drift. Choices at every later coordinate follow the ordinary quantizer, including any consequential rounding changes. This differs from changing the tie convention at every half-integer, as in the [slack experiment](epoch27-slack.json).

Select one early and one late tie before looking at the consequences. Traverse projection calls, input positions and coordinates in increasing lexicographic order. Take the first tie in the prompt, then independently take the last tie whose position directly predicts a token other than the final draw. Intervention choices do not depend on the observed logit effect. They are two deterministic tests, not a statistical sample.

## Reading the data

All indices are zero-based. Each layer record is `[layer, changed_words, max_abs, rms, changed_words_by_position]` for the reconstructed residual stream after the ordered mixer and FFN additions. Each draw record is `[draw, changed_words, max_abs, rms, baseline_winner, baseline_runner_up, alternate_winner, baseline_gap, alternate_gap]`. Both gaps refer to the *same two baseline token IDs*. The alternate gap can miss a third contender. The actual alternate winner is independently scanned over every logit. The terminal state comparison covers convolution, GDN and attention state and position, excluding the unused MTP block. The recording contains counts and norms rather than internal activation vectors.

## Reproduction

From the workspace root with the warm Linux dependencies, binary-compatible node and model libraries, and the pinned GGUF path, run in a private directory for outputs.

```sh
test "$(sha256sum "$GGUF" | cut -d' ' -f1)" = e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431
export SWARM_MEM_MAX=12G RAYON_NUM_THREADS=2
swarm-build taskset -c 8-9 rustc +1.99.1 --edition=2021 -O -C overflow-checks=yes \
  -L dependency="$deps" --extern dreggference_node="$node" --extern bonsai_model="$model" \
  scripts/epoch27/dynamics.rs -o "$private/dynamics"
swarm-build taskset -c 8-9 "$private/dynamics" "$GGUF" >"$private/result.json"
```
