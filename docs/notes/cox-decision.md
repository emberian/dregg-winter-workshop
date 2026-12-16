# Exact greedy decisions from one dense byte pass

For an authenticated ten-bit hidden row, **84 exact row dots sufficed for 72 greedy decisions over 17,879,040 logits** on the portable 27B coffee, garden and ice fixtures. Each decision still needs a full coarse matrix product. [Source](../../scripts/epoch27/refine_head.rs) · [Per-draw counts and timing](epoch27-refine.json)

The [Vulkan disagreements](epoch27-vulkan-varied.json) illustrate why matching a coarse winner alone is insufficient. At draw 20 of coffee the serial gap was +0.055 for one token pair and the batched gap −0.024 for that same pair on the same prefix. A score box admitting both outputs must admit both decisions. Any rule guaranteed to return the serial decision from that box needs more information. This experiment puts the uncertainty in a very specific location, an exactly bounded omission **after the final hidden state is fixed**.

## Deterministic certificate

Fix the ColMaxNorm7 head. Let x be the post-normalization, post-rotation absmax-quantized activation, signed in [−511,511]. Each output j has a signed integer weight vector wⱼ in [−127,127]⁵¹²⁰ after group scaling. Enforce the normal portable dequantization, multiplying an exact integer dot by the row scale then column scale in binary64 and rounding to binary32. Require nonnegative finite scales, finite results and the ordinary rounding mode. This map is monotone even when two values round to a tie.

Write x = d h + r coordinatewise by floor division, with d=4 for signed int8 h and 0 ≤ r < d. Compute pⱼ = h·wⱼ. One integer per output, Sⱼ = ∑ᵢ max(wⱼᵢ,0), suffices for the upper bound

    x·wⱼ ≤ d pⱼ + (d−1) Sⱼ.

The bound follows termwise, with negative weights contributing at most zero to the omitted term. Given only the residual box it is attained by taking the high end on positive coordinates and zero elsewhere. The uniform version substitutes 127×5120 for every Sⱼ. Both ignore possible tighter bounds from the input range.

1. Choose any provisional token c. In generation we take the coarse winner. In verification use the claimed token. Compute its exact score.
2. Apply the original score conversion to the integer upper bounds. Recompute every remaining candidate whose upper score exceeds c's exact score, or equals it with a lower ID.
3. Choose the best exact score with ties in favor of the lower ID. In verification, require it to equal c. Every excluded challenger already loses to c. Refining all candidates can only improve the incumbent.

The result has the original greedy semantics. A difficult query can force all outputs to be opened. This argument does not cover sampling or a digest of unseen logits. A deliberately exhaustive two-output control found 8,922 coarse mistakes in 50,625 examples. Skipping equal upper bounds caused 96 errors. Refinement made zero errors. The signed scalar identity was checked on all 1,023 inputs and 255 weights at d=4,16,64.

## Trust, arithmetic and communication

The experiment assumes the exact hidden row, its position, the prefix, scales, bounds and opened weights are independently trusted or authenticated. For each of five independent private uniform b over M31, precompute a=∑ⱼ bⱼwⱼ. Check ∑ⱼ bⱼpⱼ = h·a in that field before pruning. Each p is range checked at ±128×127×5120, so a wrong integer in range differs modulo 2³¹−1. For a fixed wrong vector independent of the private checks, conditioning on all but one challenge coordinate gives miss probability (2³¹−1)⁻⁵. Use a fresh private table or an argument for key reuse. Do not leak the table or give repeated accept/reject feedback. The benchmark keeps the two roles local and runs extra negative controls offline. It supplies no public proof, trunk authentication or privacy.

The signed 10-bit dot fits int32. VNNI uses unsigned activations plus an exact row-sum correction for the bias of 128 or 512. Even 1023×127×5120 fits int32. The private checks accumulate blocks of 32 products before reducing, below 2⁶³ even at the checked range limit. In a split protocol each eight-bit input takes 5,120 bytes and coarse responses take **993,280 bytes per draw** as i32. These reveal information about logits and hidden states. Adaptive weight fetches reveal likely tokens. The five private vectors and their images occupy 5,068,800 bytes at four bytes per field element, twice that in this probe. S takes 993,280 bytes. The implementation materializes both sums and absolute sums, plus scales and other diagnostic metadata. Timings assume all are local.

## Results

The [portable reference](epoch27-teacher-exact.json) recorded three 24-draw sequences. We ran the complete 64-layer portable trunk on each prompt plus 23 serial IDs. Within each trajectory the head used the last prompt position and every subsequent prefix. All 72 true winners matched. The independent full VNNI control matched every reference logit bit. The probe checked every bound against all 17,879,040 reference logits. For each draw, changing the last coarse score by one failed the private check. Claiming the exact runner-up forced the true winner into the refinement set and lost on exact comparison.

| Coarse input | Exact row dots including winners | Maximum per draw |
|---|---:|---:|
| 8 bits with S | 84 | 3 |
| 8 bits with uniform bound | 133 | 10 |
| 6 bits with S | 193 | 19 |
| 4 bits with S | 1,607,121 | 216,191 |
| 8 bits randomized | 77 | 2 |
| 6 bits randomized | 88 | 3 |
| 4 bits randomized | 264 | 50 |

Counts use the true winner threshold. The timed deterministic eight-bit path independently chose its provisional winners, used 84 dots, and returned the same tokens. Three alternating warm pairs on four Ryzen cores measured 957.152 ms for the full two-byte VNNI head and 788.270 ms for the one-byte head including five private checks, a 17.6% reduction. The latter's component medians were 570.923 ms for dense products, 147.687 ms for checks, 47.939 ms for candidate selection including the first exact dot, and 0.043 ms for the extra dots. Total also includes transposes, allocations and operand preparation. Nine tiles of eight known rows give an offline comparison. Both paths expand the head to 1.27 GB int8. Setup took 0.653 s to unpack and compute bounds plus 4.214 s for private projections. The timings exclude setup, trunk, network and generating the reference. They do not predict single-token latency or a full-model speedup.

## Optional probabilistic pruning

For m = 2^(bits−1)−1, draw fresh independent Rᵢ uniformly in [0,510] after fixing x and W. Use hᵢ=floor((m xᵢ+Rᵢ)/511). Each residual m xᵢ−511 hᵢ has mean zero and support length at most 511. [Hoeffding's inequality](https://www.stat.yale.edu/~pollard/Books/Pttm/Subgaussian23oct23.pdf#page=6) gives an upper bound floor((511 pⱼ + ceil(511 √(56 ∑ᵢ wⱼᵢ²)))/m) except with probability at most 2 exp(−112) per output. Zero columns are exact. A union bound over 72×248,320 outputs gives less than 2⁻¹³⁶, conditional on fixed inputs before each independent randomization, in addition to authentication error. Integer square roots avoid downward rounding. The verifier must control the randomness. Allowing the provider to choose the rounding errors invalidates this guarantee. Counts vary with fresh draws. This never grants a choice among near-tied tokens.

## Reproduction

Use the same pinned checkpoint, node rlib, compiler and host controls as the teacher experiment. The capture contains trusted local operands and logits. Keep it in a private directory. The benchmark requires AVX512 VNNI.

```sh
s="$PWD/scripts/epoch27"
rustc +1.99.1 --edition=2021 -O -C target-cpu=native -L dependency="$deps" \
  --extern dreggference_node="$node" "$s/refine_head.rs" -o "$private/refine_head"
cd "$private"
umask 077
export SWARM_MEM_MAX=14G RAYON_NUM_THREADS=4
read -ra args <<<"$(python3 -B "$s/decision_contract.py" --args)"
swarm-build taskset -c 10-13 ./refine_head "$model" collect "${args[@]}" >capture
swarm-build taskset -c 10-13 ./refine_head "$model" probe <capture >counts
swarm-build taskset -c 10-13 ./refine_head "$model" bench <capture >bench 2>setup
python3 -B "$s/decision_contract.py" --results . >result.json
```
