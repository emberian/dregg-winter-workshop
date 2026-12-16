# Catena arithmetic for a two-sided Bonsai decision certificate

A single coarse score per vocabulary row suffices to form **both** endpoints of a score interval. If one lower endpoint outranks every other upper endpoint, the exact greedy token is already determined. Otherwise only overlapping contenders need exact scores. This changes what must be evaluated, while preserving the ten-bit decision rule.

## Where the code fits

The local Hellas trees expose complementary interfaces. [Catgrad's Qwen3.5 definition](https://github.com/hellas-ai/catgrad/blob/7629a506680fdd9380706bd31b43017d1bf153fc/catgrad-llm-models/src/models/qwen3_5.rs#L404-L415) chooses explicit per-layer attention types or every fourth layer by default. [Catena Models](https://github.com/hellas-ai/catena-models/tree/6ba010accb0192aaaf531c146bf6ed8295ee6d9c) has its own Qwen3.5 Hex programs and hybrid state schedule. At this revision both use open hypergraphs, but Catena Models directly depends on [Catena](https://github.com/hellas-ai/catena-lang/tree/dfad87438018925b9b5e591f3cc8b59806e88719) and has no Catgrad dependency. The [GGUF loader](https://github.com/hellas-ai/catena-models/blob/6ba010accb0192aaaf531c146bf6ed8295ee6d9c/src/checkpoint.rs#L48) only handles F32, BF16 and F16. Selecting Qwen3.5 does not make it load Bonsai PTQ1_0 weights.

[The new Hex primitive](../../scripts/epoch27/bonsai_catena/projection.hex) uses the same scalar adapters in Catena Models' `memory.hex`. [The Rust harness](../../scripts/epoch27/bonsai_catena/emit.rs) runs Catena's actual elaboration, checking and default code generation for both CUDA and HIP. It checks that both scalar entry points have identical bodies across dialects. [The CPU control](../../scripts/epoch27/bonsai_catena/bounds.cpp) compiles those bodies with the host C++ compiler using ordinary assertions and no GPU runtime. It supplies packed-byte traversal, FP16 scale import, ColMaxNorm7 group scales, FP32 logit conversion and tie handling. No GPU kernel was timed or executed. This is one exact operator and its readout rule. A full Catena backend still needs loading, state, nonlinear arithmetic and scheduling.

## One accumulator for both endpoints

For x in [−511,511], write x=4h+r with h=floor(x/4) and 0≤r≤3. The runtime uses the upper eight bits of x+512 to obtain h+128. A packed trit t in {−1,0,1} times a group scale from 0 to 127 yields signed weight w. Compute

    L = 4 Σ h w + 3 Σ min(w,0)
    U = 4 Σ h w + 3 Σ max(w,0)
    L ≤ Σ x w ≤ U.

The proof is termwise, with the largest contribution from an omitted digit depending on the sign of its weight. Each signed term in either endpoint lies between −B and B for B=512×127. Add B to each term. Accumulate L in the low and U in the high half of one unsigned 64-bit word. At the largest Bonsai inner dimension, 17,408, even 2×B×17,408 = 2,263,875,584 fits a 32-bit **unsigned** lane. The low half cannot carry into the high half. Remove K×B at the end. The same bias works for the exact dot. The native score conversion multiplies by positive or zero row and column scales in binary64 before converting to binary32. This order is monotone for the finite scales in the fixture. Lower token index wins equal final scores.

Choose c maximizing the pair (scaled L, −index). Keep c and every other j whose (scaled Uⱼ, −j) exceeds (scaled L꜀, −c). Anyone excluded loses even to the lower bound of c. A singleton needs no further score. Otherwise evaluate the exact dots for the survivors and choose the best. The greedy token is certified for the stated arithmetic. This says nothing about sampling a non-greedy distribution or about returning the exact score itself.

## Results

The [72-row capture](epoch27-teacher-exact.json) comes from three complete 24-draw portable 27B trajectories. The CPU control reads the pinned checkpoint's entire 248,320×5,120 PTQ1_0 head. It independently computes the full exact head as an oracle and the interval rule per draw. Selection reads only bounds, candidate weights and the captured quantized input. The oracle is used to test every result. The control includes oracle work and is not a speed benchmark.

| Check | Observed |
|---|---:|
| Bit-identical exact logits | 17,879,040 / 17,879,040 |
| Exact logits inside the generated intervals | 17,879,040 / 17,879,040 |
| Correct greedy IDs | 72 / 72 |
| Singleton winners needing no refinement | 54 / 72 |
| Total survivors, including singletons | 96 |
| Maximum survivors on a draw | 3 |
| Exact row dots needed on the 18 ambiguous draws | **42** |

The [one-sided baseline](cox-decision.md) used 84 exact dots on the same draws. Both methods still scan the dense coarse head. These numbers compare refinement counts. They do not predict half the latency. The local smoke test covers 392,832 signed activation, trit and scale combinations, all 1,280 byte and digit-plane pairs, all feasible four- and five-trit encodings, one synthetic accumulation at each of 257 scheduled inner widths and 50,625 two-output decisions. Ignoring the lower-ID tie produced 216 errors in that last control. Keeping it produced zero.

**Authentication boundary.** The scalar intervals alone permit fabricated answers. On a split execution, bind the hidden input and scale, the coarse vector, model weights, metadata, and opened contender rows independently. One efficient option is to verify the signed coarse projection Σhw once using the private probes from the [existing experiment](cox-decision.md). Precompute signed positive and negative sums at model enrollment, then derive both endpoints locally. This would need 1,986,560 bytes of bound metadata at four bytes per sum and 993,280 bytes of coarse replies per draw, plus any exact openings, instead of transmitting a packed u64 for every row. The new test does not implement remote authentication. Even the indices of requested openings can reveal likely output tokens.

## Reproduce

Run `scripts/epoch27/bonsai_catena/run` with the two pinned checkouts under `HELLAS_ROOT` (defaults to `~/hellas`). It generates code and runs the self-contained controls. For the full test, pass the pinned GGUF and a private capture produced by [refine_head.rs collect](cox-decision.md#reproduction). The digest check is required because the C++ control uses the tensor directory offset 11,121,920 of `output.weight` at this particular release. Use little-endian Linux or macOS with C++17, a compiler supporting `_Float16`, and Rust 2024.

On a separate build host the same test runs as follows. Use a fresh private directory, place the generated include there, and keep the capture on its original host.

```sh
scripts/epoch27/bonsai_catena/run --emit "$work/generated.inc"
# On the machine with the model, using the matching generated include
test "$(sha256sum "$model" | cut -d' ' -f1)" = e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431
export SWARM_MEM_MAX=5G
swarm-build taskset -c 14-15 c++ -std=c++17 -O3 -march=native -ffp-contract=off \
    -I"$work" scripts/epoch27/bonsai_catena/bounds.cpp -o "$work/bounds"
swarm-build taskset -c 14-15 "$work/bounds" "$model" "$capture"
```
