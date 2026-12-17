# Private column scales in the portable 27B trunk

[Arithmetic check](../../../scripts/epoch27/scale_absorption.rs) · [Scale cache](first-use.md) · [Head construction](../band-head.md) · [Epoch driver](../epoch27.md)

For this public checkpoint, **one private bit per column suffices to choose the denominator** of an exact integer operator. The coefficient stays private too. Use a fixed column order and bind the choice and the coefficient to the registered model. A single denominator across the whole trunk would overflow a centered [dsig field](../../../dsig-v2/crates/dsig-field/src/lib.rs) element on real inputs.

This answers a representation question. The experiment is a clear local computation. A private proof would have to hide the coefficients, the selector, the integer dot, rounding intermediates and any revealing openings. A plaintext client receiving each projection still sees model-dependent outputs. Omitting the scale file from a transcript alone gives no guarantee of weight privacy.

## Three exact representations

For each column let `W` denote [the existing ColMaxNorm7 integers](../../../scripts/epoch27/weights.rs), with signed trits already multiplied by the rounded group factors. Let `a` be the FP32 result of dividing the restored FP16 maximum by 127. For a ten-bit input, `d = x·W` and `|xᵢ| ≤ 511`. Write `a = u·2^f`. The integer operator `W′ = uW` gives `v = x·W′ = du`. It can be checked in factored form without expanding a wider matrix.

The checker replays all 3,899,392 pinned scales, compares them against the expanded GGUF and sums the absolute integer weights in each column. In the table, b is the smallest common denominator exponent per shape and D is the largest per-column bound `511‖W‖₁`. The last column counts scales whose own reduced denominator exceeds 2³⁹.

| Input × output | Matrices | b | D | Above 39 |
|---|---:|---:|---:|---:|
| 5,120 × 14,336 | 16 | 39 | 211,702,190 | 0 |
| 5,120 × 16,384 | 48 | 47 | 211,929,585 | 47 |
| 5,120 × 34,816 | 64 | 38 | 213,214,750 | 0 |
| 6,144 × 5,120 | 64 | 38 | 252,352,240 | 0 |
| 17,408 × 5,120 | 64 | 38 | 697,866,057 | 0 |

**One bit.** Choose `f = −39` when `a·2^39` is integral and `−47` otherwise. Only five matrices need both values. Keep the choice private at every position of the affected shape. Publishing an exception list or selectively sending a second word would reveal indices. Across this checkpoint `0 < u < 2^31`. The check verifies `2u·k·511·127 < p` column by column for actual input width k and `p = 2^61 − 2^54 + 1`. Thus a single signed field element suffices for v. The largest actual column bound is 420,203,219,585,269,120. Four geometries can instead fix their own b from the table without a selector.

**Four bits.** Prefer this for smaller products. Normalize the FP32 significand to 24 bits. The exponents span −48 through −32. The sole −48 entry has an even significand. Halve it and increment its exponent, leaving `0 < u < 2^24` and `f+47` in four bits. The largest column bound on |du| is 11,468,732,889,175,611. Both schemes require an authenticated private scale or an authenticated derivation from the checkpoint. The bit counts describe arithmetic witnesses, independent of commitment and proof size.

**One global denominator.** Exactly two reduced denominators require 2⁴⁷. Writing `A = a·2^47` gives a largest coefficient of 492,940,492,800. The bound `511 A ‖W‖₁` reaches 107,572,024,213,828,894,720. It exceeds the centered limit 1,143,914,305,352,105,984 on 3,899,263 columns. Even choosing the minimum b separately per matrix leaves 50,308 columns outside that limit. A fixed two-word alternative splits `A = 512H + L`, with `0 ≤ L < 512`. The maxima of the bounds on |dH| and |dL| are 210,101,609,792,634,560 and 91,463,930,880. Recombine as a wide integer. A single field congruence on the recombination would lose the high bits again.

## The intermediate rounding still matters

[The portable order](../../../scripts/epoch27/io.rs) is `RN32(RN64(RN64(d·s)·a))`. Write the finite nonnegative FP32 activation scale as `s = m·2^e` with integer `m < 2^24`. All measured column bounds have `|d| < 2^30`, but 327,460 down columns exceed 2²⁹ in their bounds. Thus `z = d m` satisfies `|z| < 2^54` and the first binary64 multiply can require rounding. Compute

    r = 0                            if |z| ≤ 2^53 or z is even
        −1                           otherwise if z ≡ 1 (mod 4)
        +1                           otherwise
    y = RN32(RN64(v m + r u) · 2^(e+f))

This is round-to-nearest ties-to-even for both signs since binary64 spacing in the upper interval is two. Scaling by these powers of two is exact in binary64. The second integer product fits signed i128. A field proof needs limbs or equivalent bounded arithmetic there. Retain d and u privately for the correction, or prove a range where it vanishes. An opening of v alone does not certify the correction. The checker exercises both tie directions and signs synthetically.

## Whole-model check and transport boundary

The fixed France workload traversed 1,280 projections on nine positions, including the recurrent flush. All three representations reproduced all 35,094,528 output bit patterns from the original local formula on the same integer dots. The largest |d| was 81,757,823, so no first-round correction fired on this trajectory. With b = 47, **239 actual values** fell outside the centered field interval and the largest magnitude was 9,293,796,533,747,712,000, beyond signed i64. The selected IDs were `[11751, 13, 248046, 198, 248045]`, with the [stock digest](../epoch27.md) `71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691`. This compares the rescaling locally and the final digest against the existing reference. It does not independently recompute every driver dot.

[Epoch queries](../../../scripts/epoch27/epoch.rs) accept signed i16 inputs and use [Everyday80](../../../hfhss/crates/dark-pouw/src/stream_reinspire.rs) with q = 288,230,373,735,792,641. All 256 original matrices derived Δ = 2²⁶ and a maximum absolute message of 2,147,483,628. Even the 24-bit version exceeds that window in **every** column’s worst-case bound. The encrypted response is a residue with a message spacing and a noise budget. The p61 signed bound above cannot replace those checks. Scaling W also changes the supported i8 coefficients, column norms, compilation, masks and decryption failure analysis. Preserving that transport calls for the original dot followed by a separate private rescaling step. No encrypted rescaling or hidden proof was run.

## Reproduce

Use the authenticated public GGUF and driver index from [first use](first-use.md), the same epoch driver and release libraries, and an AVX-512BW host. Copy `scale_absorption.rs`, `first_use.rs`, `weights.rs`, `tiled.rs`, `kernel.rs`, `scan_fast.rs` and `io.rs` into a fresh directory. Run inside `SWARM_MEM_MAX=10G RAYON_NUM_THREADS=4 swarm-build taskset -c 0-4 bash`. The hash suffix below is specific to that build.

```sh
lib="$E/target/release"
rustc +1.99.1 --edition=2021 -C opt-level=3 -C target-cpu=native -C overflow-checks=yes \
  -L dependency="$lib/deps" --extern dark_pouw="$lib/libdark_pouw.rlib" \
  --extern bonsai_model="$lib/libbonsai_model.rlib" \
  --extern sha2="$lib/deps/libsha2-0e810b469b3a029d.rlib" scale_absorption.rs
"$E/driver" "$model" france 5 ./scale_absorption "$E/index" "$cache"
```
