# Can the combined q32 counter consume its own shape?

**Yes for a fixed candidate shape, conditional on the child prefix.**
The 14,785,885-byte book with factored bank arithmetic passed
the same profiler. It charges 33,169,142 words under the candidate
ceilings. The q32 slack is 17,003,530 words after 29,335 masks and
alignment. At q31 the deficit is 8,162,294 words. Step four consumed
29,294 masks and produced 29,335. Step five consumed and produced
29,335. The respective duplex counts were 13,851 and 13,872.
Both logs checked against the ceiling. The run still depends on the
prefix assumptions below.

## Native placement by registration

Each q32 layout has 50,319,360 usable words. Each mask costs five words.
Round the mask bank up to a multiple of 256 words before subtracting
it and the tiled data from capacity. These are two historical layouts.
See [guest routes](guest-routes.md) for the later positional-call results.

| Registration bytes | Tiled words | Masks charged | Extra alignment words | Slack words |
|---:|---:|---:|---:|---:|
| 14,785,885 | 33,169,142 | 29,335 | 13 | 17,003,530 |
| 14,714,405 | 42,242,210 | 29,351 | 189 | 7,930,206 |

## Earlier comparison

For the 14,714,405-byte registration in [the combined counter experiment](fp-pcs.md),
the q32 verifier can accept 32,768 predecessor slots alongside the 563-slot
q20 leaf. Its own Qrom148 proof would need 29,351 slots. Substituting that
count back into the guest gives the same native layout descriptor and mask
count. The ordinary prover still chooses lane classes dynamically.

| Combined counter | Step 4 | Step 5 | Candidate ceiling |
|---|---:|---:|---:|
| Duplex calls including matrix folds | 13,857 | 13,878 | 16,384 |
| Claim constants | 444 | 444 | 512 |
| Last predecessor climb | 1,069 | 1,021 | 1,185 |
| Arena words after execution | 736,496 | 734,028 | 918,276 |
| Input predecessor slots | 29,310 | 29,351 | 32,768 |
| Tiled data words | 42,242,210 | 42,001,570 | 42,242,210 |
| Output slots including ClaimBatch | 29,351 | 29,338 | 29,351 |

Step five consumed the actual fourth receipt. Its final climb used 1,024
lanes instead of 2,048. This saved 240,640 words and 13 masks. Both
receipts used q32. The fifth took 61.38 seconds to prove with two workers,
including 695,464 bytes of opening in a 1,883,416-byte receipt. A fresh
process reopened it in 990 ms. The change in mask count rules out treating
a repeated width as a repeated dynamic shape.

## What the checker bounds

The [combined profiler](../../panzk/crates/panzk-zkvm/examples/profile_recursive_shape/combined.rs)
reads the bound transcript and merged query plan headers and checks stage
heights and fold widths against native Qrom148 parameters. It activates
only the q20 and q32 routes, including all 52 reverse batch checks. For
height h and N queries the number of distinct parents is at most the sum
of min(N, 2^d) over d from 0 to h−1. Each parent costs one climb row.

| Route | Queries | Heights | Parent bounds | Rounded classes |
|---|---:|---|---|---|
| q20 | 190 | 12 | 1,015 | 1,024 |
| q32 | 186 | 23, 19, 16, 13 | 3,045, 2,301, 1,743, 1,185 | 4,096, 4,096, 2,048, 2,048 |

For m distinct leaves and p parents, the merged queue costs 8(m+p)
words and the siblings cost 6(p+1−m). Their sum increases in both
arguments. Every later fiber reuses at least one symbol. Charging for
the remaining symbols, stage lists, folds, field advice, equality tables,
coefficients, guards and alignment bounds the honest views by 435,746
words for q32 and 80,976 for q20.

The two counter matrix groups each fold two claims. Each guest duplex
row handles at most 16 absorbed words and one squeeze. The matrix replay
omits two final five-word values. At D duplex rows, budget 16D+10 words
and D six-word draws. Charge two descriptor words even for matrix rows
that use no descriptor. Including snapshots, headers, descriptors,
coprocessors and groups, the [Arena constructor](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs)
needs at most 911,892 words. The emitted allocation effects add at most
6,384 words including alignment. This charges even disabled branches,
except that [bankSlot](../../panzk/lean/PanZk/Zkvm/FpPcs.lean) allocates
its digest only once per route, on the last row. The 20-bit Arena
therefore fits without a suffix cut.

For the 14,714,405-byte registration, 29,287 coprocessor masks and
64 batch masks give the second [placement](#native-placement-by-registration). The next bank
has 3,417 spare rows. On this registration one extra lane class of
32,768 predecessor rows at 712 region words and 68 pointers per row
would add 25,559,040 words, exceeding the margin.

## Scope and reproduction

The unresolved implication is from a permitted predecessor shape to
its hidden verifier schedule. The proposed prefix budgets 16,384 duplex
rows, 64 sponge rows, 128 coprocessor rows and 512 constants. Step
four attained the candidate lane classes and step five measured the
prefix for that actual predecessor. The checker tests these ceilings
on supplied logs. It does not derive them for every smaller dynamic
shape, establish monotonicity of native mask costs, or install a fixed
envelope in the prover and verifier. A next check would derive the
absorb and squeeze schedule from each hidden coprocessor shape and
compose it with the two matrix folds. Hidden equations, bank derivation
and joint hiding remain separate obligations.

Use the [combined experiment instructions](fp-pcs.md) with `--steps 5`.
Set `D` to the emitted book directory and `RUN` to the reported directory
of step logs. The example can also price a new book without logs.

```sh
export DSIG_THREADS=2
cargo run --offline --locked -j2 -p panzk-zkvm --example profile_recursive_shape -- \
  --combined "$D" "$RUN/step4.log" "$RUN/step5.log"
```

Each optional log must describe one combined q32 append. The checker
recomputes its native tiled total, width and mask count. Changing the
fifth duplex count to 16,385 or increasing its reported coprocessor
slot count by one caused rejection. The logs are diagnostic input and
do not authenticate a receipt.
