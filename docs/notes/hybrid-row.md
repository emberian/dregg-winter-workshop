# A single uniform row plus 30 free data pads spans the opening in this fixture

Keep Quarter's 24 data rows and one uniform row U at their physical
addresses. Set the other seven rows and their weights to zero for the
lanes and five quadratic rounds. Five independent basis rows join only
in the [sixth affine fold](basis-blind.md). This gives 30 committed rows.

The [fixed-coin regression](../../dsig-v2/crates/dsig-binfield/src/row_rank.rs)
uses SplitMix64 seeds 23–25, each of the eight possible U positions,
and 56 sample indices 4507·i for i = 0,…,55. The bank uses synthetic
weights on the first 578 five-limb slots with the existing address
permutation. All 24 cases gave the same ranks over K = GF(2⁶⁴).

| Free data pad coordinates | Rank with U |
| ---: | ---: |
| 0 | 340 |
| 24 | 364 |
| 25 | 365 |
| 29 | 369 |
| 30 | 370 |
| 48 | 370 |
| 384 | 370 |

Each active row uses 56 leading pad pivots to preserve its samples.
U retains 456 − 56 = 400 free coefficients. Each data row retains
72 − 56 = 16 free pads. Take one per row in physical order before
starting the next pass. Thus 30 uses a second pad on just six rows.
All 384 data pads **without varying U** also reached 370.

## Why the target changes

Write D for the five-round fold and B for the packed basis rows over
E = GF(2³²⁰). At fixed s outside {0,1}, fixing Y = (1−s)D + sB requires
ΔB = (1−s)ΔD/s. This correction preserves all samples by K-linearity
of the encoder. The final scalar σ = ⟨h,D⟩ can now vary. The extra
message T = (⟨h,Y⟩ − (1−s)σ)/s follows from Y and the earlier messages
at fixed coins. For a fixed bank answer the test therefore asks for
all 320 transposed lane coordinates and 5 × 2 × 5 quadratic message
coordinates. The [previous target of 365](../foundations/row-argument.md)
used a projection that fixed σ directly.

For U alone, each round's change occupies a single row before folding.
Its constant coefficient change is zero or the incoming claim change,
according to row parity. The first sibling has no bank terms in this
layout. Its equality weights are a fixed E multiple of U's across
columns when U's row factor is nonzero. Thus U's lanes determine the
sibling lane changes and hence the first quadratic coefficient change
by linearity of ring switching. At most four more E elements remain,
giving 320 + 4 × 5 = 340. If U's row factor vanishes the lanes vanish
and the bound holds trivially.

This test concerns the opening alone. The earlier claim batch also
reads pads. Counting the remaining coordinates does not prove that
a joint shift exists. Neither the frequency of deficient coins nor
simulation before drawing s is measured here.

Run from the repository root with

```sh
DSIG_THREADS=2 cargo test -j2 --locked --offline -p dsig-binfield --features row-lab --lib -- row_rank::tests
```
