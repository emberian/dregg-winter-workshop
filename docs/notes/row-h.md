# Factoring the Quarter row functional

The [Rust diagnostic](../../dsig-v2/crates/dsig-binfield/src/row_h.rs)
computes the public weights for the last scalar check of the
[row verifier](../../dsig-v2/crates/dsig-binfield/src/row_lab.rs).
It compares all 512 entries, including the 56 columns omitted from the wire.
All 512 entries matched on the three real two-input Quarter payment
proofs (seeds 23–25). Each had 2,890 bank terms in 584 runs. The
calculation used **1,829 extension products instead of 35,145**, with
25,108 to 25,566 extra extension XORs for carry corrections. The release
verifier still folds the dense table.

## One binary map for every column

Write the equality table on the 14 word variables as a product of the
five high variables and nine low variables. Apply the actual address
permutation to both tables. The high index is the physical row with
its two low bits XORed into bits 3 and 4. The low index rotates the
physical column's low bit into bit 8. Call the resulting entries Rᵢ and Cⱼ.
With λ = eq(r) on the five row challenges, the folded weight is

    hⱼ = T(Cⱼ) + η Σᵢ λᵢ vᵢⱼ,
    T(u) = Σᵢ λᵢ φₐ(Rᵢ u).

Here v is the sparse word claim and φₐ sends XᵏYˡ to α^(64l+k).
Only binary linearity is available. Moving λ inside φ would generally
give the wrong answer. Instead compute T once on the 320 basis elements.

Let D = α⁶⁴ + α⁴ + α³ + α + 1. Multiplying a vector w by X shifts
each limb left and reduces each high bit by X⁴ + X³ + X + 1. Thus

    φₐ(Xw) = α φₐ(w) + D Σₗ bit₆₃(wₗ) α^(64l).

Seed each of five 64-entry blocks with T(Yˡ). For each next entry multiply
the previous result by α and XOR the precomputed λᵢ D α^(64l) for every
overflowing row limb. Advance the row words with the native mul_x shift.
The resulting table is directly usable by PhiLut. In the bank contribution,
reuse a product via mul_y only when the next term has exactly the previous
weight times Y and stays in the same physical row. No assumptions about
sort order, distinct indices, or slot boundaries are needed.

## Operation model

For nonzero coordinates let B count bank terms and G count runs under
that checked rule. Each equality table costs one extension product per
internal node. The diagnostic adjusts for zero coordinates as Rust does.

| GF(2³²⁰) products | Dense | Factored |
| --- | ---: | ---: |
| Equality tables | 16,383 | 511 + 31 + 31 |
| Fold or assemble map | 15,872 | 5 + 160 + 160 + 315 |
| Bank | B | 32 + G |
| Total | 32,255 + B | 1,245 + G |

Map applications fall from 16,384 to 160 + 512. The new map needs a
second lookup table, 10,080 mul_x shifts and 50,400 high-bit tests.
The bank loop also checks successive Y multiples. Counts omit common
α-power generation, lane and scalar checks, and transcript work.
The verifier can share λ with the opening codec. The table conservatively
charges its construction here. These are arithmetic counts, not gas or
CPU speedups. The prover and its rank checks still use dense weights.

## Reproduce

From the workspace root, use the test profile with debug assertions.
The first command exercises full bank slots, a repeated term, the last
allowed index and degenerate coordinates. The second compares both
assemblies inside the real verifier after its five sumcheck rounds.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dsig-binfield --features row-lab --lib -- row_h::factored_matches_dense --nocapture
DSIG_ROW_H_CHECK=1 DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-wire --features row-lab --lib -- evm_joinsplit::tests::quarter_row_lab --nocapture
```

## Contracting the projection directly

The Rust diagnostic now compares a second scalar calculation with the
dense dot product. The direct calculation takes the binary map basis,
column equality table, bank, row weights and projection. It never reads
a materialized column weight.

For bit k collect the XOR of all active Y[j] whose permuted column
coordinate C[j] has bit k set. Multiply those 320 sums by the corresponding
map basis images and add. This transposes a binary matrix. No extension
scalar moves through φ. The 56 skipped positions are zero in Y, while
the column equality factors still use all nine variables.

Scan bank terms in reverse. Within one physical row and a verified
successive tower-generator run, use reverse Horner on the addressed Y[j].
Multiply once by the first coefficient and accumulate in that row. Apply
λ once per occupied row and η once to the sum. The 578 five-limb slots
give 584 runs across eight occupied rows, including six splits at row
boundaries. Repeated indices are allowed.

The transfer therefore needs 320 + 584 + 8 + 1 products after building
the tables and basis, compared with 456 + 584 + 32. This saves 159 full
products in that schedule. Skipping empty rows and deferring η would also
improve the materialized baseline. Seed 25 incurred 72,919 selected XORs
in the direct transpose. This is an arithmetic comparison only. The
Osaka scalar runtime still consumes supplied weights. The two commands
above exercise both routes.
