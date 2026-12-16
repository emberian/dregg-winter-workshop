# Wider base rows and narrower extension rows for salted WHIR

At log inverse rate 8, try a salted profile with five, three and three
pre-terminal folds and six final variables. It reads **328 fewer extension
symbols** and **432 more base symbols** than S03. The base tree uses one
GF64 element per column. An extension row uses three GF64 elements per
column, and the EVM fold multiplies each by a full GF192 weight. Shifting
the work toward the base tree saves an estimated **0.10–0.44M gas** per
opening at the same first domain reduction. This is a cost model of a
new profile, without an EVM receipt or a browser proof.

| Rate-8 profile | Folds including terminal | First reduction | Query counts | Tree depths | Base / extension symbols | Expected opening bytes |
|---|---|---:|---|---|---|---:|
| S03 | 4 / 4 / 4 / 5 | 2 | 27 / 22 / 17 | 21 / 19 / 18 | 432 / 624 | 61,235 |
| Wider base | 5 / 3 / 3 / 6 | 2 | 27 / 20 / 17 | 20 / 20 / 19 | 864 / 296 | 57,022 |
| Wider base, larger domains | 5 / 3 / 3 / 6 | 1 | 27 / 18 / 16 | 20 / 21 / 20 | 864 / 272 | 56,126 |

The [shape probe](../../dreggference/scripts/p3_opening_next.py) calls the
pinned Plonky3 constructor. It checks that the separately derived round
schedule agrees with its proof geometry. All three profiles use the same
104-bit composed target, one OOD sample per commitment and zero grinding.
The library reports 105.716, 105.736 and 105.350 composed bits respectively
under its Johnson-bound assumptions. The numbers price the upstream PCS
calculation. The application transcript, Merkle hash assumptions and
folded ring advice still have their own soundness obligations.

## Where the estimate comes from

The expected wire lengths include the actual per-query row widths, eight
salt words per row, the larger final polynomial and the pruned frontiers.
They exclude the 352-byte caller-supplied statement and outer payment
fields. A tree's strata are the powers of two in its query count. At any
level a subtree is either covered by a stratum, or the probability it is
missed equals the product of the miss probabilities for each independent
stratum group. Summing occupied subtrees gives an expected 971.6 versus
957.9 sibling hashes for S03 and the same-reduction proposal. Thus most
of the wire saving comes from extension rows. The model gives a 169k gas
drop in the all-nonzero calldata floor for those 4,213 bytes. The
[opening bill](p3-opening-bill.md) was execution-bound, where changing
those bytes instead saves about 67k in ordinary intrinsic charges.

The execution estimate fits the measured rate-5 to rate-8 fold and
terminal differences, then varies assumed unit costs. The total number
of column-weight construction multiplies stays at 45
(`15 + 15 + 15` versus `31 + 7 + 7`). The final polynomial has 64
coefficients instead of 32, adding 32 multilinear closing multiplies and
nearly doubling the work of each last STIR check. A rate-8 opening at
the same reduction models at roughly **5.8–6.1M gas**, using the measured
6.11M unsalted opening as an anchor and budgeting approximately 0.08M
for S03 salts and hash framing. The sensitivity grid varies base symbol
folds from 500 to 750 gas, paired selector steps from 1,500 to 2,300, a
32-coefficient STIR check from 7,500 to 13,000, the removed odd selector
factor from 1,200 to 1,800, and a closing product from 1,000 to 1,600. It
uses 400 gas per change in expected parent count and 16 per changed wire
byte. These ranges are assumptions calibrated to two existing receipts,
with no measured interval for the new shape.

Keep the first reduction at two for the first experiment. The codeword
domains stay at 2²⁵, 2²³ and 2²² symbols. The sum of raw salt allocations
over the three trees falls by 16 MiB as the leaf counts change. Reducing
the first domain by only one bit prices another 0.10M or so of gas savings
but doubles both extension domains, adding 288 MiB of raw extension
symbols across their encodings before salts, digests and scratch. Sample
browser peak memory before considering that variant.

## Make the new profile bind the changed geometry

Pin the fold schedule, tree depths and salt framing in the program and
challenger. Replay each draw under that profile, including the changed
quadratic-round boundaries. Bind each Keccak leaf to the complete row
and its eight salt words. Authenticate every tree under its own root at
the exact drawn indices, with duplicate draws still entering the
arithmetic. Derive each selector point from the same index passed to
the path check. Then evaluate the changed terminal polynomial and its
linear combinations. The initial ring tensor, its value check, and the
direct relationship of the folded ring weight to the 17 final WHIR
coins all still apply. The preserved ring dimensions keep the existing
ring-cost interval in the model. Proofs from different geometries need
distinct program identities.

The first two folds still eliminate eight variables, so the
[fixed-tape diagnostic](p3-native-hiding.md) can keep its 256-word
blocks. The two high-position query sets carry at most 47 constraints
instead of 49. Reserving four positions per first-fold group gives
`8 × (28 − 3) = 200` GF64 correction directions if all restricted
rank-three conditions pass. The current layout gives 144 such directions.
This calculation calls for a fresh rank check over complete packets
under the new transcript.

The discriminating implementation test is one new public browser
transfer and one independent withdrawal at the same reduction. Compare
the actual opening gas intervals against S03, including the extra
terminal work. Check the full Lean decision against the native one and
test substituted rows, salts and paths both within and across packets.

## Replay the schedule and price model

```sh
python3 -B dreggference/scripts/p3_opening_next.py \
  --deps /tmp/dww-p3.xaBHIh/target/release/deps
```
