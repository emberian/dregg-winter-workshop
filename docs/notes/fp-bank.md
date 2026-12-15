# Pulling bank coefficients back through hidden reductions

The fixed-point verifier replays each nonempty product seal and checks that its
challenge lands at the end of the cross terms. The bank draw λ follows the
last ClaimBatch round by exactly one permutation. That call absorbs the final
five-word opening value, and its descriptor must point to the same snapshot
used by the child opening statement.

[Lean framing checks](../../panzk/lean/PanZk/Zkvm/FpBank.lean)

## Which bank terms are independently derivable?

The entry WordAnd verifier makes two final checks and seals one product.
Slots 0 through 29 cover its ten cubic rounds. A, B and C occupy 30–32,
eleven quadratic rounds occupy 33–54, and slot 55 pads the segment value.
The product, auxiliary mask α and cross term occupy 56–58. For the seal
challenge e and opened value z, the two product query constants contribute

    λ²(e A + z) + λ³(z B + e P + X)

where A, B, P and X are the padded public sends. Their two linear queries
add λ²e, λ³z, λ³e, λ², λ³ at slots 30, 31, 56, 57, 58 respectively.
The outer and inner final checks at weights 1 and λ also touch some of these
slots. Compare only after combining all contributions.

The final batch query follows q preceding checks, so its output carries
weight λ^q. In reverse order a quadratic round at challenge r carries
scale s to its two fresh pads with coefficients s and sr(1+r). The next
scale is sr. At the first claim, the resulting scale also multiplies the
segment pad at slot 55. Division is unnecessary, including when r is zero.
The same walk works on the entry inner rounds. The outer cubic walk
uses Lagrange weights at 0, 1, 2 and 3 with the omitted second value
reconstructed from the preceding claim.

[Lean arithmetic fixture](../../panzk/lean/PanZk/Zkvm/FpBankProduct.lean) ·
[Rust differential](../../panzk/crates/panzk-zkvm/src/fp_bank.rs)

## Reproduction and limits

```sh
DWW_FP_BANK=1 DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --lib -- entry_product_matches_native_sparse_bank sequential_receipt_survives_prover_exit --nocapture --test-threads=1
```

The standalone fixture uses each of the two plain entry circuits and one
Identity batch. The emitted book checks all 81 coefficients and the total
residual. The Rust test changes each coefficient and additional inputs
and outputs independently, for 218 rejected cases across the two systems.

With DWW_FP_BANK=1 the test harness replays the entry of real children
and compares all five limb coefficients of each selected slot against
the native PCS word query. It subtracts the contributions of the other
coprocessors from the native residual before comparing the five checked
equations. The fixture takes the entry gate factor, wiring and constant
evaluations, terminal tiling weight, aggregate initial scalar, and batch
ordinal from Rust. It accepts 4 to 65,535 prior queries.

The full bank still requires deriving all other families' contributions
and the actual query order, authenticating the inputs and binding the
complete resulting query to the checked opening. The arithmetic fixture
runs separately from the recursive book and adds no new mask disclosures
to the recursive receipt. It establishes no joint hiding result.

On a five-process Qrom148 counter run the differential reached the following
shapes. Each row includes the 59 entry slots and the two fresh pads per
ClaimBatch round. The middle coprocessor slots remain unverified in this
fixture.

| Child | Batch rounds | Prior checks q | Checked slots | Total slots |
|---|---:|---:|---:|---:|
| Counter leaf | 20 | 49 | 99 | 563 |
| First predecessor | 25 | 552 | 109 | 7,964 |
| Second predecessor | 28 | 771 | 115 | 9,850 |
| Third and fourth predecessors | 29 | 771 | 117 | 9,893 |
| Sparse RAM leaf | 22 | 223 | 103 | 3,493 |
| Sparse RAM predecessor | 28 | 719 | 115 | 9,750 |
