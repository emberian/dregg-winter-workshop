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

## The regions batch: one outer and one inner check

A child's first run is its regions batch over k regions, the entry's rows
region zero. The [emitted ragged
book](../../panzk/lean/PanZk/Zkvm/FpRagged.lean) derives the following
global zero-check ordinals from k. Ordinals start at zero. W and N are the
rounds of the two shared sum-checks, w_m and n_m region m's own variables,
r and ρ the two points.

| Equation | Ordinal | What it states of region m |
|---|---:|---|
| Outer | 0 | α^m eq(τ,r) ∏_{j=w_m}^{W−1}(1+r_j) times A_m B_m + C_m |
| Inner, claim | 1 | γ^{3m} (A_m + γ B_m + γ² C_m plus constant term) |
| Inner, end | 1 | γ^{3m} ∏_{j=n_m}^{N−1}(1+ρ_j) times the segment value and its wiring at the first n_m coordinates of ρ |
| Seal opening m | 2+2m | e A_m + z_m plus auxiliary mask |
| Seal tie m | 3+2m | z_m B_m + e P_m + X_m |

The next family starts at 2+2k. The segment coefficient combines the
inner equation at λ with λ^q ∏ρ_batch γ_batch^m. The latter term
comes from ClaimBatch's reuse of the same segment pad.
The fixture compares the residual of the ragged checks alone. Adding the
batch's residual again here would double count it.

[The common arithmetic](../../panzk/lean/PanZk/Zkvm/FpRaggedCore.lean)
handles product deltas and cubic and quadratic pullbacks. Each reverse
round advances three independent cursors over native sends, field draws
and consecutive logical bank coefficients. No padded dense zero table is
needed for a short region. Both walks run once, over the longest region;
a shorter region enters by its suffix selector. The greatest region
dimensions must be the shared header's two round counts.

The [Rust differential](../../panzk/crates/panzk-zkvm/src/fp_ragged.rs)
runs under `DWW_FP_BANK=1` on each child the test build records. It compares the
selected slot limbs with the complete native PCS WordClaim, including
implicit zero coefficients, then executes the emitted verifier and
compares the aggregate scalar after removing all other coprocessors.
These are arithmetic checks on the real child tapes, outside the
registered recursive relation. A run over K regions has 3 W + 4 K + 2 N sends
and K products. The slot counts below were measured on the shapes of early
December, when the entry was a run of its own and every region had an inner
sum-check.

| Child | k | Ragged slots | Entry + batch + ragged | Total slots |
|---|---:|---:|---:|---:|
| Counter leaf | 1 | 62 | 161 | 563 |
| First predecessor | 10 | 426 | 535 | 7,964 |
| Second predecessor | 13 | 538 | 653 | 9,850 |
| Later predecessor | 13 | 541 | 658 | 9,893 |
| Sparse RAM leaf | 3 | 150 | 253 | 3,493 or 3,513 |
| Sparse RAM predecessor | 13 | 538 | 653 | 9,750 |

The caller supplies the registered systems, segment widths, public
wiring and constant matrix evaluations, global λ and γ_batch, final
batch challenges and ordinal q. The independent Rust reference uses
all three Boolean sides. Integrating this into a self-verifier requires
binding the matrix views and shape and joining the other families to
the same final bank and opening.

### Local duplex boundary

The ragged book replays the native duplex starting from the statement's
last state and the words it leaves pending. It absorbs run zero and k,
reads τ and α across the full 17-word rate, and squeezes again after
each of the W 15-word cubic messages. It consumes all region finals
before γ, then each ten-word quadratic message of the one inner
sum-check. The segment values, one a region, and
both product and cross blocks precede the seal challenge. A separate
copy of the native verifier aligns after all opened values to give the
closing state for this comparison.

Both 25-word state pins are supplied by the differential harness.
The local align is for the test only. The real transcript proceeds to
the next family with pending words, so composition must carry that
buffer or check the continuation against the same authenticated view.
The counter leaf test changes both endpoints, the pending prefix,
region count, draws, sends and coefficients independently.

Regenerate the arithmetic books (`scripts/emit-all panzk/fp-bank-product panzk/fp-ragged`
does the same).

```sh
cd panzk/lean
LEAN_NUM_THREADS=2 lake build panzk-fp-bank-product-emit panzk-fp-ragged-emit
.lake/build/bin/panzk-fp-bank-product-emit ../crates/panzk-zkvm/artifacts/sem_vm
.lake/build/bin/panzk-fp-ragged-emit ../crates/panzk-zkvm/artifacts/sem_vm/fp_ragged.sembook
```

[Four Lean identities](../../panzk/lean/PanZk/Zkvm/FpRaggedAlgebra.lean)
check the cubic send weights, quadratic pullback, product seal and reuse
of segment pads under standard axioms. In particular, the last cubic
message has fresh coefficients L₀+L₁, L₂ and L₃, whose sum is one.
The last quadratic message has fresh c₀ coefficient one. Each seal check
also contains a fresh coefficient one on α or the cross pad. These
queries therefore stay sparse even at interpolation nodes before folding.
This accounts for the claimed ordinals through the end of the ragged
family. Later families and the final batch exponent remain separate.
