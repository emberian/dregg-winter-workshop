# What $15 buys on Osaka

*15 December 2026 · Keccak-only follow-up to the [static arithmetic experiment](settlement-response.md)*

A single local transaction executed the combined GF128 cost experiment for **12.76M gas ($13.54)**. The second table took 12.78M ($13.56). The new row opening passed, and the payment equation failed on the synthetic transcript as expected. The meter simulated admission, observed the vault writes and rolled them back. **No payment settled at this price.** The last accepted [browser transfer](joined-row.md) remains 101,589,007 gas with a separate 101,649,933-gas recipient withdrawal.

My recommendation is to keep the Keccak-only route and the working Everyday80 demo. The price experiment fits, but GF128 misses even a candidate Everyday64 security screen. The next optimization needs to save arithmetic at a wider field size.

## Measured gas

The fixed quote from the [original report](../foundations/ethereum-settlement-critique.md) is $1,399.855/ETH and 0.758122594 gwei. A $15 transfer allows 14,134,119 gas. For comparison, this is below the 16,777,216 Osaka transaction limit. The target covers one transfer. It excludes setup, funding, priority changes, and the recipient's later exit.

| Local receipt | Calldata B | Gas | Remaining at $15 |
|---|---:|---:|---:|
| GF128 opening alone, seed 1215 | 41,328 | 7,037,575 | 7,096,544 |
| GF128 opening alone, seed 1216 | 41,968 | 7,063,718 | 7,070,401 |
| Combined cost control, seed 1215 | 52,336 | 12,760,231 | 1,373,888 |
| Combined cost control, seed 1216 | 52,816 | 12,775,806 | 1,358,313 |

The combined call deploys no code. It calls 15 already deployed Lean pages. Their one-time deployment used 62,930,657 gas across separate transactions. The 12,037-byte experimental verifier used another 2,645,688 deployment gas. The local meter and empty vault are test equipment. No price here includes a production deployment.

| Combined call, seed 1215 | Gas |
|---|---:|
| Prefix, public words and 15 arithmetic pages | 4,716,008 |
| Gather 578 coefficients and dot 571 sends | 785,608 |
| Read Y, check lane equation and derive scalar | 573,040 |
| Five sumcheck rounds and row weights | 43,210 |
| Terminal contraction and bank check | 3,227,015 |
| Grind check, position derivation and sort | 71,075 |
| Leaf hashes and 42 folds of 32 words | 875,955 |
| Shared authentication paths | 213,579 |
| Projection evaluation, quotient and weight identities | 1,146,532 |
| Ordinary intrinsic including calldata | 854,800 |
| Remaining overhead including meter, calls, rollback and vault | 253,409 |
| **Total** | **12,760,231** |

The calldata floor was 2,105,500 gas and did not bind. The first combined call carried a 352-byte statement, 1,280 bytes of delivery, 9,248 bytes of synthetic sends and product openings, and 41,456 bytes for the row opening. The latter includes a 32-byte commitment, two 16-byte evaluations, 64 lane values, five pairs, 7,296 bytes of Y, eight nonce bytes, 10,752 bytes of raw leaves, 6,792 bytes of quotient and weights, and 15,360 bytes of siblings. The delivery sample checks the memo digest only. There is no encryption or recovery protocol in the meter.

## What the new opening actually checks

The [Rust prover helper](../../dreggference/scripts/row_direct.rs) takes a fresh matrix of 32 × 456 base-field words. Each row is a degree-at-most-455 polynomial in an additive basis. It evaluates all 262,144 positions using a nine-level additive FFT per coset, then hashes addressed columns and addressed internal nodes with the Solana wire module's ordinary Keccak-256. The encoding uses GF32 points in the affine coset starting at 2¹⁸, two GF32 limbs per base word, four per extension element and single 32-byte hashes. This changes the field, column coordinates, layout, Fiat–Shamir framing and tree from the deployed test wire.

The [reference prover](../../dreggference/scripts/row_direct.py) computes two claims. P evaluates the binary table at a 20-coordinate point, with the nine column bits allowing implicit zero padding through column 511. V is a weighted sum over 578 pairs of base words. Each pair encodes one extension element. The first 72 columns are reserved in each row. There are 192 pairs per row. This is an experimental placement with random table data. Hiding and pad rank for a real witness remain open.

The [verifier](../../dreggference/scripts/RowDirect.sol.in) recomputes the challenges, checks the 64 lanes against P, and mixes their packed form with V. Five quadratic sumcheck rounds reduce the 32 rows to a projection Y. After binding Y, an 18-bit proof of work and 42 distinct query indices select raw columns. The verifier derives all positions, sorts them, folds each column with the row weights and checks a single ordered multiproof against the root. The prover skips nonces yielding duplicate positions. It cannot reduce the number of draws.

For every sampled position the Python reference independently evaluates Y in the additive basis and compares the result with the fold of the Rust FFT column. The EVM checks the monic quotient identity at a fresh point derived from the entire packet including the hint. It also checks the barycentric weight identity at that point. The remaining polynomial and weights are 414 extension coefficients plus 42 four-byte values. No quoted figure relies on taking a supplied fold, point, row weight or terminal scalar on faith.

### Contracting the terminal without materializing the full weight matrix

The verifier needs the dot product of Y with the folded binary-linear image of a table of equality weights. Write aᵣ and bⱼ for the row and column equality weights, λᵣ for the five-round fold, and φ(x) for the sum of powers of α selected by the 128 bits of x. For the four tower limbs with basis elements eₕ and polynomial bit Xᵏ, compute

    C[h,k] = Σⱼ bit[h,k](bⱼ) Yⱼ
    D[h,k] = Σᵣ λᵣ φ(aᵣ eₕ Xᵏ)
    answer = Σₕ,ₖ C[h,k] D[h,k].

This follows from binary linearity. The [terminal generator](../../dreggference/scripts/row_direct_terminal.py) processes groups of four source values with 16-entry XOR tables. To advance D, multiplication by X shifts the image by α except for the bit leaving each 32-bit limb. Its correction factor is α³² + α⁷ + α³ + α² + 1. The recurrence feeds overflow back at the positions determined by X³² = X⁷ + X³ + X² + 1. The Python prover independently constructs the complete 32 × 456 matrix and checks the final scalar by literal folding. The bank contribution uses the same Y and λ with a separate challenge η.

## Where payment acceptance stops

The [combined driver](../../dreggference/scripts/row_direct_bank.py) absorbs 578 synthetic field elements in a fixed sequence of 264 challenge rounds. It projects all 44 public words, runs the [Lean static pages](../../dreggference/lean/Dreggference/Evm/RowBinary.lean), gathers the actual computed coefficients and forms the residual R including the final send dot. The point comes from those challenges. The opening uses the resulting bank coefficients, and the transcript also binds R.

A valid payment would need **R = V**. The random table has an honestly opened V, while the synthetic messages do not prove the spend relation. The measured differences R + V were nonzero on both runs. The EVM and host agreed on each difference and on the terminal scalar.

| Seed | R + V, hexadecimal |
|---|---|
| 1215 | d8febdee1f8490543f3646805a36384c |
| 1216 | f0d4da735143e1b2d0531bdc63f2ceac |

The [local meter](../../dreggference/scripts/RowDirectMeter.sol.in) requires this nonzero diagnostic. It calls an isolated empty Lean vault with a simulated callback inside a reverting subcall, checks both burns and three appended commitments, calls commitRoot and forces a typed revert. The outer test checks the exact revert data. After each receipt the host checks both nullifiers, leaf count and root against the pre-call state. Only the measurement event survives. The successful outer transaction confers no payment authority.

For seed 1215 the combined control rejected 16 altered packets covering the root, P, V, lanes, sumcheck, Y, nonce, leaf, quotient, interpolation weight, sibling, public statement, message, delivery, truncation and extension. The standalone opening rejected the 13 relevant alterations. These checks validate the experimental framing and arithmetic on the tested packets. They are separate from settlement and a proof of security.

## What happens at 192 bits

The wider [arithmetic control](../../dreggference/scripts/row_binary.py) uses K[z]/(z³+z+1) over K = GF(2⁶⁴). Three cubic products over GF32 and a quadratic recombination fit in six packed bit planes. Both input tapes matched all 579 Python outputs under an independent schoolbook product. The largest Lean page was 24,152 bytes. The two arithmetic-only receipts cost 8,416,447 and 8,416,363 gas.

| Component inside static page calls | GF128 | GF192 |
|---|---:|---:|
| Word map | 1,814,812 | 3,359,157 |
| Keccak wiring | 1,654,134 | 3,085,510 |
| Pointer | 138,051 | 252,979 |
| Layout | 148,992 | 273,062 |
| Bank | 653,817 | 1,234,987 |
| **Total** | **4,409,806** | **8,205,695** |

Changing just this cost line in the first combined bill gives 16,556,120 gas ($17.57). This is a sensitivity calculation. There is no joined GF192 receipt. It keeps the narrower transcript, terminal, opening and calldata prices, so it gives a poor basis for forecasting a real GF192 payment. Even at these prices the shortfall is 2,422,001 gas. The repeated path-word and Keccak maps together cost 6,444,667 gas. They are the first place I would seek a structural saving.

### How far can the opening bound move?

I recalculated the conditional [QuarterRowBound](../../dsig-v2/lean/Dsig/ConcreteSecurity/QuarterRowBound.lean) arithmetic over exact rational numbers, replacing the field size and the degree of the packing term. The first row uses the existing threshold and multiplicity. A second choice trades some sampling margin for a much smaller exceptional set. Both use D = 455, n = 2¹⁸, 42 draws, and no grinding credit.

| Threshold | Multiplicity | List bound | GF192 interactive bits | GF192 at 2⁴⁰ quantum queries |
|---|---:|---:|---:|---:|
| 10,973 | 106 | 2,437 | 140.89 | 52.54 |
| 12,742 | 3 | 74 | 155.67 | 67.33 |

At the second threshold the same GF192 calculation yields 83.33 bits at 2³² queries. GF128 yields only 19.33 at 2³². These are figures from one sufficient bound under its hypotheses. The illustrative [QROM envelope](../../dsig-v2/crates/dsig-binfield/src/accounting.rs) uses 64 rounds and 256-bit digests for the opening. It cannot certify a whole transcript with hundreds of interactions. The change in threshold needs no wire changes. I would investigate this path for a separately specified 64-bit profile and keep Everyday80 as the demo default. The stronger recursive profile is unchanged.

## The next decision

A cheaper word map matters more than a smaller delivery packet. For the next design I would give the repeated path constraints explicit depth, lane, child and bit coordinates, just as the [43-port address layout](settlement-response.md) did for Keccak states. Demand a differential test against the actual word compiler at the target field width. A matching prover must enforce ownership, policy, membership, value balance, distinct nullifiers and routing, and produce R = V without extra advice. Require a joint hiding and soundness argument before assigning a security profile. Then repeat the existing independent browser withdrawal and charge the entire lifecycle. Until those checks close, this is a cost experiment.

## Reproduction

From the workshop root with warm Lean artifacts and Foundry installed locally, run

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
python3 -B dreggference/scripts/row_direct.py
python3 -B dreggference/scripts/row_direct.py --joined
python3 -B dreggference/scripts/row_binary.py --uniform --wide
python3 -B dreggference/scripts/row_direct.py --screen
```

The direct runs use seeds 1215 and 1216. The helper compiles a single Rust file including the existing Keccak host module. Transaction tests use a fresh loopback Osaka Anvil and temporary Forge directory. No shared Rust rebuild or public transaction is involved.
