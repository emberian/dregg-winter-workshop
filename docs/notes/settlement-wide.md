# Can a wider Keccak verifier fit a $30 payment?

*15 December 2026 · Local Osaka Anvil · seed 1215*

**The GF192 cost experiment fit in two calls at $22.65. The GF256 experiment took three calls and $47.11. Neither authorized a payment.** Both checked an actual opening of a fresh matrix. The synthetic upstream messages failed the payment equation and the meter rolled back all vault effects.

For accepted transactions, see the [two-wallet trade](settlement-rfq.md). Its 100 wei and 250 test tokens actually changed hands. The wallets independently withdrew both payouts and both change notes. The final exchange took 295,807 gas, 0.145% of the 203,330,266 gas spent through the trade. That difference is why the verifier still deserves most of the optimization effort.

## Three field widths, one workload

These prices use the earlier $1,399.855 per ETH and 0.758122594 gwei scenario. The $30 limit corresponds to 28,268,239 gas in aggregate. Each call also has to fit Osaka's 16,777,216 limit. One-time deployments, funding and later recipient withdrawals are outside this price. Every transaction in the successful measurement path contributes its full receipt gas including calldata. Failed alternatives are separate tests.

| Arithmetic | Transactions | Total calldata | Receipt gas | Total gas | Cost |
|---|---:|---:|---|---:|---:|
| GF128 | 1 | 52,336 B | 12,761,443 | 12,761,443 | $13.54 |
| GF192 | 2 | 84,008 B | 10,068,134 + 11,270,527 | 21,338,661 | $22.65 |
| GF256 | 3 | 143,024 B | 16,094,172 + 16,040,014 + 12,260,018 | 44,394,204 | $47.11 |

These are measured totals from the width-parametric emitter. The earlier [GF128 report](settlement-direct.md) used a slightly different emitter. Its 16,556,120-gas sensitivity calculation changed only the price of the static bank. Actually widening the sends, opening, scalar and tree folds, and carrying a continuation between calls, costs substantially more.

Each run uses the same 32 × 456 base-word matrix with root
`cf2f99925de6bbb73cfaf2b028eddeb6e2d38fb1291f04429f320346133c1663`.
The width and domain tag change the challenges, mask placement, projection, positions and proof. The 42 draws, 18-bit grind, 256-bit Keccak tree, 1,280-byte memo delivery sample and 43-port arithmetic graph remain fixed. The 352-byte public statement is for the local vault. It carries no public outflow.

The base field K has 64 bits. The [Lean compiler](../../dreggference/lean/Dreggference/Evm/RowBinary.lean) stores 4, 6 or 8 GF32 bit planes in each EVM word. The cubic extension uses z³ = z + 1 over K. The quartic extension over K first forms GF128 with v² = v + C t, then w² = w + C t v, where t² = t + C and C = x²⁵ over GF32. The host checks the trace-one conditions. The 256-bit kernel reuses the 128-bit kernel three times. All three use the same static register allocator. Compiler refinement concerns emitted EVM execution. It does not certify payment validity or the security of the new fields.

## What each transaction checks

The [driver](../../dreggference/scripts/row_wide.py) generates the table, commitment, Fiat–Shamir tape, two claimed values, five sumchecks and opening. The [stage contract](../../dreggference/scripts/RowWide.sol.in) hashes every emitted continuation. A subsequent sender must reproduce the precise public state of the right stage. A failed attempt leaves it available for another sender. A completed stage cannot be reused. The continuation alone is insufficient for recovery. The relay also needs the remaining proof packet.

**GF192.** The first call carries 15,560 bytes. It recomputes the public projections, runs 15 deployed pages, gathers all 578 weights, and computes the residual including the 571-send dot. It emits 19,616 bytes containing the statement, root, first claim, bound transcript, residual, evaluation point and bank weights. The second call carries 68,448 bytes including that continuation. It performs the complete lane, sumcheck, terminal, tree and quotient work, then exercises the local effect meter.

**GF256.** The same two-call partition exhausted gas on the first transaction. Moving only the dot left the middle call too expensive. The working cut uses 20,192, 54,976 and 67,856 calldata bytes. Call one computes the public maps and commits to the send vector. Call two checks that vector, computes the dot, absorbs the claims and performs the first four of eight terminal limb contractions. It commits to the exact packet prefix through Y, records the partial terminal equality, and carries the row factors and transposed column sums. Call three checks the prefix, completes the other four contractions and checks the opening. The largest call has only 683,044 gas of protocol headroom.

| Opening component | GF128 | GF192 | GF256 |
|---|---:|---:|---:|
| Y | 7,296 B | 10,944 B | 14,592 B |
| Authenticated leaf payloads | 10,752 B | 10,752 B | 10,752 B |
| Siblings | 15,360 B | 15,168 B | 15,776 B |
| Quotient and interpolation weights | 6,792 B | 10,104 B | 13,416 B |

The host independently evaluates the row projection at every sampled point. Stage outputs are checked against the host, including the terminal scalar and the difference between the public residual R and the actual bank evaluation V. The verifier derives the weights and checks the opening. **R must equal V for a real spend.** The [meter](../../dreggference/scripts/RowDirectMeter.sol.in) deliberately requires a nonzero difference. Its callback is available only in a reverting subcall. The host checks that both nullifiers, leaf count and vault root are unchanged. No payment receipt is issued.

## Recovery and negative controls

* Both wider runs rejected the closing packet before the corresponding stage, a duplicate first stage, 15 changed final packets, and a replay after completion. In GF256 a changed send vector and reuse of the intermediate stage also failed.
* A submitted transaction with a changed sibling path reverted. A different Anvil account then finished using the public continuation and the original valid opening. The measurement used two local relay accounts. The failed transaction is excluded from the successful path.
* The single-call GF128 comparison rejected 16 altered packets. Its standalone opening took 7,040,365 gas for 41,328 bytes and rejected 13 alterations.

## Decision

The $30 budget leaves 6,929,578 gas in GF192. This is a useful engineering allowance for a possible lower target. The [conditional opening screen](settlement-direct.md#how-far-can-the-opening-bound-move) still gives only 67.33 bits at 2⁴⁰ quantum queries with the alternative threshold. It does not establish an Everyday64 profile. GF256 has a better opening screen but would need to save at least 16,125,965 gas at this quote. The current demonstration therefore retains Everyday80 and the explicit stronger controls.

Prioritize the repeated word constraints and Keccak wiring. A matching word compiler, browser prover, joint hiding argument, complete security analysis, recursive and Solana readers, and the actual R = V check remain prerequisites for a new payment path. The price experiment uses no signer secrets, meaningful private witness, real KEM delivery or recipient recovery. It does not price a two-party trade.

## Reproduce

Run from the workshop root with warm Lean artifacts, Rust and local Foundry.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
python3 -B dreggference/scripts/row_direct.py --seeds 1215
python3 -B dreggference/scripts/row_direct.py --joined --seeds 1215
python3 -B dreggference/scripts/row_wide.py --bits 192 --seeds 1215
python3 -B dreggference/scripts/row_wide.py --bits 256 --seeds 1215
python3 -B dreggference/scripts/row_direct.py --screen
```
