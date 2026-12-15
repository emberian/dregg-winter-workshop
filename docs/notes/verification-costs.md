# Which workshop operations are already inexpensive?

*15 December 2026 · local Osaka Anvil, signed LiteSVM exercises, a saved devnet trace and host benchmarks*

**Most of the measured host operations cost cents.** The expensive part is often proving the private computation that entitles someone to request the effect. This distinction matters for a design that puts policy in Lair, consumes evidence through an Anchorcall and waits for a response through a Powercall. The price of applying an independently verified result is a different line item from proving that result.

The [calculator](../../dreggference/scripts/workshop_costs.py) has 122 scenarios. Its EVM inputs come from fresh [receipts](verification-costs.json) and the linked payment reports. The default scenario fixes ETH at $1,399.855, effective gas at 0.758122594 gwei, SOL at $56 and the fee budget at $30. This reprices measured work. No live quote, public transaction or deployment is involved. Gas and signed packets are the reproducible units. USD amounts change with the assumptions.

The [funded verification experiments](incremental-sharing.md) add ten cases.
The fastest individual transfer used 58,962,985 gas in four transactions.
The calculator separates the original equations from new randomized checks.
The [conditional market](dispute-market.md) requires an independent watcher and
is excluded from that comparison.

## How to read a price

- **Accepted** means a local execution applied the effect with the named proof. The original browser [payment](joined-row.md) and the [atomic two-wallet quote](settlement-rfq.md) paid real local balances. The latter cost 203,330,266 gas through settlement, including 295,807 for the final call. Public funding, exits and timing can still identify participants.
- **Registered** means a local registrar admitted a root using the [Lean receipt verifier](../../dreggference/lean/Dreggference/Evm/KeccakReceiptVerifier.lean). The bill includes that transaction where indicated. Producing a sound application proof or gaining independent agreement on the root remains a separate cost and trust obligation.
- **Proof check** prices the particular relation encoded by the fixture. A WHIR opening, a lattice fold and an application proof give different assurances. The driver checks the true return value and a changed public statement rather than treating transaction success as proof acceptance.
- **Experimental** includes the wider [rollback controls](settlement-wide.md). The bank equation failed on synthetic messages. No payment is issued. The aligned layout changes a public map in a cost model and has no active wire change.
- **Solana** costs assume one signature per listed packet at 5,000 lamports, with an optional fixed addition per packet. The calculation holds packet counts constant. Compute units indicate work and proximity to limits. Durable rent reserve, maximum refundable stage balance and fees are separate. Unknown capital requirements are omitted. The archived trace uses actual recorded fees repriced at the selected SOL price.
- **Host** rows report [projection experiments](public-inference-equations.md) and upgrade certificates in bytes and milliseconds. No dollar rate is assumed. These checks exclude end-to-end token correctness and service payment.

## One new saving on a shared receipt root

For independent synchronous Powercalls I tested a [transport helper](../../dreggference/scripts/CostBatch.sol.in). A payer supplies the book identifier once, then each 32-byte public context and 48-byte digest in tree order. The helper derives the scoped keys, reconstructs the tree, and supplies each ordinary inclusion proof to the unchanged [portal](../../dreggference/lean/Dreggference/Evm/DreggPortal.lean). Each port still requires its own one-use state write. The helper has no registrar key or escrow authority.

Each branch starts from the same registered root and unconsumed keys. The comparison includes the same registration on both sides. All events matched on the portal address, topics, order and data.

| Independent results | Separate calls, gas | Packed call, gas | Packed USD per result |
|---:|---:|---:|---:|
| 1 | 112,550 | 119,063 | $0.1264 |
| 2 | 176,846 | 153,143 | $0.0813 |
| 4 | 307,036 | 222,413 | $0.0590 |
| 8 | 570,336 | 363,210 | $0.0482 |
| 16 | 1,103,172 | 649,586 | $0.0431 |
| 32 | 2,180,896 | 1,232,329 | $0.0409 |
| 64 | 4,361,564 | 2,419,481 | $0.0401 |

At 64 the fee fell **44.5%**, from $4.63 to $2.57. Including registration, the batch used 5,188 calldata bytes over two calls versus 33,060 over 65. The one-time helper deployment cost 543,299 gas in the [recorded run](verification-costs.json#L533). A single group of 32 or 64 more than covers that deployment difference. With one record the direct route is cheaper.

The helper accepts powers of two through 64 for this experiment. The full ordered list must be available. With 32 entries one caller consumed the last port directly. A different sender then consumed the first 31 through the helper. The observed bitmap matched exactly, and the history cost 1,273,211 gas including registration. Reordered, truncated, changed and fully consumed packets failed. Only the explicit spent-port error can be skipped. **Never use partial application for the linked legs of a trade.** The [quote route](settlement-rfq-host.md) rolls both legs back together.

A useful next comparison is a genuine untrusted proof of many port authorizations against the same ordered public list. At the example price, 64 results with a $0.10 fee ceiling each allow about 6.03M gas total. The current host work would leave roughly 3.61M gas for certification if the remaining bill stayed fixed. A bare opening near that price would still have to establish the application relation.

## Funding and host operations

| Complete measured scope | Gas | USD | Qualification |
|---|---:|---:|---|
| Fresh ETH deposit and immediate root | 154,582 | $0.16 | One public deposit |
| Counterfactual address, sweep, root | 294,222 | $0.31 | Includes payer transfer, excludes principal and sweep reward |
| Token approval, deposit, root | 203,438 | $0.22 | Mock ERC20 |
| Yield deposit, root and redemption | 607,764 | $0.65 | Mock lending pool and registered exit, includes approval |
| Anchorcall, nullifier, commitment, signal and ETH | 185,443 | $0.20 | Registration included, assumes reserve and pinned roots |
| Asynchronous Powercall through fulfillment | 407,286 | $0.43 | Escrow, registration, response, payout and release |
| Asynchronous Powercall through timeout | 425,607 | $0.45 | Includes registered era rotation and permissionless refund |
| Fixed Spine tip and payout | 12,035,720 | $12.77 | Includes domain funding, PikkuFold fixture, outbox payout |

The [host driver](../../dreggference/scripts/cost_host.py) checks the recipient increase and reserve decrease, the solver's escrow return net of fees, early and repeated refunds, and replay of consumed effects. The asynchronous timeout depends on era advancement. The initial rotation costs 165,738 gas including registration. A later rotation in the timeout case costs less because existing storage is overwritten. Per-scenario totals follow the state visible in the driver. Deployment and initialization are listed separately in the raw log.

For one payer, grouping 64 ETH deposits and one root publication cost **1,289,061 gas versus 6,361,147** for 64 immediate publications. Both histories ended at the identical root with the same number of leaves. That is $0.0214 per bundled note, with one-time [helper](../../dreggference/evm/test/DepositBundle.sol) deployment excluded. It does not hide deposit amounts or allow unrelated payers to debit one another.

The [Spine fixture generator](../../dsig-v2/crates/dsig-lattice-pcs/examples/emit_pikkufold_keccak_kats.rs) uses an independently generated ternary witness and fixed lane hashes. The tested bridge finalized the supplied root, paid the specified 1.5 local ETH and cleared its liability. That does not prove [remote finality or execution of the claimed fills](fill-finality.md).

## What to optimize by proof family

1. **Payment proofs.** A 12,366-byte PikkuFold tip check took 11,666,989 gas. The 57,260-byte n16 hiding Johnson128 WHIR opening took 3,136,076. Reducing bytes alone would miss this inversion. Keep proving time, wire size, execution and final effect separate.
2. **Small application checks.** The one-AND, four-word Keccak slab cost 11,221,714 gas at Johnson106 and 12,760,943 at Johnson128. The Unique80 fixture failed the capped Osaka call. The scoped Forge measurement passed with a modeled 20,164,818-gas transaction including intrinsic, above the cap. A cheaper exchange rate cannot make that fit one transaction.
3. **Proof reuse.** The [signed zkLean measurements](solana-workloads.md) used 49 packets and 7,542,173 CU for eight statements together versus 256 packets and 48,425,208 CU at eight times the single price. The depth-two ordered payment pair used 121 versus 222 packets. That pair's joint prover learns both private traces. A sponsor who should never see spend keys cannot use it as a drop-in relay.
4. **Public decisions.** In the [CoReceipt policy control](solana-workloads.md#when-a-proof-is-unnecessary), checking a deliberately public choice directly used 100 packets for the lot versus 142 with a separate proof. Both retain a private spend proof. Exposing previously secret inputs would change the service.
5. **Repeated signatures.** [ML-DSA](solana-mldsa.md) key preparation cost 1,002,272 CU plus eventual closure. Verification falls from 1,256,116 to 351,244 CU per use. The second verification recovers preparation in compute. The two setup packets and closure still cost fees.
6. **Shared Keccak layout.** The Solana lane placed four initial words in slots 28–31 of each of four rows, plus word 16 in slot 27 of the first row. The [EVM implementation](../../dreggference/scripts/row_uniform.py) factors the four groups into bitwise equality maps. The 43-port GF192 pointer group fell from 252,979 to 185,091 gas, or 26.8%. The whole arithmetic-only receipt fell by 67,888 gas, about $0.07. Both 579-output tapes, two literal gather evaluations, all 5,031 distinct words and 130 hash vectors matched. Real pool proofs retain their existing layout.
7. **Size the public job before proving.** The proof lane measured the same HOL upgrade statement with automatic capacity and with a narrower, publicly pinned capacity per role. In a two-thread Everyday80 run, proving fell from 81.67 to 8.99 seconds. The complete certificate shrank from 753,280 to 608,288 bytes, with decode and verification falling from 21.26 to 18.13 ms. This is the [public class experiment](native-witness-folds.md) using [witness_budget.rs](../../panzk/crates/panzk-zkvm/examples/witness_budget.rs). Do not specialize on private execution data. The separate [zkLean gate exercise](live-agent-upgrade.md) uses a different statement and profile.

## Capital can dominate the fee

The [saved devnet CoReceipt fill](../../dreggference/web/public/coreceipt-cost.json) spans 372 packets, including 244 uploads and 124 verification steps. The proof account held 1,765,383,950 lamports and closed at settlement. The marker retained 721,000 lamports. At $56/SOL the equivalents are $98.86 temporary, $0.04038 retained and $0.10416 in fees. Devnet funds have no dollar price. This is a hypothetical conversion of the recorded quantities, without any new network activity.

The accepted Everyday80 [native SOL transfer](solana-rows.md) is a different workload. The latest 50-packet run used 34,468,526 CU, with $0.014 base fees, $0.08306 durable reserve and $31.99 temporarily funded at the same conversion. Through the recipient's exit, the two stages can be reused sequentially. Base fees total $0.028. The [calculator](../../scripts/solana-terminal-costs) supplies the live workspace's run counts and dated rent assumptions. [PayWord](solana-payword-rpc.md) prices collection and refund separately from one-time key registration. Amortizing one cumulative collection over delivered work is appropriate only when the worker can actually redeem it.

## Reproduce

Run from the workshop root. The price calculation consumes saved measurements and does not start a network client. Groups include cumulative rows and nested measurements, so summing the whole catalog would double count.

```sh
python3 -B dreggference/scripts/workshop_costs.py
python3 -B dreggference/scripts/workshop_costs.py --eth 1400 --gwei 1 --sol 56 --bid 100000 --budget 5 --json
python3 -B dreggference/scripts/test_workshop_costs.py
```

The local EVM replay uses Foundry, emitted Lean artifacts, warm test helper bytecode and a loopback Osaka Anvil. The calculator can read its output via `--snapshot`. Use the default family order for comparable addresses and gas. A different order can change calldata zero bytes. Use `--only checks`, `--only bridge`, `--only portal`, `--only ports` or `--only funding` for an isolated run.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
python3 -B dreggference/scripts/cost_host.py --json /tmp/workshop-costs.json
python3 -B dreggference/scripts/row_binary.py --factored --bits 192
(cd dreggference/evm && forge test --offline -j2 --use 0.8.30 --match-path test/EvmShieldedSlabBench.t.sol --match-test '^test_verify_smoke_u80' -vv)
```
