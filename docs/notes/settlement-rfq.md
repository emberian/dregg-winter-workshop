# Two independent wallets, one atomic quote on Osaka

On 15 December 2026 two browser wallets exchanged 100 wei for 250 units of a test ERC20 called Q. The local Lean vault accepted both complete Everyday80 JSP2 legs and published one root in the same final transaction. Each wallet reopened after the original contexts closed. Alice withdrew 250 Q and Bob withdrew 100 wei. Two more fresh contexts withdrew their change of 25 wei and 50 Q. Both vault asset balances finished at zero.

The trade took **203,330,266 gas in 19 transactions**. Only the final transaction consumed the notes. All 18 preceding transactions verified the two proofs and prepared the two receipts. This uses the [accepted payment verifier](joined-row.md). The [reduced-field meter](settlement-direct.md) is a separate cost experiment.

## What each wallet checked

Alice deposited 125 wei. Bob deposited 300 Q and published the two-leaf prefix. Each generated a random salt for the incoming invoice and another for its own change. Before proving, each browser independently constructed its outgoing spend using one funded note and a zero dummy input. The outputs were the agreed payment, change and a zero fee slot. The final three public outflow fields were all zero.

The [wallet](../../dreggference/web/src/evm-rfq.ts) obtains its public statement from the same witness used for proving. After negotiating terms and destination invoices, the parties exchange 64-byte previews carrying the first ten words' digest and the payment commitment. Both wallets independently derive the opposite payment from their own invoice, compare their local spend preview and recompute the ordered memo with the agreed deadline. They check the proof's public fields again before releasing it.

The [host protocol](settlement-rfq-host.md) gives the precise capsule format, memo domain, expiry rules and issuance constraints. The [staged verifier](../../dreggference/scripts/RowStages.sol.in) reserves RFQ1 for paired spends. There is no reserve lock during staging. Either party may still spend its original input until execution. A quote alone supplies no proof that the other party funded its leg.

## What failed without a partial payment

* Each browser refused a changed incoming commitment, an altered local preview, the wrong ordering and an expired proposal. The changed proposals carried recalculated memo hashes.
* The [relay](../../dreggference/web/scripts/row-settle.mjs) exercised the ordinary payment route with each tagged leg and tried an altered memo. Both failed. Early pair consumption with zero or one finished proof, changed expiry, crossed statements, duplicate legs, early cleanup and replay also failed.
* On one Anvil branch the pair landed after expiry. The transaction reverted for 45,250 gas. Both receipts remained ready until a party removed them with the expiry cleanup call.
* On another branch Bob used a fresh valid withdrawal proof to spend his input first. A pair transaction then reverted for 165,731 gas. Both receipts remained ready. Alice's nullifiers, both asset balances, root and leaf counters remained exactly as they were after Bob's withdrawal. No logs survived the failed transaction.

Both branches used the original staged proofs. The [runner](../../dreggference/web/scripts/rfq-wallet.mjs) restored the local snapshot between alternatives. In the successful history all four nullifiers went from fresh to spent, the committed leaf count rose from two to eight, and the backing balances stayed unchanged until withdrawals. Recovery scanned the published prefix by invoice commitment without taking an append position from the relay. Each exit checked the independent recipient balance increase and vault decrease in the correct asset.

## Whole receipt costs

| Scope | Transactions | Calldata bytes | Gas | Largest receipt gas |
|---|---:|---:|---:|---:|
| Alice's proof | 9 | 384,580 | 101,510,364 | 13,942,099 |
| Bob's proof | 9 | 385,060 | 101,524,095 | 13,941,583 |
| Atomic pair and root publication | 1 | 868 | 295,807 | 295,807 |
| **Through trade** | **19** | **770,508** | **203,330,266** | **13,942,099** |
| Through both proceeds withdrawals | 37 | 1,540,468 | 406,562,675 | 13,942,159 |
| Through both additional change withdrawals | 55 | 2,309,852 | 609,773,256 | 13,942,255 |

Both trade proofs were fresh, 77,168 and 77,648 bytes. The table starts with funded positions. Deposits used another 95,901 and 169,534 gas including initial publication. Test mint and approval used 66,275 and 44,052 gas. Deployment, adverse branches and read-only controls are excluded. Receipt sizes vary with fresh proofs.

### Ordinary transfer regression

The same verifier deployment procedure passed a separate `--settle` run with unpaired payment and withdrawal. The transfer used 101,573,907 gas, publication used 76,021, and the reopened recipient's 150 wei withdrawal used 101,653,394. Total gas was 203,303,322.

## Privacy and recovery boundaries

A solicited party learns the pair, size and negotiated invoice. The preview omits the individual nullifiers and change commitments. Releasing a proof exposes its public statement even if the other party walks away. Public observers see staged data, the two linked legs, commitments, nullifiers, deadline, timestamps and publication. Funding and exits reveal their amounts and assets. This tiny two-depositor rehearsal offers little anonymity against inference. The shared RFQ memo occupies the normal memo slot. It does not authenticate an extra encrypted delivery feed.

The test conductor supplies distinct simulated passkey inputs, coordinates the invoice exchange, retains the wallets' private recovery records and pays the relay transactions. Each proof and recovery runs inside its own browser context. This is a bilateral quote with known counterparties. Private order discovery, auction fairness, anonymous transport, unsolicited delivery, production passkey recovery and remote finality require separate evidence.

## Run locally

Follow the [wallet instructions](../../dreggference/web/README.md) for Chrome, Playwright, the Lean artifacts and both WASM profiles. From the workshop root, build the mock token if its artifact is missing, then run the quote.

```sh
(cd dreggference/evm && forge build --offline --use 0.8.30 -j2 test/DreggFiTestHelpers.sol)
(cd dreggference/web && DSIG_THREADS=2 CARGO_BUILD_JOBS=2 node scripts/evm-check.mjs --rfq)
```

The default is Everyday80. The stronger control can be selected with `--standard128`. The local relay accepts a warm `ROW_TEST_BINARY` as described in [joined-row.md](joined-row.md). Every transaction goes to an isolated loopback Osaka Anvil. The [standalone host controls](../../dreggference/scripts/rfq_host.py) simulate opening verification and are separate from this browser test.
