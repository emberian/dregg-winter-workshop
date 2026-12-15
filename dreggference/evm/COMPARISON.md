# Ethereum comparison and implementation tracker

Use the December 13, 2026 measurements in the [SEAL paper, Tables 2, 3
and A1](https://docs.sealpool.app/whitepaper.pdf) and its
[versioned benchmark record](https://github.com/Polylog-Labs/seal-mono-repo/blob/v0.3.0-rc.1/benchmarks/2026-12-13.json).
The paper URL is mutable. The copy used here has SHA-256
`ff65316d397af37d2489a4b77a1f9db0ee48c208fd0f31a549320800789c0ff0`.
The comparison script checks the published JSON digest.

## Reproduce the measurements

From the repository root, with Foundry available, run

```sh
python3 dreggference/scripts/deposit_gas.py --hardfork osaka --json /tmp/receipts.json
python3 dreggference/scripts/compare_evm.py /tmp/receipts.json
(cd dreggference/evm && forge test --offline --match-path test/DreggFiSettlementCost.t.sol -vv)
(cd dreggference/web && DSIG_THREADS=3 node scripts/evm-check.mjs)
```

For offline use pass `--reference PATH` with the released JSON. See
[the browser instructions](../web/README.md) for dependencies. The script
compares new local measurements with published receipts. It does not rerun
the reference contracts.

## What the numbers cover

The local run used Anvil 1.7.1, the reference 1.5.1. Both used Osaka,
chain 31337 and local contracts. Receipt gas includes calldata and intrinsic
gas. Exclude deployment and setup. Publish roots separately unless an action
explicitly includes publication.

| Receipt | Local gas / calldata bytes | Published gas / calldata bytes |
| --- | ---: | ---: |
| First ETH deposit | 95,913 / 100 | — |
| ETH deposit into funded pool | 61,713 / 100 | 120,484 / 164 |
| Standalone root publication | 88,817 / 4 | 1,028,479 / 4 |
| First ETH deposit with immediate publication | 154,582 / 100 | — |
| Direct transfer verification | — | 4,189,650 / 81,764 |
| Self-submitted transfer | — | 4,456,311 / 81,220 |
| Two-note relayed transfer with fee | — | 4,478,156 / 82,372 |
| Two-note ETH withdrawal | — | 4,482,407 / 82,372 |

Local standalone publication follows two deposits. The deposit ABIs and
recovery data differ. Record the exact prefix, token, payer, prior publication
and fee path on every run. A direct verification call in Forge costs 2,896,476
gas in the reference. It excludes transaction and calldata costs.

The local Foundry test isolates settlement by subtracting the nested
test verifier frame. At a padded proof length of 108,040 bytes, the transfer
uses 167,749 gross execution gas outside that frame. At 128 bytes, transfer
and full ETH withdrawal cost 123,489 and 163,165 respectively. Both append
three commitments. These measurements use the Cancun Foundry config and
exclude calldata, intrinsic gas, refunds and a subsequent publication. Leave
the receipt cells empty until a real terminal verifier checks the spend.

### Target for the terminal verifier

The seeded small proof wrapped in the current `spendPrivate` ABI would use
106,532 calldata bytes. Its ordinary intrinsic cost is 1,715,516 gas and
its transaction floor is 4,257,290 gas. With the upper-length settlement
measurement above as a conservative proxy, the verifier could use about
2,374,025 gas before lifting the transaction above its floor. The budget
to match the published self-transfer receipt is about 2,573,046 gas
(4,456,311 − 1,715,516 − 167,749). This is a planning estimate for that
calldata shape. Recompute it for the actual terminal proof, call overhead
and settlement state. Once verification fits under the floor, smaller
calldata is needed for further receipt savings.

### Client comparison

Both direct relations have two inputs, three output commitments, uint128
amounts and a 32-bit leaf index. The local tree has 16 four-way levels. SEAL
has 32 binary levels. The local small proof measured 106,120 bytes on the
seeded native fixture. SEAL reports 79,264–79,456 bytes for its EVM proof.
The profiles differ. Its P100T direct proof reports 105.67 bits for the
smallest term and 104.72 bits when summing the error terms. Our
[conditional QROM opening certificate](../../dsig-v2/lean/Dsig/ConcreteSecurity/EvmJoinSplitPlan.lean)
targets 128 bits for the opening. Neither figure establishes the other
system's whole-protocol security.

Local Chrome 159 ran the two-input self-transfer workload three times per
mode. The median of the last two runs was 2.207 s single-threaded and
0.923 s on three threads with the small schedule. Wasm linear memory reached
135.125 and 159 MiB. Timing includes witness construction and a self-check,
excludes building the tree and loading the module. The reference reports
4.35–4.80 s single-threaded and 0.82–0.90 s threaded on an M4 Pro, with 12
Chromium or 8 WebKit threads. For a speed comparison rerun both clients on
one machine with matching threads, browser version, cache state, timer
boundaries and process memory sampling. Keep raw repetitions.

### Acceptance criteria for the remaining work

| Workstream | Current boundary | Next test of parity |
| --- | --- | --- |
| Settlement | Browser proofs verify locally and match the vault digest. WHIR fixtures check openings only. | Settle a one-note transfer, two-note transfer and withdrawal on Osaka with a verifier checking the entire relation. Check spent flags, balances, new commitments and publication. |
| Delivery and recovery | Passkey custody, snapshot reconstruction, proof-bound memo hashes and a log event. | Download the whole encrypted feed, authenticate each envelope against settlement, restore incoming notes from an encrypted export or sender file after relay expiry. Recover change and deposit openings without a daemon. |
| Pending payments and links | Current standard inputs require one owner. Cross-chain refunds concern escrow. | Prove claim and refund branches with a shared nullifier and a delay measured from the recorded root. Test both orderings, old roots and a lone recipient. |
| Relaying | A private fee note is possible. The benchmark withdrawal also uses a fee note. | Bind fee, expiry, submission context and delivery hash. Test sponsored permit deposits, a public withdrawal fee, relay failover and direct resubmission. Compare equivalent fee types. |
| Aggregation and consolidation | A shared prover can batch work. Independent client aggregation and eight-input EVM consolidation remain open. | For 1, 2, 4, 8 and 16 withdrawals, count all authentication, certification and settlement receipts. Test partial queues and direct exit. Track root publication separately. |
| Trading and yield | CREATE2 deposits, CoReceipt fills, cross-chain intents and a yield adapter have contract tests. | Exercise the real proof path for a private two-leg quote, atomic conversion, a bound contract call with a minimum return, and a failed redemption. |
| Wallet privacy and disclosure | Local membership checks and scoped viewing keys exist. | Test separate receiving addresses, account export and restore, selective proof of control that cannot settle, and explicit disclosure of who learns each field. |

The reference's sixteen-withdrawal figure is 18,810,536 gas over **four**
transactions, with a two-input first withdrawal and fifteen single-input
withdrawals. Its eight-action mixed batch is a different workload. Neither
is a rule for publishing a deposit root. Never divide a joint prover's cost
by sixteen to estimate the latency or price of the first independent user.
