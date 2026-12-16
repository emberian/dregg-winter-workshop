# Who finishes a payment when the browser closes?

15 December 2026, 20:08–20:18 Eastern · Workshop baseline `4164298fe` · [Host inventory](fi-ops-host.md)

**The public Solana relayer answered. A user still depends on the next caller for some work.** Give the last payment in a quiet market the same recovery test as a busy batch. Turn off the submitter, restart the operator after sending a packet, allow no unrelated transactions and check the recipient's spend or the original payer's refund.

## What was running

Two public [status](https://fi-demo.dregg.pro/v1/status) reads reported Solana Devnet, Standard128, slots 533532409 and 533532969, 10 Pool5 leaves, Spine height 2, zero Spine leaves, zero resting orders and zero fiat escrows. Recent transactions included one flash swap and one Spine JoinSplit. Height comes from the daemon mirror. Neither it nor an RPC slot proves a particular assertion finalized, the last recipient can spend, or the fee payer still has capacity.

On hbox one `dreggfi-devnetd` ran in a session scope. I found no matching supervisor, settlement timer, Anvil, standalone `payword-settlement` or `dreggference-node` process there. Two `pqtlsn-sol` processes and a separate keeper scope under the PQTLSN project establish no Fi settlement coverage. Both hbox and persvati had the Solana CLI, validator executable, Node and Cargo. Persvati also had Foundry and built `solana_origin`, `row_stage` and `personal_continuation` test executables in its shared target. Foundry was absent from the hbox shell path. No Anvil was running on persvati at the sample. A local Anvil process alone identifies no deployment or durable service.

Public status gives no deployed verifier digests or binary revision. The finalized account reads below supply the digests. This baseline used no live transaction, wallet, service configuration or key material.

## Check a pool before funding

The [preflight](../../scripts/fi-pool-preflight.mjs) uses Node with the workshop's `dreggference/web` dependencies. From the repository root, the first command runs offline controls, the second models a pool initialized with the flat host digests and the third reads the public deployment pinned in [the explorer](../../dreggference/web/src/coreceipt.ts). Only the third uses the network.

```sh
node scripts/fi-pool-preflight.mjs --self-test
node scripts/fi-pool-preflight.mjs
node scripts/fi-pool-preflight.mjs --devnet --json
```

Exit **0** means controls passed or every checked key matched. **1** means at least one blocked route. **2** means an unavailable or invalid observation. Inspect each route separately. The live check reads the Devnet genesis, executable flags, 240-byte pool header and filtered 84-byte verifier headers at finalized commitment. It checks the pinned pool scope, account shapes and observed key registrations. It trusts the RPC. A match establishes key compatibility only. It cannot confirm program revision, proof acceptance, wallet support or sponsor capacity.

At **slot 533534691** both reads reported the following state. The pool had 10 leaves. Its minimum was Everyday80. The relayer reported a stricter policy of Standard128.

| Direct operation | Public pool pin | Matching frozen registration | Operator decision |
|---|---|---|---|
| Private spend (98) | Matches | Absent | Block this direct spend. A matching registration is needed. |
| Flash fill (99/100) | Matches | Present | Key checks pass. Check order placement, liquidity and fee capacity separately. |
| PayWord (102) | Older host key `3af824279879abaa…` | Absent | Keep current settlement packages off this route. Use a compatible separate pool and frozen key. [Market evidence](fi-ops-market.md) |
| Direct JoinSplit (103) and RFQ (115) | Current flat host pin | Absent | Require a compatible pool, key and proof transcript. This result does not test Spine assertions. |

## Why the flat initializer also fails

In the [Devnet initializer](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L2428), `init-devnet` pins ordinary host digests for D12 JoinSplit and PayWord. The [SBF verifier](../../dsig-v2/crates/dsig-solana-wire/src/keccak.rs#L63) hashes two ordered halves above 2,790,000 bytes. I decompressed each [WPRG](../../dreggference/crates/dreggference-wire/artifacts), rebuilt the [payload](../../dsig-v2/crates/dsig-solana-wire/src/prover.rs#L1028) with empty tables, and calculated both Keccak digests independently using the web project's Noble library.

| D12 key | Payload bytes | Host prefix | SBF prefix |
|---|---:|---|---|
| Private spend | 2,600,418 | `6ed8efa2c1505727` | `6ed8efa2c1505727` |
| CoReceipt fill | 1,705,554 | `9ad559dd5ef60316` | `9ad559dd5ef60316` |
| JoinSplit | 2,820,984 | `9b3a8de7eaf10b8d` | `17bde09e12a441d0` |
| PayWord, 16 ticks | 2,810,064 | `bdccff1b0c29feb7` | `aec13b76f22bd2de` |

At the baseline, `upload-vks` resumes an exact on-chain key prefix and freezes only CoReceipt and JoinSplit. Its frozen-phase check alone cannot establish digest agreement. The [PayWord sponsor](../../dreggference/crates/dreggference-node/src/chain/payword.rs#L491) rejects the host pin. Direct JoinSplit also needs the browser prover, daemon precheck, frozen account, pool and receipt to agree. Keep each profile pinned independently, including legacy Spine. Use the [SBF JoinSplit functions](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit.rs#L1240) and [PayWord pin and prover](../../dreggference/crates/dreggference-sdk/src/pool_tab/payword.rs). Verify the actual frozen headers and pool on a fresh isolated deployment, then consume both proofs and reject the host variants. Re-uploading identical bytes cannot change an existing pool's pin.

## Solana handoffs

| Responsibility | What can continue after the client leaves | Missing operator or state |
|---|---|---|
| Fund and publish wallet state | [Devnet daemon](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L7807) serves `/v1/devnet/faucet`, `/v1/wibe/deposit` and `/v1/sync`. It rebuilds from `ledger.json`, checks Pool5 parity and can reconcile `pending-wibe-deposit.json` using finalized observations. | Alert on `reconciliation-required.json`. Preserve the ledger and encrypted discovery pairs. Sponsor inventory, fees and faucet replenishment need an operator. WIBE restart handling covers that specific deposit. |
| Price and fill | [Swap handler](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L3712) matches opposing orders on arrival. Direct flash fills require a deposited order, read SPL swap reserves, enforce the Dutch floor and settle atomically. `init-devnet` seeds the demo AMM. | Resting orders and pickup tokens live in memory. Expiry pruning needs another order. No durable matcher, automatic refund worker for abandoned orders, independent market price service or reserve rebalancer was observed. A computed reserve quote covers one venue. |
| Upload and settle | [Stage driver](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L2083) streams packets, checks the written cursor and cranks a stage within the request. Direct JoinSplit uses opcode 103. Ambiguous consumer failures can retain the stage and quarantine the mirror. | A fresh attempt draws a new stage salt. Journal the stage, pinned statement, proof, encrypted outputs and signed packet before dispatch. Reconcile the first signature and effect before retrying. Key-upload restart is a separate mechanism. |
| Finalize, defend and exit | [Assertion path](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L4621) tries to finalize a prior tip on the next assertion. [Anyone can finalize](../../dreggference/crates/dreggference-program/src/spine_vault.rs#L666) after the deadline with no open challenge. Use the actual asserter for bond return and the domain cap on paying tips. | A quiet tip needs a timer. Watch challenges, retain answer material and resolve deadlines. [SDK instructions](../../dreggference/crates/dreggference-sdk/src/spine_vault.rs) cover disputes and outbox claims. A claim still needs the pinned payout proof and a funded writer. Do not count an assertion as a withdrawal. |
| Sponsor a Pool5 claim or refund | [payword-settlement](solana-payword-rpc.md) supports `verify`, `observe`, `settle`, `prefix` and `close-stage`. Retain a prepared settlement package with encrypted deliveries, one private journal per fee payer and append history. A sponsor can resume without the original note witness. | Schedule retries and deliver outputs separately. Timeout requires its own proof. Stage closure returns rent. Claim and refund compete for the same nullifier. The gateway rejects public PayWord submissions. |
| Register and fund a native worker | [Node CLI](../../dreggference/crates/dreggference-node/src/main.rs#L100) has `register-model`, `bond`, restartable `register-node-id`, `open-tab` and `open-channel` with retained sessions. `serve` sweeps earned vouchers and defends disputes. `claim-tab` accepts a retained voucher. | These are distinct from Pool5. A keeper can invoke [expire-tab](../../dreggference/crates/dreggference-node/src/main.rs#L2602) with its own fee payer. An initial successful exit can mean **pending**. Schedule another call after the public window and check the refund. PayChannel release requires the payee and session. |
| Fund proof rent and take over | [Row SDK](../../dreggference/crates/dreggference-sdk/src/pool_tab/row.rs) separates grant, writer upload, replacement fee payer and distribution. A keeper can use `sweep_expired_stage` with the leased header and `RentLease::reclaim` after expiry with retained grant terms. | [Paid rehearsal](solana-service-market.md) runs via `scripts/check-solana-rows --paid`. No standing offer book, funded lease allocator, uploader, closer or sweeper was identified. The [pricing and queue code](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/market.rs) takes supplied offers. |

## EVM and interchain handoffs

* **EVM settlement and exits.** [Direct delivery](../../dreggference/scripts/p3_native.py) accepts `--folded --delivery --wasm FILE`. The [browser runner](../../dreggference/web/scripts/evm-check.mjs) starts loopback Osaka Anvil. Its [relay](../../dreggference/web/scripts/p3-delivery-wallet.mjs) pays for `spendDelivered` and a separate `commitRoot()`. A new recipient can use their credential, encrypted memo, authenticated history and a current unspent check to prove withdrawal. [Atomic deposits](../../dreggference/evm/README.md) avoid waiting. For lazy leaves a funded publisher must flush even one pending tail and verify a committed count beyond its index. Persist the deployment, history, receipt cursor and sponsor budget. [Gas pricing](p3-sponsor.md) is an offline scenario.
* **Solana to EVM.** From the web directory, `node scripts/evm-check.mjs --solana-exit` uses [a local bank and solver](solana-exit.md). [OriginWatch](../../dreggference/crates/dreggference-sdk/src/spine_vault/origin/recovery.rs) resumes from pinned policy and bank reads. [Relay](../../dreggference/crates/dreggference-sdk/src/spine_vault/origin/adapter.rs) needs the authenticated checkpoint, evidence, fee payer and retained result signer through stage closure. A strict refund requires authenticated post-expiry absence. The alternative challenge rule requires a request and later execution. A remote checkpoint publisher, solver with ETH inventory, evidence archive and settlement worker remain necessary.
* **EVM to Solana.** [reverse_order.py](../../dreggference/scripts/reverse_order.py) with `--row-test FILE` runs fill and expiry branches with a local bank and Osaka fixture. [Solver](../../dreggference/scripts/reverse_solver.py) checks the funded route. Retain the encrypted payment book, invoice and independent unlock. The runner reopens the book to dispatch terms after maker exit. A standing solver needs that authorized handoff, actual SOL capacity and a trusted outcome publisher. After a refund, check [collect](../../dreggference/scripts/ReverseOrigin.sol.in#L150), cleared pin and maker credit. Vault status 3 alone can leave principal at the adapter.
* **EVM to EVM.** [Observed target fill](interchain-status.md) changes chain IDs in one Foundry instance and uses a test registrar. [The router demo](../../dreggference/crates/dreggference-sdk/examples/dreggfi_interchain_demo.rs) also uses simulated venues. Neither establishes remote finality or a continuously available solver.

## First unattended checks

1. Leave a lone assertion, an expired lease and an expiring tab. Restart the keeper between detection and confirmation. Verify finalization, return of principal and credit to the pinned payer once.
2. Stop an uploader mid-proof and again after the consumer lands. Resume the same obligation, verify the successful signature and marker, recover the encrypted output and spend it once. Report ambiguous observations separately.
3. Stop an EVM relay after the spend and before publication. A replacement publishes the root. The recipient recovers and exits after another append. On both interchain routes withhold the checkpoint, require a pending outcome, then restore authenticated evidence and observe one payout or refund.
