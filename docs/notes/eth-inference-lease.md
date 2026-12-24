# Paying for confidential inference with ETH

**Retired, 2026-12-22.** The Ethereum Sepolia service that this describes is wound down ([record](sepolia-winddown-2026-12-22.md)): its workers are stopped and its unit files are deleted. **Send nothing to its contracts.** They are still on chain and still take deposits. No worker watches the escrow, so ETH locked there buys nothing and comes back only when the lease expires; the payment vault gives nothing back at all.

The buyer verifies encrypted projections locally and sends a cumulative
108-byte DTIK after each group of 24 accepted projections. Four groups pay
for a token. A lease reserves 4, 8, 12 or 16 ticks. A partial token can
cost one to three ticks if the session stops. A voucher authorizes payment.
The contract has no model verifier.

**The payment is public.** The chain links payer, worker, model, deposit,
timing, redeemed ticks and refunds. The escrow never needs prompt text,
outputs, token IDs, signed projections or the admission secret. The
service can link a payer with its compute session. This escrow is separate
from both Solana shielded PayWord and the Ethereum private transfer vault.

## When a participant disappears

The [escrow](../../dreggference/evm/script/InferenceLease.sol) has no
administrator. It fixes the payer, worker, terms and expiry when funded.

* Only the pinned worker can submit `collect(channel, voucher)`. The latest
  valid DTIK releases the cumulative amount in a **single terminal close**.
  The payer cannot preempt that close with an earlier tick. A worker that
  closes early gives up all higher ticks. It must retain its earned
  voucher and have gas for inclusion **before** expiry.
* After a partial close anyone can call `refund(channel)` immediately.
  Without a close, at or after expiry the full deposit is refundable,
  including vouchers the worker failed to submit in time. A full close
  leaves nothing to refund. Refunds always pay the original funding address.
  No deployment key, website, passkey, operator or private receipt is needed
  to trigger one. A transaction still needs gas.
* Both recipients must be able to receive plain ETH. A reverting payer can
  block its own refund independently of worker collection. A lost payer
  key does not redirect a refund. A failing worker payout leaves the
  original deposit refundable at expiry.

### Recover from the deposit receipt

Use the verified chain and escrow and the original deposit transaction.
Find the successful receipt's `Opened(bytes32,address,uint64,uint64)`
event from that contract. Topic 1 is the channel and topic 2 the
left-padded payer. The data holds the tick cap and Unix expiry in seconds.
Inspect them using Foundry.

```sh
cast chain-id --rpc-url "$RPC"
cast receipt --rpc-url "$RPC" "$DEPOSIT_TX"
cast call --rpc-url "$RPC" "$ESCROW" \
  'leases(bytes32)(address,uint64,uint64,bytes32,bytes32,uint64,bool,bool)' "$CHANNEL"
cast calldata 'refund(bytes32)' "$CHANNEL"
```

The getter returns payer, cap, expiry, scope, payment root, paid ticks,
closed and refunded. Check the chain, deployed code and payer before
acting. For an eligible refund, send the last command's calldata to the
escrow with **zero ETH** using any funded account. Check `refunded` and the
original payer's credit. Do not deposit again to retry.

## Funding and admission assumptions

The [buyer adapter](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/buyer/evm-lease.ts) builds
the native buyer's 224-byte lease prefix. The model session nonce follows
separately. Use a fresh random 32-byte PayWord seed and an independent
32-byte admission secret for every lease. A full close publishes the last
preimage, which is that lease's seed. Reuse could authorize another lease.

The scope binds protocol domain, chain ID, escrow, payer, worker address
and owner, model digest, SHA-256 of the admission secret and price. It
occupies both the voucher's allowance and the hash chain's refund owner
field. Changing a visible header cannot transfer a preimage to another
domain. The channel is Keccak-256 of the scope and payment root.

The worker must authenticate the **secret**, independently read funding,
check its terms, and serialize admission once per channel. The opening
alone is public. Protect the worker connection and never put the bearer
secret in RPC requests or logs. A buyer can fund an unusable hash root or
stop sending after one group. Offering a group on credit exposes the worker
to those 24 projections. A lost acknowledgment can still leave an earned tick.

Check both runtime hashes, chain ID, worker, owner, model and price before
funding or admitting. Wait for canonical funding and recheck the live
lease before releasing the grant. The testnet hosts depend on their RPC
providers for accurate chain data. The browser budgets two hours and the
worker requires at least one hour left at admission. The contract itself
uses block time without a grace period or cancellation window.

## Reproduce without public transactions

From the repository root, with the workspace toolchains, web dependencies
and Foundry including solc 0.8.30 installed, run

```sh
(cd dreggference/lean && lake exe emit-dreggfi-evm --only Zku1SemVmVerifier)
cargo build --locked -j2 -p dreggference-wire --example evm_lease_ticks
(cd dreggference/web && node scripts/evm-lease-check.mjs)
```

The [Anvil exercise](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/evm-lease-check.mjs)
uses the [Rust payer and verifier](../../dreggference/crates/dreggference-wire/examples/evm_lease_ticks.rs).
It simulates the number of accepted groups and tests payment separately
from model execution. A copied deposit gets its own channel. An altered
voucher, cross-channel replay, payer-initiated close, early refund, repeat
close and second refund all fail. A third party can trigger both the unused
balance refund and the full timeout refund to the rightful payer.

| Osaka Anvil operation | Sample gas |
| --- | ---: |
| Deploy Lean Keccak-p[1600,12] kernel | 3,738,821 |
| Deploy escrow | 1,109,723 |
| Fund | 117,582 |
| Collect 3 of 8 ticks | 351,229 |
| Refund 5 unused ticks | 40,216 |
| Collect 4 of 4 ticks | 406,658 |
| Collect 16 of 16 ticks | 1,073,711 |
| Refund after expiry | 59,453 |

These measurements use local Osaka rules and vary with fresh randomness.
**Estimate each creation and call on the target network** before sending.
Applying the Osaka gas limits to a different network can exhaust the gas
budget and consume a deployment nonce without publishing code. Recompute
both addresses from the actual pending nonce after a failed first creation.

A price of 10¹² wei per tick pays
4 × 10¹² wei for one token before fees. At the sample four-tick close,
gas above about 0.00984 gwei per gas consumes more than the worker earns.
Allow for testnet subsidies and keep the service cap separate from
network fees.

The P12 kernel and the escrow are the last two CREATEs of the one Ethereum
plan (`eth-deploy plan`, [deployment.rs](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/crates/dreggference-p3/src/deployment.rs)):
the kernel is emitted from the current Lean with the payment programs; one
escrow per operator is compiled with solc 0.8.30 for its worker, owner root and
price (`operators.json`) and the model the service pins name. Escrows differ
only in their immutables: the record's `escrowCode` gives the masked runtime
hash and immutable ranges a buyer checks an offered escrow against
(`dreggference_wire::service_offer::escrow_masked_code_hash`). The plan is
rehearsed on a private Anvil with the target chain id, which fixes each escrow
runtime hash. `eth-deploy verify` checks the last escrow creation transaction,
every runtime and each escrow's five immutable fields at the receipt block and writes
`inference-deployment.json`. See the [runbook](fi-operations.md#sepolia-redeploy).
