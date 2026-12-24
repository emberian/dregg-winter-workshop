# Pay the supplier from two D12 service receipts

16 December 2026 · local Wasm · Everyday80 spends · synthetic post-claim tree

**Keep the operator's proceeds in the pool at collection.** A worker
with two ordinary notes of three units each can already prove a five-unit
supplier payment and keep one unit of change. A fresh supplier wallet
can decrypt its own note and prove a five-unit withdrawal with neither
buyer nor provider present.

The [experiment](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/scripts/check-pool5-supplier) starts **after** two
assumed PayWord collections. The funding, service, claim proofs, policy
authority, ordered host and settlement are outside the experiment.
The current market host requires an immediate public withdrawal.
This is a proof composition result in one D12 domain. No bridge,
Solana validator, SBF execution, EVM transaction or actual payout.

## What ran

Use Node 26, the installed web dependencies and the single-thread
`dreggfi_vault.wasm` in `dreggference/web/public` or `DREGGFI_WASM_OUT`.

```sh
DSIG_THREADS=2 scripts/check-pool5-supplier
```

The fixture uses the [compact worker’s](../../dreggference/crates/dreggference-node/src/paid_service/compact.rs)
program, genesis, pool and quote asset. Two placeholders stand in for
consumed channels. Each partial claim appends three units of proceeds
and a one-unit refund. The test constructs real encrypted delivery
pairs and discards the buyers' synthetic credentials. Fresh Wasm
instances reopen custody from independently generated test PRFs.

| Alternate use of the same receipts | Spend proof bytes | Prove and self-check | Supplier exit proof bytes |
|---|---:|---:|---:|
| Withdraw the first three units using the compact destination | 271,336 | 1,361 ms | — |
| Spend one receipt for two units plus change | 263,032 | 1,361 ms | 267,720 |
| Spend both for five plus change, three-output spend | 263,952 | 1,438 ms | 263,648 |
| Same inputs and real outputs, two-output direct JoinSplit | 260,690 | 1,748 ms | 263,952 |

One run using Wasm SHA-256
`0e9e3a2848d07c2cf27c640c066e2686c753f68ecd3b70f80e59c3a18cb9d831`.
Randomized proof lengths and local timings vary. Each row starts at
the same root. The first two input nullifiers of the last two rows
match exactly. So do the supplier and change commitments and 4,272
encrypted delivery bytes. The third commitment in the ordinary spend
is padding. Both spends disclose zero public outflow. The supplier
recovers against each resulting root using the public commitments,
ordered frame pair, its placement and its own credential. It reads the
amount directly from the recovered opening. The provider
recovers change independently. The script assumes a public placement
index and does not simulate a device recovering that index from an archive.

[Wasm custody](../../panzk/crates/panzk-passkey-wasm/src/pool5.rs)
self-verifies the generated proofs. A separate unkeyed Wasm instance
also verifies the ordinary three-output spends and exits against the
fixture's statements. A private spend fails under the host's withdrawal
statement and under reversed memo binding. A JS set checks that
replaying a used note or submitting the competing alternative would
repeat a burn. The market ledger itself never ran.

## The expensive part of the direct wallet request

The [browser send path](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/main.ts) also requests
two association proofs. The script uses the [web fixture’s](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/pool5-fixture.mjs)
synthetic clean tree and gap root. It generates and self-verifies two
depth-six Qrom128 proofs in Both mode and matches both link commitments
to the corresponding JoinSplit public fields. One run added 1,496 ms.

| Binary payload | Bytes |
|---|---:|
| JoinSplit proof | 260,690 |
| Two encrypted frames | 4,272 |
| Two association proofs | 2,672,928 |
| Total | 2,937,890 |
| Base64 encoding of these five fields | 3,917,188 |

Association evidence accounts for **91.0%** of these raw bytes. Even
halving the JoinSplit would remove only 4.4% here. This is client-to-relay
payload before JSON metadata. It says nothing about transaction size,
compute units or Ethereum gas. The synthetic policy admits the receipt
leaves. A real authority must decide which earned notes qualify. The
next size experiment should compare a shared two-input association proof
against both independent proofs at the same policy, roots, link checks
and security level. Do not drop those checks for a smaller benchmark.

## Where to connect the market

1. Add an explicit option to retain a shielded balance. The current
   [operator](../../dreggference/crates/dreggference-node/src/market/compact.rs)
   immediately calls `FundingWitness::withdraw`, and the
   [host](../../dreggference/crates/dreggference-node/src/market/payout_apply.rs)
   reconstructs a fixed positive public debit. A claim-only option can
   stop after [settle_payword](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs)
   has checked the actual claim, inserted the proceeds and optional refund,
   published their envelopes and consumed the channel. Require unchanged
   reserves. This defers one spend proof, three leaves and two burns per
   claim until the worker actually spends.
2. Give that option a distinct signed effect and recovery rule.
   [payout_effect_since](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/local_market.rs)
   requires a debit of the earned amount and exactly three new markers.
   For a retained balance require one channel marker, no public debit,
   exact new commitments and deliveries, and the authorized predecessor,
   scope, mode and amount. Keep the [original signed decision](compute-retention.md).
   Check [ledger capacity](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/ledger.rs)
   separately for each operation. Never promise cash-out without room
   to append its outputs.
3. Publish authenticated placement for the worker's later supplier
   payment. The SDK's spend and JoinSplit transition methods require
   prior proof verification and do not publish these new frames themselves.
   Preserve both frames with their exact first position, root and binding
   in the accepted record. The market host needs its own admission and
   proof policy for this action. Calling a direct Solana prover in the
   fixture does not confer admission on the local host or vice versa.
4. Acceptance test with two funded orders. Stop buyers before collection,
   lose one host reply, recover the exact decision, restart the worker
   without buyer files and send to the supplier. Remove the worker, then
   require the supplier to recover and exit from authenticated history.
   Replay both alternatives against the ordered host. Compare one
   exhausted claim, one partial claim, refund competition and a missing
   delivery. Record remaining reserves, public disclosures, fees and
   bytes across the whole history before calling this settlement.
