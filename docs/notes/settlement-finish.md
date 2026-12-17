# When is settlement finished?

16 December 2026 · Proposed acceptance contract for the settlement lane

**Bob can use the money after Alice disappears.** The [manual's stipend
test](../manual/one-turn.md) is the right starting point. Make it a
release test. A successful second payment is especially informative.
It forces the first receipt, confidential delivery, authentication path,
available funds, fee arrangement and the next authorization to agree.

## How we got here

The original task was to get a fresh browser payment into the EVM vault
and let a fresh recipient withdraw on Osaka with the sender offline.
The [first full run](joined-row.md) paid 203,314,961 gas for transfer,
publication and withdrawal. A scalar check had been only one part of
the verifier. The first complete result told us where the time went.

The direct [S03 route](direct-p3-payment.md) changed the proof construction.
A browser now proves the payment statement directly. This does not give
the network a compression theorem for arbitrary PanZK or SemVM receipts.
The [ordinary wallet](pool5-next.md) pays again from received notes.
The [atomic router](pool5-atomic.md) removes a second approval. The
[specialized withdrawal](pool5-exit-funded.md) spends an ordinary note
with the same real burn at lower cost. The experimental profile still
lacks the ordinary disclosure screen.

The [operations guide](fi-operations.md) records earlier paid Devnet
and Sepolia runs. That version is a baseline. A new build must show
its own receipts and compatibility with every retained obligation.
The browser and validator improvements in [this run](pool5-sbf-paid.md)
are local. The [service host](pool5-retain-host.md) is a different
settlement authority again.

We let several independent demonstrations stand in for the main
journey. There are three separate cuts to close. A proof can pass while
the vault rejects the transaction. A vault can accept while Bob lacks a
usable opening. A payment can settle correctly while no native policy
ever authorized it. Every handoff needs a named decision maker and
evidence the next participant can check.

## The release test

Pick one request identifier, payer, beneficiary and asset per run. Keep
it across interruptions. Select a chain and a settlement guarantee
before signing. Repeat on the native host, Solana and the EVM. A chain
switch never moves funds. Different encodings are fine if they implement
the promised effects. A bridge is an additional operation.

| Step | What has to happen | What kills the claim |
|---|---|---|
| 1. Grant | A Lair authorizes an exact spend or a bounded service. A Bushel call carries the method, predecessor, asset, fee ceiling, payee, use count, expiry and disclosure policy. Anchorcalls and Powercalls bind publication and the later decision to this authority. | A test driver decides whether to pay, the spend can change destinations, or restarting the caller restores a consumed right. |
| 2. Pay | The ordinary product wallet spends real funded positions. An independently built receiver reconstructs the complete public statement. The selected vault orders the debit, consumes markers once and publishes output positions and recoverable delivery. | A fixture supplies a verifier result, the relay invents a successful signature or the wallet treats an intermediate proof as payment. |
| 3. Recover | Stop Alice, her relay and Bob's browser. Give a fresh Bob his recovery credential, public deployment pins and an independent source of durable history. Reconstruct the exact amount, path and spend status locally. | Bob needs Alice's opening, a sender-provided index, an online operator's private database, an unexpired blob or an unauthenticated claim that a burn is absent. |
| 4. Circulate | On one branch Bob pays Carol without a public withdrawal. On another he buys verified compute, stops the buyer before collection and lets the worker spend the retained proceeds with a fresh authorization. | The worker has to cash out to pay a supplier, the buyer has to return, or one terminal can be booked twice. |
| 5. Exit | On a restored funded branch Bob uses an independent gas payer and the direct verifier after a later deposit, a stale group, an unavailable sequencer and an upgrade. Check the actual destination balance and remaining reserve. | Exit needs a group, a privileged signer, a dispute window with a missing clock, an unavailable proving key or unreserved capacity. |
| 6. Repair | Interrupt every write boundary. Resume on a replacement process after lost acknowledgement, stale policy, competing spend, failed publication or chain rollback. Check one ordered result, no lost principal and an explicit fee bound per role. | A blind resend, a stranded intermediate stage, an unbounded operator loss or a changed historical outcome after later activity. |

For each step retain *public* input and output commitments, program and
key digests, authorization identifier, proof profile, observed order,
finality basis, recovery bytes and a machine-checkable receipt. Keep
openings, salts, private addresses, prompts and recovery keys out of the
public evidence bundle. Include independent refusals for altered terms,
wrong destination high bits, missing delivery, replay and wrong roots.
Compare complete histories on matched initial states. Never charge
three recipients for one proof as if three independent payers shared it.

## What I would ship first

1. **One ordinary route per public test network.** Reproduce the exact
   release build from source, including key generation, deployment,
   browser modules, replacement relay and the existing ledger. Publish
   a capability and version matrix. Verify deployed program hashes,
   registration, spend authority and existing balances before funding.
   Exercise the normal HTTP route with independently operated wallets,
   then retain the exact receipt and public evidence needed to replay
   it. This requires a separately authorized public release.
2. **Recovery without the original operator.** Implement independent
   history reconstruction for direct transfers, distinguish program
   state from local Spine receipts and make missing history visible.
   Run the same journey with a dead relay and two late observations.
   Require the user to see which balances can actually leave.
3. **Connect the native mandate.** Start at [native authority](native-authority.md),
   [funded upgrade](funded-upgrade.md) and the [service claim](pool5-claim-only.md).
   Carry the same authorized effect through wallet, host, chain receipt
   and native continuation. Treat retained proceeds as a new resource.
   Test reservation release on a supplier payment as well as cash-out.
4. **Require evidence for every enabled variant.** Use the existing
   [privacy model](p3-salted-simulation.md) to state the exact claim per
   version, account for transcript and retry leakage and complete the
   proof-specific checks before offering a privacy guarantee. Cover
   observer-visible metadata, recipient key privacy, fee payer linkage,
   backups and querying patterns separately. Keep unsupported variants
   off by default. A demo label or a larger field is not a reduction.

A release can be useful before every optimization lands. Everyday80
is the test baseline. Preserve an explicit stronger control and never
downgrade it silently. Keep [paired admission](pool5-association-reader.md),
ExitP, [shared wiring](p3-salted-joint.md) and [cooperative degree
checks](smallwood-hankel.md) separately qualified. Promotion requires
the full journey at the named profile, solo fallback, measured benefit
and disclosed assumptions. A new protocol may remove a test only by
explicitly removing the corresponding promise.

## Cost and progress

Run a lone payer first. Then run ten independent wallets, a hundred
actual obligations, interrupted operators and final exits. The existing
[hundred-bill forecast](pool5-economy.md) is a model. Replace each price
with a receipt before calling it a measured workload. Report browser
latency and peak memory, ingress bytes, key setup, every signed packet,
chain compute and fees, rent and capital duration, recovery work, retry
and failure costs, peak transaction and total per successful obligation.
Separate fees from refundable capital. Test privacy and progress at low
volume, including the last user of an old release.

The 25M and 8M gas goals drove a redesign. The 5M solo and 2–3M
amortized goals remain useful research targets. None establishes
authority, solvency, privacy or recovery. The primary measure is the
cost and success rate of a beneficiary obtaining and using a payment
independently, under the advertised trust and scheduling assumptions.
