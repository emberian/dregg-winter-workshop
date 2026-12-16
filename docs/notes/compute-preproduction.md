# Encrypted inference preproduction plan

16 December 2026 · compute proposal · planning baseline dbfac0fe1

**Decision: proceed to private multi-host integration. Hold public testing.**
The first release candidate is one unattended encrypted purchase across
independent processes, using test assets. A public release decision is separate.
All new commands, interfaces and acceptance criteria below are proposals.

[First private acceptance results](compute-acceptance.md) include an
actual two-host handoff, operator mailbox and crash tests. Independent
payout custody and public admission are still open. The plan below
retains the original baseline and proposed gates.

## The acceptance run

A buyer supplies a private prompt and a price ceiling once. Two providers
advertise signed offers. Kill the selected provider's compute process after
verified projection 53. Disconnect the buyer during recovery, then restart
it with only its own durable state. A second provider finishes positions
49–96. Lose a wallet reply after commit. Each operator collects using its
own records and the buyer replays the exact result offline. Repeat with
the payout order reversed. No human selects a replacement, copies a pin
between roles, edits a journal or submits a second funding command.

Start with pinned Bonsai 2B PTQ1, R1 Everyday80, greedy local prefill and
one paid continuation. Hold price at two fixture quote per 24 verified
projections for the first comparison. Require 53 + 48 remote receipts,
4 + 4 earned, 132 returned or retained out of 140, two distinct
nullifiers and one accepted terminal per lease. A clean purchase and a
replacement must agree on token IDs, exact bytes and the generation
transcript. Fresh encryption and channel commitments will differ.

Compute owns integration on persvati. Use hbox as the other private host.
Put providers on different hosts and the buyer in a separately permissioned
environment. Test both host assignments. Document shared administrative
control. Do not infer independent administration from two machines.

## What already works and where it stops

| Evidence | Boundary to cross |
|---|---|
| [Automatic order](compute-automatic.md) and [private prompts](compute-prompts.md) | Local controller starts both roles. It still has fixture signing authority and uses paths in one private tree. |
| [Signed successor](compute-tender.md) | Speed bids, slot and keys are local fixtures. The SDK verifies the award but the remote encrypted operator does not consume it. |
| [Market RPC and payout](market-node.md) | Reuse signed quotes, activation and terminal recovery. Registered inference reveals the prompt. The payout host shares an entire private snapshot. |
| [Last-voucher cuts](conditional-inference.md) | Identical worker counters can mean undelivered work or a saved result with a missing voucher. |
| [Resident measurements](compute-hbox.md) | Warm registration gains exist on local leases. Isolation across independent customers remains to be demonstrated. |

## First merge and parallel work

Proposed owners describe interfaces to coordinate. No lane is assigned by
this document. Shared market and wallet edits need coordination first.

1. **Compute + Personal + Consensus — payment decision.** Extract a
   versioned order transition function from the [node controller](../../dreggference/crates/dreggference-node/src/market/encrypted.rs).
   Persist the exact intent before each external effect. Record the
   evidence needed to reconcile that effect. The same transition code
   must drive the CLI, restart and fault tests. Evaluate the existing
   [recovery compiler](finish-repair.md) against these cases. Keep a
   separate unresolved state when evidence cannot distinguish outcomes.
2. **Market — key custody and settlement.** Provision separate test
   identities locally at each operator. Buyer pins public receipt and
   payout keys independently. Remove fixture signing seeds, worker PRFs,
   synthetic readiness and static clock from the candidate path. Exercise
   [payout](../../dreggference/crates/dreggference-node/src/market/payout.rs)
   against an encrypted one-output exhausted channel and a two-output
   partial channel. Require an authenticated head and advancing expiry.
   Use only a dedicated private ledger until the operator can receive a
   scoped witness instead of unrelated ledger history.
3. **Compute + Market — encrypted transport.** Define a versioned grant
   and test vectors first. Bind request commitment, pinned model and
   policy, previous leaf and accepted prefix, successor epoch, absolute
   projection start, relative tick cap, price, budget, expiry, new leaf,
   pinned operator and session. Sign the capacity hold before debit.
   Verify the ordered funded leaf before activation. Consume the grant
   once and persist the receipt before replying. Reconnects recover
   that receipt. Extend the [private socket](../../dark-pouw/dark-pouw-worker.cpp)
   to accept a verified position separately from local credit. Preserve
   the existing zero-credit requirement. At 48 paid, start at QAUTH 49
   with zero new vouchers. Keep prompts and recurrent state on the buyer.
4. **Compute performance — resident workers.** In parallel, cache only
   validated immutable public model data and device layouts keyed by
   model, arithmetic profile, manifest and implementation version. Fresh
   session keys, masks, query counters, leaf, credit and private buffers
   per admission. Start with one active lease per worker. Bound queue,
   GPU memory, input size and timeouts before enabling concurrency.
   Quarantine a failed worker until cleanup is confirmed. Keep cold
   startup available as an explicit comparison.

The first three tracks join in one cold cross-host run. Start with a
single independently signed 24-projection group, one genuine PayWord
and a terminal wallet receipt. Then test one uninterrupted token. Only
then enable successor activation. Run the identical suite warm before
allowing resident workers by default.

## Recovery decisions that must be executable

| Durable evidence | Automatic action | Must refuse |
|---|---|---|
| Intent exists, funding reply missing | Query by original intent and authenticated head. Recover the existing lease or obtain definitive absence. | New debit based on a timeout alone |
| Provider dies before first voucher | Resolve activation and existing reservation. Exercise expiry/refund or explicit safe reuse. | Silent second reservation |
| Confirmed disconnect after 1–3 groups and both payment records agree | Preserve earned rights, fence stale activation and auction only unpaid groups within the original ceiling | Reuse of old masks, credit or registration |
| Buyer authorized more than worker retained | Recover the exact outstanding voucher or adjudicate against the agreed deadline | Closing the lower claim while a higher right is unresolved |
| Last reply absent versus result saved before ACK | Require durable buyer verification for the existing final tick. Redeliver a saved authorization verbatim. | Charging from worker counters alone |
| Wrong proof, changed prompt, stale award or conflicting head | Preserve evidence and stop. Resolve any already earned rights separately. | Treating rejection as routine failover |
| Withdrawal or refund reply lost | Recover the accepted terminal for that channel and exact claim | Paying twice or accepting an unrelated spend |

A malicious buyer may still withhold the last voucher. Keep that exposure
explicit and bounded per admission. A deputy that checks retrievable
ciphertext would sell a different service. Prototype it separately before
making any stronger fairness claim.

## Go/no-go evidence

* Run losses at 0, 23/24/25, 47/48/49, 53, 71/72/73 and 95/96.
  At each boundary cut before and after durable authorization, delivery,
  ACK and ledger commit. Include lost replies, duplicates, stale original
  workers, simultaneous successors, a second provider failure, root
  eviction, refund races and clock unavailability.
* Remove the buyer before withdrawal. Remove operator A's filesystem
  from B. Deny the controller access to both private key stores. Require
  no shared state path, secret transfer, prompt RPC or full ledger export
  in the wider test profile. Reject a wrong operator or swapped grant.
* Compare cold and warm on the same inputs and host assignments. Exercise
  alternating customers and cancellation at each phase. At 0 and 20 ms
  added RTT report sample counts, p50/p95, first-token and recovery time,
  setup, proof and settlement time, bytes, CPU, RSS and GPU high-water
  marks. Record refusals and unpaid work separately. Require bounded
  resource use and no cross-order state reuse before claiming a win.
* Publish a private machine-readable run record with revisions, profile,
  public test-case IDs, roles, transitions, failure location, verified
  counts, balance deltas, terminal equality and timings. Keep prompts,
  private openings, replay material and raw ledgers out of aggregate logs.
* Any duplicate debit, incorrect token, unverified payout, leaked private
  state, unbounded resource growth or ambiguous payment treated as final
  blocks expansion. Demonstrate admission shutdown while preserving
  withdrawal, refund and replay. Require explicit sign-off on residual
  trust, operator costs and failure handling before any public rollout.

### Existing regression entry points

Use the [private build environment](compute-automatic.md#configure-once)
and fresh directories. These establish local behavior only.

```sh
swarm-build taskset -c 4,5 scripts/check-automatic-order trial-53 53
swarm-build taskset -c 4,5 scripts/check-automatic-order trial-early early
swarm-build taskset -c 4,5 scripts/check-automatic-order trial-invalid invalid
swarm-build taskset -c 4,5 scripts/check-prompt-order trial-one one
```
