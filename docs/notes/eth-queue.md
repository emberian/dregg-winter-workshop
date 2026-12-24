# Can another Sepolia buyer use the GPU during settlement?

**Retired, 2026-12-22.** The Ethereum Sepolia service that this describes is wound down ([record](sepolia-winddown-2026-12-22.md)): its workers are stopped and its unit files are deleted. **Send nothing to its contracts.** They are still on chain and still take deposits. No worker watches the escrow, so ETH locked there buys nothing and comes back only when the lease expires; the payment vault gives nothing back at all.

The December 16 one-token run started about 11 seconds after the
[deposit](https://sepolia.etherscan.io/tx/0x910581d7aa5469d48c272197332280c18254404fa85932dd6a16125ee2a92b41).
The [collection](https://sepolia.etherscan.io/tx/0x3d5cda18334c1dd1f5df5d55dfe5a3aec9d308c831091b64f4171c661e48e383)
still had to reach the safe head. Solana could already use the GPU in the
meantime. The [supervisor](../../dreggference/crates/dreggference-lease/src/bin/supervisor.rs)
drops the shared inode lock when the stream ends, before calling
`collect`. The supervisor suspends ETH offers until recovery completes.
The [ETH adapter](../../dreggference/crates/dreggference-lease/src/eth/service.rs)
separately refuses admission
behind an unfinished `early.json`.

**Keep the public gate for now.** A deposit included after that collection
cannot reach safe first on the same canonical chain. Only a buyer who
already funded earlier could gain GPU time in this window. The
[browser](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/buyer/session.ts) waits for a fresh
offer before funding even a continuation. To speed up sequential orders,
measure how often the next buyer actually has a safe deposit waiting.
Opening a second deposit sooner would tie up more buyer funds without
reserving the GPU. A second provisional start would change the loss limit.

There is a further tradeoff. One safe follower can keep the existing
gas ceiling, one-token **provisional** limit and one unpaid group per
stream. It creates **two unsettled payments**. If a reorg drops the first
collection and a prolonged outage prevents retries, both vouchers can
expire unpaid. A literal limit of one unresolved ETH lease rules out
this overlap. No public service, transaction policy or price changed in
this experiment.

## A bounded option for an already-funded buyer

Assume a single operator process holding the existing directory lock,
an intact durable journal, a dedicated signer and the operator's trusted
canonical RPC as in the [operator guide](eth-operator.md). Consider two
four-tick leases A and B.

1. Allow consideration of B only after A's opening is safe and its full
   collection has a successful canonical receipt. Match the journal hash,
   receipt block hash and transaction index, latest closed state and four
   paid ticks. Verify A's original funded terms at safe. Require the
   contiguous signer journal and latest and pending nonces all agree on
   A's nonce plus one. Missing, pending, reverted or contradictory evidence
   closes admission. Keep A pending until normal safe confirmation.
2. Keep ordinary offers suspended. Add a separate, fresh indication
   restricted to [buyers already checking their deposit](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/buyer/eth-payment.ts).
   Preserve every installed pin. Simply dropping `early_ticks` fails
   [offer validation](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/inference-offer.ts).
   Recheck at the control socket and again under the job lock. Reject
   `fundingTx` for B. Require the usual secret, matching safe and latest
   lease, fresh head and at least 3,600 seconds remaining. Check both
   deadlines for time to finish the stream and submit.
3. Charge all historic signed ceilings, including A, plus one worst-case
   0.002 test ETH allowance for B against the lifetime 0.02 limit. Require
   latest balance for B and safe balance for A's ceiling plus B. Count
   the allowance from B's durable admission until it is replaced once by
   B's signed ceiling or retired unsigned. Never release a signed ceiling.
4. Publish B's predecessor and allowance with zero credit in the same
   one-use directory rename. Keep the nonblocking GPU lock only for
   admission and streaming. If Solana wins, publish nothing. Keep one
   active stream, no waiting line on the GPU and no third ETH admission.
   This preserves exclusion. The lock gives neither chain guaranteed turns.
5. Serialize settlement in predecessor order on disconnect **and restart**.
   Exclude the active stream from collection. Only A can retry its original
   transaction. Never collect a partial B while it can still earn more.
   Persist B's latest cumulative voucher before acknowledging it. A lost
   acknowledgment or crash leaves only settlement work. Never replay
   computation. Retire a disconnected zero-tick B without signing.
   Recheck capacity and the submission margin before signing B after A
   settles. Freeze on ambiguous outcomes. In particular, the existing
   `issued()` skips an expired unused nonce. To forbid signing different
   bytes at any previously signed nonce, quarantine that case even after
   safe expiry. Absence from one RPC cannot erase a prior signature.

## Offline check

A temporary Python subclass against revision `18f25ba76` exercised the
real grant authentication, capacity check, directory publication, hard-link
lock, voucher verification and receipt reconciliation with synthetic
lease and RPC responses. The first collection was at block 10 with the
safe head at 9. The stock gate refused B. The experimental gate accepted
a safe B and acknowledged four groups. Reopening the directory recovered
the fourth cumulative voucher. No signer, network, GPU or service was used.

The probe refused a missing receipt, unpaid latest state, pending nonce
ahead, mismatched safe terms, second early grant, insufficient balance,
budget exceeded by one wei, Solana-held lock, duplicate B and third lease.
**Counterexample** — directly calling stock `collect(B)` reached a trap
at the signing call while A was still unsafe. Latest and pending nonces
can agree before safe confirmation. Checking A first kept B unsigned.
Advancing safe to block 10 retired A and left B eligible. A production
test still needs real reorgs, crash injection around publication and
acknowledgment, browser offer races and continued reconciliation during a
slow stream. The probe exercised a single ordered pair.

## What the worker paid

For the linked Sepolia claim, 491,378 gas at 11,943,440 wei per gas cost
5,868,743,660,320 wei. Four ticks earned 4,000,000,000,000 wei. The
**shortfall was 1,868,743,660,320 wei** before compute. The buyer paid
separately to open the channel. This is a different receipt from the
[earlier safe-start run](fi-operations.md).

The worker could afford at most 8,140,372 wei per gas on this sample.
The 0.01 gwei tip alone cost 4,913,780,000,000 wei. Assuming the same
1,943,440 wei base fee and gas use, a 0.005 gwei tip would have cost
3,411,853,660,320 wei total, leaving 588,146,339,680 wei before compute.
Test inclusion delay and partial claims before adopting a lower tip.
A slower transaction can block the signer through expiry. Any fee change
must preserve old journal retries by recording the original fee terms and
using the legacy defaults for older entries. A smaller tip leaves the
1 gwei maximum and lifetime reservations unchanged. At the observed fee,
covering gas alone instead takes 1,467,185,915,080 wei per tick. The
[contract price](../../dreggference/evm/script/InferenceLease.sol) is
immutable, so repricing would require a new deployment and buyer pins.
