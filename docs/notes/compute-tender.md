# Who completes a paid encrypted token after a worker dies?

16 December 2026 · private hbox · pinned Bonsai PTQ1 2B · R1 Everyday80 · D12 Pool5

**Award the remaining 48 projections as one two-tick lease.** The two
fixture operators now sign bids at the same price. Reversing their
advertised slots per tick changes which identity completes the job.
The other bidder is the original provider offering a fresh process.
The signing keys match the keys pinned for encrypted stream receipts.

## The four conditions

Each condition ran the [private build and environment](compute-handoff.md#reproduce)
on Linux with a warm private sketch, fresh buyer and operator processes
and new directories. A loopback relay in front of the operator added 20 ms
or 0 ms of round trip to registration frames only, with registration
windows of 1 and 16. The 20 ms runs used suffix slots `3,1` and the
0 ms runs `1,3`. Both zero-delay runs exercised the replacement-first
withdrawal order. Hbox used Rust 1.99.1, compatible
warm SDK dependencies, two CPU threads and a Vulkan RX 6750 XT with CPU
scan. The driver used local test assets only.

## What is authenticated

The [controller](../../dreggference/crates/dreggference-sdk/examples/private_purchase/handoff.rs)
checks the authenticated funding snapshot, opening, 72-byte authority
and exact authorized tick two from the buyer after SIGKILL at receipt 53.
It moves the original operator directory aside. Five uncredited projections
are repeated, while the buyer reconstructs the paid 48 locally.

The [tender](../../dreggference/crates/dreggference-sdk/examples/private_purchase/tender.rs)
commits to the old leaf, original authority, voucher digest, fixed input
and local prefill selection with a fresh nonce. Both signed offers bind
the request, registered model, R1 computation policy, remaining groups,
asset, buyer, scope and expiry. The SDK ranks the two ML-DSA-44 bids.
The winner signs the SDK reservation over the selected offer, exact
new channel commitment, terms, finish and activation deadline. The
controller rechecks the saved award before committing the funded
ledger and before starting service. File and directory syncs precede
the debit. A second award cannot consume the same buyer change.

The private award is 10,452 bytes including a 32-byte nonce, two signed
offers and the reservation signature. The combined file stays with the
job. A fresh process can reconstruct it before or after withdrawal with
`DREGG_PREFIX_JOB` pointing to the original buyer directory and
`DREGG_MARKET_ROOT` pointing to the same trusted ordered market.

```bash
"$PRIVATE_PURCHASE" audit "$suffix_dir" <a.pin
```

The audit reopens both ledger snapshots and recomputes the winner from
the saved signed bids. It never reissues the reservation. A changed nonce,
each damaged bid, changed reservation signature, truncation and trailing
bytes all failed with no output or head change. Wrong checkpoint, second
spend of change, wrong withdrawal wallet and swapped channel also failed.

## Money and generation

The controller spent 130 change into **four** reserved quote and 126
fresh change. The original worker earned four and the selected successor
earned four. Buyer custody found live 126 and six refunded from the
initial lease. The exhausted successor has one output and no refund.
The vault went 250 → 246 → 242. Both exits survived an interrupt and
repeated acknowledgment. The [renewal test](compute-renewal.md) also
ran on both shapes after two evictions each. The single-output renewal
took 1.17 s and a retry 42 ms.

The buyer checked 53 then 48 encrypted receipts. The final result matched
the local transcript and independent replay, 11751 → 13 (“ Paris.”).
No change to the paid group size, greedy decoding or token boundary.

## Trust and next decision

The fixture controller holds both signing seeds, fixes the clock at 450
and supplies the two speed forecasts. It simulates signed capacity
acceptance without operating an independent queue. A restarted process
can check the award. A controller crash after debit and before delivery
still needs separate recovery. The old compute worker dies while its
mailbox survives. The private socket, browser and live service have no
new suffix admission contract. An actual network rollout would need
provider-owned queues and signing, acceptance of one authenticated
activation per channel, and recovery of ambiguous voucher delivery.
A buyer can still withhold the last voucher. The GGUF loader pins the
model and packed checks verify encrypted replies under their own
assumptions. The award provides no public execution proof.

GLM and Kimi reviews focused the checks on both bid orders, durable
reconstruction, failed registration windows and setup costs. See the
[latency experiment](compute-floor.md) for scope and results.
