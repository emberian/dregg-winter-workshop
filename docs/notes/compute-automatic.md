# One encrypted order with automatic worker recovery

16 December 2026 · hbox · pinned Ternary-Bonsai-2-2B-PTQ1_0.gguf
· Vulkan RX 6750 XT, CPU scan · R1 Everyday80 · local D12 Pool5

With matching workshop binaries configured, submit one order. The
[native R1 path](native-r1.md) now runs the Bushel and D12 checks for
ordinary noncompact managed orders. Invoke the Rust command directly.

```sh
"$MARKET_NODE" buy-encrypted "$PWD/order-001"
```

The [node](../../dreggference/crates/dreggference-node/src/market/encrypted.rs)
runs the initial purchase, settles its verified work,
selects a successor if necessary, settles the remaining work and verifies
the result. The private directory identifies the order. To retry after
an interruption, use the **same directory**. A new directory starts
a new purchase with its own local fixture ledger.

Supply [private UTF-8 text or exact token IDs](compute-prompts.md) to buy
one greedy continuation after local prefill. With no input on a **new**
order the sample uses five fixed tokens. Its result on stdout includes
`"tokens":[11751,13]` (“ Paris.”), the pairs of worker IDs and quote
amounts, and the private result path. All other output is diagnostic.
The buyer keeps 132 of 140 quote. Neither remote buyer mode nor the
browser acquires automatic failover from this command.

## Configure once

Use [the private worker build and model](compute-log.md#reproduction)
and [hbox settings](compute-hbox.md#check-the-whole-path). Set absolute
paths DREGG_BONSAI_2B_GGUF, DPW_LIVE_WORKER_BIN and PRIVATE_SKETCH_DIR.
Keep the sketch directory exclusive and the whole order private.
Use compatible versions of the helpers as a set.

```sh
umask 077
export RAYON_NUM_THREADS=2 SWARM_MEM_MAX=10G
swarm-build cargo build --locked -j2 -p dreggference-node --bin market-node --example private_step --example confidential_buyer
swarm-build cargo build --locked -j2 -p dreggference-sdk --example private_purchase --example earned_exit
debug=$(cd "${CARGO_TARGET_DIR:-target}/debug" && pwd -P)
export MARKET_NODE="$debug/market-node"
export CONFIDENTIAL_BUYER="$debug/examples/confidential_buyer"
export PRIVATE_BUYER="$debug/examples/private_step"
export PRIVATE_PURCHASE="$debug/examples/private_purchase"
export EARNED_EXIT="$debug/examples/earned_exit"
```

## Decisions the node makes

* Lock the private order, validate the pinned model before the first
  debit, and record each lease start before launching its helper.
  Concurrent buyers cannot both control one directory.
* [The buyer](../../dreggference/crates/dreggference-node/examples/private_step.rs)
  reports exit 74 only for a disconnected encrypted query with exactly
  one outstanding projection and no rejected checks or slash evidence.
  A clean break between complete voucher frames must agree with both
  the durable worker mailbox and buyer authorization, on a live leaf.
  The last voucher follows verified result publication.
* For one to three earned ticks, prove and withdraw the first payout.
  Recheck that settlement against the authorized tick. Run the
  [signed two-bidder tender](compute-tender.md) for exactly the
  remaining groups. Reconstruct the paid prefix locally, then use
  fresh encrypted work starting at the next unpaid matrix. Only one
  successor is permitted. No worker KV state is transferred.
* Persist agreed progress before the randomized withdrawal proof. A
  restarted node can finish that proof without requesting inference
  again. Recover a lost wallet acknowledgement once when the ordered
  ledger already records a spend. Check the terminal against the
  channel's first spend, reopen buyer refunds and change, check the
  funded leaf against the result, replay the continuation independently
  and publish complete.json without overwriting a conflicting answer.
  A repeated purchase still revalidates the records.
* Direct helper calls have a ten-minute deadline and bounded response
  reads. The private local account, ledger history, clock and fixture
  keys remain trusted. The ledger and helpers must stay available for
  recovery. Do not restore uncoordinated copies of the order.

## Evidence

The test harness [kills the actual C++ worker](../../scripts/compute-break-worker)
through a Linux PID descriptor immediately before the next projection.
Only that harness knows the injection position. No test script chooses
a lease, calls a wallet, supplies a payment checkpoint or drives recovery.
The SDK and node used scoped Rust 1.99.1 builds against compatible warm
artifacts on hbox. Timings below are single observations of the initial
node integration, before adding model preflight, process bounds and the
extra uninterrupted balance check. They exclude a second command.

| Loss after | Paid groups | Remaining remote projections | Quote earned | Wall |
|---|---:|---:|---:|---:|
| None | 4 | 0 | 8 | 13.89 s |
| 29 | 1 | 72 | 2 + 6 | 22.43 s |
| 53 | 2 | 48 | 4 + 4 | 22.19 s |
| 83 | 3 | 24 | 6 + 2 | 21.96 s |

Each row returned the same tokens. Reopening those payment shapes
confirmed the buyer's 132 and vault 242. One- and three-tick successor
claims also survived two evictions each on isolated forks. The final
53-loss test took 24.86 s including concurrent exclusion, loss of the
first wallet reply and a second submission via an alternate spelling
of the path. Peak process RSS was 2,330,988 KiB, excluding GPU residency.
The completion bytes and market head were unchanged on replay.
Nine launcher tests passed.

```sh
for case in full 29 53 83 restart early invalid; do
  swarm-build taskset -c 4,5 scripts/check-automatic-order "test-$case" "$case"
done
```

The restart case stops the first prover after both parties saved
progress. Reissuing the customer command completes without a second
worker launch. At 11 projections there is no voucher. The node refuses
a second debit even on retry. A corrupt answer at 54 produced
StreamRejected and no replacement.

## Remaining failure boundary

[The follow-up suite](compute-acceptance.md) adds a second-loss payout,
reconciliation of a saved final voucher and replay with both providers offline.
An interrupted start with no agreed state, no first voucher,
invalid computation or contradictory records still require
separate reconciliation. Keep the whole directory. No automatic refund,
new purchase, adjudication or guarantee of payment beyond the highest
delivered voucher is implied. A crash between publishing the answer
and delivering its voucher remains a fair-exchange gap. The default local
controller signs fixture bids itself. External signing is opt-in. Independent provider discovery,
remote capacity enforcement and public settlement are separate work.
