# Replacing an encrypted Bonsai worker mid-token

**16 December update.** The [signed suffix tender](compute-tender.md) now selects the operator and reserves exactly four. The measurements below describe the original fixed assignment at 7f3254852.

15 December 2026 · hbox RX 6750 XT · R1 Everyday80 · local Pool5 D12

**Resume from the paid group boundary.** One auction, one buyer, two
different provider keys and two withdrawals. A forced worker loss at 53
cost five extra remote projections and no extra service ticks. A complete
restart would require 149 remote projections and six ticks in total.

## Reproduce

Build the private_step, private_purchase and earned_exit examples and the
loopback operator as in [the hbox setup](compute-hbox.md). Export absolute
paths PRIVATE_BUYER, PRIVATE_PURCHASE, EARNED_EXIT, DPW_LIVE_WORKER_BIN,
DREGG_BONSAI_2B_GGUF and PRIVATE_SKETCH_DIR. Use a warm private R1 cache,
the pinned Ternary-Bonsai-2-2B-PTQ1_0.gguf and fresh private output directories.
The measurements used scoped Rust 1.99.1 builds with compatible warm workshop
dependencies, two CPU threads and Vulkan packing with CPU scan.

```bash
export DPW_STREAM_CPU_SCAN=1 DPW_FHAT_CACHE_MB=10240 DPW_WINDOW_BLOCKS=12
swarm-build taskset -c 4,5 cargo test --locked -j2 -p dreggference-node \
  --test native_r1 -- --ignored --exact native_r1_partial_second_group
cargo test --locked -j4 -p dreggference-sdk --example private_purchase -- \
  tender::tests::reopened_award_rejects_any_changed_byte
```

The first runs a paid cut, a replacement worker and both independent
withdrawals. The second reopens a saved suffix award and refuses a
changed nonce, signed bid or reservation signature, a truncated award
and trailing bytes. See also the
[funding checks](../../dreggference/crates/dreggference-sdk/examples/private_purchase/handoff.rs).

## What survived

1. Buyer 42 receives 140 quote and reserves ten for worker 43.
   The controller drops two ACKs per voucher. After 53 verified projections
   it kills the compute process with SIGKILL and waits for confirmation.
   Query 54 fails with a broken pipe. Two cumulative ticks cover 48
   projections at two quote per tick. There is no token publication.
2. Put the original worker directory aside. From the buyer's retained
   opening, authorized frame and 72-byte independent authority, verify
   the funding snapshot, channel, tick and amount. Spend the original
   130 change into a ten-unit channel for worker 45 and 120 change.
   The sealed memo is last in that immutable funding snapshot. The wallet
   requires one matching live note at the original channel index plus one.
3. Reconstruct the first 48 projections locally from the fixed input.
   Fresh masks, signing key and encrypted session cover positions 49–96.
   The loopback credit file carries the absolute group cursor 2→3→4.
   The new channel earns only relative ticks 1 and 2. A local prefill
   selected 11751. The suffix produced continuation 13. Check 48 receipts,
   one key upload, CPU bit parity and the full transcript before publishing
   the result and releasing the last voucher. Independent replay read
   [11751, 13], “ Paris.”. No KV state crossed between workers.
4. Both operators separately reopen and withdraw four units. Interrupt
   each withdrawal after the signed response, then retry with the retained
   authority. Retry the first again after the second exit. Terminal pins
   match and the head stays fixed. Vault 250 → 246 → 242. Buyer custody
   verifies the spent 130 note, live 120 note and two live six-unit refunds.
   The buyer keeps 132. No replacement auction was needed.

## Observations

One original-first run took 33.58 s including negative controls, replay,
claims and withdrawals. GNU time reported max RSS 2,331,144 KiB, a process
maximum excluding total simultaneous memory and GPU residency. The auction
took 543 ms. Fresh workers used a warm buyer cache.

| Measurement | Original | Replacement |
|---|---:|---:|
| Funding | 1.507 s | 2.534 s |
| Buyer and worker through disconnect | 10.908 s | 8.344 s |
| Verified remote projections | 53 | 48 |
| Completed query / response bytes | 1,191,383 / 2,310,984 | 1,085,712 / 2,073,216 |
| Key upload bytes | 118,784 | 118,784 |
| Claim package bytes | 267,881 | 262,617 |
| Withdrawal proving | 1.283 s | 1.231 s |

A separate replacement-first run passed in 25.20 s at 2,330,804 KiB.
These single runs do not establish an ordering advantage.
The failed send added 15,195 bytes to the buyer's attempted-query counter.
These are protocol counters excluding registration and framing. Timings
include CPU audits. A wrong amount, malformed buyer checkpoint, second
successor spending the same change, wrong worker and wrong channel each
returned an ordinary error with empty stdout and an unchanged market head.

## Boundary

GLM and Kimi review motivated explicit change reuse, setup counts, refund
checks and pre-publication assertions. Fresh encryption and a new leaf
change ciphertext and result bindings. Exactness concerns verified arithmetic,
generation transcript and output. The loader pins public weights. Packed
checks validate the encrypted answers under their assumptions. There is
no public proof of a particular physical execution.

The controller and local ledger are trusted, with fixture identities,
a fixed prompt and one permitted replacement. The compute subprocess
dies while the mailbox and controller survive. Moving a directory exercises
independence from its original path, without OS-level tenant isolation.
The controller picks worker 45 directly. The production private socket
does not yet authenticate a suffix descriptor or auction the suffix.
A buyer can still withhold the final voucher after delivery. Admission
exposure is [per lease](compute-fair.md). Before generalizing, bind the
paid position, model, generation, old and new leaves and retry limit in
an authenticated grant, and test ambiguous delivery at that boundary.
See [buyer economics](compute-crossover.md) and [registration costs](compute-floor.md).
