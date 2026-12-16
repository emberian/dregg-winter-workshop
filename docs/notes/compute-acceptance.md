# Encrypted orders under interruption

16 December 2026 · private workshop · pinned Ternary Bonsai 2B PTQ1 · R1 Everyday80 · D12 Pool5

**Keep the pilot private.** One normal customer command completed after
the original compute process died on hbox and a replacement ran on
persvati. The two operators signed their own bids. The replacement kept
its key and its earned voucher on persvati. The fixture wallets and
ordered ledger still ran on hbox. This demonstrates less dependence on
the first provider, without establishing independent financial custody.

## Questions for a review

Before running a test, predict which evidence the next process must
recover, which party can provide it, and which irreversible effect would
be wrong. Then change only one observation. These are useful paired
cases for a new reviewer.

| Cases | Tempting rule | Distinguishing observation and required outcome |
|---|---|---|
| Before / after final mailbox delivery | Require the buyer to see ACK 4 | A verified answer and the exact authorized fourth voucher survived. Redeliver identical bytes if the worker has three. Reconcile if it has four. Both close once at eight. |
| Before / damaged / forged | A hash match proves delivery | The damaged pin fails. Changing the output **and** recomputing its pin passes the hash comparison but fails independent token replay. Both hold at the prior mailbox tick without settling it. |
| Missing / oversize wallet reply | An invalid response means the spend failed | The first-spend record exists. Recover the same 32-byte terminal, even if the first response was 33 bytes. Never authorize another debit from that observation. |
| Finish / twice | No more replacements means no more payment | Kill after 29. The first worker earned two. A replacement completing 72 earns six. A replacement killed after 25 of its own projections earned two. The latter yields no token and no third lease. |
| Operators offline / roster missing | A replay needs the original workers | The buyer's confirmed terminal, opening, authorization, signed award, result and trusted public pins suffice with the ledger. Missing or substituted pins must fail. |
| Rejected input / new sample | A directory without an initial lease means a new sample | Retrying an empty directory after an invalid prompt cannot silently buy a different generation. Require explicit input. |
| Restart / admission replay | In-memory deduplication is sufficient | Death erases the set. The [operator journal](compute-resident.md) fences the same leaf before the first registration ACK, including across two racing processes. |

One disagreement changed the model. It initially held the second
operator's earned tick in the double-loss case. The decisive facts
were a verified group, the matching authorized and earned frame, and
a confirmed disconnect. None authorize a third lease. Preserve the
counterexample even if both implementation and model later change.

## How to review a change

Start with a prediction, before opening the expected trace. Who has the
last verified answer, who has the latest authorization and what has the
ledger already accepted? Ask a second reviewer to make a different
plausible rule fail with the smallest change in event order. A useful
regression test must show which effect is forbidden, even if both
branches eventually produce the same text. A discrepancy between the
model and the node is a question about the contract. Inspect the records
on both sides before changing either expectation.

## What ran

On hbox the [driver](../../scripts/check-compute-acceptance) runs
the [terminal cuts](../../scripts/check-order-cuts) and
[two-signer orders](../../scripts/check-split-order). Each customer
invocation controls the entire lifecycle. The harness intercepts actual
bytes or terminates the worker. It checks reply equality and ledger
history on a second invocation. The two-signer tests stop both signers
and move both operator job directories offline before that invocation.

The [13 aggregate observations](compute-cuts.jsonl) can be checked
without the machines. Each row describes a decision, so several rows
can belong to one purchase. The [model](compute-recovery-model.md)
does not invoke the implementation. It checks 4,520 modeled outcomes,
ten pairs indistinguishable to the worker, 72 two-lease continuations
and nine intentionally incorrect decision rules. The admission tests
separately reject three counter mutations. These counts are not counts
of live orders or a proof of crash safety.

```sh
scripts/compute-recovery-model
scripts/compute-recovery-model --policy proposed --trace docs/notes/compute-cuts.jsonl
```

With the [local environment](compute-automatic.md#configure-once), a
current worker supporting both admission options, and no other active
user of the sketch directory, run the suite in a fresh private directory.

```sh
swarm-build taskset -c 4,5 scripts/check-compute-acceptance acceptance-1
```

On hbox all seven encrypted orders and their recovery controls completed
in 119.91 s with peak process RSS 2,352,356 KiB, excluding GPU memory.
Two independently launched runs yielded the same aggregate rows after
sorting. GLM and Kimi reviews motivated the oversized-reply control,
testing a recomputed but incorrect result hash, and checking signer
restart behavior. In this design receiving a voucher changes the mailbox.
Only the later wallet transition spends the nullifier.

Only aggregate records belong in source control. The test directory
contains private signing material, payment authorizations and model
inputs. The extractor checks the logs against retained checkpoints,
committed ledger hashes and saved answers. Counts alone cannot
authenticate any of those facts.

## The cross-host run

The [reproducer](../../scripts/check-host-order) uses two preconfigured
private SSH hosts and Unix-domain socket forwarding via the coordinator.
Each argument is an absolute path on the corresponding **remote** machine
to a trusted shell file exporting WORKSHOP_ROOT, the model and executable
paths from the local guide. The operator needs PRIVATE_PURCHASE for its
signer, DPW_LIVE_WORKER_BIN, DREGG_BONSAI_2B_GGUF and
scripts/compute-private-link. Use the same protocol revision on both
hosts. Each host creates fresh private state.

```sh
scripts/check-host-order /path/on/hbox/buyer.env /path/on/persvati/operator.env
scripts/check-host-order /path/on/hbox/buyer.env /path/on/persvati/operator.env cut
```

The initial operator used Vulkan packing and CPU scan on hbox. A separate
supervisor killed it after 29 verified replies. The two fixture operators
offered three and one slots per tick respectively. The [signer](compute-signers.md)
on persvati held the winning leaf. The [private socket](compute-admission.md)
began at absolute matrix 24, QAUTH 25, relative credit zero. The buyer
rebuilt 24 projections locally and repeated the five beyond the last
voucher. The replacement used CPU packing and scan. Each newly credited
group required the actual voucher at the operator. Its final voucher
matched the buyer host's copy byte for byte by digest.

| Observation | Measured value |
|---|---:|
| Remote encrypted projections verified | 29 + 72 |
| Operator quote earned and withdrawn | 2 + 6 |
| Buyer change plus refund | 124 + 8 |
| Vault | 250 → 248 → 242 |
| Generated token IDs | 11751 → 13 |
| Successor DPW traffic in / out | 1,759,304 / 3,335,369 B |
| Successor DPW frames | 146 |
| End-to-end wall time, two runs | 42.28 s and 44.73 s |
| Second buyer-side max RSS | 2,318,716 KiB |

These are single observations with two CPU threads per heavy job and
warm workshop build artifacts. DPW traffic excludes signer RPC, SSH
framing and wallet work. The second run used the checked-in launcher.
After moving both worker directories aside, stopping the signers and
closing the transports, repeating the customer command returned identical
bytes and an unchanged market head. Unsetting the roster then failed.

### Does final recovery still require a live signer?

In the optional cut run, wait until the remote signer accepts the last
voucher and the local mailbox has synced the same bytes. Before ACK 3
reaches the replacement buyer, take both forwarded socket paths offline
and end the buyer's input. Replay must succeed without issuing another
activation or contacting the remote signer. Without that exact mailbox
copy, the controller still requires remote acceptance before it advances
local credit. This distinction relies on the trusted coordinator writing
its replica only after the external signer acknowledges. The replica
is not a standalone signed receipt of acceptance.

The cut run completed in 46.16 s. The buyer process saw EOF, the
controller reopened the saved result and authorization, and the node
reported recovered tick three on the successor. Persvati retained the
same voucher digest. Hbox withdrew six exactly once after the original
two. This test removes new connection paths, not established connections
or the ability to read local disk. It does not cover loss between remote
acceptance and the coordinator syncing its copy.

## Why this is still a private pilot

* The trusted supervisor checks funding. The remote worker sees a held
  reservation and a fresh admission, without its own independent funding
  observer. The first worker still shares an administrative host with
  the buyer. SSH forwarding establishes a trusted test path. Public
  discovery, transport-bound activation and independent administration
  remain open.
* The signer prevents conflicting holds for one request. It cannot prove
  available capacity across different requests. Clock, payout PRFs and
  withdrawal destination remain fixtures. The operator retained a valid
  voucher but did not perform an independent remote wallet exit.
* The customer's terminal checkpoint is checked against the first spend
  on the same ordered ledger. It cannot repair ledger rollback. A saved
  result with no final authorization is still insufficient. If the
  controller cannot reconstruct an unambiguous authorization, it stops.
  There is no atomic exchange guarantee or automatic pre-voucher refund.
* The host run tests one direction and fresh compute processes. The
  [resident controls](compute-resident.md) separately cover admission and
  restart isolation. Concurrent encrypted workloads, key and buffer
  isolation under sustained load, end-to-end reversed host roles and
  a provider without access to the buyer's host still need direct tests.
