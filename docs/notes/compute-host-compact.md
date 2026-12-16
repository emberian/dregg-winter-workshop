# What could the second operator collect without the buyer?

16 December 2026 · private hbox and persvati · Ternary Bonsai 2B PTQ1 ·
R1 Everyday80 · D12 Pool5 · test assets only

**Persvati collected six quote using its own wallet.** It retained its own
channel opening and exact voucher, received a compact tree witness over a
direct private iroh connection and produced both proofs locally. Its
wallet secret stayed on persvati. Hbox later collected two. Reopening the
buyer twice produced the same tokens [11751, 13], the same 132 remaining
and no new ledger transition. The earlier [host experiment](compute-acceptance.md)
had performed both exits on hbox.

## Predict before running

[Predictions](compute-exit-model.md) were recorded at 0cf238d11 before
the independent reader inspected the implementation. Start with these
pairs. Ask what the other participant can still know before consulting
the trace.

| Change one fact | Prediction | Check |
|---|---|---|
| Operator has the signed voucher but loses its own opening | No new payment | A fresh command failed. Restoring the opening allowed intent creation. |
| Same numeric operator ID, fresh different wallet | No payment | A valid independent wallet for 45 could not open the funded lease. |
| Process stops after signing vs host stops after commit | Both callers see no receipt. Only the second has spent. | Zero then one new transition. Both retries use the same signed intent. |
| Another operator moves the head | The first spend still identifies the original terminal | Retry with no proof cache returned the same pin. Omitting the intent failed. |
| Partial credit vs confirmed payout | Only confirmed closure can retire a partial reservation | Restart after intent and after a lost response kept the seat occupied. Restart after verified payout made it available. |
| Valid data record vs complete stream | Authenticating one record says nothing about whether more follow | A missing, corrupt or wrong-position end marker failed the adapter tests. |

The final variant restarted the hbox signer after the partial exit. It
compared the release marker byte for byte with the original seat and
required vacancy. The signer then accepted a new reservation on a
different local test ledger. The launcher deliberately stopped before
its first projection, leaving that test reservation active. A late payout
retry for the first order returned the original receipt, left the new
seat unchanged and wrote no new release marker. That second synthetic
interruption is excluded from the first order's accounting.

The [aggregate trace](compute-wave6.jsonl) separates ten remote payout
observations from eleven local signer observations. The model also ran
260 modeled withdrawal observations, rejected 780 changed effects and
exercised 48 reservation restart schedules. These counts are distinct
from the number of actual jobs.

## Who held what

* The initial operator on hbox used Vulkan packing and CPU scan. The
  harness terminated it after 29 verified projections, leaving one paid
  group. Its wallet retained the two-output claim with a buyer refund.
* Persvati signed the successor grant, retained a fresh opening and
  verified its own cumulative vouchers. The [activation protocol](compute-link.md)
  requires matching grant credentials and fresh challenges. The C++
  [admission journal](compute-resident.md) independently fences leaf reuse.
  The CPU successor started at projection 25 with zero local credit,
  recomputed five uncredited projections and finished 72. Three ticks
  exhaust the new lease, with a single output. The worker counted
  146 DPW frames, 1,759,304 bytes in and 3,335,369 out. Counts exclude
  SSH, link authentication and settlement traffic.
* The customer command stopped pending payout with empty stdout and
  status 75. Both signers stopped. The test supervisor moved the buyer
  files and local operator mirrors aside before either claim was made.
  The host had the ledger, public grants and signed final decisions.
  The supervisor explicitly started the wallet commands. This is an
  acceptance test for independent participants, not an unattended
  deployment manager.
* The private funding host stopped immediately after committing 45's
  payout. The restarted endpoint had the same descriptor. The recovered
  terminal matched the committed history before and after 43 withdrew.
  Only public endpoint descriptors, public wallet data, voucher hashes
  and ordered commitment pins are used by the payout coordinator.
  The account on hbox still administers the first operator and host.
* A separate Python reader checks the four local snapshot digests and
  append order, grant positions, exact authorization against each
  operator's voucher digest, decision bindings, nullifier insertion,
  withdrawal deltas, refund shapes and buyer receipts. It found
  250 → 244 → 242 and withdrawal order 45 then 43. Rust verifies the
  cryptography. The reader cannot prove public finality, host honesty
  or that the operator physically executed a specific model.

## Run the controls

Use [the private binary setup](compute-automatic.md#configure-once) with a
current journal-capable worker, short private directory paths, two threads
and the pinned model. The workshop used scoped Rust 1.99.1 builds against
warm compatible dependencies and a warm buyer sketch.

```sh
scripts/compute-exit-model
scripts/compute-exit-model --trace docs/notes/compute-wave6.jsonl
scripts/compute-link-test
export DREGG_TEST_OPERATOR_WALLETS=1
for mode in finish twice; do
  swarm-build taskset -c 4,5 scripts/check-compact-order "trial-$mode" "$mode"
  scripts/compute-exit-model --order "trial-$mode"
  swarm-build taskset -c 6,7 scripts/compute-retention "trial-$mode" "retain-$mode"
done
```

The two local outcomes were 2 + 6 with a delivered token and 2 + 2
with no token or third lease. The second buyer recovered 136. Both
orders exercised signer restart and cold payout replay. The independent
[wallet evidence experiment](compute-retention.md) ran 23 checks per
operator per order. Keep the 41-byte private wallet alongside the 6,943
bytes of operator records and the trusted endpoint pin. After confirmed
commit the matching 2,420-byte intent can recover the receipt without
the half-megabyte proof cache. Do not discard the cache while the
outcome is unresolved. These are measured receipt dependencies only.

For the [cross-host test](../../scripts/check-host-compact), configure
the same private SSH aliases as [the earlier run](compute-acceptance.md).
Each argument names a trusted remote shell file exporting WORKSHOP_ROOT,
MARKET_NODE, PRIVATE_PURCHASE, DPW_LIVE_WORKER_BIN and DREGG_BONSAI_2B_GGUF.
Hbox additionally needs PRIVATE_BUYER and PRIVATE_SKETCH_DIR. Install
the scripts under WORKSHOP_ROOT on both hosts. Supply a private IPv4
address on hbox reachable from persvati. The coordinator runs on the Mac.

```sh
scripts/check-host-compact "$HBOX_CONFIG" "$PERSVATI_CONFIG" "$PRIVATE_HBOX_IP" >events.jsonl
scripts/compute-exit-model --trace events.jsonl
```

The ten payout observations matched on four independent launches with
fresh identities, including the final seat-reuse variant. One timed run
took 81.46 s including provisioning, deliberate crashes, proof generation,
private SSH coordination, retries and independent replay. This is not a
latency target. The final customer command stops pending collection.
The test supervisor starts the independent operators, moves the buyer
files, induces the host crash and reopens the buyer. The wallet commands
run under their respective roles. There is no automatic public scheduler.

The GLM and Kimi reviews changed two tests. Checking only release file
size would accept a zero-filled marker. Checking only the last received
MAC would accept a valid prefix followed by truncation. The live rebooking
test and the [authenticated close controls](compute-link.md) now exercise
both distinctions. The pin for the initial private QUIC endpoint is still
provisioned over trusted SSH.

## Decision and limits

Keep testing privately. The signer and wallet are separately invoked,
but use plaintext workshop credentials. SSH supplies confidentiality and
initial pin distribution. The session MAC establishes shared grant
possession. Public discovery, independent funding finality, dynamic time,
withdrawal destinations and protection from privileged directory rollback
remain open. The [seat](compute-seats.md) limits accepted reservations.
It does not establish GPU quiescence or multi-tenant memory isolation.
No test here resolves a buyer's malicious refusal to authorize final
delivery. The next independent rehearsal should reverse host roles and
replace the trusted funding observer before expanding access.
