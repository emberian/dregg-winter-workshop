# Check a funded encrypted Bonsai run offline

The workbench checks the **full** run in [the compute log](compute-log.md#measurements-and-cuts).
It can detect inconsistent sizes, counts and payments. An invented but internally
consistent log could pass. No public signed answer or claim packet accompanies
those measurements.

## Export a summary

Use Node 22.18 or later. From the workshop root, check the published measurements
and exercise the log parser with its built-in tests.

```sh
node dreggference/web/scripts/inference-receipt-check.mjs
```

An operator who has already run [private_purchase full](compute-log.md#reproduction)
can supply its complete stderr locally. Use the current example with the 16 claim
mutation checks and ordinary collection enabled. Keep the source log private.
The exporter reads stdin only. It never scans a directory or opens a wallet.

```sh
node dreggference/web/scripts/inference-receipt-check.mjs --export < full.log > summary.json
```

Only use the output on success. In **Paid inference → Finish the job**, choose
**Open a summary**. The browser accepts a small JSON object with the fixed
`DreggFi/Bonsai2B/Full/v1` identifier and numeric counters. Keep the log,
outbox, voucher, key, opening, sketches, exit pins and private ledger files
out of the browser. The exporter discards all names, paths, timings and
token IDs. The run type itself identifies the fixed public example.

The [exporter](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/inference-receipt-check.mjs)
requires one uninterrupted job. It checks the [buyer's](../../dreggference/crates/dreggference-node/examples/private_step.rs)
ordered matrix names, cumulative byte counts, receipt and decryption counts,
zero additional tab payments and final reference comparison. It also checks
the [controller's](../../dreggference/crates/dreggference-sdk/examples/private_purchase.rs)
four acknowledgements, last saved tick, claim sizes, rejection controls and
final split. The exporter derives the number of sends from the two reported
losses per acknowledgement. A restart, cold exit, concatenated logs, changed
log format or interleaved partial lines can cause rejection. The historical
measurements in the browser come directly from the public table. The parser
tests use in-memory inputs shaped like the Rust diagnostics.

## Recompute the totals

The [browser](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/flows/inference-receipt.ts)
uses the [2B dimensions](../../hfhss/crates/bonsai-model/src/config.rs)
and [fused layer order](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs).
There are 18 linear attention layers and six full attention layers. Each
has four matrices. For one input row the [packed format](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs)
uses 58 bits per value. The [client counters](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu.rs)
include 347 bytes per request for framing and authorization and 40 per response
for shape and root. One shared key adds 118,784 bytes. These counters omit
outer transport framing and worker signatures.

Each 24 answers earn two units. Four distinct vouchers explain the 8 / 132
split. The 12 sends account for 1,296 bytes despite only four payments.
The [claim writer](../../dreggference/crates/dreggference-sdk/examples/private_purchase/cold.rs)
adds 208 public statement bytes, 64 digest bytes, three batch and tier bytes,
three four-byte lengths and two 2,136-byte delivery envelopes. The browser
checks this 4,559-byte difference and the Everyday80 size bound. A matching
length leaves the proof body unchecked.

## What a stronger public export needs

For a future fixed test run, add an opt-in export after successful
`bank.apply_claim` and the replay rejection. Build a new record in memory
from the accepted public statement, verifier key digest, statements root,
tier, count, proof bytes and a digest of the exact ordered routing frames.
Exclude discovery messages and all private custody state. Pin the expected
pool root and channel nullifier independently before service. Recompute the
settlement binding and public inputs, then run the registered D12 verifier. Test that mutating a public word, the
memo digest or a proof byte fails.

The D12 statement hides the split. Establishing the exact payout requires
additional independently authenticated evidence, such as the corresponding
verified withdrawal and ledger history. Establishing which work the buyer
accepted also needs a separate binding to the ordered verified responses.
The buyer's private sketch checks do not transfer with a payment proof.
