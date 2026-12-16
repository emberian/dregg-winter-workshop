# Recovering a private Bonsai answer

The [funded compute example](compute-log.md) writes two files to the buyer
outbox after the computed continuation matches a complete local replay.
Keep both private. Retain the 32-byte `result.pin` separately from the
144-byte `result.bin` before moving the answer. Set
`BUYER_RESULT_PIN` to a fresh file path in an existing private directory
to publish the pin directly to separate storage. Use one path per lease.
The default is `BUYER_OUTBOX/result.pin`. Both directories must have
trusted writers. The buyer prints the
verification command to stderr. In a fresh directory, with the pinned
GGUF still available, run the printed command or its equivalent.

```sh
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
swarm-build "$PRIVATE_BUYER" verify ./result.bin ./result.pin
```

This prints `Verified continuation [11751, 13] " Paris."`. The verifier
uses the same fixed five prompt IDs, greedy selection and CPU quantized
path as the buyer. It needs no ledger, provider, sketch directory or
wallet. The first token comes from local prefill and the second follows
the encrypted continuation.

The [record](../../dreggference/crates/dreggference-node/examples/private_step/delivery.rs)
contains `DRGBUY01`, the funded leaf, prompt digest, model plan digest,
chained pass tip and two little-endian u32 token IDs. The pin is SHA-256
of those exact bytes. A party replacing both files could relabel the
lease. Even then, an incorrect answer must fail the independent numerical
replay. The pin is local buyer evidence. It cannot prove worker identity,
execution privacy or payment. The payment contract separately compensates
groups of checked projections. A completed answer can therefore exist
after final voucher withholding. Payment can also survive a crash before
the answer is saved.

## Exercise the handoff

With the [compute environment](compute-log.md) and a verbose operator
that reports the execution path, run the [checker](../../scripts/check-private-delivery).
Omit `--expect hybrid` for a delivery-only check.

```sh
DPW_STREAM_CPU_SCAN=1 swarm-build taskset -c 8,9 scripts/check-private-delivery \
  --expect hybrid "$purchase"
```

The test uses a private temporary directory. It checks a 53-projection
interruption with four earned units and no completed answer, then a fresh
eight-unit purchase. It copies only the buyer record and pin into a new
directory. Negative controls cover truncation, trailing data, a changed
lease and forged prompt digest, model plan, chain tip or token IDs under
recomputed pins. No malformed case may print an answer.

Persvati, 15 December 2026. The combined check passed using the registered
GGUF, two logical CPUs, the Everyday80 local Pool5 auction and the Radeon
operator. The worker reported 96 integrated-device input and Horner paths
with CPU scans. Nine backend controls and all eight buyer controls rejected.


## Publication recovery

The buyer syncs and installs the result before publishing the pin.
Publication retries require the original verified result and lease leaf.
Existing bytes must match exactly. A record-only interruption, a legacy
pin-only interruption and a lost final acknowledgement can all be retried
without replacing either artifact. A missing authority directory leaves
an incomplete result. Do not reconstruct a trusted pin from a supplied
answer alone. This local retry does not restart the auction or reissue a
voucher.

Run `cargo test -p dreggference-node --example private_step delivery::tests`
for the isolated filesystem checks. No GGUF or worker is needed.
