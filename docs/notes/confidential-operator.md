# Operating the confidential Bonsai worker

15 December 2026 · One registered Ternary-Bonsai-2-2B R1 continuation per lease

The [native buyer](../../dreggference/crates/dreggference-node/examples/confidential_buyer.rs)
keeps the prompt, generated text, private verification probes, payer seed and
the unencrypted activations. It runs prefill and selects the first token locally.
The worker performs the 96 encrypted trunk projections for the *next* token.
The buyer checks each signed response, runs the remaining layer operations and
head, and independently replays the generation before authorizing the last tick.

The public model is 429,183,456 bytes. Both ends check the
[model digest](../../dreggference/web/src/flows/service-pins.json).
The operator also checks the Vulkan HELLO, the Ed448 public key and the hash
of the ML-DSA-44 receipt key. DPW1 uses the individual registration root for
each matrix. Leave the global manifest override unset. The buyer pins each
weight and column-scale digest during registration. Service pins identify a
particular operator and model. They give no assurance of a bonded on-chain
challenge, GPU attestation, uninterrupted delivery or future sponsor capacity.

## Provisioning

Use the same private filesystem for the operator's directory and leases.
The user unit expects the following layout under
`~/.local/lib/dreggfi-bonsai`. For a staged release set `WorkingDirectory`
in the unit to the actual private installation. Keep the operator directory
across upgrades. Match the [sponsor](../../scripts/sponsor-inference) to the
same lease directory and public owner.

* `bin/bonsai_worker.py` runs with system Python 3.11+ and websockets 15.
* `bin/llama-dark-pouw-worker` is the [Vulkan worker](../../dark-pouw/dark-pouw-worker.cpp)
  built with `--private-socket` support. Resolve the GGML runtime beside it
  or in the host's library path. The unit selects the Radeon ICD.
* Build `bin/inference-tab` with
  `cargo build --locked -p dreggference-node --bin inference-tab`.
  It provides the [wallet and admission checks](../../dreggference/crates/dreggference-node/src/bin/inference-tab.rs).
* `operator` is mode 0700. Keep the worker seed, payout wallet and all
  per-lease files private. Each lease contains a hard link to `owner.prf`.
  The only file to send to the fee sponsor is `settlement.json`.

For a **new identity only**, from the private installation directory run

```sh
umask 077
mkdir -m 700 operator
owner=$(bin/inference-tab wallet operator)
bin/inference-tab config operator "$owner"
python3 -I bin/bonsai_worker.py identity --root operator \
    --model "$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
bin/inference-tab check operator
```

Publish only the resulting public owner and two receipt pins through the
independently distributed buyer pins. Reuse the original operator state on
restart. The [user service](../../dreggference/web/ops/dreggfi-bonsai.service)
runs on two CPUs in `swarm.slice` with a 16 GiB cap. By default the Python
server listens on loopback. The unit adds the private tailnet address on
port 47924, and accepts only the workshop gateway's actual peer address
there. Public TLS terminates at that gateway, so it can see the grant,
vouchers, encrypted projection traffic and timing. Never log frames. The
buyer also makes a public Devnet deposit. Metadata and payment amounts are
observable.

## A lease

1. The uncached `GET /v1/inference/offer` returns `available: false` while
   busy, after a changed model or binary, without a fresh deployment check,
   or without capacity from the fee sponsor. Each check is valid for less
   than 60 seconds. An offer does not reserve a slot. The buyer can attempt
   `use-funded` if its channel is still live and admission never happened.
2. The native launcher opens `/bonsai/control` over WSS. The first binary
   message is the private grant JSON (at most 16 KiB) followed by 32 fresh
   random bytes. The worker authenticates the live Pool5 opening and terms.
   Admission requires at least 8,000 of the channel's original 12,000 slots
   remaining. That margin allows for service and later collection, subject
   to actual chain progress. The worker atomically publishes the one-use lease directory under the commitment,
   and checks a fresh C++ worker over a connected Unix socket. Only then
   does it acknowledge with byte 0.
3. The buyer opens `/bonsai/compute` with a binary message containing
   exactly that nonce. The remaining binary messages carry the ordinary
   DPW1 byte stream in chunks of at most 65,536 bytes. Compression and
   browser origins are disabled. The C++ child has no network listener.
   It exits after this lease, discarding session state.
4. The control socket receives one 108-byte DTIK frame after each 24
   verified projections. The Rust mailbox checks the recorded grant, admission
   timestamp and cumulative voucher locally, then saves the voucher and
   publishes `credit` before the corresponding one-byte acknowledgment.
   The service has a 600-second monotonic deadline. The wallet independently
   checks elapsed wall time. Collection checks backing and unspent status
   against the bank again. The C++ window checks the channel and tick
   before advancing. The last group can still be withheld by the buyer.
5. On disconnect, including an interrupted purchase, the worker prepares a
   claim from the last earned frame. On restart it retries missing claims
   without reopening issued leases. With zero frames there is no worker
   claim. A dropped acknowledgment can still correspond to a durable tick.
   A funded and already admitted commitment cannot start a second decode.
   Preserve its original evidence and use the buyer's expiry path if unspent.
6. The fee sponsor separately observes settlement. The operator waits for
   `settled.signature` and a later `sponsor.ready` before accepting another
   lease. These local records are assertions by the authorized sponsor.
   Confirm actual payment against the bank. A prepare failure or an unresolved
   settlement closes new sales until recovery.

## Checks

Run `python3 -m unittest -v test_bonsai_worker` in
`dreggference/web/ops` with websockets 15. The offline checks cover refused
or repeated grants, key-digest mismatch, crossed sessions, closed offers,
sponsor freshness and interrupted collection.

In a separate two-host transport run, hbox bought through private WebSockets
to persvati's Vulkan worker. The local harness used fresh identities and
the Rust PayWord verifier with synthetic funding. One- and five-token prompts
completed successive leases in 18.85 and 18.35 seconds. Each had 96 verified
projections, four voucher acknowledgments and matching independent replay.
The C++ side counted 195 frames, 2,306,083 input and 4,463,082 output bytes
including its local supervisor HELLO, excluding transport headers. These
measurements cover compute and voucher transport only. They provide no
evidence of live pool funding, sponsorship or settlement.


An interrupted run left the operator a third-tick voucher. With the isolated
transport harness, a restarted supervisor retained all 108 bytes, withheld
new admissions until a simulated sponsor acknowledgment and a later heartbeat,
then accepted another Vulkan connection. A zero-tick disconnect freed that
lease without creating a claim. A second restart accepted a fresh connection
with the same public pins. The deployment unit and test harness used different
identities and directories.
