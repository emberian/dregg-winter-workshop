# Operating the confidential Bonsai worker

**Retired, 2026-12-22.** The markets and the site that this describes are wound down ([record](fi-operations.md)); links to `fi-demo.dregg.pro` answer `410 Gone`.

15 December 2026 · One to four paid Ternary-Bonsai-2-2B R1 tokens per lease

The [native buyer](../../dreggference/crates/dreggference-node/examples/confidential_buyer.rs)
keeps the prompt, generated text, private verification probes, payer seed and
the unencrypted activations. It runs prefill and selects the first token locally.
The worker performs 96 encrypted trunk projections per paid token. The buyer
checks each signed response, runs the remaining layer operations and head,
then independently replays and saves each new prefix before authorizing that
token’s fourth tick. Across leases the buyer retains the decoder state and
selects the next input locally.

The public model is 429,183,456 bytes. Both ends check the
[model digest](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/flows/service-pins.json).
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
across upgrades. Follow the [sponsor and recovery guide](inference-sponsor.md)
to match the sponsor to the same lease directory and public owner.

* Build the [Rust supervisor](../../dreggference/crates/dreggference-lease/src/bin/supervisor.rs)
  in `dreggference/crates/dreggference-lease` with
  `cargo build --locked --release --bin supervisor`. Install the result as
  `bin/supervisor`.
* `bin/llama-dark-pouw-worker` is the [Vulkan worker](../../dark-pouw/dark-pouw-worker.cpp)
  built with `--private-socket` and `--pool5-ticks` support. Resolve GGML beside it
  or in the host's library path. The unit selects the Radeon ICD.
* Build `bin/inference-tab` with
  `cargo build --locked -p dreggference-node --bin inference-tab`.
  It provides the [wallet and admission checks](../../dreggference/crates/dreggference-node/src/bin/inference-tab.rs).
* `operator` is mode 0700. Keep the worker seed, payout wallet and all
  per-lease files private. Each lease contains a hard link to `owner.prf`.
  The supervisor gives the fee sponsor each lease's `settlement.json` and
  nothing else.

The C++ worker and wallet run as the same operator account. Both belong
to the trusted host. A private socket limits who can submit work, while
filesystem access still follows that account's permissions.

For a **new identity only**, from the private installation directory run

```sh
umask 077
mkdir -m 700 operator
owner=$(bin/inference-tab wallet operator)
bin/inference-tab config operator "$owner" "$SPONSOR_KEY"
bin/supervisor identity --root operator \
    --model "$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
bin/inference-tab check operator
```

`SPONSOR_KEY` is the hexadecimal Ed25519 public key of the fee sponsor's
payer (`payword-settlement sponsor --check` prints it). Publish only the resulting
public owner and two receipt pins through the independently distributed
buyer pins. Reuse the original operator state on
restart. As a systemd user service it
runs on two CPUs in `swarm.slice` with a 16 GiB cap. The Rust server
listens on loopback only: buyers on port 47924, the sponsor on 47926.
A buyer or sponsor on another host needs a bridge to those ports. The iroh
bridge the retired demo used, `reach-bridge`, is at revision `30062aeaf`
(see "Reaching a worker" in [fi-operations](fi-operations.md)). `--origin`
names the site whose pages may open the streams. Public TLS terminates at
the site's gateway, so it can see the grant,
vouchers, encrypted projection traffic and timing. Never log frames. The
buyer also makes a public Devnet deposit. Metadata and payment amounts are
observable.

For a four-token upgrade, install the compatible C++ worker, Rust
supervisor and wallet together. Raise `max_ticks` in the root
`operator/deployment.json` from 4 to 16 before restarting. Keep the old
per-lease configurations, owner, payout salts, encrypted deliveries and
evidence intact. The mailbox checks each lease against its own terms.

## Reading the offer

The uncached `GET /v1/inference/offer` returns a fresh `observed_unix_s`
on every request. Only a ready offer carries the payment terms, pins,
endpoint and `checked_unix_s`. The bank check and the sponsor's last signed
statement of capacity must each be less than 60 seconds old. The supervisor publishes no per-buyer
progress, remaining credit or estimated completion time.

| Status | Meaning |
| --- | --- |
| `ready` | One lease can begin. Availability is checked again at admission. |
| `busy` | The operator has an active request. |
| `settlement_pending` | A claim is being prepared, recovered or awaiting confirmation. |
| `sponsor_waiting` | A fresh capacity decision is required from the fee sponsor. |
| `offline` | A local pin changed, or the bank check is missing or stale. |

## A lease

1. Each payment tick costs one Devnet lamport. A buyer reserves exactly
   4, 8, 12 or 16 ticks for 1, 2, 3 or 4 paid tokens. The offer’s
   `max_ticks` limits the reservation. The funded note fixes the actual
   amount. A fresh offer is needed before another lease. An offer alone
   does not reserve a slot.
2. The native launcher opens `/bonsai/control` over WSS. The first binary
   message is the private grant JSON (at most 16 KiB) followed by 32 fresh
   random bytes. The worker authenticates the live Pool5 opening and terms.
   Admission requires at least 8,000 of the channel's original 12,000 slots
   remaining. That margin allows for service and later collection, subject
   to actual chain progress. The worker atomically publishes the one-use
   lease directory under the commitment. It passes the verified grant’s
   tick count to a fresh C++ worker over a connected Unix socket and
   checks its pins before acknowledging with byte 0.
3. The buyer opens `/bonsai/compute` with a binary message containing
   exactly that nonce. The remaining binary messages carry the ordinary
   DPW1 byte stream in chunks of at most 65,536 bytes. Compression is
   disabled. The worker accepts the exact browser origin
   `https://fi-demo.dregg.pro` or an originless native client. Both
   still require the grant and session binding. The C++ child has no network listener.
   It exits after this lease, discarding session state. The 96 matrices
   register once. Every paid token needs a new single-row key upload with
   a distinct root and the next session ID. The matrix index starts over
   while query authorizations continue from 1 through at most 384.
   The worker checks credit before packing any part of a new token.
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
   An already admitted commitment cannot start a second session.
   Preserve its original evidence and use the buyer's expiry path if unspent.
6. The fee sponsor fetches the claim from the supervisor and reports the
   consuming signature. The supervisor runs `inference-tab inspect` on the
   lease and writes `settled.signature` only when its own RPC shows that
   signature executing this lease's worker collection at `confirmed`
   commitment. It then waits for a later signed statement of capacity from
   the sponsor before accepting another lease. A confirmed bank can still
   roll back. A prepare failure or an unresolved settlement closes new sales
   until recovery.

If the model or GPU is unavailable, stop the supervisor and run
`bin/supervisor recover --root operator` on the private installation.
The same exclusive lock and recovery scan apply. This can prepare a missing
Solana package using `bin/inference-tab`. It opens no listener and needs
no GPU identity. `scanned_leases` counts inspected directories, including
leases that earned nothing. A successful scan says nothing about payment
confirmation. The independent fee sponsor still has to submit the package.

## Checks

Run `cargo test --locked --bin supervisor --test solana_recover --test sponsor_desk` in
`dreggference/crates/dreggference-lease`. The offline checks cover refused
or repeated grants, key-digest mismatch, crossed sessions, closed offers,
signed sponsor requests, settlement only on the supervisor's own chain
reading, interrupted collection and the shared GPU lock.
To check startup against an installed Vulkan worker, set
`DWW_TEST_GPU_WORKER` and `DREGG_BONSAI_2B_GGUF` to the executable and model
paths. Run `cargo test --locked --bin supervisor -- --ignored tests::native_vulkan_identity_and_private_lease_socket --exact`
under a private GPU reservation. This uses a disposable identity and no funds.

One hbox buyer used successive 16- and 4-tick leases to check 480 encrypted
projections on persvati and independently replay five paid tokens in 76.4
seconds. A separate two-token run took 29.63 seconds. Disconnecting after
the fifth voucher left a replayable one-token prefix with the buyer and
five earned ticks with the worker. These private WebSocket runs used real
Vulkan projections and Rust PayWord verification with synthetic funding.
They excluded public routing, live deposits and sponsorship.

| Paid tokens | DPW frames | Input bytes | Output bytes |
| ---: | ---: | ---: | ---: |
| 1 | 195 | 2,306,083 | 4,463,082 |
| 2 | 292 | 4,597,888 | 8,919,158 |
| 4 | 486 | 9,181,498 | 17,831,310 |

C++ counts include the supervisor HELLO and exclude frame headers. Each
additional token takes one key upload and 96 projection requests. Direct
C++ window checks covered all four limits, refused stale sessions and
sequence numbers, and denied further staging before payment or beyond the
grant. Single-token restart controls covered 1, 2 and 3 paid groups.

An interrupted run left the operator a third-tick voucher. With the isolated
transport harness, a restarted supervisor retained all 108 bytes, withheld
new admissions until a simulated sponsor acknowledgment and a later heartbeat
(the file records the native sponsor has since replaced),
then accepted another Vulkan connection. A zero-tick disconnect freed that
lease without creating a claim. A second restart accepted a fresh connection
with the same public pins. The deployment unit and test harness used different
identities and directories.
