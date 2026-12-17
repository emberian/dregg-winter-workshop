# Bonsai R1 browser buyer

This standalone Cargo package builds the funded client for the Web Worker.
It shares the native [buyer](../../crates/dreggference-node/examples/confidential_buyer.rs),
[DPW client](../../crates/dreggference-node/src/dpw_packed_gpu.rs), model
arithmetic, sketch construction, receipt verification and PayWord implementation.

## Build and check

Use the repository Rust toolchain, `shasum` and the web app's Node dependencies.
From `dreggference/web` run

```sh
rustup target add wasm32-wasip1
npm run build:buyer
npm run test:buyer-wasm
npm run test:buyer-rust
```

`npm run build:wasm` and the main web build include the buyer. Rerun
`npm run build:buyer` for buyer-only changes. The scripts limit Cargo to
two jobs. They reuse `buyer-wasm/target` by default. Set `CARGO_TARGET_DIR`
to an absolute path to reuse another build directory. Cargo keeps separate
artifacts for the release binary and unit tests.

`build.sh` creates `public/confidential-buyer.wasm` and its SHA-256 sidecar
`public/confidential-buyer.json`. Serve those generated files together from
the same trusted origin as the application. The digest catches mismatched
versions. It does not authenticate the origin.

The smoke test loads the actual module in the browser's WASI adapter and
rejects bad token counts and model lengths before any lease, payment or
compute request. For a full-length model digest rejection and a two-step
replay against native transcript digests, run

```sh
npm run test:buyer-wasm -- --full-size
DREGG_BONSAI_2B_GGUF=/path/to/bonsai.gguf node buyer-wasm/engine-smoke.mjs
DREGG_BONSAI_2B_GGUF=/path/to/bonsai.gguf npm run test:buyer-wasm -- --gpu-error
```

The second command also re-hashes a modified result and checks the model
replay still refuses it. The third command simulates a local GPU failure
and checks that preparation stops before publishing any sketch cache.
These checks use no wallet or network.
`unit.sh` runs Rust tests inside WASI with a disposable scratch directory
and no compute transport. Its encrypted product test uses a full Everyday80
ring, checks the answer against integer multiplication, and checks a modified
cell is rejected before any secret-key read.

## Browser boundary

* [The Rust adapter](build.rs) selects native items by name with `syn`.
  [Model loading and arithmetic](builder/engine.rs) and the
  [packed client](builder/client.rs) share their source with the node.
  Changes within a function for WASI I/O and wallet handling must each
  match exactly one source site. Missing or ambiguous sites fail the build.
  Generated modules live in Cargo's `OUT_DIR`.
  The browser build omits server, local Unix transport, node RPC and
  in-band tab payment code.
* The dedicated Worker supplies a private, symlink-free WASI volume.
  `/model` and `/prompt` are read-only. The guest authenticates the 429,183,456-byte
  GGUF before parsing those same bytes. Sketches, their MAC key and local
  registration memos stay under `/sketch` for this Worker. Browser randomness
  supplies both private probes and new session keys.
* The local CPU path needs no GPU. If the Worker sets `DREGG_WEBGPU=1`,
  the guest uses `gpu.contract` for local R1 preparation, compares a full
  matrix with the CPU result and refuses accelerator failures. The local
  accelerator has access to private probes and belongs inside the buyer's
  trust boundary. See the [hardware parity checks](gpu/README.md).
* Only `dpw.open`, `dpw.read`, `dpw.write` and `dpw.close` carry the compute
  connection. Reads and writes accept a pointer, length and timeout in
  milliseconds, and may return a partial byte count. The guest sends the
  32-byte connection binding followed by DPW1. It checks both worker pins
  supplied by the application and the manifest of every registered projection.
  The [controller](../src/buyer/session.ts) checks the funded payee owner
  against the same service configuration that supplies those two keys.
  The application trusts that association between payment and compute identities.
* Standard input carries the 256-byte local funding handoff and one-byte
  acknowledgements. Standard output in buy mode carries 108-byte DTIK
  vouchers and the eight-byte end-of-lease marker. Every 24 verified
  projections authorize a tick. The fourth tick of each token also requires
  agreement with local replay, a verified transcript and a saved prefix.
* The guest writes one pair of signed receipts per projection under
  `/outbox/lease-J/receipt-N` with 1-based indexes. Each pair contains
  a 315-byte execution receipt followed by the 4,135-byte stream receipt.
  Prefixes live under `/outbox/step-I/`. The browser host must save these
  records and the exact voucher durably before forwarding that voucher.
  Private WASI writes alone last only as long as the Worker.
* The one-byte ACK confirms the ordered tick on that lease's control
  connection. It provides no independent settlement proof. If a reply is
  lost, a transmitted voucher can still be collected. Keep the authorization
  record and check the bank before considering more funding.

## What a receipt's slot means

The host obtains a bank slot while checking the funded deposit. It requires
at least 8,000 slots before expiry at admission. As in the native buyer,
each lease uses that snapshot for QAUTH and for its 64-slot receipt window.
The guest does not refresh the bank slot during the lease. A worker without
an independent slot clock can sign the QAUTH minimum slot. The receipt binds
the channel, sequence, fresh query and key-switching roots, but it cannot
establish the current chain slot when a response arrived.

Any move to live slot refresh needs a measured test on the paid route.
Hold one reply for 65 slots while the host advances, then compare acceptance
against a promptly returned reply on a fresh query. Also check that all four
tokens in a full lease can complete within the observed timing limits.

## Reopen the last encrypted projection

For a single paid token the browser opts into `DWW_SAVE_PRIVATE=1`.
The guest calls `dpw.save_query` before dispatching projection 96 and
`dpw.save_reply` after verifying the signed response, before decryption.
Each import accepts a pointer and byte count and must block until the
corresponding private record and its pin have committed. Zero indicates
success. Ordinary stream writes and the worker's settlement path never
receive the private query capsule.

The 532-byte query record is an owner secret. Its session seed covers
the encrypted step. Keep the entire record in the encrypted buyer store,
separate from any signed receipt made public. The second record holds
the signed encrypted answer. Neither record carries the payer seed.
An interrupted browser missing the second record can use a copy retained
by an operator that opted into this service. Losing the first record
prevents reopening the private answer.

The [same Rust reader as the native buyer](../../crates/dreggference-node/examples/conditional/private_resume.rs)
runs in a fresh guest using `resume /prompt /resume`. Its inputs are the
pinned model, original prompt, two records, worker keys, lease channel,
sequence and record digests. `/resume/query` and `/resume/reply` are
read-only. The browser supplies `DWW_RESUME_CHANNEL`, `DWW_RESUME_SEQ`,
`DWW_RESUME_PIN` and `DWW_RESUME_REPLY_PIN` alongside the two worker pins.
The guest reconstructs the first 95
projections locally to reproduce the input to projection 96, re-creates
the encrypted query, verifies its identity and the signed response,
checks the rolling commitment to the private trace, decrypts and checks
the transcript against the local model. No wallet,
network or voucher callbacks are available during this read. Recovery
leaves the existing payment authorization and acknowledgement counts
unchanged.

To check native-to-WASI parity, use the private fixture produced by
the native interrupted-purchase test. Keep `query`, `reply`, `prompt`
and `pins.json` on the private host. From `dreggference/web` with
`DREGG_BONSAI_2B_GGUF` set, run

```sh
DWW_PRIVATE_FIXTURE=/path/to/private-fixture node buyer-wasm/engine-smoke.mjs
```

The [browser integration test](../../crates/dreggference-lease/tests/browser_departure.rs)
uses a fresh disposable Anvil contract, Rust supervisor, Vulkan worker,
Chrome and the built browser guest. One run interrupts the guest after
both writes. The other interrupts it before the signed reply enters the
guest and retrieves the operator's opt-in copy. Both leave the fourth
tick unspent. From the repository root with a
reserved GPU, Foundry and cached compiler, the Lean-emitted contract
kernel, `DWW_TEST_GPU_WORKER`, the pinned model and local Playwright
available, run

```sh
swarm-build taskset -c 12,13 cargo test --locked -j2 -p dreggference-lease \
  --test browser_departure -- --ignored --nocapture --test-threads=1
```
