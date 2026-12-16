# Bonsai R1 browser buyer

This standalone Cargo package builds the funded client for the Web Worker.
It shares the native [buyer](../../crates/dreggference-node/examples/confidential_buyer.rs),
[DPW client](../../crates/dreggference-node/src/dpw_packed_gpu.rs), model
arithmetic, sketch construction, receipt verification and PayWord implementation.

## Build and check

Use the repository Rust toolchain, Python 3 and the web app's Node dependencies.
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

* `build.rs` runs `buyer.py` and `engine.py` against the local node sources.
  Generated modules live only in Cargo's OUT_DIR. The selectors check for
  missing or ambiguous boundaries. Revisit them when moving native code.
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
