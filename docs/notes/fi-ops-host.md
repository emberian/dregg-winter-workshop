# Which hosts does fi-demo need?

15 December 2026, 20:08–20:10 Eastern. Baseline before any changes, compared
with the workshop checkout at `5fb4048a2`. The browser wallet needs the
[gateway](../../dreggference/crates/dreggference-lease/src/bin/gateway.rs), the
[Devnet daemon](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs)
and the wallet's Wasm vault. The daemon already serves the encrypted feed,
maintains two commitment trees and hosts a protocol lab. A separate Bushel
host, proof repository and court watcher belong to different journeys.

## What answered

I checked process names, service states, `GET /health` and `GET /v1/lab/catalog`
on the private hbox upstream. These checks omit the public gateway, chain RPC,
wallet state, proof execution and payment. A catalog entry establishes routing
only.

* One `dreggfi-devnetd` ran in a session scope. Health returned
  `ok=true` and `network=solana-devnet`. The session scope gives no evidence of
  automatic restart. The gateway forwards `/v1/` requests. Check `/health`
  directly on the upstream.
* The catalog allowed two concurrent jobs and listed six POST routes under
  `/v1/lab/` — `naming/register`, `naming/pir-query`, `ble/demo`, `lair/step`,
  `poa/step` and `zolean/prove`. The [workshop router](../../dreggference/crates/dreggference-node/src/protocol_lab/mod.rs)
  also has **`market/run`, `projection/run` and `tab/run`**. Check for those
  three paths after an update, then run the actual browser actions.
* Two `pqtlsn-sol` processes ran in transient or session scopes. User units
  `dreggcloud-notary`, `dreggcloud-demo` and `dreggcloud-service-house-v2`
  were active. The first describes a DreggCloud narration notary. Neither
  its status nor the process counts establish which committee signs for Fi.
  The two MiniDregg hosts serve GitWeb. `dregg-feed` and `dregg-watch`
  describe market alerts and personal watchlists.
* No `panzk-spined`, `dragon_dead_drop` or `dreggference-node` process
  appeared by name on hbox. Process names alone cannot rule out embedded
  implementations or workers elsewhere.

### Standalone lab check on persvati

At 20:15 Eastern I tested the catalog and all nine POST routes on a fresh
loopback listener, then stopped it. The example, node and SDK were built
from `3dd10c53c` with Rust 1.99.1 and prebuilt dependencies from the shared
target. Those lower dependencies were reused without a full revision check.
The tested executable had SHA-256
`17d64a2108944d937c404ac14c75b572b2904f0d59fb714a98e6fc905a3a0c69`.
The run used temporary identities, sample inputs and in-memory accounting.
It left the hbox daemon and public routes untouched.

| Exercise | Observed result |
|---|---|
| Market, seed 7 | Two of three adverts qualified. The replacement differed from the first selected worker. |
| Projection, seed 65535 | All 128 scores matched the plaintext calculation. The wrong signed answer caused zero key reads and the accepted answer one. Out-of-range seeds on both routes returned 400. |
| Tab, seed 0 | At 1, 3 and 8 ticks the payer refund was 7,000, 5,000 and 0 sample lamports. All splits summed to the budget including the refund. Nine ticks returned 400. |
| Lair and POA | A reactive stream refused the replay. An external mail turn reduced the mail escrow from 3 to 2. |
| Naming | A scoped public lookup hit. The absent name yielded a verified gap. Web registration returned 422 without the fixture committee and succeeded with it. |
| Zolean and BLE | The union-find proof verified and its altered copy failed. BLE verified the proof, decrypted the sample and isolated the other recipient. |

## Wallet roles in one daemon

| Role | Operator check | What it establishes |
|---|---|---|
| Encrypted discovery and association witnesses | Read the public [sync API](../../dreggference/web/API.md) starting at `GET /v1/sync?after=0&limit=1`. Follow the cursor through both trees. From `dreggference/web`, `node scripts/discovery-check.mjs --prove` tests local recovery and spending after reordered appends. | Clients decrypt locally. Check the commitment and witness against the correct root. A missing memo may mean an incomplete feed. The local test uses no live relay. |
| Proofs | The [browser vault](../../dreggference/web/README.md) proves a send, including association proofs. Verify an actual receipt separately from a successful benchmark. | Ordinary sends need no remote proving service. A lab Zolean proof concerns a different statement. |
| Policy delivery and names | The daemon handles `/v1/wibe/deposit`, `/v1/wibe/claim` and `/v1/rabe/memo`. Its ledger rebuilds the graduated directory. The loopback daemon test `e2e_wibe_deposit_onion_claim_joinsplit_sweep_graduation_and_drgrabe1_policy` covers that integration. | AuthMesh policy witnesses and role envelopes are optional. A normal send uses a validated receiving descriptor. A session pin supplies no directory attestation. |
| Onion delivery | Inspect `onion_ingress` in `/v1/status` and use the daemon's local `http_e2e_hardened_routes_fiat_onion_dark_cow_poi_sanctions_payword_and_bounds` test. | The daemon can unwrap a three-hop packet in one process. The native [blind-relay CLI](../../dreggference/crates/dreggference-node/src/main.rs) provides separate ingress and egress roles. No independent relay operators were established here. |
| Fiat escrow | Compare `pqtlsn_seats` in `/v1/status` to independently provisioned seat pins (SHA3-256 of each seat's ML-DSA-87 key). Settlement is a `pqtlsn` receipt of the payer's bank call, checked under those pins. | The daemon verifies the receipt and reads the payment from its disclosed `SATS_0`. Without `pqtlsn_seat_pins_hex` it pins three local devnet ML-DSA-87 seats whose seeds no notary runs. The escrow route alone supplies no independent signers. Changing the seat pins breaks outstanding fills. Proceeds enter the daemon's Spine mirror. |

The status handler queries the configured chain for a slot. A successful HTTP
response can carry a null slot and `slot_error`. The model view has a separate
upstream. The gateway rejects PayWord and inference POSTs. See the
[public network split](../../dreggference/web/README.md#public-demo-network).

## Run the optional roles independently

**Local lab.** On a workshop build host with the warm dependencies, build
the [lab-only server](../../dreggference/crates/dreggference-node/examples/protocol_lab_serve.rs)
and start it on loopback. With the local wallet running, the browser check
exercises worker selection, projection verification and one and eight ticks.
Use the same loopback endpoint on the machine running Chrome.

```sh
swarm-build cargo build --offline --locked -j2 -p dreggference-node --example protocol_lab_serve
"${CARGO_TARGET_DIR:-target}/debug/examples/protocol_lab_serve" 127.0.0.1:47923
# In a second terminal from the workspace root
cd dreggference/web
node scripts/roles-check.mjs 'http://127.0.0.1:5173/?api=http://127.0.0.1:47923'
```

In `#lab`, run [Lair](../../dreggference/crates/dreggference-node/src/protocol_lab/lair.rs)
with `reactive_stream` and check that replay is refused. The lab shares
in-memory state. [Naming](../../dreggference/crates/dreggference-node/src/protocol_lab/naming.rs)
has its own directory. Register a disposable scoped name, then check a PIR hit
and a miss. `web_attested` without `lab_notary` should return 422. Enabling
it selects a local ML-DSA-87 fixture, separate from the fiat committee.
The [native buyer](paid-inference-cli.md) embeds its own Lair controller.

**Persistent Bushel and Spine.** The [binary](../../panzk/crates/panzk-zkvm/src/bin/panzk-spined.rs)
serves framed TCP. For an isolated new deployment use a fresh private state
path, a dedicated 32-byte chain ID in hex and the controller's public
ML-DSA-44 key. Enroll additional participants at genesis with `--principal
KEY`; each principal's index is the one its key names, and `init` prints it.
Reopen the same state file on restart with one writer.

```sh
panzk-spined init --state-file "$journal" --chain-id "$chain_hex" --controller "$controller_public_key_file"
panzk-spined --listen 127.0.0.1:47924 --state-file "$journal" --snapshot-every 256
```

Check `SpineRpcClient::query_state` before and after a signed turn, then
compare the Bushel log head and length after restart. The [native turn test](../../dreggference/crates/dreggference-node/tests/spined_native_turn.rs)
uses `SpinedSettlementBackend`. Starting this host leaves fi-demo's own
`spine_tip_height` unchanged. Folded delegated calls need the [separate Rust
deployment](personal-log.md) with signed policy and an independently
maintained latest head. The ordinary CLI cannot open that deployment.

**Proof and data availability.** See [proof delivery](proof-delivery.md)
for the binaries and public theorem article, and run
`cargo test --locked -j2 -p dragons-breath-condenser --test dead_drop_daemon`. The [dead drop CLI](../../dragons-breath/crates/dragons-breath-condenser/src/bin/dragon_dead_drop.rs)
provides `serve`, `submit`, `rollover` and `pickup`. DPF pickup uses two
replicas. Check recovery of the receipt against its digest with two of four
[Tensor ZODA groups](proof-repository.md) and refusal with one. Two local
processes demonstrate the protocol, with independent custody and durable
retention still unverified. Private inference archive replication
is a separate owner-only operation.

**Watchers.** A [named delegate](authmesh-journeys.md#a-named-watcher)
can observe earnings and recommend collection. The controller checks the
grant and consumes the recommendation. For a bonded native worker,
`dreggference-node serve` starts the [court watcher](../../dreggference/crates/dreggference-node/src/court_watcher.rs)
when it resolves the court from protocol configuration or `--court-id`.
Check the watcher startup separately from the worker listener. Preserve the
defense journal. `defend` runs the same loop without serving, with the
worker's identity, model and journal. Even `defend --once` can submit
transactions. None of these actions are required to read the wallet feed.
