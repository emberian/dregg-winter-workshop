# Market node

The registered buyer and operator speak typed irpc over an authenticated iroh connection. A separate funding peer checks the local D12 host. The operator receives a private channel opening only after it signs the reservation and QUIC channel binding. It receives the prompt only after the funding check and buyer authorization succeed. A deployment can keep the operator and ledger directories on separate machines.

The tested configuration runs separate processes on hbox loopback. It uses direct private UDP addresses, no public relay, no DNS lookup and no public transactions. The observer is a trusted local authority. The buyer and payout wallet still use the workshop identities and clock. Anyone with access to the same Unix account may be able to read its files. The service operator sees the prompt. The encrypted projection service uses its own contract.

## Fast check

Build the node and settlement commands on the designated host. Run the admission exercise after changes to RPC, funding observation or scheduling.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
cargo build -j2 --locked -p dreggference-node --bin market-node
cargo build -j2 --locked -p dreggference-sdk --example earned_exit
export MARKET_NODE="$PWD/target/debug/market-node"
export EARNED_EXIT="$PWD/target/debug/examples/earned_exit"
scripts/check-market-node admission MODEL.gguf NEW_PRIVATE_DIR
```

Use the actual target directory if it differs. The check starts the observer, copies its public descriptor to the worker, starts an operator without the market root, and gives the buyer the public operator descriptor. A second wallet must be refused while the first reservation is live. After an accepted timeout the operator independently rechecks the ledger over irpc and can accept the next wallet. This check never asks the model to produce a token.

For a full purchase, use a separate fresh directory and install `jq` for the final comparison. The optional cache contains checked public row preprocessing. This command can take several minutes on CPU.

```sh
scripts/check-market-node paid MODEL.gguf NEW_PRIVATE_DIR ROW_CACHE
```

The paid exercise exits the first buyer after controller admission and reopens the same request. The worker deliberately drops a payment acknowledgment after committing the frame. After reconciliation the operator exports its signed cumulative payment. Only the exported payment crosses to the settlement host. The host verifies the selected key, reservation digest, funded leaf, channel, tick and actual PayWord frame, then prepares a D12 withdrawal with the fixture wallet. The buyer reads its change and refund and recovers the result from its controller.

## Compare native claims in the workbench

In Research, open **Full inference** (`#protocol/inference/full`), select **Audit report**, then **Open claims**. Use the binary files from the private directories created by the commands above. The paid path writes `host/order/exit/claim.bin`. The timeout path writes `host/order/timeout-claim.bin`. Keep the rest of the job directory private. This tool does not need an opening, recovery key, prompt or model.

The recorded summary above the picker checks arithmetic. The picker independently replays each native D12 Everyday80 slab against the fixed whole-payload key digest. It recomputes the statement from 26 public words and checks the workshop scope, slot 500 expiry, output shapes, delivery order and encrypted memo binding. The ordinary Solana history verifier keeps its own segmented key digest. A claim file cannot tell the browser the token, amount, channel's current spendability, recipient plaintext, or which ledger head was accepted.

Compare two files to distinguish different nullifiers, the same public statement, or competing statements for one nullifier. A valid worker payment and a valid timeout can exist on separate copies of a funded snapshot. Only an accepted ledger transition resolves that race. Use the terminal pin and `market-node balance` against the ordered host for the actual wallet outcome.

The browser worker starts on demand. Each selection gets fresh Wasm memory. The compiled module and public key stay warm for one minute or until **Clear**. The standalone workbench embeds the verifier, worker and circuit. It accepts local files with network access disabled.

Run these checks from `dreggference/web` after the web build. The browser check needs Playwright and Chromium. The first two arguments come from one completed two-buyer `scripts/check-market-network` run. Pass the timeout file from the admission exercise as the third.

```sh
node scripts/local-claim-check.mjs "$PAIRED" "$SINGLE" "$TIMEOUT"
node scripts/local-claim-browser-check.mjs "$PAIRED" "$SINGLE" "$TIMEOUT"
node scripts/pack-workbench.mjs "$NEW_HTML"
node scripts/local-claim-browser-check.mjs "$PAIRED" "$SINGLE" "$TIMEOUT" "$NEW_HTML"
```

For a competing-claim check, supply a fifth file with the same nullifier as the first and a different verified statement. Use an empty fourth argument for the Vite preview. The tests use existing proofs, never submit them and do not print answer data.

## Running separate roles

Run `market-node help` for the full command surface. Set DREGG_MARKET_ROOT on the buyer and funding host. Start `market-node funding-peer 127.0.0.1:0 OBSERVER_STATE` there. Provision a copy of OBSERVER_STATE/provider independently to the operator. On the operator set DREGG_LISTEN to a private numeric socket address, DREGG_FUNDING_PEER to that copy and DREGG_LOCAL_WORKER to the agreed payout identity. Start `market-node operator MODEL STATE - PRICE CAPACITY JOBS`. The dash occupies the old local order-root argument. Port zero chooses a port, retained on operator restart. The provider file contains the pinned iroh endpoint and route, ML-DSA key hash and payout owner root. Keep the state directory private. Use a trusted directory of those records on the buyer. Addresses must be mutually reachable. Use private interface addresses instead of loopback when the peers run on separate hosts.

The buyer retains its job key, controller head and order directory. Keep DREGG_BUYER_HEAD outside the order directory. A funded buyer can reconnect only to the selected operator identity. The local Unix mode remains available for the [two-provider exercise](market-network.md). In iroh mode the operator needs no buyer filesystem paths or market ledger copy. The current buyer still runs alongside the local funding writer.

## RPC and authority

The [typed protocol](../../dreggference/crates/dreggference-node/src/paid_service/market_rpc.rs) declares separate price, reservation, identity, activation, buyer proof, prompt, offer, proof, history, payment and completion calls. The SDK still defines the bytes covered by the offer and reservation signatures. The operator signs the specific reservation and iroh TLS exporter before opening disclosure. The funding peer signs a fresh query about that leaf and the current ordered head. The buyer must prove the original job key on a fresh challenge before prompt acceptance.

Proof responses stream in pieces of at most 128 KiB with a 64 MiB total bound. An explicit final record covers byte length and SHA-256. The buyer checks the end of stream and separately runs the registered model verification. The Lair controller admits the original Powercall and retains the decision. Only then can the meter release a payment. Reconnection reuses the original admitted nonce and journal. A transport response alone cannot advance the buyer's acknowledged payment prefix.

A single compute thread owns the worker and its durable capacity. Incoming handshakes and initial calls have independent limits so an occupied worker can refuse a competing bid promptly. A dropped final acknowledgment cannot invalidate a verified result already written. A spent observation releases capacity even if the buyer died before completion. Unactivated leases need an unlocked guard plus the authoritative ledger check. An unavailable observer preserves the hold.

## What the workshop exercised

Three separate processes ran on hbox loopback. The operator knew the funding peer's public descriptor, the registered model and its own directory. The buyer exited immediately after recording controller admission, then a new process restored the request. It received a 20,138,843-byte proof over irpc, verified the registered token, and reconciled the same 3-unit payment after a lost acknowledgment. After shutdown a fresh process opened the operator journal and exported the signed frame. The wrong expected tick was refused. The independent withdrawal took the fixture vault from 250 to 247. The buyer found 131 change and 6 unused units, and recovered the identical token from its retained controller.

A fresh run of `scripts/check-market-node paid` over `/dreggference/market/2` used the previously checked 23,547,272-byte row cache. The operator reported 257.449 seconds producing the 20,138,843-byte reply. The buyer measured 257.642 seconds awaiting that response. Those clocks cover overlapping work, so their difference is not a network benchmark. Payment redelivery took one reconnect. With the per-order withdrawal file moved aside, the shared host still recovered the identical wallet balance. A separate copy of the funded state produced a full timeout refund. The served and offline browsers both recognized the two valid competing statements. The paid host refused the alternative terminal pin and its head stayed unchanged.

The node suite exercised interrupted backup publication, stale buyer heads, validated payment intent before snapshot publication, typed refusals, bounded proof streaming and signed reservation redelivery. The two-buyer run also replayed historical withdrawals and restored both completed controllers from two archive pieces. A single machine cannot establish cross-host routing, availability under WAN loss or independent key custody. The private ledger observer attests the host's own ordered state. A separately pinned observer is still a trust assumption.

The peer protocol uses [iroh](https://docs.rs/iroh/1.7.0/iroh/) and [irpc](https://docs.rs/irpc/1.0.0/irpc/). Price and reservation messages carry the existing SDK's canonical signed bytes. Session activation binds the operator signature to the exact reservation and QUIC connection. Both peers must speak `/dreggference/market/2`. Quotes and reservations distinguish a busy operator from a declined request. The buyer can retry a busy call after 10 and 40 milliseconds within its original deadline. It redelivers an interrupted reservation with exactly the same signed bytes. A decline is terminal. The proof stream is limited to 64 MiB and 1,024 chunks.

A completed-result read refuses an unfinished admission before repairing any pending meter state or starting a heartbeat. A restarted service can resume that same admission. A cold operator export can reconcile a validated payment intent if the process stopped before publishing the worker snapshot. For shared orders, the accepted transition and current ordered ledger allow a buyer to check a balance even if the per-order receipt is lost. The independently retained funding and terminal pins are still required.

The exposed commands still assume the local auction fixture, independent key provisioning, one active paid job per provider, and the original static slot model. External funding, a genuinely independent payout wallet, multi-host authority and an authenticated advancing clock are open. The local Unix harness still uses its own framing. There is no automatic retry onto an unrelated operator after a funded request.
