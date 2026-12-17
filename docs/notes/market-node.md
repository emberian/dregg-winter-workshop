# Market node

## What runs in the workshop

Start with [native operator selection](#shop-before-funding) and the [private rehearsal](#fast-check). The buyer, worker and funding peer are Rust processes. The buyer checks signed offers, reserves against recovered auction proceeds and sends the challenge over iroh. The operator sees the prompt. The host still controls the local ordered ledger and workshop clock.

Follow a payment through the code.

1. [Purchase](../../dreggference/crates/dreggference-node/src/paid_service/purchase.rs) obtains an offer and records a challenge before asking for the response. During recovery, an outstanding payment skips new work.
2. [InferencePolicy](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy.rs) checks the Powercall and asks Lair to resolve the pending Soon. Its staged callback runs [the registered client replay](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/client_resume.rs) with the original nonce, commitment, step and sampling temperature.
3. The recorded path saves the confirmed controller checkpoint before `pay_confirmed` releases the verified PayWord tick. The operator needs the confirmed frame to collect. A lost acknowledgment can be reconciled independently of token generation.

The [open-weight audit](#verify-a-private-open-weight-prefill) below is a separate offline capability. It has no Powercall, voucher or withdrawal. A completed native purchase retains the controller's response digest after acknowledgment. That digest cannot reconstruct the original proof bytes or establish that a later OWP1 archive came from the paid worker.

The [older service demo](market-launch.md) uses a Python approval and billing launcher. It is not required to run the native path above.

The registered buyer and operator speak typed irpc over an authenticated iroh connection. A separate funding peer checks the local D12 host. The operator receives a private channel opening only after it signs the reservation and QUIC channel binding. It receives the prompt only after the funding check and buyer authorization succeed. A deployment can keep the operator and ledger directories on separate machines.

The tested configuration runs separate processes on hbox loopback. It uses direct private UDP addresses, no public relay, no DNS lookup and no public transactions. The observer is a trusted local authority. The buyer and payout wallet still use the workshop identities and clock. Anyone with access to the same Unix account may be able to read its files. The service operator sees the prompt. The encrypted projection service uses its own contract.

## Check the buyer's authority

The local buyer command is the issuer. Before discovery it creates a one-order ML-DSA owner key and a separate tender key. The tender ID binds both. The owner signs a Bushel delegation and drops its source and routing slots. Only the tender key persists. This separates permissions inside one buyer process. Independent owner custody would require an external issuer.

The [mandate](../../dreggference/crates/dreggference-node/src/market/mandate.rs) covers the prompt, sampling parameters, step count, original spending and price limits, eligible routes with operator and payout keys, model, asset, policy and deadline. A declined operator may be skipped. Before each hold the buyer checks the live capability and the signed policy. After acceptance the exercise binds the exact reservation, operator signature, channel leaf, approval nonce and recovered balance.

The wallet decrypts the auction pair and checks the quote's inclusion and unspent status. The [Lean reserve book](../../dreggference/crates/dreggference-node/src/market/mandate/Reserve.lean) uses Bushel's existing debit region with a scalar return. The successful compiled lane theorem establishes the spending ceiling, exact debit conservation and an empty effect log. SemVM checks the public balance, packed command and expected change. The order digest is transcript context. The wallet supplies the authenticated input and checks that the change used by D12 agrees. SemVM alone cannot establish a funded note or the buyer's identity.

The agent signs the award and drops its last slot. The same Lair dispatches the Anchorcall, burns the mandate predecessor in its local portal and signs the resulting latch. Every eligible operator competes for the same predecessor under a fixed kernel. A trusted market directory records one winner with the existing successor publication primitive. The resulting authority digest becomes the membrane policy bound into the inference controller. Only successful registered replay can release a service tick. The reservation itself earns nothing.

After stopping the buyer, keep the original market directory, protected buyer head and adjacent job key. With the same buyer and tier, inspect an approved, active or settled order locally.

```sh
DREGG_MARKET_ROOT="$LEDGER" DREGG_BUYER_HEAD="$HEAD" market-node check-reserve "$ORDER"
```

The command needs neither model nor operator. It checks the pinned order, replays the grant and debit proof, checks the original publication and reopens the spent quote and change in the funded snapshot. The report describes funding. Use the settlement commands for the final payout. A live writer locks the checkpoint. Keep the order private, including the plaintext prompt and `reserve.bin`. The new DRGMKT02 backup includes this evidence. Prior orders and archive generations lack the mandate.

The shared host now [orders the exact funding checkpoint with the award](native-reserve.md).
It prepares the buyer record, grant and ledger snapshot before publishing the
exclusive choice. If the buyer stops between selection and the final
acknowledgement, keep the original directory, buyer head and tender key.
Before the first inference, recover the approved live reservation with

```sh
DREGG_MARKET_ROOT="$LEDGER" DREGG_BUYER_HEAD="$HEAD" market-node recover-reserve "$ORDER"
```

The command returns the original funding pin. It never bids, issues a tick
or chooses a replacement award. For an active purchase use `resume-buy`.
The host still owns the static era, the ledger and the exclusive publication
directory. Loss or rollback of that directory remains outside recovery.
The SemVM proof covers the debit. Signed Bushel turns, admission and ledger
ordering rely on local Rust hosts.

On hbox the buyer recovered 140, reserved 9 under a ceiling of 12 and kept 131 in change. After an admission cut, a fresh process verified a 20,138,843-byte registered reply and recovered from a lost payment acknowledgment. The operator independently withdrew 3. The buyer recovered 6 unused and finished with 137. The reservation reports matched across settlement. Two of three 64,740-byte backup pieces restored the identical controller result. Separate admission testing recovered a full timeout refund.

The book is the output of the `market-reserve-book` executable of `dreggference/lean`, and `scripts/emit-all dregg/market-reserve` writes it. To compare a fresh emission with the file, run from the repository root.

```sh
cd dreggference/lean
lake build market-reserve-book
out=$(mktemp)
.lake/build/bin/market-reserve-book "$out"
cmp "$out" ../crates/dreggference-node/src/market/mandate/reserve.sembook
```

## Shop before funding

Given a trusted operator directory, ask for a three-tick lease at up to nine quote per tick and a total ceiling of 30. The optional last argument writes a new private file. Keep the SHA-256 from standard output independently.

```sh
market-node quotes 3 9 30 DIRECTORY offers.bids > prices.json
jq '.offers, .sha256' prices.json
```

The command sends a fresh tender to the listed operators. It needs no model file, prompt, order directory, ledger, or buyer head. Operators learn the workshop buyer root, requested model, policy and tender ID. Treat this as a private interaction. No reservation is made. A provider can reconcile a previous hold while handling a query.

Open **Research → Full inference → Audit report → Open quotes** in the served or portable workbench. Paste the independent digest to authenticate the exact buyer export. Without the digest, the browser can verify each ML-DSA signature against the key carried in the file. It cannot establish who selected the roster, whether offers were omitted, or whether the buyer chose these limits. A file cannot establish that an operator remains available.

To use a selected operator, supply its key hash and the selected price as a ceiling. The buyer queries only the pinned route from its trusted directory, rechecks the price, payee and registered model, and requests a fresh hold. This example asks for one verified token within the three-tick lease. It requires the usual independent buyer head and local funding host.

```sh
DREGG_OPERATOR_PIN=$(jq -er '.offers[0].operator' prices.json) \
  market-node buy MODEL.gguf NEW_ORDER 760,314 1 3 "$(jq -er '.offers[0].unit_price' prices.json)" 30 DIRECTORY
```

The quote file contains buyer limits and complete signed SDK offers. It excludes prompt tokens, routes, secret keys and openings. The SDK's workshop module pins the Bonsai plan fingerprint. Changing the registered model or execution policy requires checking the fingerprint against independently loaded weights and updating this pin. Both operator startup and new network purchases recompute the fingerprint from the SHA-256 checked GGUF. Pricing uses the public pin alone.

On hbox, three fresh processes querying one loopback operator with the full model took 0.99, 1.02 and 0.99 seconds with about 958,000 KiB peak RSS. The pinned lookup took 0.01 seconds each at the timer's resolution and at most 18,488 KiB. These are quotation costs only. Generation, buyer verification and settlement costs are separate.

An empty search leaves no buyer key or order directory. Once a hold is attempted, preserve the existing state. The native buyer caps selection at the expected 140 units and still checks the actual decrypted proceeds before funding. The operator retains at most 256 replay records under the static clock. It refuses job counts it cannot fulfill, including after abandoned holds consume the last slots. This does not establish safe expiry of replay history.

## Fast check

Install `jq` for the integration checks. Build the node and settlement commands on the designated host. Run the admission exercise after changes to RPC, funding observation or scheduling.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
cargo build -j2 --locked -p dreggference-node --bin market-node
cargo build -j2 --locked -p dreggference-sdk --example earned_exit
export MARKET_NODE="$PWD/target/debug/market-node"
export EARNED_EXIT="$PWD/target/debug/examples/earned_exit"
scripts/check-market-node admission MODEL.gguf NEW_PRIVATE_DIR
```

Use the actual target directory if it differs. The check starts the observer, copies its public descriptor to the worker, starts an operator without the market root, and gives the buyer the public operator descriptor. A second wallet must be refused while the first reservation is live. After an accepted timeout the operator independently rechecks the ledger over irpc and can accept the next wallet. This check never asks the model to produce a token.

For a full purchase, use a separate fresh directory. The optional cache contains checked public row preprocessing. This command can take several minutes on CPU.

```sh
scripts/check-market-node paid MODEL.gguf NEW_PRIVATE_DIR ROW_CACHE
```

The paid exercise exits the first buyer after controller admission and reopens the same request. The worker deliberately drops a payment acknowledgment after committing the frame. After reconciliation the operator exports its signed cumulative payment. Only the exported payment crosses to the settlement host. The host verifies the selected key, reservation digest, funded leaf, channel, tick and actual PayWord frame, then prepares a D12 withdrawal with the fixture wallet. The buyer reads its change and refund and recovers the result from its controller.

## Collect from the operator after the buyer leaves

### Compact payout

Use this mode when the worker should receive only its funding witness and refund delivery descriptor. It needs no ledger mount or external wallet executable. The pinned host still orders the ledger, authorizes the unspent state, checks reserves and supplies the opaque terminal digest. Use the full mode below when the operator must independently replay the complete private ledger. Neither mode establishes public finality.

`tests/fi_journey.rs` runs it on the local stack: the buyer cut after its first admitted step and resumed, the operator dropping its first response and payment acknowledgement, a full payout refused by the compact host, and the payout made while the buyer's order directory is away.

For separate processes, set the same auction tier at funding and payout. Give the host a new private state directory, distinct from any full payout service. Provision its public `provider` file independently to the operator. Endpoint state remembers its disclosure mode. Starting a compact service under a retained full identity or the reverse fails. Older state without a mode marker requires a new endpoint and fresh pinning.

```sh
# Host
DREGG_MARKET_ROOT="$LEDGER" market-node compact-payout-host 127.0.0.1:0 "$COMPACT_STATE"
# Operator, after stopping service
DREGG_LOCAL_WORKER=43 market-node compact-payout "$STATE" "$LEAF" "$TICK" "$PROVIDER" > terminal.bin
# Buyer, even if the terminal file was never delivered
DREGG_MARKET_ROOT="$LEDGER" market-node recover-balance "$ORDER" 3 3 1 "$FUNDED_PIN"
```

The host verifies the awarded key and earned cumulative PayWord. It opens the funding leaf and rightmost occupied leaf together. The worker checks the two paths against the authenticated root and count, then reconstructs the receipt and optional change paths locally. It checks the claim slab, decrypts its exact receipt, proves the withdrawal, verifies it, and derives the new tree root including all three spend outputs. Neither the other users' memos nor the pool's spent set or liability map travels in the reply. The proof exposes the note count, position and neighboring commitments. The current cap is 2,216 bytes for the tree witness and 4,300 for the application reply. The submission still contains both proofs.

The worker signs the expected effects before submitting. They bind the prior pin, channel nullifier, resulting tree root, two spend markers, asset, amount and ordered delivery hash. The full request signature separately covers the proof bytes and QUIC channel. The host checks both proofs, rederives the effects from its own ledger, and compares the head before commit. The worker relies on the authenticated host for the mapping from these checked effects to a private ledger pin. The host can reconstruct the same mapping from the first accepted spend and its predecessor after restart. No separate host receipt file is needed. Protect the ordered history against rollback and loss.

The shared [wallet API](../../dreggference/crates/dreggference-node/src/paid_service/compact.rs) accepts an independently held worker vault. The host calls `tree::witness_for_pool`. An operator authenticates the lease, paid amount, channel nullifier, current root and count, then uses `FundingWitness::path` to refresh its channel proof. `FundingWitness::withdraw` takes the verified channel identity, earned amount, optional cached proof and a `Delivery` carrying the exact funded amount, slab, encrypted envelopes, vault and tier. It returns spend bytes and the expected final tree root. These are still a candidate. The registered node supplies the ordered host protocol. An encrypted replacement must supply its own verified lease and voucher before using this API.

The fresh compact run delivered a 20,138,843-byte registered proof, recovered the same token after one reconnect, paid 3 and returned 6 unused units. The worker used no external wallet program. Its compact attempt directory contained `claim.bin`, a 32-byte keyed `claim.tag`, and `spend.bin`. The served and standalone browser workbenches both checked that claim. A separate regression opened a single-output exhausted channel from the two-operator purchase and matched the final ordered root. Use the second operator's `DREGG_LOCAL_WORKER` and the run from `scripts/check-market-network` for `exhausted_channel_uses_the_actual_ordered_position`.

After 209 unrelated deposits in an isolated paid run, full replies grew from 13,130 to 19,858 bytes. Compact replies including the original funding pin grew from 1,988 to 2,436 bytes. These counts exclude transport framing. Cold recovery succeeded twice after the worker stopped before submission, then the host died immediately after commit and a later deposit moved the ledger. The 2,420-byte operator signature was sufficient above the common job files after commit. On the fresh compact run, the baseline was 5,400 bytes. The 535,177 bytes of attempt files alone failed to recover the receipt. Baseline size depends on the provider descriptor and attempt size depends on randomized proofs. A same-size damaged signature also failed. Keep the entire attempt while settlement is unresolved. See the [retention study](receipt-retention.md#a-second-consumer-cares-about-intent).

Run the compact interruption check against a previous three-tick, one-token run. It works in an isolated fork. The deliberate interruption settings are for tests only.

```sh
DREGG_NETWORK_RUN="$PAID_RUN" VERIFIED_PURCHASE="$MARKET_NODE" \
  cargo test --profile dev --locked -j2 -p dreggference-node --bin market-node \
  compact_worker_after_intent_and_host_death -- --ignored --nocapture --test-threads=1
```

### Full checkpoint payout

To run the complete iroh purchase and operator payout on private loopback, build the same two binaries as above, then run the following with a new directory.

```sh
scripts/check-market-node payout MODEL.gguf NEW_PRIVATE_DIR ROW_CACHE
```

The buyer exits after recording admission, resumes, and verifies one token. The operator drops a payment acknowledgement. After the buyer reconciles it, the check stops the serving and funding peers and takes the buyer order directory offline. An independent operator process reopens its own paid journal, proves the D12 claim and withdraws, then asks again for the accepted receipt. Only after comparing the two terminal pins does the buyer return and independently recover the same balance.

In the fresh hbox loopback run, the buyer received 20,138,843 proof bytes and reconnected once after a lost payment acknowledgement. The operator wallet proved a 263,520-byte withdrawal. The vault moved from 250 to 247, the worker received 3, and the buyer found 131 change plus 6 unused units. The original and recovered token matched. Both browser editions replayed the new claim from the worker's `STATE/jobs/LEAF/payout-HEAD/claim.bin`. Share only the claim if appropriate, never the ledger snapshot or operator state.

### Separate commands

Use the **payout host only on an explicitly private ledger**. It shares the current snapshot with the selected operator after validating a cumulative PayWord. Snapshots contain liabilities, encrypted memos and nullifier associations. They contain no prompts, wallet keys or buyer openings. The workshop uses public fixture PRFs, a fixed withdrawal destination and a trusted local ordering authority. Separate process execution demonstrates which records are required. It gives no production custody guarantee.

On the ledger host, start the payout service. Keep the state directory private. Copy only its public `provider` file over an independently trusted route. Use the same auction tier at issuance and settlement.

```sh
DREGG_MARKET_ROOT="$LEDGER" market-node payout-host 127.0.0.1:0 "$PAYOUT_STATE"
```

After the operator stops serving, use its own state directory and the retained base58 leaf name from `STATE/jobs`. Supply the exact cumulative tick independently of any reply. Set the worker selector to the payee used at funding. This process needs the existing `earned_exit` executable. The model, buyer order directory and ledger mount can all be absent.

```sh
DREGG_LOCAL_WORKER=43 EARNED_EXIT="$EARNED_EXIT" \
  market-node payout "$STATE" "$LEAF" "$TICK" "$PAYOUT_PROVIDER" > terminal.bin
```

Success writes exactly 32 binary bytes. A response can be lost after commit. Repeat the same command with a fresh output file and the original worker state. The buyer needs only its own opening, original funding checkpoint and trusted ordered host. This example uses the 3-tick lease at 3 quote per tick with one paid tick.

```sh
DREGG_MARKET_ROOT="$LEDGER" market-node recover-balance "$ORDER" 3 3 1 "$FUNDED_PIN"
```

Use tick 0 to recover a timeout. The ordinary `balance` command still checks an externally supplied terminal pin. Both paths validate the spend and current refund status. Recovering the original token from a controller remains a separate operation requiring its confirmed payment history.

### Authority and recovery

1. Before publishing funding, the host retains the awarded reservation, buyer public delivery descriptor, nullifier and exact funding pin. A pending record alone cannot authorize a read. This path requires a grant recorded at issuance.
2. Each request on `/dreggference/payout/1` binds the operator's ML-DSA signature to the leaf, payload and live QUIC channel. The host checks the funded operator identity and the buyer's PayWord before returning a checkpoint. The worker independently checks its retained authorization, the refund owner and current opening.
3. The worker proves on the current root and uses its wallet to inspect the exact receipt, prove the spend and confirm the candidate transition. It saves a signed candidate before submission. The host independently replays the claim and spend proofs, checks the public debit and destination, and compares the candidate pin. The wallet checks which private receipt it spent. The host relies on the operator signature for that association.
4. Verification runs outside the ledger lock. If the predecessor changes before commit, the worker can try a fresh snapshot up to three times. The worker keeps its randomized claim and spend per attempt. After a committed spend, the original accepted terminal must match a signed candidate for this reservation and payment. A timeout or unrelated later deposit cannot supply that evidence.

The following full-mode regression uses a completed one-token iroh job in an isolated fork. It creates an authentic grant from the original funding inputs, evicts the old root, removes buyer availability, kills the payout host immediately after commit, advances the ledger again and retrieves the original receipt twice. It exercises unauthorized reads, incorrect ticks, changed spend bytes, wrong debits and buyer recovery without a local exit package. The test-only `DREGG_CUT_PAYOUT_COMMIT=1` terminates the host with status 75.

```sh
DREGG_NETWORK_RUN="$PAID_RUN" VERIFIED_PURCHASE="$MARKET_NODE" EARNED_EXIT="$EARNED_EXIT" \
  cargo test --profile dev --locked -j2 -p dreggference-node --bin market-node \
  independent_worker_after_departure_and_lost_payout_reply -- --ignored --test-threads=1
```

## Encrypted workers collecting independently

The opt-in R1 workflow uses the same compact D12 wallet as the registered node, with a different paid-work contract. A group of 24 verified projections earns one two-unit voucher. The first provider reserves five ticks but can earn at most four. After a verified cut, the successor receives a new lease for exactly the remaining groups. An incomplete group never earns another tick.

### Rehearse both outcomes

Follow the [local compute setup](compute-hbox.md) for the binary paths and the pinned model. A workshop rehearsal on 16 December started two external signers and a private payout host, killed the first worker after 29 verified projections and the second after 72 or 25, and stayed on one machine. The managed R1 cuts and replacement run as `cargo test -p dreggference-node --test native_r1 -- --ignored`; recovery of a compact worker payout after its signed intent and a host death runs as `market::payout::tests::compact_worker_after_intent_and_host_death`.

| Verified work before each stop | Withdrawals in order | Buyer recovery | Delivery |
| --- | --- | ---: | --- |
| 29 projections, then 72 | 43 takes 2, 45 takes 6 | 132 | Tokens 11751 and 13 in the workshop example |
| 29 projections, then 25 | 45 takes 2, 43 takes 2 | 136 | No completed token, no third lease |

In both runs the buyer retried while waiting, then went offline before either provider created its claim. The harness moved both buyer directories and both local worker mirrors away, stopped the signers, and retained each operator's private state. Removing the operator opening, naming another operator, or supplying the wrong count failed. Both workers stopped after signing their intent. The host died after the first debit and before acknowledgement. On restart, proofs without the corresponding signed intent could not recover a receipt. Both operators recovered the same terminal pins after moving their attempt files away. The buyer returned with both local summaries missing. Removing the final authorization prevented completion. With the authoritative records restored the buyer reconstructed both summaries and reconciled the order twice. For the complete order, a separate check removed the final local acknowledgement while preserving the voucher. The signer returned the same receipt on redelivery. Once retained, the acknowledgement also supported recovery after signer shutdown. The previous local-wallet route passed the successful split test.

### Participant commands

Start the two [independently pinned signers](compute-signers.md) and give each operator launcher its own key, as `native_r1_peer` does for one provider. The controller must have access to the trusted roster at `DREGG_TENDER_DIR`. Keep operator master files, Ed448 seeds, and delivery records private. For this mode the R1 contract requires Everyday80. Choose mode before creating an order. A mode change or a missing marker on an issued order fails closed.

```sh
export DREGG_COMPACT_ORDER=1
market-node buy-encrypted "$ORDER"
```

Exit 75 with empty stdout means the buyer has finished authorizing work and is awaiting payout. Keep the same order and pins. The host needs only the order's market directory. Stop the signing services before opening their state for collection. Provision the host's `provider` file to each operator over a trusted route.

```sh
DREGG_MARKET_ROOT="$ORDER/market" market-node compact-payout-host 127.0.0.1:0 "$HOST_STATE"

# In the first operator's process, for the example with one confirmed group
DREGG_LOCAL_WORKER=43 market-node encrypted-payout "$STATE43" "$HEX_LEAF43" 1 "$PROVIDER" > paid43.bin
# In the replacement's process, using three confirmed groups for the finish case
DREGG_LOCAL_WORKER=45 market-node encrypted-payout "$STATE45" "$HEX_LEAF45" 3 "$PROVIDER" > paid45.bin
```

Each `HEX_LEAF` is the 64-digit directory name at that signer. The count is **local to its channel**. The interrupted replacement above uses 1 instead of 3. A successful collection returns a 32-byte terminal pin. Replay the same command after a lost reply. To finish, rerun `market-node buy-encrypted "$ORDER"` on the buyer with its trusted roster. No live signer, inference worker or external withdrawal binary is required for this replay. An incomplete second lease exits with an error after reporting the reconciled balance, without publishing a result.

The signer verifies the exact channel opening and persists the reservation and acceptance. Before disclosing the opening over the private Unix channel the buyer verifies a fresh ML-DSA response against the pinned signer. The signer persists credit and signs each voucher against the signed reservation and original funding pin. The trusted buyer separately seals the final voucher. The host checks both decisions, the composite Ed448 and ML-DSA identity, funding inclusion, exact leaf and ordered spend. A signed intermediate voucher alone cannot establish that no higher authorization exists.

The test relies on trusted local Unix transport, a private ordered writer and workshop payout identities. It does not test a multi-machine rollout. The distributed payout begins after the controller confirms the agreed cut. A failure before any final decision can still require delivery recovery. Keep the buyer evidence, operator grant, paid frame and attempt until that outcome is known. Never infer completion from an operator counter.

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

To run the quote checks as well, append the admission run’s `host/preview.bids` and `host/quotes.json` as arguments six and seven. Use empty strings for omitted optional arguments. For a competing-claim check, supply a fifth file with the same nullifier as the first and a different verified statement. Use an empty fourth argument for the Vite preview. The tests use existing proofs, never submit them and do not print answer data.

## Running separate roles

Run `market-node help` for the full command surface. Set DREGG_MARKET_ROOT on the buyer and funding host. Start `market-node funding-peer 127.0.0.1:0 OBSERVER_STATE` there. Provision a copy of OBSERVER_STATE/provider independently to the operator. On the operator set DREGG_LISTEN to a numeric socket address, DREGG_FUNDING_PEER to that copy and DREGG_LOCAL_WORKER to the agreed payout identity. Start `market-node operator MODEL STATE - PRICE CAPACITY JOBS`. The dash occupies the old local order-root argument. Port zero chooses a port, retained on operator restart. The provider file contains the pinned iroh endpoint and route, ML-DSA key hash and payout owner root. Keep the state directory private. Use a trusted directory of those records on the buyer. Every role reaches the others by endpoint ID. On separate hosts set DREGG_REACH={"relays":"n0","relay_only":true} on every role (and the buyer): each provider file then carries only an endpoint ID and a relay URL, and no host needs an address the others can reach (see `paid_service::peer`). Without DREGG_REACH the routes are direct UDP sockets, which must be mutually reachable.

To start both roles from one description instead, run `fi-stack up dreggference/web/ops/network/local.json NEW_RUN_DIR`. It starts every `stack.processes` entry of the description in order, writes RUN_DIR/stack.json once each `ready_file` exists, logs each role to RUN_DIR/logs/NAME.log and stops them on Ctrl-C. `fi-stack check NETWORK.json` resolves the description without starting anything. Every child gets DREGG_NETWORK, so it reads its ledger, clock, roster and model from the same file. `local.json` selects the generated four-layer model (`market.model.synthetic`): pass `-` as MODEL, and build with the `litesvm-harness` feature, which the crate's tests enable. The cargo test `dreggference-node --test fi_journey` runs the funded signed-replay purchase, compact payout, change recovery and notice export against this bring-up.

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

Paid iroh sessions request a two-second transport heartbeat and ten-second silence limit. The application still permits long proof generation. A restarted buyer after the deliberate admission cut recorded 10 interrupted handshakes in this run compared to 17 previously. This is a retry count on one host.

The exposed commands still assume the local auction fixture, independent key provisioning, one active paid job per provider, and the original static slot model. External funding, a genuinely independent payout wallet, multi-host authority and an authenticated advancing clock are open. The local Unix harness still uses its own framing. There is no automatic retry onto an unrelated operator after a funded request.

## Verify a private open-weight prefill

The operator and an independent reader can now check a whole Bonsai prefill using the same portable model implementation. Both supply the pinned GGUF and an ordered file of token IDs. The proof archive contains activations. **Only authorize auditors who may read every request in the group.** The service is private and direct. It has no public discovery or relay.

```sh
umask 077
mkdir audit
cd audit
printf '%s\n' '[[760],[314,760],[760,279,314,279]]' > requests.json
market-node audit-prove "$MODEL" requests.json group.owp > producer.json
market-node audit-verify "$MODEL" requests.json group.owp > reader.json
cmp producer.json reader.json
```

Use one through four nonempty requests, at most eight token IDs in total. Sequence lengths can differ. Each JSON result contains the registered execution plan digest, whole-file SHA-256, transfer pin, byte count and one activation digest, logit digest and greedy vocabulary index per request. Digests and pins are base58. The result is for a fresh prefill. It supplies no stochastic draw, continuing decoder state, service signature, credit or settlement authority. Keep the existing paid protocol for that contract.

The verifier checks 97 length-prefixed OWP1 frames against the local model. Its transcript binds the independently supplied request order, boundaries, token IDs, model, step, projection ordinal and weight name. At each projection the reader derives the input activations from each sequence, applies the registered ten-bit quantization and checks exact equality with the proved rows. The verified outputs are lifted to integers and rescaled with locally derived scales. Attention, recurrence and nonlinear transitions remain separate for each sequence. The final head uses one last row per request. The command releases no result until every sequence reaches the end and the archive ends exactly there.

### Deliver to a private auditor

Each reader creates its own identity once. Repeat the identity command with the same state directory to recover a lost public ID. Use distinct state directories for readers and holders. A legacy key without a saved holder descriptor has an ambiguous role and requires fresh enrollment. Give the archive holder only the printed public ID. Build the allowlist independently, one ID per line. The holder starts a server for a single archive. Provision the public `provider` file separately to the reader. Replace loopback with a reachable private address for separate hosts.

```sh
# Reader
market-node audit-identity reader-state > reader.id

# Archive holder, after agreeing the authorized IDs
market-node audit-serve 127.0.0.1:0 server-state group.owp allowed.ids

# Reader, with a trusted copy of server-state/provider and the producer's pin
market-node audit-fetch reader-state provider "$PIN" received.owp
market-node audit-verify "$MODEL" requests.json received.owp
```

Use the `pin` in the independently retained producer result. The server prints this same pin when ready. It authenticates the length and ordered SHA-256 hashes of 128 KiB blocks. It differs from the whole-file digest. Each connection must authenticate an allowlisted iroh identity before receiving the manifest. The server reads the list at startup. Restart it to change the list. Revocation cannot recover an already disclosed archive.

After an interrupted fetch, repeat the same command with the same pin and destination. Keep the private `.part` file. The reader checks its full-block prefix and compares any torn tail with the corresponding part of the next block. It requires a matching end record, EOF and the complete manifest before publishing. A complete local copy can be checked against the pin even when the server is gone. This transfer check says nothing about inference until the separate model replay succeeds.

Run the Rust integration test `independent_readers_after_holder_loss` below. It generates a fresh four-request proof, serves two auditors, interrupts both and checks both final files after the server stops. It refuses an unlisted auditor, a different peer, a different manifest, a changed prefix, altered projection order, changed weight binding, trailing data, changed request order and changed sequence boundaries with identical flattened tokens.

### What the reader can reproduce

The [audit path](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/open_weight.rs) stacks rows only while evaluating a shared linear projection. It packs one weight once, then discards it. Each request releases its layer state as soon as its last row advances. This relies on the fresh-prefill restriction. A decoder that continues sampling needs its KV and recurrent state.

On hbox, the two-CPU comparison used fresh processes, the registered 2B file and the optimized dev build. Each row below is one observation under shared workshop load. Timings include loading the model and writing or reading a private archive.

| Request lengths | Initial prove | Layer replay prove | Initial verify | Layer replay verify |
| --- | ---: | ---: | ---: | ---: |
| 2 | 6.53 s | 6.91 s | 5.68 s | 5.70 s |
| 1, 2, 4 | 13.50 s | 9.81 s | 5.91 s | 6.55 s |
| 2, 2, 2, 2 | 16.29 s | 10.01 s | 6.02 s | 6.78 s |

All three archives and result files matched the initial request-at-a-time implementation byte for byte. Proving four requests peaked at 992,784 KiB initially, 1,144,644 KiB with four full sequence states and 959,076 KiB with layer replay. The multi-request producer benefits most. A single reader can still run local inference more cheaply than verifying a proof.

Two authorized readers fetched the same 22,207,380-byte file on loopback. One resumed from 393,216 bytes and fetched the remaining 21,814,164. After the first interruption the server was killed and restarted with that reader removed. Its saved prefix stayed unchanged while the second reader received 131,072 bytes. Restoring the roster and restarting again allowed both readers to resume concurrently. Both verified with the server offline. A separate model-backed check compared the three unequal prompts to the paid path's local forward. Another generated a correct zero matrix product under the requested transcript and confirmed that the reader rejected it at the first derived input.

### Verify separate jobs in one pass

Use one to four request-file and archive pairs, with independent prompt lists per file. A reader must be authorized for every file it opens.

```sh
market-node audit-verify-many "$MODEL" a.json a.owp b.json b.owp > reports.json
```

The command returns an ordered JSON array. A failed proof or trailing byte in any file suppresses the entire output. Recheck individual pairs with `audit-verify` to isolate a failure. The coordinator shares a single packed matrix and checkpoint for the current projection. Each archive keeps its own challenge, sequence boundaries, distinct model states and EOF check. There is no combined proof or cross-file trust.

On two pinned hbox CPUs, rechecking the three previously produced archives in the table above took 5.70, 5.67 and 5.38 seconds separately (16.75 seconds total) and 9.77 seconds together on both runs. Peak RSS for the joint runs stayed below 851,000 KiB. The four-request producer took 9.50 seconds and 850,424 KiB. The new producer emitted the same archive bytes and verification returned the same JSON. The loader now shares 111,247,360 bytes between the tied embedding and vocabulary head, and the packer writes directly into the final buffer. The registered plan still commits to both uses. These timings include other changes to the packer and arithmetic and are observations on shared hardware.

For a source checkout, run the model-backed checks alongside the transfer gate. These tests need the registered weights and are skipped by the ordinary model-free suite. The transfer gate also forces a file-size error after the first complete frame and checks that the CLI leaves no output or temporary file. Rust callers of the streaming prover must stage their own output until it succeeds.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 DREGG_BONSAI_2B_GGUF="$MODEL"
cargo test --profile dev --locked -j2 -p dreggference-node --lib -- \
  --ignored open_weight_matches_local_paid_prefill open_weight_valid_product_wrong_input \
  --test-threads=1
cargo test --profile dev --locked -j2 -p dreggference-node --test market_audit -- --ignored --test-threads=1
```

## Comparing local weights with registered openings

The [projection probe](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/open_weight_probe.rs) checks a real two-token forward on the pinned Bonsai PTQ1 GGUF. It uses the existing integer projection path and activation quantization for both methods. It does not issue tokens, sample, fund a lease or change the model accepted by the service.

On hbox with two computation threads, the probe ran all 97 projections, including the output head. Each proof timer surrounds the named prover or verifier. Timings are sums of those calls, measured sequentially within a single forward. Other workshop activity overlapped the run, particularly the output head.

| Operation | OuterLab71 Standard128 replay | OpenWeight |
| --- | ---: | ---: |
| Projection proof generation | 288.080 s | 1.010 s |
| Projection proof verification | 25.106 s | 1.030 s |
| Weight opening bytes only | 15,176,570 | 0 |
| Buyer prepares independent per-matrix checkpoints | Not measured | 1.866 s |

OpenWeight still counts **16,015,747 bytes** for complete projection proofs. Opened inputs account for 4,734,976 bytes and outputs for 11,128,832. The byte counts use each library’s proof sizing functions. Whole network transfers and proofs linking the full computation are separate costs. The registered timing includes its weight-opening check. The open-weight verifier independently packs each matrix from the authenticated model and evaluates it at the transcript challenge. Prover checkpoint construction took 0.703 s, GGUF loading took 0.527 s and restoring checked worker preprocessing took 11.592 s. These setup costs are outside the proof timers. This harness uses the checked worker cache for the common forward, so its restore cost is not a demonstrated requirement for an open-weight-only worker.

The probe checked opened activations against the forward, rejected 97 altered evaluations and refused a different real weight matrix of identical shape. Independently evaluating the weights at **the registered transcript's own points** took 1.025 s in total and matched every OuterLab71 evaluation. The two protocols still have different transcripts and verification assumptions. This result does not establish equal security or a speedup for an end-to-end purchase.

In a separate run with another paid job active, three fresh sequence states using warm, authenticated weights completed the same forward locally in 0.731, 0.726 and 0.711 s. All 248,320 output logits matched bit for bit each time. Open-weight verification alone took 1.500 s in that run. A buyer who already has these weights and CPU resources can compute this result more cheaply than verifying this profile. Further work should measure where independent audits, shared verification or a constrained buyer justify the additional cost. Keep any alternate transcript under a separately negotiated registration.

Run from the repository root with the worker row cache from a completed purchase. The default checks both methods on two matrices and OpenWeight on all 97. Set `DREGG_OPEN_FULL=1` to compare both methods on every matrix. The full run took 332 seconds including controls and setup.

```sh
DREGG_OPEN_FULL=1 DREGG_BONSAI_2B_GGUF="$MODEL" DREGG_OPEN_CACHE="$PAID_RUN/operator/state/rows" \
  DSIG_THREADS=2 RAYON_NUM_THREADS=2 cargo test --profile dev --locked -j2 \
  -p dreggference-node --lib registered_open_weight_probe -- --ignored --nocapture --test-threads=1
```

## Sharing one weight evaluation across requests

The [cohort experiment](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/open_weight_probe/cohort.rs) runs four distinct two-token inputs from fresh sequence states. The auditor knows the model, request order, row boundaries, and all opened activations. Only rows that use the same registered projection can share a proof. No sampling decisions, payment authorizations or recurrent states cross requests.

| Four requests over all 97 projections | Prove | Verify | Opened proof size |
| --- | ---: | ---: | ---: |
| Separate proofs | 3.988 s | 4.018 s | 64,062,988 B |
| Separate claims in one list per weight | 3.980 s | 4.027 s | 64,051,639 B |
| One stacked matrix per weight | 1.144 s | 1.150 s | 63,607,171 B |

These hbox timers cover the proof calls and the verifier's activation comparison. They exclude model loading, forward execution, input capture, checkpoint preparation and negative controls. The experiment retained 63,455,232 bytes of input and output rows. Buyer setup took 1.86 s for this run. Read the timings as a comparison within a single run on a shared machine.

Repeating after the current model-engine updates gave 4.007 s separately, 4.021 s in a list and 1.151 s stacked, with identical proof sizes. A list still evaluates each weight matrix four times. Stacking the independent rows lets one sumcheck authenticate all four products against a single weight evaluation. The same approach gave 1.053 s verification for two requests versus 2.019 s separately. The four-request proof size fell by less than 1 percent. This is useful when a trusted auditor has several jobs ready together. It provides no cross-user confidentiality. Reordering or removing one request, or changing an output, invalidated the proof for every projection. Losing a participant before the batch is fixed requires a new transcript. Waiting time for a cohort and independent delivery to each buyer remain unmeasured.

```sh
DREGG_BONSAI_2B_GGUF="$MODEL" DREGG_OPEN_CACHE="$PAID_RUN/operator/state/rows" \
  DSIG_THREADS=2 RAYON_NUM_THREADS=2 cargo test --profile dev --locked -j2 \
  -p dreggference-node --lib registered_shared_auditor_cohort -- --ignored --nocapture --test-threads=1
```

### Framed proof transfer in the earlier experiment

The experiment below uses the original projection-only transcript. To check sequence transitions against independently supplied prompts, use [the prefill commands](#verify-a-private-open-weight-prefill) above. The two transcripts share the OWP1 encoding and are not interchangeable.

The [OWP1 codec](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/open_weight_wire.rs) carries complete OpenWeight projection proofs, including the weight binding, canonical extension-field elements, rounds and opened rows. It reuses the meter’s lossless signed block packing. The receiving auditor supplies dimensions independently and checks the activation domain and framing. Changing the order or shape changes the verification context. Each frame is bounded before allocating its activation vectors.

On a subsequent four-request stacked run, 63,456,008 bytes of raw opened rows (including vector lengths) occupied 22,055,344 packed bytes. The **97 complete frames measured 22,206,992 bytes**, plus 388 bytes of length prefixes. Encoding took 68.7 ms, decoding took 70.2 ms, and verification after decoding took 1.257 s. The same cohort test starts a fresh process with only the pinned model path, fixed public prompt schedule and the private stream on stdin. That process independently prepared its weight checkpoints, verified all 97 frames and required EOF in 5.41 s including model load. On a second run, 97 frames again totaled 22,206,992 bytes, decode took 62.6 ms and warm verification took 1.157 s. The cold process finished in 5.35 s. A separate fresh process rejected a canonical frame with an altered weight binding. The activation packing does not hide the input or intermediate values. The reader checks matrix products under that context. It does not independently establish whole-model sequencing, sampling or payment authority. The paid model profile remains unchanged.

## Cross-protocol follow-ups

* **Host retention.** To find the first accepted PayWord spend the SDK now probes pinned, structurally checked snapshots for the sorted spend marker. It avoids rebuilding the D12 tree at every midpoint. The head and selected transition still require full checks. Compact payout still requires ordered host history. The host uses complete snapshots and keeps up to 8,193 pins for the 8,192-leaf workshop checkpoint. An incremental store must reproduce the predecessor and the first accepted spend before reclaiming anything.
* **Time and payment authority.** The funding observer signs a fresh challenge but uses a fixed slot. An independent advancing slot must travel with the accepted head and be checked again after a long computation. Exercise two orders, advance one to timeout while the other has pending work, and distinguish a new release from an already acknowledged payment. The SDK's delegated watch can schedule collection. It cannot sign a wallet spend.
* **Other roles.** Keygate’s existing anonymous tab uses DRGPOOL2 and DRGTAB01, with a caller-supplied audit result. Pool5 would need a separate authority adapter binding a verified Powercall to the exact lease. Onion's relay gate meters cells separately. Require a proof retry to count actual relay traffic without advancing the inference meter twice. Neither integration is active here.
