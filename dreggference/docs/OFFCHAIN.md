# Who runs a paid inference?

The [tunnel acceptance test][tunnel] sends an encrypted projection through two relays, verifies all 128 outputs and settles two prepaid bills against compiled programs in LiteSVM. One payer buys a 4 MiB block from the ingress and 20 ticks of worker service. The egress forwards for free. Registration goes directly to the worker. The pay desk handler runs in process and the tunnel uses loopback sockets.

| Bill | Payer debit | Payee credit | Treasury | Collection fee | Payee net |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ingress | 10,000 | 8,500 | 1,500 | 5,000 | 3,500 |
| Worker | 20,000 | 17,000 | 3,000 | 5,000 | 12,000 |

All figures are lamports in this fixture. The table excludes setup and funding fees. The ingress rejects an unpaid connection and recovers its bill by reopening the journal after disconnect. A duplicate voucher, another watcher pass and a repeated worker claim pay nothing extra. This measures a single immediate collection for each payee. A relay can spread its fee across several blocks by collecting a later cumulative voucher, subject to its claim window and credit exposure.

## Start locally

The [protocol lab][lab] runs three independent examples. POST `{"seed":7}` to market and projection, and `{"seed":7,"ticks":3}` to tab. The seed controls a scenario within a route. Reusing it does not transfer a worker identity, receipt or balance between routes.

| Route | What to inspect |
| --- | --- |
| [`/v1/lab/market/run`][market] | A publisher commits two PTQ1 matrices. Two operators sign three adverts. The client drops a cheap partial match, draws by bond and reroutes when the winner starts unbonding. Keys are public fixtures and chain records are local. |
| [`/v1/lab/projection/run`][projection] | A signed wrong answer fails before the client reads the decryption key. A separate accepted answer matches plaintext arithmetic. The small test ring is insecure. |
| [`/v1/lab/tab/run`][tab] | The payer and worker advance PayWord ticks. The escrow rules calculate a cumulative claim and refund in memory. |

For a complete local model, [the synthetic GGUF CLI test][gguf] compares generated tokens from `bonsai-infer --in-process-dev` and `bonsai-reference`. The [process test][process] starts a real TCP worker and resumes the payer file in a second client process. Its RPC server is a test double. The [full-system deployment][deployment] uses compiled programs behind a loopback JSON-RPC bridge.

## Follow the handoffs

| Who hands what to whom | Existing executable path | Boundary to keep visible |
| --- | --- | --- |
| Publisher → operator → client | [Worker adverts][advert] bind the manifest, layer claims, endpoint and price with Ed448 and ML-DSA-44. [`query --discover-workers`][discover] reads each operator's identity, bond and model, then [rechecks the selected operator][recheck]. | [The CLI resumes an existing tab after drawing][resume]. If the draw picks a different payee, it refuses. Select before opening a tab, or restrict a resumed session to its funded operator. A layer claim still needs a successful serving check. |
| Payer → worker | In [the tunnel test][tunnel], the owner registers the escrow and binds the query key over direct HTTP. Ticks, key staging and the encrypted query travel through ingress and egress. The client verifies and compares all 128 clear outputs. | The worker sees the control connection. [Prepaid credit and verified answer acceptance][prepay] are separate events. A rejected answer cannot undo a tick already sent. |
| Worker → tab collector → creator and treasury | [The serving loop][serve] sweeps claims. [`submit_tab_claim`][claim] uses the [SDK checkpoint builders][checkpoints]. The [SDK payout test][payout] checks DREGG, SOL, other SPL and refunds. | The tunnel test submits the claim directly and asserts gross payout. The fixture sets royalty to zero. [The split rule][split] deducts creator royalty first, then charges treasury on the remainder for non-DREGG payments. |
| Vault owner → channel payee | [The channel acceptance test][channel] prepays two queries, refuses a third, accepts another voucher and requests close. The [channel watcher][settle] settles tick **3** during the grace period. | The highest admitted voucher and the bill for answered work can differ. A `PayChannel` names its own payee and split. Its settlement is independent of a model tab claim. |
| Relay customer → ingress | [The pay desk and byte meter][meter] check vouchers and persist bills. [Reopening the registry][reopen] recovers credit already spent. The [SDK relay test][relaypayee] settles to an unbonded payee. | [`blind-relay`][relaycli] starts the forwarding hops. The desk, meter and [relay settlement watcher][relaywatch] are library components that the command does not start. |
| Client → standby → challenger | [The four-layer generation test][failover] completes after a bad primary, quarantines it and packages evidence for court. [The CLI][outbox] can export the judged outbox. | Standbys use explicit endpoint and key pins. [Packed GPU mode refuses standbys][packed]. [Automatic court driving][driver] is scoped to in-process evidence. An exported remote receipt has no automatic filing step here. |
| Challenger → court → defending worker | [The packed batch test][court] evicts an honest reply from RAM. The challenger completes the [ML-DSA receipt job][job] and [opens a bond dispute][bond]. [CourtWatcher][watch] reads the journal, answers Case B rounds, releases the bond record and closes the case. | This test uses an ephemeral payer and a small ring. It demonstrates court collection independently of the tunnel's paid query. [The restart control][restart] compares retained and missing defenses in an in-process court. |

The worker has separate recovery obligations. [The signing log][signlog] prevents a conflicting signature for an existing sequence. [The tab journal][bill] recovers the worker's bill. [The defense journal][defense] keeps material needed to answer a later challenge. A successful claim proves none of the other recovery steps. [`defend --once`][defend] can answer existing cases without starting the serving listener.

For a different settlement backend, [the local Spined test][spined] streams 1,337 units, settles twice, refunds the balance and reloads the ledger. Its service units are ticks. The test does not run a model projection.

## Focused test commands

Run individual filters from the Cargo workspace. The first three need no validator or external model.

```sh
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-node --test total_system bonsai_infer_cli_matches
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-node --lib paid_relay_
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-node --lib live_chain_recheck_drops
```

The following node tests load `dreggference_program.so`, `dreggference_col_dispute.so` and `qsag_solana_sbf.so` from [`dreggference/target/deploy`][deployment]. Set `DREGG_PROGRAM_SO` to override the first path for the node tests. The SDK relay test uses the [SDK's program lookup][sdklookup].

```sh
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-node --test full_system_litesvm_acceptance paid_inference_through_drgblnd1
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-node --test full_system_litesvm_acceptance pay_channel_vouchers_pay
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-node --test full_system_litesvm_acceptance packed_batch_case_defended
DSIG_THREADS=2 cargo test -j2 --offline --locked -p dreggference-sdk --test svm_e2e pay_channel_settles_to_a_relay
```

## What remains to connect

1. **Discover before paying.** [The default worker fixture][worker] omits the persistent Ed448 signer that adverts require. Use the registered key and a temporary journal as in [the court fixture][court]. Check the live advert before opening the tab and give a separate creator a nonzero royalty.
2. **Run metering from the relay CLI.** Restore the registry before listening. Expose billed bytes and cumulative vouchers alongside worker fees. Test an interrupted stream that earns relay credit without a completed projection.
3. **Restart the worker too.** Reload the signing, defense and billing journals. Replace direct tab submission with [one sweep][sweep]. Measure aggregation against immediate collection at the last safe claim slot.

A later court extension should challenge the exact receipt from the paid session. First verify that its model roots, receipt format, signing identity and retained openings match the court inputs. The existing packed fixture uses different inputs, so a verdict from that fixture cannot establish recourse for this request.

[lab]: ../crates/dreggference-node/src/protocol_lab/mod.rs
[market]: ../crates/dreggference-node/src/protocol_lab/market.rs
[projection]: ../crates/dreggference-node/src/protocol_lab/projection.rs
[tab]: ../crates/dreggference-node/src/protocol_lab/tab.rs
[gguf]: ../crates/dreggference-node/tests/total_system.rs#L821
[process]: ../crates/dreggference-node/tests/total_system.rs#L272
[deployment]: ../crates/dreggference-node/tests/full_system/cluster.rs#L43
[worker]: ../crates/dreggference-node/tests/full_system/cluster.rs#L160
[advert]: ../crates/dreggference-node/src/http_node.rs#L2536
[discover]: ../crates/dreggference-node/src/main.rs#L4049
[recheck]: ../crates/dreggference-node/src/worker_discovery.rs#L610
[resume]: ../crates/dreggference-node/src/main.rs#L3524
[tunnel]: ../crates/dreggference-node/tests/full_system/blind_onion.rs#L156
[prepay]: ../crates/dreggference-node/src/channel.rs#L855
[serve]: ../crates/dreggference-node/src/main.rs#L3224
[claim]: ../crates/dreggference-node/src/http_node.rs#L6995
[checkpoints]: ../crates/dreggference-sdk/src/pq_tab.rs#L162
[payout]: ../crates/dreggference-sdk/tests/svm_e2e.rs#L1285
[split]: ../crates/dreggference-wire/src/protocol.rs#L511
[channel]: ../crates/dreggference-node/tests/full_system_litesvm_acceptance.rs#L313
[settle]: ../crates/dreggference-node/src/paychannel.rs#L784
[meter]: ../crates/dreggference-node/src/blind_relay_pay.rs#L564
[reopen]: ../crates/dreggference-node/src/blind_relay_pay.rs#L596
[relaypayee]: ../crates/dreggference-sdk/tests/svm_e2e.rs#L5949
[relaycli]: ../crates/dreggference-node/src/main.rs#L3340
[relaywatch]: ../crates/dreggference-node/src/blind_relay_pay.rs#L289
[failover]: ../crates/dreggference-node/src/bonsai_engine.rs#L14047
[outbox]: ../crates/dreggference-node/src/cli_total.rs#L1554
[packed]: ../crates/dreggference-node/src/cli_total.rs#L603
[driver]: ../crates/dreggference-node/src/cli_total.rs#L520
[court]: ../crates/dreggference-node/tests/full_system/court_defense.rs#L101
[job]: ../crates/dreggference-sdk/src/pq_receipt.rs#L66
[bond]: ../crates/dreggference-sdk/src/bond_dispute.rs#L113
[watch]: ../crates/dreggference-node/src/court_watcher.rs#L120
[restart]: ../crates/dreggference-node/src/bonsai_engine.rs#L16343
[signlog]: ../crates/dreggference-node/src/http_node.rs#L9287
[bill]: ../crates/dreggference-node/src/http_node.rs#L9768
[defense]: ../crates/dreggference-node/src/defense_journal.rs
[defend]: ../crates/dreggference-node/src/main.rs#L3163
[spined]: ../crates/dreggference-node/src/settlement.rs#L1135
[sdklookup]: ../crates/dreggference-sdk/tests/svm_e2e.rs#L117
[sweep]: ../crates/dreggference-node/src/http_node.rs#L3092
