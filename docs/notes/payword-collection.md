# When should a worker cash a PayWord?

**Keep exact cumulative vouchers for repeat service.** A client can check an
[inference result](../../dreggference/crates/dreggference-node/src/inference.rs#L578)
without any settled tick. The [direct client](../../dreggference/crates/dreggference-node/src/main.rs#L2516)
checks a signed receipt, query authorization, freshness and the output sketch
before releasing payment. The worker checks that a tick advances a funded
allowance. The [vault](../../identity/crates/dregg-tab/src/vault.rs#L425)
checks the latest voucher when moving money, pays only the increase over
the settled tick and releases unused reserves at close. Whoever controls
the funds must enforce that last rule so either party can disappear.
A claim says how much the payer released. It cannot prove delivery or
reverse a prepayment for a bad answer.

## Three different clocks

* **Work.** The [native worker](../../dark-pouw/dark-pouw-worker.cpp#L720)
  tracks fees in memory per tab and allowance. It can advance one packed
  barrier on credit, with sub-tick rounding. The next request can carry
  payment for the last barrier. [Flushing pending ticks](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu.rs#L2586)
  delivers them to the worker. Funding can be vouched for by a
  [pinned attestor](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu.rs#L570).
  The [HTTP worker](../../dreggference/crates/dreggference-node/src/http_node.rs#L2900)
  offers a direct tab one query of credit. Pool tabs and vault channels
  require prepayment. Credit leaves the worker exposed on the last answer.
  Prepayment shifts that risk to the client.
* **Model tab.** The [serving CLI](../../dreggference/crates/dreggference-node/src/main.rs#L2641)
  sweeps every 60 seconds by default at 250,000 gross atoms or within
  1,500 slots of the last guaranteed claim slot. That slot is expiry plus
  configured grace (at least 150) plus 150. [Claims remain possible](../../dreggference/crates/dreggference-wire/src/tab_escrow.rs#L38)
  until finalization. The [submitter](../../dreggference/crates/dreggference-node/src/http_node.rs#L7073)
  sends a transaction per [4,096 ticks](../../identity/crates/dregg-tab/src/lib.rs#L70)
  or fraction thereof.
* **Merkle PayChannel.** The [RPC worker](../../dreggference/crates/dreggference-node/src/http_node.rs#L4232)
  scans every 10 seconds, collecting the highest persisted voucher at
  [1,000,000 gross atoms](../../dreggference/crates/dreggference-node/src/paychannel.rs#L39)
  or on [close request](../../dreggference/crates/dreggference-node/src/paychannel.rs#L774).
  Solana grants [4,320 slots](../../dreggference/crates/dreggference-wire/src/pay_channel.rs#L46)
  after that request. The [relay watcher](../../dreggference/crates/dreggference-node/src/blind_relay_pay.rs#L289)
  takes its own threshold and interval. The [relay CLI](../../dreggference/crates/dreggference-node/src/main.rs#L3340)
  starts forwarding without that watcher.

## What the 59% costs

The [LiteSVM tunnel](../../dreggference/crates/dreggference-node/tests/full_system/blind_onion.rs#L156)
prepays one 4 MiB ingress block and 20 worker ticks. It forces collection
for both. After 15% treasury, zero creator royalty and one 5,000-lamport
fee each, ingress keeps 3,500 of 10,000 and the worker 12,000 of 20,000.
The 59% is 5,000 divided by the relay's 8,500 credit. Setup is excluded.

For 100 blocks at those prices, assuming sufficient reserves and one fee
per successful redemption, the calculation in lamports is

| Collection policy | Fees | Relay net |
| --- | ---: | ---: |
| Collect every block | 500,000 | 350,000 |
| Collect voucher 100 once | 5,000 | 845,000 |
| Independent 1% tickets paying 100× | 5,000 expected | 845,000 expected |

Both latter policies spend 0.59% of aggregate pre-fee credit in expectation.
With tickets the chance of zero pay after 100 blocks is `0.99^100 ≈ 36.6%`.
Relative standard deviation is `sqrt(99/n)`, still 44.5% at 500 blocks.
The single-inference fixture reserves only 16 relay blocks and 100 worker ticks. Even one
winning relay ticket exceeds that channel's reserve. A cap on winners
changes expected pay unless the issuance rule accounts for it.

Tickets could help across unrelated one-off payers where a single voucher
cannot span their channels. They need funding for actual wins, a unique
draw bound to the service and both parties before either can choose to
abort, and one redemption per winner. A worker-selected signature and
payer-selected leaf alone give no such guarantee. Compare against batching
independent claims before adding that mechanism.

## Measured collection across reconnections

The [LiteSVM test](../../dreggference/crates/dreggference-node/tests/full_system/blind_onion.rs#L358)
uses a separate 128-tick relay channel. A hundred loopback connections
each bought a 64 KiB allowance, with 41,300 bytes of metadata responses
in total. The relay registry restarted before settlement. The payer
released 100 vouchers. No tick had been settled. The first collection
paid 850,000 lamports to the relay before a 5,000 fee, giving 845,000
net. The treasury got 150,000. Retrying added zero. A 101st stream was
interrupted after its header. That bill was below the normal threshold.
During close grace the relay collected 3,500 net for it. Closing released
the remaining 270,000 back to the vault. Buying an allowance does not
establish completion of an inference job.

The tests also use full Merkle paths for self-contained vouchers, and
fresh session material for each independent encrypted request. Production
settlement logic is unchanged. With a local SBF build, run

```sh
DSIG_THREADS=2 cargo test -j2 --locked --offline -p dreggference-node --test full_system_litesvm_acceptance -- full_system::blind_onion:: pay_channel_vouchers_pay_for_inference_and_the_watcher_settles_on_close --nocapture --test-threads=1
```

For local credit, [Spined already runs the vault](../../dreggference/crates/dreggference-node/src/settlement.rs#L1135)
and replays its ledger without Solana. Its test meters synthetic ticks.
Connecting that backend to actual paid inference would demonstrate local
accounting under the daemon's authority. Use the Solana fixture separately
to test custody of on-chain funds.
