# Keep an earned D12 payment, withdraw it later

16 December 2026 · private ordered workshop ledger · synthetic balances

The operator and host select a separate **retain-host** endpoint. A claim
creates spendable worker proceeds, an optional buyer refund and one exit
reservation. It consumes the channel without paying ETH, SOL or a public
quote balance. The operator can later redeem the proceeds with a second
signed authorization. The original full and compact payout endpoints
continue to require a withdrawal.

## Run the registered route

Use a funded job from the [market node](market-node.md). The funding
host needs the same ordered ledger and the grant recorded when the job
was funded. Set the same auction tier throughout. Use a new private
directory for the endpoint. The endpoint's stored mode and identity
prevent reopening the existing payout address as a retained endpoint.

```sh
DREGG_MARKET_ROOT="$LEDGER" market-node retain-host 127.0.0.1:0 "$RETAIN_STATE"
```

Send only the public `$RETAIN_STATE/provider` descriptor through a trusted
channel. Stop the worker service before collection. Its machine needs
its wallet, paid journal, original channel opening, funded operator key,
the pinned provider descriptor, and the independently known last tick.
The buyer and model can be offline.

```sh
export DREGG_LOCAL_WORKER=43
market-node compact-retain "$STATE" "$LEAF" "$TICK" "$RETAIN_PROVIDER" > claim.pin
```

A successful command returns exactly 32 bytes. This is a historical
**claim** pin. Use the buyer's independent original funding pin to
reconcile the ordered receipt. In this example a three-tick contract
costs three units per tick, and the worker earned one tick.

```sh
export DREGG_MARKET_ROOT="$LEDGER"
market-node retained-balance "$ORDER" 3 3 1 "$FUNDED_PIN" < claim.pin
market-node recover-retained-balance "$ORDER" 3 3 1 "$FUNDED_PIN"
```

The receipt class is `local_worker_retained`. Both commands check
the exact claim at its own predecessor and look for buyer change and
refund at the current head. Ordinary `balance` and `recover-balance`
still expect an actual public debit. A later worker exit cannot replace
the original buyer receipt.

To authorize a **separate full withdrawal** to the fixed workshop
destination, the worker uses the same state and private endpoint.

```sh
market-node compact-redeem "$STATE" "$LEAF" "$TICK" "$RETAIN_PROVIDER" > exit.pin
```

Retain the original job directory through both acknowledgements. A
replacement host reopens the same endpoint state and ledger. Repeat
the original command after a lost reply. A changed head during
submission requires a fresh opening and approval. An already published
exit must match the saved exit packet and signature before recovery.

The corresponding encrypted signer commands are `encrypted-retain` and
`encrypted-redeem` with the signer state, hex leaf, tick and retained
provider. Use `encrypted-retained-balance DIR EXIT_AUTHORITY` with the
claim pin on stdin. Existing encrypted buyer automation still requests
the withdrawal route. Do not switch a running order to another mode.

## Trust and retention

* [Host](../../dreggference/crates/dreggference-node/src/market/payout.rs).
  Check the signed request on the live private connection, pinned worker
  identity, original grant and cumulative voucher. Compute the due amount
  independently. Verify the exact [D12 settlement](../../dreggference/crates/dreggference-node/src/market/payout_apply.rs)
  against the current head outside the writer lock. Check the head again
  and atomically persist the [ticket and settlement](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/retained.rs).
* [Operator](../../dreggference/crates/dreggference-node/src/market/compact.rs).
  Verify the funded leaf and right edge, prove the claim and open its
  encrypted receipt. Check owner, positive amount, quote asset, amount
  left for refund, positions, binding and proof before saving the
  `retain-intent-*` signature. The two phases `DREGG_PAYOUT_PHASE=prepare`
  and `submit` apply to collection only. Publish the intent to durable
  protected storage before submitting on a volatile worker.
* [Recovery](../../dreggference/crates/dreggference-node/src/market/retain.rs).
  Look up the channel's first consumption, reconstruct exactly one
  claim and check the operator signature. The local `retained-note.bin`
  contains private metadata, an encrypted receipt and the compact
  path witness. The [wallet API](../../dreggference/crates/dreggference-node/src/paid_service/compact.rs)
  reconstructs a standard D12 input from this material and the wallet.
  A fresh path, unspent check, and new approval remain necessary for
  any later spend.
* [Reserved withdrawal](../../dreggference/crates/dreggference-node/src/market/redeem.rs).
  Refresh the payment's actual leaf against a current D12 root. The
  worker creates a full spend, validates its marker and signs a digest
  tied to the receipt effect, head and withdrawal statement. Retain
  both `redeem-*.bin` and `redeem-*.sig`. The host verifies the full
  spend and consumes the reservation with the debit. The wallet
  independently checks the resulting note root. An already consumed
  ticket cannot authorize a second withdrawal.

The host remains a trusted ordering and availability authority. The
wallet cannot independently recompute a private ledger pin from its
compact openings. Authority for the association between the private
worker note and a later withdrawal comes from the operator's signed
decision and local opening checks. The reserved space does not prove
solvency or guarantee host inclusion, a recovery deadline, refund
capacity or chain finality. The workshop uses fixed domain, slot,
destination and test wallets. A retained input is suitable for the
[supplier experiment](pool5-supplier.md), but this endpoint has no
general supplier relay or ticket release for onward transfers.

## Paid replay

Use a private paid run from `scripts/check-market-node paid` and a
matching compiled wallet. The [test](../../dreggference/crates/dreggference-node/src/market/payout_test.rs)
forks only the funded snapshot and exercises independent processes
over loopback. No model is run during replay.

```sh
DREGG_NETWORK_RUN="$PAID_RUN" VERIFIED_PURCHASE="$MARKET_NODE" \
  DSIG_THREADS=2 RAYON_NUM_THREADS=2 cargo test --offline --locked -j2 \
  -p dreggference-node --bin market-node retained_worker_after_intent_and_host_death \
  -- --ignored --nocapture --test-threads=1
```

In the initial private replay the operator fetched a 1,988-byte compact
opening. After 209 deposits it fetched 2,436 bytes. The corresponding
full snapshots grew from 13,130 to 19,858 bytes. The worker first stopped
after saving its intent. The restarted worker submitted the same claim
and the host died after committing, before acknowledging it. A later
deposit moved the head. A fresh operator with 5,395 bytes of common job
state and a 2,420-byte signed intent recovered the original claim twice.
The 266,313 bytes of attempt files on their own failed, as did an altered
signature. A cold buyer recovered six unused units and a three-unit
worker payment without a withdrawal. These byte counts exclude network
framing and depend on randomized proof output and endpoint descriptors.

The [integrated replay](pool5-preproduction.md) also exercised the
separately signed reserved withdrawal. The current head advanced with
that debit and an unrelated deposit. The operator recovered the exact
withdrawal again, the claim still returned its original pin, and the
buyer recovered its original bill without changing that newer head.
The encrypted signer variant has not been exercised end to end.
