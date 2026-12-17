# Recover one authorized D12 purchase after losing the buyer

16 December 2026 · settlement · Rust market-node · Everyday80 · private loopback

A buyer authorized a three-tick lease, stopped immediately after the
portal selected the award, then restarted without a funding
acknowledgement. The buyer recovered that reservation and bought one
verified step from the registered Bonsai operator. The worker retained
the proceeds with the buyer offline and withdrew later. Repeating both
requests returned the original receipts. The buyer recovered the same
bill and answer in fresh processes.

| What happened to the original 140 quote units | Amount |
|---|---:|
| Reserved at 3 units per tick | 9 |
| Immediately available change | 131 |
| Earned by the worker | 3 |
| Refunded to the buyer | 6 |
| Buyer after settlement | 137 |

The buyer and operator were distinct Rust processes communicating over
direct loopback iroh. The operator loaded the pinned 429,183,456-byte
Bonsai 2B model and checked 23,547,272 bytes of cached preprocessing.
The one-step proof reply was 20,138,843 bytes. The worker reported
262.586 seconds to produce or reopen it. The buyer waited 262.771
seconds for the reply. Those times overlap. This was a fresh paid run
with a prepared model cache, not a latency forecast.

## Where the decision lives

1. The [buyer mandate](../../dreggference/crates/dreggference-node/src/market/mandate.rs)
   binds the order and permitted routes. The local owner signs a Bushel
   delegation and drops its source slots. The buyer checks the accepted
   operator, the recovered auction balance and the debit with the
   [Lean-compiled reserve book](../../dreggference/crates/dreggference-node/src/market/mandate/Reserve.lean).
   The tender key consumes the delegated capability. Lair dispatches an
   Anchorcall and signs the latch. This produces a candidate for the
   shared market. The dispatch by itself does not publish a winner.
2. Before any exclusive choice, the [market buyer](../../dreggference/crates/dreggference-node/src/market/mod.rs)
   prepares the D12 funding transition and saves the original signed
   evidence, channel opening, order, buyer checkpoint and protected
   buyer head. The host records the operator grant and observation.
   The approved order contains the digest of the entire funded ledger.
3. Under the existing exclusive writer lock, the
   [SDK](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/ordered_funding.rs)
   checks that digest and the previous history, then durably publishes
   the immutable snapshot and a 192-byte recovery record. The record
   contains the kernel, mandate predecessor, signed award digest,
   prior history digest, funded pin and checksum. The file writer
   syncs both the file and its directory before returning.
4. The existing AnchorPortalHost selects one successor per mandate.
   Its value binds the signed award and **the exact funded pin**.
   Only that decision can advance the market head. The host syncs
   the head, removes the recovery record and finally acknowledges
   funding to the buyer. The order's `funded.pin` file is a receipt
   for that decision. There is no handshake with the operator on
   recovery and no automatic rebid.
5. The original purchase path verifies the operator reply through its
   native inference policy before releasing a tick. One dropped payment
   acknowledgement caused one reconnect. With the buyer order directory
   offline, [the worker](pool5-retain-host.md) submitted the earned
   claim and received a shielded note. A second authorization consumed
   its exit ticket and withdrew three units. The two decisions have
   different pins. Retrying the claim after redemption still returned
   the original claim. Both buyer bill readers agreed.

The paid run produced three ordered checkpoints for funding, retention
and redemption. The final binary separately reproduced the original
buyer authorization report and passed the paid worker interruption
replay on that same job. The final build added an earlier expected-pin
comparison to the storage writer. It reran all three funding cuts and
the two-operator admission controls. It did not repeat model inference.

## What a replacement writer does

Every LocalMarket opener resolves an interrupted funding record while
holding the writer lock. It never reruns selection. It compares the
record to the complete previous history and the portal choice.

| Interrupted state | Next opener |
|---|---|
| Prepared snapshot and record, no portal selection | Keep the old head. No grant consumption or funding acknowledgement. |
| Portal selected, head still behind | Read the exact selected snapshot, check its pin and append rules again, then advance once. |
| Head already contains the selection | Check it and remove the record. Never append the pin twice. |
| Torn record, conflicting selection or missing selected snapshot | Refuse to proceed. Keep the decision and history intact for repair. |

Use `market-node recover-reserve ORDER` with the original buyer head,
tender key and market directory for an approved lease before inference.
For an active lease use `resume-buy`. Historical pre-upgrade receipts
retain their original buyer checkpoint check. New funding always
publishes the pin-bound choice. A bare older choice cannot activate a
new pending record.

## Reproduce

Use a private build and fresh directories. The optional
`test-funding-interruption` feature adds process exits at three specific
durability boundaries. Normal builds omit them. The shell starts
processes and checks their outputs. Rust makes the decisions.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
cargo build --locked --offline -j2 -p dreggference-node --bin market-node \
  --features dreggference-sdk/test-funding-interruption
export MARKET_NODE="$PWD/target/debug/market-node"
root=$(mktemp -d)
for phase in prepared selected committed; do
  scripts/check-market-node "reserve-$phase" "$MODEL" "$root/$phase"
done
scripts/check-market-node retain "$MODEL" "$root/paid" "$ROW_CACHE"
```

The run here linked the current SDK, Rust node library and market CLI
against private warm workspace dependencies on hbox. The operator and
observer were stopped before the refund checks. The selected and
committed cases separately withheld the snapshot and truncated the
record. Each refusal left the head untouched. Restoring the original
bytes allowed two identical recoveries, a full timeout refund and cold
buyer reconciliation. A closed lease could not be resumed.

Seven scoped Rust tests passed, including the historical award test.
The new signed-authority control rejects an incorrect candidate pin
before publication, a second nomination under the same predecessor,
and a later checkpoint presented as the original one. A fresh process
also replayed the paid job with the worker interrupted after saving its
intent and the host stopped after committing but before replying.

## Scope

This is an actual registered purchase on a trusted local D12 market
with workshop balances, a local issuer and a static clock. The model
operator sees the prompt. The SemVM proof establishes the debit. The
host still authenticates the order, custody, funding and unique
publication. Recovery requires the protected buyer head and intact
authoritative market directory. Copying or rolling back that directory,
physical storage failure and losing the buyer's key are outside the
test. No public chain or settlement bridge is involved.

The [stipend acceptance test](settlement-finish.md) remains broader.
Here the worker redeemed its proceeds. Using the same receipt to pay a
supplier without a public debit requires a separately authorized
onward spend and a rule for its reserved exit space.
