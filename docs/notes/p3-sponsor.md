# Who pays when the other wallets leave?

For a local DirectP3Lab trial I would offer **one prepaid attempt**, with
a separate decision for withdrawal. The sponsor pays gas. A participant
can bring a third-party underwriter instead of holding gas money.
An attempt can fail and consume the allowance. Refuse before signing if
funding is short. Never count the note, the vault's reserves, a future
withdrawal or a promise to reimburse as available money.

The [offline quote](../../dreggference/scripts/p3_sponsor.py) models this
policy. The local vault has no fee collection or reimbursement mechanism.
The script reads archived receipts and sends nothing.

## What a wallet could show

At the [workshop scenario](settlement-direct.md) of 758,122,594 wei/gas
and $1,399.855/ETH, these are rate-8 gas costs **per participant**, with
one root publication per phase. Dollar figures are rounded illustrations.
The script admits in integer wei. Neither price is a market observation.

| Attempt | Successful receipt gas, whole phase | Mean cost | Ceiling at browser limits | Proposed ceiling |
|---|---:|---:|---:|---:|
| Solo encrypted transfer | 11,896,402 | $12.63 | $35.61 | $13.96 |
| Solo recipient exit | 11,916,123 | $12.65 | $35.61 | $13.96 |
| Shared transfer, 8 invoices | 65,457,741 | $8.68 | $22.26 | $9.84 |
| Shared transfer, 16 invoices | 126,276,582 | $8.38 | $20.03 | $9.49 |
| Shared exit, 16 invoices | 126,911,290 | $8.42 | $20.03 | $9.49 |

* **Send now with [encrypted delivery](p3-delivery.md)**. The recipient
  can recover with their credential and public history. The sender's
  separate change exit would need its own quote.
* **Wait for [16 invoices](p3-joint.md)**. Retain the invoice, authorize
  public grouping and supply the full proof packet before accepting.
  Require one funded group order covering all 16 attempts, certificate
  and publication before starting. Split the bill equally, including
  failed work, only with explicit consent. Under the proposed limits this
  requires 6,782,828,083,193,750 wei per participant. If a seat goes
  missing before acceptance, wait or request a fresh solo quote. A bare
  batch packet cannot acquire encrypted delivery by changing the fee.

The direct control for the same 16 invoice packets consumed 186,983,055
gas including publication. The solo delivery archive has a different
router, memo and payment shape. Setup, funding, proof generation, operator
overhead, refunds, collection and retries are excluded throughout.

## Limits a signer could enforce

The [browser driver](../../dreggference/web/scripts/evm-check.mjs) requests
16,777,216 gas **for each transaction**, even publication. The browser
column applies the scenario fee ceiling to these limits. The driver does
not pin that price. The proposed column would require a signer enforcing
lower gas limits and the all-in fee ceiling on zero-value calls.

| Call | Proposed gas limit |
|---|---:|
| Solo transfer or exit, rate 8 / 5 | 13M / 14M |
| Certificate, width 16 / 8 | 15M / 10M |
| Shared row, rate 8 / 5 | 8M / 9M |
| Root publication | 150k |

All archived receipts fit these numbers. The subsequent
[combined delivered batch](p3-joint-delivery.md) submitted its width-16,
rate-8 certificate, individual rows, direct controls, publication and
stale attempt with these caps and a fixed fee ceiling. Those local
transactions passed. Other widths, profiles, states and live-network
conditions still require their own validated limits.

## What a failed prefix costs

The [race](../../dreggference/web/scripts/p3-batch-wallet.mjs) let one
wallet settle directly after certification. A relay paying the certificate
and first stale row spent 13,518,063 + 2,393,280 gas, or **$16.89** at the
scenario price, excluding the competing direct spend. If everyone then
leaves, income conditional on shared completion can be zero. Even a
successful certificate alone costs $14.35. A stale receipt at the calldata
floor supplies no bound on another failed call.

For each job reserve the whole phase before any signature. Pending includes
all remaining authorizations, even after a lost response or peer timeout.
For one operator across all jobs maintain

    sum over jobs max(0, charged + pending limits × max fee − collected) ≤ funded loss allowance

Admission checks this sum with the new job included. Every definitive
outcome replaces exactly one hold with a charge no larger than that hold,
including a revert. Unique settled repayments only lower exposure.
Stopping, including after admission, preserves the inequality. Advances
are exclusive to one job. Surplus cannot cover another job. A prepaid
underwriter must cover actual costs even on failure. Reconcile unused
funds separately once all authorizations are definitively closed.

A customer who reimburses **after** completion requires the same initial
operator allowance as pure speculation. With zero advance the tighter
16-row transfer requires 108,525,249,331,100,000 wei of funded risk.
The first stale row, unknown transactions and any fresh retry all compete
for that same allowance. An uncollected loss continues to consume it.
The model conservatively keeps even unused holds indefinitely if no
final receipt arrives. This protects the limit at the expense of capacity.

## Connecting a Lair

This single-writer model follows the [service risk invariant](solana-service-proofs.md).
A possible integration would bind the accepted order in a
[Lair Anchorcall](../../panzk/crates/panzk-zkvm/src/lair.rs) and grant
each dispatch via a narrowly scoped Powercall. Pin chain, vault, router,
packet digest, ordered cohort, consent, deadline, payer, nonce and exact
transaction limits. Serialize reservations and cash receipt IDs in one
durable journal before signing. Reconcile against authenticated final
outcomes. A local deadline alone cannot retire an outstanding signature.
Any replacement signer must inherit the journal. The Python model assumes
these inputs and does not implement persistence, signing or finality.

## Run offline

Each quote starts with a fresh hypothetical allowance. The default refuses
an unfunded transfer. The tests reuse a single account across jobs.

```sh
python3 dreggference/scripts/p3_sponsor.py
python3 dreggference/scripts/p3_sponsor.py --width 1 --phase exit --prepaid
python3 dreggference/scripts/p3_sponsor.py --tight --prepaid
python3 dreggference/scripts/p3_sponsor.py --tight --risk-wei 108525249331100000
python3 dreggference/scripts/p3_sponsor.py --max-wei-per-gas 1000000000 --usd-per-eth 1500
python3 dreggference/scripts/p3_sponsor.py --test
```
