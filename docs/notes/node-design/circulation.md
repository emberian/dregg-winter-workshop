# Can the supplier afford to lose a worker?

Quote three numbers when selling a continuation. The [primary reservation](../../../dreggference/crates/dreggference-sdk/examples/private_purchase/tender/grant.rs#L41) locks 10. Four authorized groups of 24 verified projections cost 8. To replace a worker after one group while its channel is still open, the buyer needs **16 available at the outset** under the current pricing and one-replacement rule. The [suffix tender](../../../dreggference/crates/dreggference-sdk/examples/private_purchase/tender.rs) needs another 6. The buyer may have enough to pay every invoice and still be unable to finish.

## One auction, three purchases

Proposed local D12 acceptance history, zero fees, quote units only. Keep the [pilot's](../compute-service-runs.json) verified encrypted Bonsai continuation and deliberately postpone the primary's collection on the third purchase.

1. Open one auction. Of 250 in the vault, the customer controls 140. Leave the other 110 untouched. Disable further deposits.
2. The customer buys twice from the same worker. Each purchase reserves 10, returns 2 and pays 8. Spend the first 130 change to fund the second. The customer holds 120 + 2 + 2. The worker holds two private notes of 8 each.
3. In separate runs the worker pays a supplier 15 or 16 from those notes. Restart the supplier with its own custody and authenticated history. The supplier buys from another operator. Interrupt after 30 verified projections, one authorized group. Resume from projection 25.
4. At 15 the supplier has 5 free. Require a visible funding shortfall before dispatch. At 16 it has 6 free. Finish without contacting the primary. Later collect both claims before expiry. The supplier retains its 8 refund. Reconcile 110 + 124 + 8 + 2 + 6 against the unchanged vault. Exercise exact spends with zero change explicitly.

## What needs building

Replace [per-order markets](../../../scripts/compute_service/runtime.py#L204) with one ordered test host. Generalize [funding](../../../dreggference/crates/dreggference-sdk/examples/funded_inference/escrow.rs#L207) beyond fixed buyer custody and 130 change. Join [retained claims](../pool5-claim-only.md) to [supplier proofs](../pool5-supplier.md) with actual policy admission, signed placement, recoverable envelopes and reserved ledger space for exits. Neither experiment runs that composition. Measure peak locked units, time blocked, proof bytes, retries and exit capacity. The host still controls ordering and clock.

Alternatively, offer the cheaper capital requirement by waiting for collection and spending the refund. Kill the primary's collector and measure that promise. At expiry race timeout against a delayed claim, drop the winning acknowledgement and demand one durable outcome. A timeout win leaves earned work unpaid. A [delegated grant](../market-grants.md) can authorize a watcher, but its separate escrow rules cannot extend the Pool5 deadline.
