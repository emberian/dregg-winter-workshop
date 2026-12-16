# Recovering a buyer order when discovery disappears

The [service buyer](../../scripts/compute_service/buyer.py) keeps a signed
public roster in the buyer's separate, private state directory. The
native market-node order retains the digest of its signing and wallet
identities. Keep both directories. Do not create an order directory or
supply a different path to recover an interrupted purchase.

Before a new order, the buyer asks the pinned service for the current
directory and verifies it against the separately enrolled authority and
the durable epoch floor. Each route goes to one provider's signer and
encrypted stream proxy. No operator wallet, key path or fallback
withdrawal binary is passed to the local node. A new directory may update
routes for an unfinished order only when both signing pins and both
wallet descriptors still match.

Exit 75 with empty output means the native buyer is waiting for payout.
The buyer records that phase and closes the proxies. Subsequent attempts
have no compute launcher. A notification can cause the node to check the
ledger again. It cannot itself authorize any payment. Lost notifications,
a timeout, or a separate invocation with the same order do not require
another reservation. An archived roster authenticates historical records
without authorizing fresh work. A missing original order or lost roster is
an explicit stop. This includes loss between saving the directory and
starting the first native action. The buyer's local files and clock must
resist rollback.

Run from the repository root with Python 3.11+ and OpenSSL 3+.

```sh
python3 -m unittest scripts.compute_service.test_buyer
```

These six checks use fresh directory signatures and actual local TLS
with a recording substitute for market-node. They separately test
provider routing and the buyer's control decisions. The decisive retry
control shuts down discovery after losing a payout notification, then
checks the original order twice. The stub sees one invocation with live
proxies and two confirmations without them. The test would fail if a
second live invocation were needed, even if the returned tokens matched.
These tests do not perform encrypted inference, withdrawal or proof
verification. Those require the complete private-host rehearsal.
