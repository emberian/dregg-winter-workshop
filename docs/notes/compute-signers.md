# Who can sign an encrypted replacement?

16 December 2026 · local Unix sockets · private fixture ledger · R1 Everyday80

The [suffix tender](../../dreggference/crates/dreggference-sdk/examples/private_purchase/tender.rs)
can use two separate ML-DSA-44 signing processes. The buyer requires both
independently pinned responses, selects one offer and asks only that signer
to reserve the exact lease. An unavailable bidder stops this two-party
exercise. Recovery reads the recorded bids and reservation and uses the
pinned public identities alone.

## Private workshop setup

Use fresh state and short absolute socket paths. Start one signer per
operator. Each command serves indefinitely, writes exactly 89 bytes to
stdout at readiness and never prints private key material. Retain the public pin
separately before admitting the operator. A pin contains 57 Ed448 public
key bytes followed by SHA-256 of the ML-DSA-44 public key.

```bash
umask 077
base=$(mktemp -d)
mkdir "$base/roster"
export DREGG_TENDER_DIR="$base/roster"
"$PRIVATE_PURCHASE" signer 43 "$base/a" "$base/roster/43.sock" 3 >"$base/roster/43.pin" &
"$PRIVATE_PURCHASE" signer 45 "$base/b" "$base/roster/45.sock" 1 >"$base/roster/45.pin" &
```

In this demonstration the operator-side launcher uses the private
`a/key` or `b/key` for its C++ worker. Keep these files, both master
seeds, and the held-reservation directories away from the buyer. Publish
only the pins to a trusted buyer-owned directory. The example above assumes
a private trusted account for provisioning. Before a restart, retain the
same keys and slot forecasts. Use new socket paths in a fresh directory
and check each pin against its independent original before use.

Use a buyer-owned, mode 0700 directory. In external mode the node pins
the roster for each lease. Its worker launcher receives DREGG_OPERATOR_ID,
no key-file argument and no buyer prompt setting. The trusted operator
supervisor must provide the worker key itself. The [split test](../../scripts/check-split-order)
illustrates the local launcher. The [host test](../../scripts/check-host-order)
places the successor key and mailbox on a second machine.

The directory variable selects external signing. Missing pins or peer
failures in this mode cannot produce a fixture signature. Unset selects
the original local experiment. Keep the trusted pin files available under
the configured directory for award recovery even after both processes exit.

## Decisions and discriminating tests

The [signer](../../dreggference/crates/dreggference-sdk/examples/private_purchase/tender/peer.rs)
answers typed SDK invitations and reservations. For a held suffix it also
accepts a 148-byte credit message containing DRGPAY01, the exact leaf and
a 108-byte voucher. It reloads the saved reservation, checks the cumulative
voucher against its terms and scope, persists it, advances relative credit
and returns a one-byte ACK. A stale tick or unrelated leaf cannot unlock
another group. The [two-host check](compute-acceptance.md) uses this path. It checks
the registered model, accepted suffix shape, buyer, local scope, quote,
expiry, its own speed and key, exact lease and acceptance deadline.
The operator digest in a reservation binds both pinned keys. A different
leaf after a lost reply could otherwise create a second accepted commitment
for the same invitation. Before replying, each signer persists one digest
per request and syncs the directory. Exact retries reproduce the same
deterministic signature. Truncated or changed state stops service.

```sh
swarm-build cargo test --locked -j2 -p dreggference-sdk --example private_purchase \
    independent_keys_and_one_hold_after_missing_reply
```

The test signs with two fresh keys and rejects swapped pins, an altered
Ed448 key, wrong scope, model, policy, buyer, asset, deadline and extra
bytes. It discards a reservation reply, restarts the signer, tries a
different leaf **before** retrying the original, and checks the exact
acceptance after dropping both signers. A test that only retries the
original would also pass a signer that forgot its first commitment.

Each invitation is 208 bytes and each bid 4,000 bytes. The single-lease
reservation is 4,199 bytes and its signature 2,420 bytes. The existing
10,452-byte award format remains sufficient. A reservation is a signed
promise about capacity. It does not prove actual availability, the buyer's
accepted funding or the correctness of any computation.

## Remaining boundary

The signer uses the same operator identity as encrypted computation.
A process with the raw DPW seed could also derive the receipt signing key.
Unix socket access assumes trusted private endpoints, with no independent
network authentication. The operator journal prevents changing one hold
under its request ID. It does not schedule competing orders or protect a
rolled-back copy. Payout PRFs, clock, buyer and ledger remain fixtures.
This is a test of control over offer and reservation signatures, separate
from the [payout custody problem](market-node.md). Public testing requires
independent wallet keys and protected key provisioning, authenticated
capacity and time, a bounded queue and recovery across machines.
