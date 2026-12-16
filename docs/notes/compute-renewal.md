# What can a disconnected encrypted worker still collect?

**16 December update.** The [two-tick successor](compute-tender.md) also renews. The opening must reproduce exactly one registered schedule. An exhausted successor has one output, a zero refund commitment and the full four units due.

15 December 2026 · hbox · fixed R1 Everyday80 private auction example

A provider can now refresh an earned claim after unrelated transactions
age the funding root out of the ledger. The buyer, model, GPU, signing
service and saved answer can all be offline. The operator needs its
private channel opening, latest earned voucher, original package, retained
authority and access to the same trusted ordered market.

## Collect from the current ledger

For a fresh local purchase use the [compute environment](compute-hbox.md),
with absolute paths. Set the market and exit pin **before** funding. These
commands exercise a fixture D12 ledger and local test identities. Keep
all files private and the authority directory independently protected.

```bash
set -eu
umask 077
mkdir -m700 trial authority
export DREGG_MARKET_ROOT="$PWD/trial/market" DREGG_EXIT_PIN="$PWD/authority/original"
export PRIVATE_PURCHASE="$PWD/target/debug/examples/private_purchase"
export EARNED_EXIT="$PWD/target/debug/examples/earned_exit"
(cd trial && "$PRIVATE_PURCHASE" full >run.log 2>&1)
job=(trial/private-full-*)
test "${#job[@]}" = 1
"$PRIVATE_PURCHASE" renew "${job[0]}" <authority/original >authority/current.tmp
test "$(wc -c <authority/current.tmp)" -eq 72
mv authority/current.tmp authority/current
"$EARNED_EXIT" --withdraw "${job[0]}" <authority/current >authority/end.tmp
test "$(wc -c <authority/end.tmp)" -eq 32
mv authority/end.tmp authority/end
```

The original authority is 32 bytes of ledger pin, 32 bytes of channel
nullifier and eight bytes of earned quote, little endian. Only the first
field may change. Always use the original authority as input to `renew`.
If a renewal reply was lost, repeat it. Once a withdrawal may have
committed, retry **withdrawal** with its retained authority. Renewal
refuses a spent channel, including a refund that won at expiry.

[Renewal](../../dreggference/crates/dreggference-sdk/examples/private_purchase/renew.rs)
checks the original opening, verifier-approved cumulative frame, immutable
package and accepted history. An earlier valid voucher for the same channel
has the same nullifier. Checking the deterministic refund commitment also
binds the amount, using the original input salt and the 10-unit reservation.
The worker wallet separately checks the actual proceeds before withdrawal.

A still-accepted root needs no new proof. Otherwise renewal obtains a new
path for the original leaf and releases the market lock before proving.
It validates the staged result with the real settlement consumer on a
copy, syncs the package, reopens the ordered head, and switches the
`renewed.pin` pointer only while the channel remains available. The same
per-exit lock serializes renewal with withdrawal. A fresh randomized
proof cannot create another right. Original and previous packages remain
intact. The root directory and ordering authority must resist rollback;
copies can fork. No network finality or guarantee of collection after
expiry follows from this test.

## Test an aged payment

```sh
swarm-build taskset -c 6,7 scripts/check-encrypted-renewal cut new-cut
swarm-build taskset -c 6,7 scripts/check-encrypted-renewal full new-full
```

The [test](../../dreggference/crates/dreggference-sdk/examples/private_purchase/renew_test.rs)
copies five files from each real encrypted job to a private fixture branch.
It performs two rounds of 209 unrelated deposits, checking actual root
eviction. A separate branch settles the buyer refund first. The original
job is never modified by the fork test. The launch script accepts a warm
test executable via `RENEWAL_TEST_BIN`.

| Job | Earned | First renewal | Retry | Before / renewed claim bytes |
|---|---:|---:|---:|---:|
| Stop after projection 53 | 4 | 1.20 s | 42 ms | 270281 / 270089 |
| Complete 96, exact 11751 → 13 | 8 | 1.64 s | 38 ms | 267833 / 266281 |

Single observations. Wrong original pin, channel, amount, a valid
lower-value claim, changed delivery bytes and stale exit authority all
failed. Reopening after package sync but before pointer publication
retained the same proof. An interruption after the wallet confirmed
withdrawal and a lost success reply both returned the same terminal
pin. The vault was debited once. Refund-first rejected both attempts.

## Review and limits

The GLM and Kimi reviews prompted the lower-tick control, bounded reads,
explicit price and tick checks, a second live-leaf check under the final
lock, and truncation tests on every selected file. The market directory
lock waits for its owner. A parent holding it while waiting for its own
child blocked the initial contention test. The worker exit lock instead
fails fast. Negative subprocess checks require an ordinary error exit
and empty stdout, so a crash cannot satisfy them.

A racing spend or root eviction during proving invalidates publication.
A later eviction can still happen between publication and withdrawal.
Retry renewal from the original authority for an unspent channel.
The tests exercise changes between commands, without forcing a precise
mid-proof interleaving. Crashes can leave staging files. There is no
garbage collector or protection against hostile local filesystem writers.
The slot and identities are fixture inputs (settle at 450, expire at 500).
Renewal cannot recover a voucher the buyer never sent.
