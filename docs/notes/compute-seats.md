# One operator, two valid reservations

16 December 2026 · private encrypted signer · R1 Everyday80 workshop

A request-specific reservation log prevents a buyer from changing a hold
on retry. It cannot prevent two different valid requests from consuming
one advertised slot. The [signer](../../dreggference/crates/dreggference-sdk/examples/private_purchase/tender/peer.rs)
now serializes capacity decisions under its existing operator directory
lock. A quote remains nonbinding. A competing hold receives the advisory
eight-byte DRGBUSY1 rejection before funding. No short response authorizes
a spend.

## What the test distinguishes

1. Two clients enqueue independent, valid equal-price reservations through
   separate Unix streams before the signer processes either. The single
   signer processes A first. Verify its signature and check B receives busy
   without a grant directory. A second process must fail to open the signer
   directory. This exercises overlapping client requests with one serialized
   writer.
2. Lose A's acceptance and reopen. Submit **B first**. A signer that forgot
   all its promises could still reproduce A's deterministic signature.
   Refusing B first distinguishes remembered capacity from recomputation.
   Exact A retry must then return the original bytes.
3. A partial voucher and a corrupted final voucher leave B waiting.
   A valid final voucher permits B's hold. Recreate the durable intermediate
   state between publishing the release marker and publishing vacancy,
   then restart. Require the signer to finish the release.
4. Once B holds the slot, retry A's reservation and replay its credit.
   The old reservation must fail. Only A's exact final voucher can recover
   its historical acknowledgement. Neither effect can free B's slot.
   Removing the capacity record from a directory with prior holds must
   prevent startup.

The parent hbox build ran the private purchase tests including
`one_seat_survives_loss_and_rejects_double_booking`. This test uses the
SDK's signed bids, reservations, PayWords and actual signer dispatch.
It supplies no live funds or worker inference. To repeat with a locked
Cargo build and compare the aggregate trace to the independent seat
model, use a private output directory on a workshop host.

```bash
set -euo pipefail
umask 077
log=$(mktemp)
swarm-build cargo test --locked -j2 -p dreggference-sdk --example private_purchase \
    one_seat_survives_loss_and_rejects_double_booking -- --nocapture --test-threads=1 >"$log" 2>&1
sed -n 's/.*\({"case":"one-seat".*}\)$/\1/p' "$log" | scripts/compute-exit-model --trace -
```

## Capacity, activation and release

The [seat record](../../dreggference/crates/dreggference-sdk/examples/private_purchase/tender/seat.rs)
is 73 bytes. DRGSEAT1 precedes the leaf, reservation digest and compact
mode byte. Vacancy has a zero body. The signer syncs the new record and
directory before exposing the signature. Each completed job keeps a
matching `released` marker. Prior request digests still prevent a changed
hold. The [compact grant](../../dreggference/crates/dreggference-sdk/examples/private_purchase/tender/grant.rs)
checks the active record before accepting the opening. Both peers retain
a separate private activation key derived from the validated grant,
canonical reservation and signature. The operator retains the exact
funding pin alongside it. These records are private.

A lease completes its service obligation at the highest service tick,
four on a five-tick primary or the exact suffix cap. The signer persists
the verified voucher and credit before releasing capacity. This is a
decision about advertised capacity. It does not certify actual device
quiescence, prove execution, close a PayWord or prove withdrawal.
A trusted supervisor still owns activation and resource cleanup. The
[admission journal](compute-resident.md) independently prevents a second
worker launch from consuming one leaf twice.

A partial lease, lost opening or pre-activation crash may leave a seat
occupied. A local timeout, stale host response or saved pre-submit
withdrawal intent cannot establish closure. After the [compact exit](compute-host-compact.md) verifies a terminal
for the original signed intent, the wallet writes a release record while
holding the signer lock. The next signer restart opens the slot only if
that record matches its exact active reservation. A stale wallet retry
cannot clear a different holder. The test restarts both signers after
intent, after an ambiguous host commit and after a verified response. There is no
automatic migration of legacy active holds or protection from rollback
of the operator's entire trusted directory. Reclamation and multi-seat
scheduling remain open.
