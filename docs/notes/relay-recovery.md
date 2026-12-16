# Did that relay record the payment?

The [relay meter](../../onion/crates/dregg-onion/src/relay_pay.rs)
now has an opt-in durable table for one funded hop. It uses the same
cell admission path as the conveyor and blind stream. The default
multi-session table remains volatile. This transfers the [market
operator's](market-resident.md) publish-before-reply rule without
introducing a circuit-wide payment identifier.

## One hop at a time

* The operator checks the escrow, dedicates an existing private directory
  to this session and calls `RelayPayTable::create_durable` once. Supply
  the session, tariff, allowance, price and live step cap in `HopContract`.
  Keep these and an independent local journal key outside the checkpoint.
  Reopen with the same inputs using `reopen_durable`. Unknown sessions
  receive no free window on this table.
* Preserve the payer's sent-cell count independently before releasing
  the associated payment. `HopPayer::recover_sent` reconstructs the payer
  and latest cumulative envelope from that count, the original terms,
  opening, handle and private seed. A peer-supplied count could release
  additional money. The example assumes a protected sender count. It
  supplies no sender database.
* Send the ordinary 140-byte envelope privately to that hop. Call
  `acknowledge_envelope` there. On the authenticated reply channel,
  `TickAck::from_bytes(...).confirms(&pending)` compares a 32-byte
  domain-separated digest of the exact envelope. Anyone with those
  bytes can compute the digest. The channel authenticates the relay.
  Keep one outstanding payment per hop and retry those bytes until
  confirmed. The latest positive tick can be acknowledged again after
  closure. Earlier ticks, altered frames and another session fail.
  Ordinary `apply_envelope` still rejects every replay.
* `try_close_session` seals the meter before returning the cumulative
  108-byte settlement voucher. Reopening checks the PayWord chain from
  its original root, at cost proportional to the highest tick. Using
  the highest tick as an already settled base would erase uncollected
  earnings. Collection and escrow finality remain separate.

Circuit assembly checks the sent-cell boundary, cross-field identifier
collisions and repeated seeds as well as same-field collisions. Different
domains can hide a repeated seed until the final tick discloses it.
These checks do not establish anonymity against traffic analysis.

## Failure boundary

The [checkpoint](../../onion/crates/dregg-onion/src/relay_pay/recovery.rs)
occupies 157 bytes plus an empty lock file. It contains an eight-byte
version, admitted cell count, closure flag, voucher and keyed BLAKE3 tag
bound to the contract. Updates lock across processes, check the prior
record against memory, stage the admission, sync a replacement, rename
it and sync the directory before success. Exact retries read and compare
without rewriting. An uncertain write requires reopen and reconciliation.
A failure after rename may leave a newer record. An old writer cannot
replace it. A missing checkpoint fails reopen. Restoring an older valid
directory or assigning the same escrow twice can still fork this history.

A durable cell admission can survive a crash before forwarding. These
counts bound unpaid admissions. They cannot attest to successful network
delivery. Blind-stream byte fragments below one cell are still local
to the connection. A sync per cell is expensive and blocks the caller.
This is a local recovery option, with no change to service defaults.

## Local checks

With a warm library test executable, run only the meter tests.

```sh
DSIG_THREADS=2 RAYON_NUM_THREADS=2 "$ONION_TEST" relay_pay:: --test-threads=1 --nocapture
```

All 12 tests passed on the Mac with a scoped rustc build. No sockets,
external funds or live operators were used. Single-run observations follow.

| Interruption | Observed result |
|---|---|
| Child process exited after recording tick one | Reopen took 4.49 ms and exact retry took 46 µs. The file stayed identical and earnings remained 7. |
| Three independent hops after three cells | One confirmed, one committed without reply, one missed the frame. All recovered with one unpaid cell. After cell four each closed at tick two worth 14. Setup through interruption took 138 ms. Reconciliation, controls and closure took 120 ms. |
| Blind stream restarted after three full cells | A fourth cell failed. Sending one tick twice bought exactly two additional admissions. |
| Failed staging write or stale writer | No extra credit. The original voucher and unpaid window survived restart. Wrong price, key, session, changed bytes and a two-tick jump under a one-tick cap failed. |
