# Paying for encrypted projections on Spined

The [native integration test](../../dreggference/crates/dreggference-node/tests/spined_native_turn.rs)
uses the local [Spined settlement backend](../../dreggference/crates/dreggference-node/src/settlement.rs)
over loopback TCP. Controller-issued units fund a vault. No Solana RPC, program,
token or simulator participates in the run.

The client and worker run in the test process. Four signed requests use fresh
Everyday80 sessions and direct sketches against the same pinned 5,120 × 128
Bonsai weight fixture. Each request authorizes seven units on the same channel.
The worker changes a coefficient of the second encrypted response **before**
signing it. The receipt passes, but the direct sketch rejects the answer,
retires its probes and leaves the decryption key unread. The client releases
a tick only when it can [bind the checked output to that receipt](../../dreggference/crates/dreggference-node/src/verified_receipt.rs).
The test also compares all 128 outputs of each accepted row with plaintext
integer multiplication.

| Event | Latest worker tick | Settled tick | Worker balance | Reserved in vault |
| --- | ---: | ---: | ---: | ---: |
| Deposit 80 of 100 units and reserve eight ticks | 0 | 0 | 0 | 56 |
| Collect the first tick and retry the same claim | 1 | 1 | 7 | 49 |
| Reject the signed second answer | 1 | 1 | 7 | 49 |
| Accept two more answers and recover from the journal | 3 | 1 | 7 | 49 |
| Collect tick three with channel release | 3 | closed | 21 | 0 |

The second collection pays the increase of 14 units and frees 35. Closing
the vault returns 59 to the buyer. Reopening the journal after close checks
balances of 79 and 21, total supply of 100 and absence of the vault.

**What replay establishes.** A second daemon opens a copy of the acknowledged
journal and reconstructs local balances. The test discards both live meters
and reloads the worker's latest uncollected voucher from a separate file.
Spined checks cumulative payment authorization. It never checks the
projections. Receipt keys and settlement principals are paired by this
fixture, and the client samples the local era for its receipt clock.
This exercises one ledger's authority and one matrix, with no public proof
of inference, consensus finality, or full model generation.

Run from the repository root with

```sh
DSIG_THREADS=2 cargo test -j2 --locked --offline -p dreggference-node --test spined_native_turn -- --test-threads=1
```
