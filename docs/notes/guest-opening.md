# Joint opening measurements on real SemVM receipts

16 December 2026. The [Rust probe](guest-opening.rs) produced and
verified two SemVM payment receipts with the same public statement and
trace shape. One unused private Arena bit differs at committed word
7,448. The probe replayed each actual verifier tape and asked whether
one change to the masked witness could preserve all measured verifier
equations on that tape.

The [native example](../../panzk/crates/panzk-zkvm/examples/guest_opening.rs)
uses a read-only SemVM callback after complete child verification. It
requires no generated verifier copy. Run the scoped Rust example under
both profiles.

```sh
DSIG_THREADS=2 cargo run --offline --locked -j2 -p panzk-zkvm --example guest_opening
DSIG_THREADS=2 cargo run --offline --locked -j2 -p panzk-zkvm --example guest_opening -- --qrom148
```

For each tape, the answer was yes across all 15 hidden claims, 61 sparse
bank checks, 21 ClaimBatch round pairs, the folded WordClaim, every
first-stage fiber, 64 clear lanes and the final clear evaluation. The
ClaimBatch equations were checked with its native routine after solving
the binary late-round system. This uses one correction for the whole
measured view, including the physical batch-pad words. Removing that
pad adjustment changed the native messages and failed the control.

| Profile | Complete receipt bytes | Opened fibers | Fiber and lane rank over GF(2⁶⁴) | Late binary rank after repair |
| --- | ---: | ---: | ---: | ---: |
| Everyday80, first | 149,248 | 174 | 5,888 | 4,480 |
| Everyday80, second | 149,056 | 177 | 5,984 | 4,480 |
| Qrom148, first | 160,432 | 186 | 6,272 | 4,480 |
| Qrom148, second | 161,168 | 187 | 6,304 | 4,480 |

The two real tapes cannot be treated as one mask. Merging their sampled
fibers and asking for one correction gave augmented rank 257 against
256 pad columns, for 341 distinct Everyday80 fibers and 366 Qrom148
fibers. Fresh independent pads for each release remain essential.

These are fixed-tape algebraic measurements, not a proof that an honest
second prover can realize the solved pads while preserving its recorder
distribution. The probe does not reproduce the later PCS messages or
commitment, and it does not couple verifier challenges or repeated
Fiat–Shamir retries. Whole-proof joint hiding, including roots and
multiple recursive openings, remains open. The criteria in
[GuestPrivacy.lean](../../panzk/lean/PanZk/Zkvm/GuestPrivacy.lean) and
[RecorderCoupling.lean](../../panzk/lean/PanZk/Zkvm/RecorderCoupling.lean)
state the conditional requirement that a complete construction must meet.

The [native full-receipt probe](opening-coupling.md) locates the first
actual divergence at the committed root, before verifier challenges.
That result identifies the commitment and Fiat–Shamir hybrid still
needed beyond this fixed-tape algebra.
