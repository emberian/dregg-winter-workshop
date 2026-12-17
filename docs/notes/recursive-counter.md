# A public counter as a recursive cycle

The counter is a cycle program. Its step is the Lean word circuit
`PanZk.Zkvm.CycleCount.counterStep`, emitted to
`dsig-v2/crates/dsig-sheetpan/descriptors/cycle_counter.wprg`: four state
words, word 0 grows by one with a row that refuses a carry out of the top
bit, and words 1 to 3 are carried. Nothing is published. A cycle registered
with `Cycle::register(program, start)` begins at a leaf whose key fixes the
start, and every later receipt proves one more application from its
predecessor receipt alone. Receipts have the same length at every count.

A receiver registers the same program and start, decides the latest receipt
at its own count `n` with `Cycle::verify`, and compares the returned state
with the start whose first word is `n` larger. A different start is a
different registration: its keys accept none of these receipts.

## What the Lean says

- `counter_sound`: the registered relation of `counterStep` relates `s` and
  `t` only if `t` is `s` with its first word one larger as an integer.
- `counted_run`: a run of `n` such steps from `s` ends at `s` with its first
  word `n` larger and the other words unchanged.
- `counter_step`: the Step statement of `counterStep` over any number of
  lanes is that many counts, each rolled into the digest.

Whether an accepted receipt implies a Step statement is the cycle's own
soundness question (`PanZk.Zkvm.CycleSound`), shared with every program.

## Earlier construction

Until 2026-12-17 the counter (SCTR0001) projected the SSP1 receipt chain:
each step proved 64 strictly increasing nullifiers, and a 328-byte header
carried the terminal root opening. Five steps measured 49.8 to 88.5 s each
with two threads and 525 to 528 KB per receipt. It was replaced by the
cycle program above. `CounterContinuity.lean` still states the closed form
of the guarded increment used by the SemVM fixed-point counter.

## Reproduction

```sh
cd panzk/lean && lake build cycle-count-emit && .lake/build/bin/cycle-count-emit ../../dsig-v2/crates/dsig-sheetpan/descriptors && cd ../..
DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -j4 -p dsig-sheetpan --test counter_receipt -- --nocapture
```

The test proves a leaf and two counts from `0,17,23,41`, then a separately
registered receiver accepts each receipt at its own count with the expected
state and digest, and refuses other counts, a changed byte, and a
registration with another start.
