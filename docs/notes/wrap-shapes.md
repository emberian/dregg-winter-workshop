# What a native wrap would have to verify

15 December 2026 · [Proof backlog](proof-log.md) · [Original DAG](sheetpan-dag.md)

**SDG2 is still terminal.** The new [packed join](../../dsig-v2/crates/dsig-sheetpan/src/transition/join.rs)
shares the two largest repeated reductions. Its binary version ends
with one table evaluation and one PCS opening. SSP1 cannot yet consume
this transcript as a predecessor. The acceptance test for a wrap is a
fresh prover extending SDG2 with the input SSP1s absent, then a cold
verifier rejecting a complete descendant of an invalid join.

[Mina's Pickles overview](https://o1-labs.github.io/proof-systems/pickles/overview/)
describes two circuits over a curve cycle. Step does application work
and consumes prior Wrap proofs. Wrap verifies Step. Sheetpan uses the same
binary fields throughout. The useful separation here is between proving a
joint decision and returning it to a fixed verifier interface. Whether we
need two different keys depends on the verifier cost of each direction.

## What changed

For two to four sealed histories the [joint coprocessor](../../dsig-v2/crates/dsig-sheetpan/src/transition/axis.rs)
runs one Keccak GKR and one SelfShout lookup argument. It packs the view
index above the instance bits. On return, the Keccak input/output bit
and segment selectors precede the view bits in the committed table.
The lookup uses one more base-four digit. Each active address rule
constrains its high bits to the registered view. A two-view arena repeats
in the upper half of the virtual lookup table, so dropping its redundant
high coordinate preserves the value. Three views pad to four with a copy
of the first. The extra copy confers no statement.

The [binary reduction](../../dsig-v2/crates/dsig-sheetpan/src/transition/pair.rs)
stops the unified verifier at the linear obligation on each table.
Let x and y be the targets, W₀ and W₁ their multilinear weights, and
(zⱼ, vⱼ) the four shared boundary claims. After both reductions and the
boundaries have entered the transcript, draw fresh m and cⱼ. For
the last selector bit s and the other point coordinates u, use

    T = x + m y + Σ cⱼ vⱼ
    W(u,s) = (1+s) W₀(u) + m s W₁(u) + Σ cⱼ eq(zⱼ,(u,s)).

Over the binary field the selector factors are one-hot on the Boolean
cube. Summing W times the joint table yields exactly the corresponding
linear combination of the original expressions. There are no products
of a left weight with a right witness. One 29-round quadratic sumcheck
ends at one PCS evaluation. No separate ClaimBatch appears in the
two-view wire. Three and four views keep individual inner reductions
and a final claim batch. The binary prover allocates a 20 GiB weight
table, so extending it densely to four views would be expensive.

## Comparisons on the same sealed inputs

| Case | SDG1 | SDG2 | SDG2 prover | SDG2 decision |
|---|---:|---:|---:|---:|
| 32-call and 12-call pair | 535,544 B | 480,112 B | 20.43 s | 30.55 ms |
| Four-seal payment diamond | 770,624 B | 590,304 B | 32.18 s | 59.69 ms |

The four-view Keccak and lookup parts fell from 244,992 to 65,136 bytes.
Four 35,328-byte unified proofs remain. The opening was 383,568 bytes.
The whole wire fell 23.4%, with little change in verifier time.
The binary run used 22,996,631,552 peak resident bytes. A preliminary
pair with separate inner proofs measured 477,016 bytes and 16.92 seconds.
The fused pair removed a protocol phase but cost more time and happened
to have a larger opening. Merged Merkle paths vary with the transcript.
Do not infer a general wire saving from the inner fusion alone.

Fresh verifier processes checked the two-entry dependency (477,080 B),
the three-seal fork and join (554,936 B) and the diamond. A detached branch and a modified canopy each produced a complete
candidate rejected by the proof equations. In the binary dependency
the canopy change failed the joint inner equation. Original SDG1 proofs
still verify. These are transparent Classical128 parameter settings.
The [SDG1 Lean reduction](SheetpanDag.lean) does not prove the new
selector permutation, joint transcript or binary reduction sound.

## Decisions still open

* The 29-variable binary commitment uses the standard Slab schedule.
  A native parameter probe with log inverse rate 3, final width 12 and
  20 grinding bits found a two-stage [7,4] schedule with 116 queries and
  Merkle heights [19,15]. That preserves the SSP1 heights and doubles the
  first fiber. [6,5] has heights [20,15] and doubles the second fiber.
  Expected PCS sizes were 460,692 and 480,986 bytes respectively.
  The [subsequent SDW1 run](proof-swarm.md) issued [7,4] with a
  460,200-byte opening on the first pair. The [6,5] comparison remains
  open. Include both canopies, hash lanes, fold gadgets and transcript
  changes in that comparison.
* Price the **two** remaining outer reductions, wiring, field lookups,
  ring and FFT checks in a compiled verifier. Test shared static wiring
  for same-key joins and the two-key payment control separately.
* Compare a dedicated wrap with direct compilation of the two-input
  verifier into the next step. Count the entire cycle, including key
  construction, peak allocation, all witness material and cold verification.
  Neither route may take child acceptance as a host input.

## Recheck

Use the binary from [the DAG replay](sheetpan-dag.md#replay). Reuse
the same raw leaf files with `--inputs DIR` to compare protocols.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
scripts/check-recursive-dag target/debug/examples/recursive_dag --packed --seals 2 --negative
scripts/check-recursive-dag target/debug/examples/recursive_dag --packed --seals 3
scripts/check-recursive-dag target/debug/examples/recursive_dag --packed --seals 4 --negative
```

The two-seal command uses the first dependency of the diamond. The
32/12 pair in the table was a separate run with the retained recursive
payment proofs. Measurements used scoped rustc builds and warm dependencies.
