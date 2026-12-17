# Verifying the opening of a two-key join inside Sheetpan

15 December 2026 · [Queue](proof-queue.md) · [Converter](../../dsig-v2/crates/dsig-sheetpan/src/transition/join.rs) · [Opening circuit](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/opening.rs)

**Later experiment.** The [folded verifier](folded-join.md) also
proves the prefix and its connection to this opening circuit. This
page records the earlier split as a comparison.

A converter with just the receiver request and the earlier SDW1 join
produced **536,896 B** of terminal evidence. A new process checked it
without the original opening, either child receipt, any leaf witness or
the converter's replay files. Two accounts made four invocations each
under different registered payment keys. The second history depends
on the first terminal state. There is no claim of inter-account payment.

**The joined opening is now proved. The join itself is still terminal.**
The receiver computes the prefix reductions from the retained bytes.
It gets one 29-coordinate evaluation claim, aligns the prefix transcript
and verifies a proof of the original opening equations against that
boundary. No Boolean reporting prior acceptance enters the proof.
Recursively accepting another join still requires constraining the
prefix, binding the approved keys and discharging the new proof's own
verification at the next level.

## Decision and complete costs

| Wire component | Original SDW1 | New SDC1 |
|---|---:|---:|
| Format, intermediate states and four prefix reductions | 132,136 | 132,136 |
| Length, original opening and two canopies | 485,552 | — |
| Two commitment roots | — | 96 |
| SDO1 component proof | — | 404,664 |
| **Total** | **617,688** | **536,896** |

The saving was 80,792 bytes (13.1%). Prefix bytes after the format tag
were identical. SDO1 contained 49,776 B of path Keccak proof, 47,856 B
of transcript Keccak proof, 9,320 B of codeword lookup, 22,384 B of
unified reduction, a 275,280 B terminal opening and 48 B of framing.
All three formats in this comparison are transparent. The explicit
Classical128 control and 20-bit grinding in the original join do not
supply a joint hiding or unbounded composition guarantee.

Local two-thread runs used the optimized test profile. The native SDW1
decision took 46–48 ms. Conversion took 5.30–5.31 s and the new receiver
spent 27–28 ms registering its component key plus 138–140 ms deciding.
The receiver times exclude construction of the common application
keys and process startup. Keep SDW1 when verification cost dominates.
SDC1 is useful for removing the original PCS witness and testing the
interface to an enclosing circuit. Both input receipts together were
1,050,920 B.

### Which obligations disappeared from the receiver?

* The [transcript](wrap-transcript.md) starts from 25 aligned words and
  constrains the nonce, 20-bit work condition, all eleven challenge pairs,
  the remaining tail challenges and 116 query draws. The first root is
  bound by the outer protocol. The second is absorbed after seven folds.
* The [sumcheck](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/sumcheck.rs)
  binds the 64 lane evaluations to the claim, transposes them, derives
  the starting value and checks all 23 rounds and the terminal product.
  Its 320 Frobenius terms use the supplied joint point. The exceptional
  Lagrange denominator has its own equation.
* The [addressed paths](../../dsig-v2/crates/dsig-sheetpan/src/gadgets/wrap_fiber/auth.rs)
  constrain the two leaf encodings, direction bits, tree and level
  addresses, 11 and 7 lower path levels, and both complete depth-eight
  canopies. The [selector](wrap-selector.md) relates each first fold
  to its proper symbol in the second fiber. The canopies replace the
  upper path siblings. The proof authenticates an opening relation,
  without certifying an exact original sibling serialization.
* A radix-four additive FFT argument uses the same low 4,096 coefficients
  as the transcript. It binds all 32,768 low codeword positions. Five
  SelfShout reads per draw select their limb planes at the same address.
  The second fold handles the high coefficient. Both Keccak arguments
  and the lookup feed their claims into the same unified reduction.

The 27-variable table has 187 external words. They comprise the 25-word
transcript, 12 words for the two roots, and 150 limbs for the joint point
and value. SDC1 carries only the roots explicitly. The receiver derives
the rest from the graph. The receiver constructs its own fixed key using
a discarded shape assignment. The test compares its digest with the one
compiled from the actual opening. Neither the receipt nor the issuer
supplies a trusted key.

### What the refusal cases isolate

The converter was given a changed first-tree sibling. Native SDW1
verification failed at the Merkle check. Conversion still produced
a complete 536,192-byte candidate. The independent SDC1 verifier
rejected it. Other checks change the Keccak or lookup proof, either
root, the expected tip, the first joint final value or the forbidden
second value. The last two reach the joint inner equation and second
inner shape check respectively.

In the circuit test, changing an **unqueried** codeword word leaves all
local equations and queried values intact. The candidate fails with the
FFT present. A test-only circuit without the FFT accepts a reissued
candidate over that assignment. The actual receiver rejects the latter
proof as well. This isolates a link that sampling alone cannot establish.

## Review findings

The GLM review asked for a direct joint-equation refusal. The original
detached origins failed earlier. Changing the final evaluation while
preserving both outer reductions now reaches that exact check.
The compact reader has one public constructor for its opening key.
It rejects missing or extra receipt bytes and never accepts a circuit
description from the issuer. The circuit builder checks the two-stage
shape, and its transcript checks the nonce and the sampled work word.
Malformed coefficient, root, lane and fiber lists have separate controls.

Kimi suggested removing the FFT only in the negative control above.
That control confirmed that the test detects the missing global
relation. These tests and the [interactive inner theorem](binary-inner.md)
do not amount to a soundness proof for the complete implementation.
The prefix and suffix share a transcript boundary, and a separate
composition argument is still required. In particular, a native
precheck at conversion would hide the false-candidate experiment.
The converter therefore makes no promise that its output will verify.

## Local reproduction

Use the same feature selection throughout. An earlier 32-call browser
capture belongs to its original registration. A current compiler key
refuses it even in the original frame. Do not infer a framing problem
from a different registered statement.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
cargo build --offline --locked -j2 --profile test -p panzk-zkvm --example recursive_dag
tool=target/debug/examples/recursive_dag
scripts/check-recursive-dag "$tool" --bridge --seals 2 --negative
# Set RUN to the printed artifact directory.
"$tool" reframe "$RUN/folder/leaf0"
scripts/check-compact-join "$tool" "$RUN/receiver/fold" --negative
export DWW_WRAP_FIBERS="$RUN/receiver/fold.fibers"
export DWW_WRAP_STATE="$RUN/receiver/fold.state"
export DWW_WRAP_CLAIM="$RUN/receiver/fold.claim"
cargo test --offline --locked -j2 -p dsig-sheetpan --lib -- transition::join::wrap:: joint_matches_dense_transcript packed_digit_is --include-ignored --test-threads=1
(cd docs && lake build WorkshopNotes)
```

The [cold runner](../../scripts/check-compact-join) stages the converter
and receiver separately. The receiver constructs the public request on
its own. The four diagnostic files (.fibers, .roots, .state and .claim)
are for component tests only. The integrated command requires none.
For repeated measurements, pass `--inputs "$RUN/folder"` to the DAG
runner to reuse the exact issuer receipts. All seeds in this example
are deterministic public test seeds.
