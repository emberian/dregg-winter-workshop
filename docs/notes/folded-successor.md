# A folded journal suffix and the next opening verifier

16 December 2026 · [Folded join](folded-join.md) · [Journal](endpoint-recursion.md) · [Queue](proof-queue.md)

[SFQ1 now compiles the ThreeStage prefix and opening together](projected-successor.md).
The measurements below describe the earlier control.

The [authenticated successor](authenticated-opening.md) now binds the
ThreeStage fibers and paths to this terminal. The isolated SFT1
measurements below remain the algebra-only control.

## Resume a Lair journal with one proof

A receiver started at payment 4 with its 68-byte checkpoint, independently
retained 32-byte pin, enrolled book and local request. It advanced to 12
with one **381,344-byte SFR2**. The payment book was the compiled Lean
fixture. No old frame, issuer arena or bridge entered the receiver's
directory. This is an incremental decision relative to the pinned position.
A stranger starting at genesis would need evidence for that position too.

* [EndpointJournal::segmented](../../panzk/crates/panzk-zkvm/src/fp_checkpoint.rs)
  binds the SFR2 profile into the registration, genesis history, checkpoint
  pins and Lair kernel. It admits full histories and folded suffixes.
  Existing inductive registrations require full histories. Everyday80
  remains the default for native leaves. This experiment explicitly selects
  transparent Classical128 and the ThreeStage schedule.
* [EndpointIvc::segment_join](../../panzk/crates/panzk-zkvm/src/word_ivc/sem.rs)
  chains two same-book seals. The second initial frontier is the first
  output. No extra application step or pair node intervenes. Each segment
  has its own nonzero, block-aligned count. Each issuer starts from a
  frontier without receiving an earlier proof.
* The receiver chooses the split, reconstructs the middle and final
  commitments from the requested calls and proposed roots, and pins both
  via [verify_outputs](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix.rs).
  The proofs check the actual book transitions. The journal checks the
  total count before issuing a checked update.
* [anchor_journal](../../panzk/crates/panzk-zkvm/src/lair/journal.rs)
  rechecks the predecessor, burns one eternal nullifier and publishes
  the new checkpoint pin. An observer confirmed the signed local change.
  Resubmission failed. Restoring a second journal to the old image and
  retrying against the advanced portal also failed, leaving the restored
  pin intact. This exercise does not test network finality or crash recovery
  across separate stores.

The two suffix frames were 616,960 bytes apiece including transport padding.
Joining took 21.87 s and produced 620,056 bytes. Folding took 11.79 s.
The cold decision took 252 ms including checkpoint loading, registration
of the folded verifier and proof verification, excluding book/key setup
and publication. Two issuances from the same frames with the same fixture
seeds matched byte for byte. A separately issued segment starting at an
altered history produced a full 379,760-byte descendant. The verifier
refused it at OuterFinal even when asked about its actual final tip.

## Inside the next verifier

[SFT1](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/successor.rs)
is an isolated proof of the opening transcript and terminal algebra **of
SFR2 itself**. It is never a journal credential. The receiver registers
without the assignment. The incoming state, roots, point and value are
public ports. So are the fold challenges, ordered raw draws and five-limb
symbols the authenticated paths must produce. End-to-end SFR2 verification
still needs the prefix and Merkle/fiber checks on either side of these
ports. The experiment explicitly demonstrates that deleting all sibling
data leaves this component unchanged.

| SFR2 profile | Suffix permutations | Public words | SFT1 proof | Issue | Verify |
|---|---:|---:|---:|---:|---:|
| Standard | 224 | 1,041 | 247,344 B | 1.43 s | 10.4 ms |
| Compact | 223 | 861 | 249,552 B | 1.09 s | 8.7 ms |
| ThreeStage | 223 | 855 | 250,032 B | 1.12 s | 9.1 ms |

The table gives proof bytes excluding public ports. ThreeStage would
require another 6,840 bytes to serialize all ports literally. These
figures cannot be compared to a complete receipt without accounting for
the missing obligations. No joint hiding of related views, pins, proof
messages, endpoints or openings is assumed or established.

1. The [transcript](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/transcript.rs)
   drives all 14 fold pairs and the work check. The low nine-variable
   polynomial lives in the first 512 slots. A degree-512 term and enforced
   zeros up to slot 1,023 allow one ten-variable radix-four FFT on exactly
   the original domain. The low MLE tree uses the space following it.
2. The [ring weight](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/sumcheck.rs)
   uses 16 lanes of 20 terms each. Twenty Frobenius steps advance 23
   coordinates to the next lane. This represents 7,360 products with
   485 row templates. [FoldedWeight.lean](../../panzk/lean/PanZk/Zkvm/FoldedWeight.lean)
   proves the lane equations imply the dense terminal equation for all
   assignments. The proof is parametric in width, lane count and dimension.
   It does not verify Rust lowering or the full cryptographic argument.
3. The FFT and SelfShout lookup share a single tuple-ordered table.
   The order is bound into the circuit digest. The native evaluator,
   projected weights and verifier VM use the same axes. Each draw reads
   all five limbs under one address. Removing the planar copy and shrinking
   the tape cut the table from 25 to 24 variables. The ThreeStage component
   went from 1.38 s to 1.12 s locally. These are individual measurements.
4. All sampled symbols agreed with the native codeword and independently
   reconstructed last folds. A changed table symbol with every matching
   read and external value changed consistently passed the local row
   checks and failed the proof decision (251,024 bytes). Regenerating
   the suffix after changing the work nonce also failed (248,808 bytes).

## Reproduce

The [journal runner](../../scripts/check-folded-journal) uses separate
processes and directories. The pin comes from the earlier receiver.
Keep that trust input independent of the proof source in an application.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
cargo build --locked --offline -j2 --profile test -p panzk-zkvm --example folded_journal --example recursive_dag
scripts/check-folded-journal target/debug/examples/folded_journal --negative
(cd panzk/lean && lake env lean -j2 PanZk/Zkvm/FoldedWeight.lean)
```

For the circuit differential, set RUN to the SDW1 artifact directory
from the [original join runner](folded-join.md#run). The exports are
native references used by tests only. No exported verdict enters SFT1.

```sh
export DWW_SFX_DIR="$(mktemp -d)"
for flag in '' --rate16 --three-stage; do
  scripts/check-folded-join target/debug/examples/recursive_dag "$RUN" \
    --fixtures "$DWW_SFX_DIR" ${flag:+"$flag"}
done
cargo test --locked --offline -j2 -p dsig-sheetpan --lib -- \
  wrap::successor:: folded_draws_match packed_weight_matches folded_tails_match \
  --include-ignored --test-threads=1
```

The measured binaries linked current PanZK and Sheetpan sources against
warm local dependencies using isolated rustc builds at opt-level 1.
The scoped suite passed 38 tests. The standalone Lean proof and its
import were checked with the warm PanZK library.
