# SDW1 opening transcript

[Wrap design](wrap-shapes.md) · [Transcript compiler](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/transcript.rs) · [Fiber checks](wrap-fiber.md)

The opening transcript starts at the 25-word duplex state immediately
after alignment. The circuit derives all eleven fold challenge pairs,
the twelve remaining round challenges, the initial two extension draws,
the grinding word, and all 116 raw query words. The low twenty bits of
the grinding word must be zero. Synthesis accepts a failed grind so that
the equations can reject it.

## Interface

Pass three dedicated segments to `compile_into`.

| Segment | Bit variables | Contents |
|---|---:|---|
| keccak | 23 | Input and output halves for 2,048 TurboShake12 permutations |
| tape | 22 | Padded messages, 32 words per lane |
| data | 22 | Proof messages, challenges, prefix state and roots |

Append the 37 returned pins to the public dynamic values. They hold
the aligned state followed by the outer and inner six-word commitment
roots. The first root was absorbed by the prefix. The inner root enters
the transcript after the seventh fold. The caller must bind the first
root to the prefix, both roots to the tree verifier and the aligned
state to the preceding transcript. These are public inputs in the
standalone test.

Run `KeccakCo` on the dedicated segment and pass its two claims into
the same unified reduction as the appended rows and links. The compiler
uses the unified verifier's squeeze argument. The 1,341 duplex calls
include the rate-only permutations needed for long squeezes. The remaining
permutations use zero input and the corresponding nonzero output.
Every live call has an exact 17-word XOR relation and eight capacity
equalities to its predecessor. Call zero reads all 25 predecessor words
from the aligned state. In particular, treating rate word 16 as initially
zero would lose part of that state.

The data ports use segment-relative word offsets. The final polynomial
starts at zero, with eight words per coefficient including the high
coefficient at word 32,768. Each round uses a 64-word lane for its
sumcheck message, optional fold terms and challenge. The beta values
advance by eight words and raw draws by one. Consumers need only the
five live limbs at each extension slot. The standalone transcript does
not check the sumcheck arithmetic, authenticate a Merkle path or prove
that a prefix state belongs to a particular join.

## Controls

The standalone Slab test commits once to a 24-variable table and verifies
the Keccak proof, unified reduction and final opening. The fixed message
fixture and the payment SDW1 inspector export both matched native folds
and all 116 draws. Two independently generated candidates failed.

* Replaying a failing nonce changed subsequent draws while preserving the
  public pins and verifier digest. The grinding constraint rejected it.
* Changing the final raw draw together with its source permutation output
  left every local row and link satisfied. The Keccak proof and joint
  reduction rejected the forged table.

Run the first regression without an artifact. The second uses an
inspector export, with the 200-byte aligned state in little-endian
word order next to the matching fibers export.

```sh
export DSIG_THREADS=2
cargo test -p dsig-sheetpan -j2 fixed_pcs_suffix
DWW_WRAP_STATE="$receiver/fold.state" DWW_WRAP_FIBERS="$receiver/fold.fibers" \
  cargo test -p dsig-sheetpan -j2 actual_pcs_transcript -- --ignored
```
