# Compiled Lean on the zkLean and zkHOL witness paths

Enable the Cargo feature `lean-native` on `panzk-zkvm` to run the native
Lean folds. Cargo compiles the Lean modules into its own output directory
with the toolchain selected in `panzk/lean`. The bridge uses a native
little-endian C ABI. The tested host is arm64 macOS. Portable and wasm
builds keep the Rust implementation and do not invoke Lean.

## What moves

| Pass | Inputs | Output per node |
|---|---|---|
| [Levels](../../panzk/lean/PanZk/Native/Levels.lean) | tag, packed children | 8 words for the summary and semantic hash |
| [Expressions](../../panzk/lean/PanZk/Native/Exprs.lean) | certified levels, six words per expression | 8 words for child links, binder summary and semantic hash |
| [HOL arena](../../panzk/lean/PanZk/Native/Hol.lean) | two packed words per node | four semantic digest words |

Each topological pass owns one output ByteArray and borrows previously
written rows for child lookups. The compiler consumes the array at each
write. [The bridge](../../panzk/crates/panzk-zkvm/src/zolean/bridge.c)
counts writes requiring copy-on-write. Tests require zero such events.
Packing the inputs, transferring arrays at the boundary, allocating
temporary digests and reconstructing Rust records still cost time.
In particular, the expression pass currently repacks the level summary.

A HOL statement used to traverse the arena once for the theory and again
for the goal. Execution also traversed it again after building its node
certificates. Both paths now share the digest table within each operation.
The lifetime is local to one immutable DAG borrow.

These passes construct witnesses. The statement, book verifier, proof
format and profile remain unchanged. Rust still implements the incremental
exporter, arena construction, native execution and proof backend. The
Lean reference for a single-step upgrade includes inductive batch behavior.
The axiom-free HOL example covers its case table, with the step visible
in the statement. Its rule tape can be hidden. Neither a shared hash
implementation nor identical goal hashes would establish joint hiding.

## What needs a proof

[Words](../../panzk/lean/PanZk/Native/Words.lean) gives each external
primitive a total Lean definition. A word load past the end returns zero.
A store past the end leaves the array alone. The fixed 64-byte input hash
uses Dsig.Emit's Keccak-p12 with lane 8 set to 31 and the high bit of
lane 16 set. The first four lanes are the result.

[WordLaws](../../panzk/lean/PanZk/Native/WordLaws.lean) proves size
preservation, read-after-write on a valid index and preservation of all
other reads. The pinned compiler's export convention consumes its array
arguments. The C shim borrows indices and consumes the store destination.
The Rust callback sees eight input words and four output words for the
duration of one synchronous invocation.

Remaining refinement obligations include the little-endian C loads and
stores, allocation and ownership, the Rust permutation, Rust enum packing,
and equality of the folds to the semantic book relations. The 256-block
permutation comparison runs the compiled Lean round function separately.
It checks examples of the accelerator contract. The kernel reasons with
the pure definitions, independently of which native symbol is linked.

## Compute only what the consumer reads

The level, expression and cut tables use pointer links. The initial arena
stores the three table pointers and their padded depths. Computing the depth
from the count removes three entire Merkle builds. For 2,599 expressions
and eight levels this also saves 5,206 leaf hash calls per certification
and 4,102 internal hashes per arena pack, before any savings from cut facts.
Environment, bus and HOL theory paths still use Merkle authentication.
Their builders now move each finished layer into the tree instead of
cloning it. All present pointer lookups share one advice cell. Optional
lookups depend only on presence. There are no per-index opening caches.

The two Lean folds share `writeRow`. The expression output is precisely
the eight words of the arena record. The original syntax remains available
by index, so there is no duplicate tag or syntax object in the summary.

## Project execution, preserve proving

The native evaluator needs every effect input and the return record.
The later SIMD prover needs every witness word. The compiler marks
dependencies backwards from the first set and stably partitions each
stage of the single-assignment schedule. Execution runs the marked
prefix. The full schedule still solves all rows for padding and proving.
A disabled effect leaves its fresh zero slots alone except that a disabled
call forwards its input fuel. Oracle destinations are slices of the input
schedule already constructed at load time.

[Projection](../../panzk/lean/PanZk/Native/Projection.lean) proves that the
prefix computes the demanded words and that executing the suffix restores
the entire original result. Each modeled step reads only its declared
operands. The Rust bitmap and effect declarations still need a refinement
argument. In tests both versions agree on all effect inputs and records
for one synthetic lane per region. This optimization alone retains
6,591/6,875 zkLean and 3,406/3,440 zkHOL scalar steps counted once per
region. It is a small static reduction.

## Compose feedback as a function

The common comparison row reads the destination shifted left by one
in one operand and in C. Write its equation as
`d = g XOR (p AND (d << 1))`. For a shift in B and C, `g = (a AND b) XOR c`
and `p = NOT a`. For a shift in A and C, `p = NOT b`. With the shift in
all three terms, `p = a XOR b`.

Squaring the affine function doubles the shift and leaves it in the
same family. Six squarings reach 64, when the function is constant.
The constant is the unique fixed point because the original function
commutes with its iterates. [Feedback](../../panzk/lean/PanZk/Native/Feedback.lean)
proves this and the three row equivalences over all 64-bit words.
The [Rust evaluator](../../panzk/crates/panzk-zkvm/src/simd_jit.rs)
implements the six rounds. Packed 32-bit lanes and general recurrences
retain their own solvers. The theorem covers the algebra. It does not
verify the Rust compiler, row classification or FFI.

## From kernels to whole statements

The hot path and the expensive proof are different measurements. With
two workers on an arm64 Mac, the zkLean fold took 0.633 ms in Rust and
0.738 ms via native Lean after removing leaf hashes. The HOL fold took
0.365 and 0.406 ms respectively. Each is a median of 21 warmed calls.
The foreign boundary still costs time. Moving more individual leaves
across it would miss the dominant cost.

The scalar evaluator accounted for 639 of 692 samples under
`ZoleanWitness::execute` on the replacement. The comparison rows in the
two books contain 1,661 and 781 instances respectively of the B and C
unit-shift pattern, counted statically before scheduling. Squaring the
feedback function handles all 64 bit positions in six steps.

| Upgrade trace | Before | With projection and six rounds |
|---|---:|---:|
| zkLean replacement | 454–473 ms | 118–119 ms |
| zkHOL case table | 264–265 ms | 95–96 ms |

The harness alternated the original and updated native executables
around one projection-only control. Each result is a median of eleven
runs after one warmup. It times arena assembly and execution on an
already constructed witness or DAG. Projection alone measured 422 ms
and 265 ms. The 218,736-word and 81,608-word arenas matched the originals
byte for byte. A separate deterministic Everyday80 run on DEFAULT_WIT
preserved all 393,016 bytes of the certificate. The books have
changed since, and those three hashes with them: the tests compare the
Lean rows with the Rust rows on the same witnesses, and the books hash
every row again. None of this requires reusing randomness
on private proofs.

## Price the public capacity class before changing the prover

The [budget example](../../panzk/crates/panzk-zkvm/examples/witness_budget.rs)
prices the two reflected zkLean statements and the HOL case table. Counts
cover region word rows, arena words and sponge words. They exclude pointer
tables, masks, entry, alignment and the eventual PCS domain. Timings below
are single local runs with fresh prover randomness. Proving includes
execution from the witness. The size is a complete serialized ZoleanCert.
The timer for checking includes decoding and comparison with the expected
capacity class. It runs the reflected installation check or HOL gate
verifier. No deployment is involved.

| Statement | Live words | Automatic reservation | Fixed reservation |
|---|---:|---:|---:|
| zkLean floor | 8,889,319 | 26,290,600 | 14,462,216 |
| zkLean replacement | 10,547,458 | 26,334,184 | 14,462,216 |
| zkHOL | 5,731,288 | 61,202,656 | 10,528,992 |

The zkHOL tree builder ran 6,113 times. Rounding the maximum of ten
regions to an even exponent reserves 16,384 lanes in each, including
the 358-step rule checker. The fixed class permits 8,192 tree operations
and 2,048 in each of the other nine regions. Both keep the same arena,
hash, control and bus capacities. All regions remain present. For Lean,
one public vector covers both statements, with 8,192 hash instances.
The two Lean witnesses share 1,688 distinct hash inputs. Deduplication
alone within the replacement would save only 392 out of 5,734 calls
and leave it above 4,096. Crossing a capacity threshold matters more
than reducing the number of occupied slots by a few percent.

| Everyday80 statement | Capacity | Prove | Certificate | Decode + check |
|---|---|---:|---:|---:|
| HOL case table | Automatic | 81.67 s | 753,280 B | 21.26 ms |
| HOL case table | Fixed | 8.99 s | 608,288 B | 18.13 ms |
| Lean floor | Automatic | 28.34 s | 959,176 B | 44.35 ms |
| Lean floor | Fixed | 15.18 s | 893,056 B | 36.53 ms |
| Lean replacement | Automatic | 32.15 s | 964,408 B | 37.70 ms |
| Lean replacement | Fixed | 15.04 s | 889,072 B | 35.38 ms |

The fixed class ran first in each pair. These are comparisons within
a statement. HOL and Lean establish different propositions. The same
shape does not guarantee equal serialized byte counts. The opening
can vary with sampled paths.

These are different public limits on the allowed workloads. A class
must be chosen before observing any private trace. Do not use the
diagnostic counts on private inputs or silently resize on overflow.
The fixed vectors were sized using the public examples. They are not
a uniform privacy claim across classes. The automatic production policy
is unchanged. Sharing a computation across proofs would separately
require binding its public interface, preserving freshness and proving
joint hiding for the new transcript.

A useful cross-book strategy is to price a whole workload as a tuple of
rule, tree, hash and memory capacities. The admissible set for one public
class has a simple functional composition law. For alternatives take
componentwise maxima. For a sequence inside one proof sum activation
counts and account separately for new linking and shared state. Round
after composition. Reusing a certified public environment can save real
work, but reusing private answers changes what a verifier can correlate.
For independent operators keep the authenticated handoff. Within one
operator's uninterrupted turn, measure fusing the memory and policy
openings as well as the arithmetic. The [workload controls](../../panzk/docs/WORKLOADS.md)
show how much of a capability-ring receipt those openings occupy.

## Reproduction

The scoped run covers both upgrade traces, field equality with the portable
implementation, malformed handles, book pins, and smaller transparent and
hiding proof round trips at the existing stronger controls.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --features lean-native --lib -- \
  zolean::native zolean::lean_ffi zolean_default_wit_proves zkhol_semvm_proves_rule \
  zolean_book_digests_match execution_prefixes_preserve feedback_matches_serial_rows \
  zolean_seal_unified zolean_seal_r14 zolean_live_composition_1 simd_jit_all_shift \
  static_reads_single_chain hiding_public_table_read --show-output --test-threads=1
```


Run the budget example without flags for the public table counts.
The flags below additionally generate and verify all six certificates.

```sh
DSIG_THREADS=2 cargo run --offline --locked --profile test -j2 -p panzk-zkvm --features lean-native --example witness_budget -- --prove --prove-lean
```
