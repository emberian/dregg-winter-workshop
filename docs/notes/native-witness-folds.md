# Compiled Lean on the zkLean and zkHOL witness paths

Enable the Cargo feature `lean-native` on `panzk-zkvm` to run the native
Lean folds. Cargo compiles the Lean modules into its own output directory
with the toolchain selected in `panzk/lean`. The bridge uses a native
little-endian C ABI. The tested host is arm64 macOS. Portable and wasm
builds keep the Rust implementation and do not invoke Lean.

## What moves

| Pass | Inputs | Output per node |
|---|---|---|
| [Levels](../../panzk/lean/PanZk/Native/Levels.lean) | tag, packed children | 12 words including summary, semantic hash and certificate leaf |
| [Expressions](../../panzk/lean/PanZk/Native/Exprs.lean) | certified levels, six words per expression | 13 words including child links, binder summary, semantic hash and certificate leaf |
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

## Cost on the upgrade witnesses

Median of five fresh processes, each taking the median of 21 warmed
calls per implementation. Cargo test profile, optimized with debug info,
two workers on arm64 macOS. The timings include packing, native calls,
reconstruction and dropping the returned records. They exclude process
startup, module initialization, SemVM execution and proof generation.

| Work per call | Trace words | Rust | Compiled Lean + Rust permutation |
|---|---:|---:|---:|
| zkLean, 8 levels and 2,599 expressions | 218,736 | 1.282 ms | 1.449 ms |
| zkHOL, 1,069 nodes | 81,608 | 0.362 ms | 0.410 ms |

The adapter costs about 13% per pass on these inputs. Neither pass caused
an output buffer copy-on-write. For HOL the avoided second traversal costs
roughly 0.36 ms in Rust. These are pass timings, not a measured end-to-end
speedup. The next useful change is to retain certified rows in a flat layout
through arena construction. Rebuilding tagged Rust records just to unpack
them into another word array adds a representation change with little value.

The scoped run covers both upgrade traces, field equality with the portable
implementation, malformed handles, book pins, and smaller transparent and
hiding proof round trips at the existing stronger controls.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --features lean-native --lib -- \
  zolean::native zolean::lean_ffi zolean_default_wit_proves zkhol_semvm_proves_rule \
  zolean_book_digests_match --show-output --test-threads=1
```
