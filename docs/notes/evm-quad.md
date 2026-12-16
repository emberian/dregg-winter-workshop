# A 16-call slab proof for the vault frontier

The [Rust experiment](../../dreggference/research/evm-quad/src/main.rs) proves
the shared path in [the insertion and publication rewrite](evm-read-pricing.md).
It uses the same transparent [one-block coprocessor](../../dsig-v2/crates/dsig-slab/src/keccak.rs)
as PanZK, with 135-byte messages instead of the 64-byte SemVM operation.
A single [wiring proof](../../dsig-v2/crates/dsig-slab/src/wiring.rs)
and the permutation proof open against one committed table.

## Reproduce

Run from the workshop root with Rust and Foundry `cast`. The optional last
command needs `uv`, `anvil` and the locally emitted vault binaries under
`dreggference/evm/artifacts`. It only uses a private, ephemeral local chain.

```sh
quad=dreggference/research/evm-quad
out=$(mktemp -d)
python3 -B "$quad/fixtures.py" "$out"
CARGO_TARGET_DIR="$out/target" DSIG_THREADS=2 RUSTFLAGS="-C target-cpu=native -C codegen-units=2" \
  cargo run -j2 --locked --release --manifest-path "$quad/Cargo.toml" -- "$out"
PYTHONDONTWRITEBYTECODE=1 RAYON_NUM_THREADS=2 TOKIO_WORKER_THREADS=2 \
  uv run --script "$quad/trace.py" "$out"
```

## What is bound

Each `.public` file contains the insertion index (4 bytes), new count
(8), write slot (1), commitment (32), write value (32), published root
(32) and the occupied left siblings in level and then child order (32
bytes each). Integers are big-endian. The verifier checks the exact
length, count and slot, reconstructs the constraints from these bytes,
and binds the full statement to the transcript. The prover computes
the witness directly from the index, leaf and siblings. The `.path`
and `.literal` files supply independent differential checks only.

Each of 16 inputs is ASCII `DRGQN5K` followed by four raw 32-byte children.
Byte 135 is `0x81` and bytes 136–199 are zero. The sponge enforces these
bits and Keccak-f[1600] with 24 rounds. The separate wiring pins the
tag, occupied children, leaf and precomputed empty subtrees. It copies
the first 256 bits of each of the first 15 outputs to the following
input at bit offset `56 + 256 * digit`. These ranges straddle 64-bit
lanes. For carry length `t`, the verifier checks the public write
against the leaf if `t = 0`, and pins it at output `t - 1` otherwise.
Output 15 is pinned to the published root. At the last possible index
both outputs coincide and
the count is 2³².

All six recorded fixture pairs passed, as did synthetic indices 2, 11
and 2³² − 1. Fresh proofs for altered public inputs failed wiring even
when all 16 permutations were correct. In particular, changing the last
input's carried child and recomputing its entire output and advertised
root still failed. Changing either the padding or the first capacity bit
and recomputing the output failed the sponge check.

## Cost on large-fill

All three programs prove the same 493-byte statement. Literal executes
the insertion, publication and receipt folds separately. Folded hoists
the two zero chains and simplifies empty carries while keeping two
independent paths. Fused shares the path. Each uses one power-of-two
segment, with zero-filled 135-byte messages for unused slots.

| Program | Calls | Slots | Table B | Proof B | Prove ms | Verify ms |
|---|---:|---:|---:|---:|---:|---:|
| Literal | 68 | 128 | 65,536 | 157,064 | 50.31 | 1.55 |
| Folded | 32 | 32 | 16,384 | 124,048 | 40.08 | 1.45 |
| Fused | 16 | 16 | 8,192 | 107,592 | 27.91 | 1.18 |

The fused proof used 82,240 bytes for the sponge, 1,376 for wiring and
23,976 for the batched opening including the commitment, counting the
three serialized components without extra framing. Relative to literal,
the [8× reduction in boundary space](evm-read-pricing.md) yielded a
1.80× proving speedup and 31.5% fewer proof bytes in this run.

Timings are medians of five release runs on a Core i9-12900 with two
workers and `Classical128`. Proving includes compiling the plan, generating
the witness and serialization. Verification includes decoding and
recompiling the plan. Both exclude fixture extraction, differential
checks, one-time empty subtree construction and local EVM execution.
The host is shared. A second five-run batch measured 60.19 ms literal
and 31.27 ms fused for proving, with 1.64 ms and 1.70 ms for verification.
The proof sizes repeated exactly. Verification times were too close to
establish a consistent improvement.

## Execution checks and limits

[Fixture extraction](../../dreggference/research/evm-quad/fixtures.py)
checks the pinned receipt paths with the existing pricing replay.
The separate [Osaka differential](../../dreggference/research/evm-quad/trace.py)
recreates the 255-deposit case. It verifies account and storage trie
openings against three linked local headers, checks the pinned vault
address and runtime hash, and replays the two calls with
`debug_traceCall` at their parent states and mined timestamps. It checks
the twelve sibling reads at slots 30–41, the write and forwarded read
at 42, the counts and root. Four insertion quads and 32 publication
quads match the 16 retained rows and two forms of empty hashes. The
public bytes and all retained messages and digests match the historical
receipt fixture exactly. The local headers are fresh. These openings
cannot authenticate the historical prestate.

The proof is transparent. A verifier with this much public data can
recompute the path cheaply. The useful result for a larger proof is the
tested wiring between the insertion, publication and receipt consumer.
To compose it with execution, replace public sibling constants with
copies from authenticated storage rows, link the write and events, and
prove call sequencing and preservation of the relevant state. This
experiment leaves trie verification, trace checks, bytecode refinement
and consensus outside the slab.
