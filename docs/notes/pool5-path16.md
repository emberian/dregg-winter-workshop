# One Ethereum Pool5 update for every retained opening

16 December 2026 · Local wallet experiment

A wallet that already holds its path can update it using **at most
1,536 bytes** of public hashes for an arbitrary forward interval. Each
wallet at the same checkpoint needs the same payload, regardless of its
leaf index. A wallet already downloading appended commitments can derive
that payload locally and obtain paths for new receipts in the same pass.

[Implementation](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/evm-path-refresh.ts) ·
[Wasm comparison](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/evm-path-refresh-check.mjs) ·
[Depth-12 predecessor](pool5-path-refresh.md) · [Wallet plan](pool5-next.md)

## Choose according to what the wallet has

* **No saved opening.** Obtain the initial membership path from a full,
  authenticated recovery. Keep the public count, scope, deployment,
  block identity and root with the opening.
* **Same root and count.** Use `checkEvmOpening(pin, opening)` to check
  each saved path. Recheck spent status even if the root stayed put.
* **Existing notes, two authenticated endpoints.** A public mirror
  calls `publishEvmPathUpdate(old, next, boundaryAtNext)`. Its input is
  the opening of the final leaf of the **old** prefix under the **new**
  root. The mirror reconstructs both roots before returning the hash
  list. The recipient calls `refreshEvmPaths(old, next, openings, update)`.
  It checks every old root and every candidate path against the new root.
  Each call returns new buffers without mutating the previous checkpoint.
* **Wallet scanning all appends.** Save one extra public opening at
  position n−1 under the old root. With the newly published commitments
  from index n through m−1, call
  `appendEvmPaths(old, next, last, suffix, indices)`. The indices in this
  call are selected locally among the new leaves. The result supplies
  the same update, initial paths for the requested new indices in order,
  and the next public boundary at m−1. The wallet can follow the tip even
  when it receives no payment. Advance the checkpoint only once all
  membership, history and block checks have succeeded.
* **Fork or missing trusted history.** Use cold recovery against the
  selected deployment. Neither membership check establishes ancestry,
  ownership, publication finality, non-consumption or data availability.

The pins are `{chainId, to, scope, count, current}` from
[readEvmHeader](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/evm-snapshot.ts). The caller
must authenticate both pins and their branch independently of any mirror.
Counts refer only to published commitments. Openings are
`{index, commitment, path}`. Each path uses the existing 1,552-byte Wasm
format with sixteen rows of one position byte and three 32-byte siblings.
The public update omits positions. `evmPathUpdateBytes(old, next)` gives
the precise expected length.

## Why it works

The [Ethereum tree](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs)
hashes the seven ASCII bytes `DRGQN5K` followed by four ordered child
hashes with Keccak-256. The empty leaf is zero. The hash of four empty
children defines the empty parent. This domain differs from the
depth-12 predecessor.

For count n increasing to m, only the parent containing n−1 can have
both old and newly inserted descendants at any given height. Send the
new value of each child that could be a sibling of an old descendant
and intersects [n, m). The leftmost child is either unchanged or contains
all old descendants of that parent. It never needs transmission.
Consequently at most three hashes per level suffice. The count pair
fixes the order from leaves to root and left to right.

A wallet consumes the whole list, changing only siblings of its own
path. A hash irrelevant to one path may be required by another. Acceptance
of one path authenticates only the data used on that path. Even if some
wallets have no use for part of a message, all request the same bytes.
A mirror can still observe the requested interval and request timing.

The local variant starts with the saved boundary leaf, prepends unchanged
left siblings at each height and pads on the right. It folds the suffix
in place. Parent i writes to slot i + p, where p is the boundary's next
base-four digit. Since p ≤ 3, that write cannot affect the unread children
starting at 4i + 4. The working row takes 32 × (m−n+7) bytes, in addition
to the original suffix, output paths, transient hashing and browser state.
This variant does not need a remote mirror or a private lookup.

## Differential results

The test makes 1,563 calls to the real browser
[VaultWasm.evmPaths](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/vault.ts) in the main
comparison and controls. It compares 912 retained paths and 1,246 new
openings byte for byte over 43 intervals. All matched. Small cases compare
every leaf, including two positions with identical commitments. Changing
one byte in each of 171 transmitted hashes across the small intervals
caused at least one old path per change to fail. Additional cases exercise
different deployments, changed pins, invalid lengths and indices, a
wallet with no new notes and a second update from its saved frontier.

| From | To | Shared bytes | Raw appended commitment bytes |
|---:|---:|---:|---:|
| 63 | 127 | 128 | 2,048 |
| 64 | 128 | 32 | 2,048 |
| 65 | 129 | 352 | 2,048 |
| 4,096 | 36,864 | 160 | 1,048,576 |
| 4,137 | 36,905 | 672 | 1,048,576 |
| 7,232 | 40,000 | 384 | 1,048,576 |
| 65,535 | 65,536 | 256 | 32 |
| 65,536 | 65,537 | 32 | 32 |

At the extreme, a **synthetic** homogeneous tree of 2³² identical leaves
achieves the 1,536-byte bound from count 1. From count 2³²−1 the mirror
sends 512 bytes. A local wallet with the prior boundary needs only the
last 32-byte append. These controls use closed-form paths, without
allocating a four-billion-leaf prefix or simulating its transactions.

The final check opens a test credential, commits two real notes and
previews a two-input spend against a 99-leaf root. It refreshes the old
path at index 6 from count 35 and creates the new path at index 97 from
the suffix. The 352-byte statement returned by Wasm matches the one
built from two cold paths. No prover, chain or vault acceptance enters
this preview.

## When to rebuild

Local Node timings in milliseconds for two existing paths, target
65,537 leaves, medians of ten trials after one warm-up. Each Wasm call
receives the whole published prefix and returns two paths. The public
column starts with the mirror payload already in hand. Local append
includes deriving that payload from the supplied suffix, advancing the
boundary and refreshing the two old paths.

| New leaves | Public bytes | Full Wasm | Apply public | Local append |
|---:|---:|---:|---:|---:|
| 1 | 32 | 6.824 | 0.419 | 0.900 |
| 64 | 480 | 6.985 | 0.401 | 1.033 |
| 1,024 | 608 | 6.953 | 0.394 | 2.773 |
| 4,096 | 672 | 6.573 | 0.386 | 8.578 |
| 32,768 | 768 | 6.872 | 0.382 | 68.246 |

If a full prefix is already available, the compiled Wasm builder is
faster for the longer gaps in this experiment. Prefer local append for
small changes, then measure the crossover on target hardware. The public
route avoids local suffix hashing but still needs authenticated endpoints
and an available mirror. These timings exclude RPC traffic, finding
payments, checking burns, proving, funding and rendering.

From `dreggference/web`, with the combined browser module available:

```sh
DSIG_THREADS=2 node scripts/evm-path-refresh-check.mjs "$DREGGFI_WASM_OUT/dreggfi_vault.wasm"
```
