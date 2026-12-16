# SDW1 opening folds

15 December 2026 · [Wrap shapes](wrap-shapes.md) · [Gadget](../../dsig-v2/crates/dsig-sheetpan/src/gadgets/wrap_fiber.rs)

For a 29-bit-variable joint table, the Slab schedule `[7,4]` folds a
128-symbol base-field leaf to one extension symbol. The first fold
and all eight TurboSHAKE12 leaf absorptions now have circuit constraints.
The enclosing verifier must still bind the query and challenge ports to
its transcript, authenticate the digest through the Merkle path and
canopy, and select the corresponding symbol of the next opening.

## What fits

With 116 queries, the fold uses 3,250 of the 4,096 lanes of a 24-variable
segment. Starting a 768-lane Dot2 bank at the next multiple of eight
(3,256) leaves 72 lanes. Move the bank from the SSP1 position before
combining the two. Slot 0 alone is packed. Keep the canonical extension
tails on slots 1 through 7.

| Emitted work | Count |
|---|---:|
| BinExt SIMD rows | 43 of 64 |
| Active BinExt equations | 27,608 |
| Query word rows | 2 |
| Leaf word rows, including initial capacity | 10 |
| TurboSHAKE12 permutations | 928 |
| Equality ranges / word equalities | 13 / 9,930 |
| XOR ranges / word XORs | 8 / 12,992 |

The standalone link dimensions are `(4,7,5)`. The fold consumes 1,664,000
bytes of the 2 MiB segment. Leaf hashing adds 464 permutations over SSP1.
If the enclosing Keccak plan already enforces a contiguous range of
zero-capacity inputs, the eight first-block capacity rows overlap that work.
These counts exclude the rest of the verifier.

## Constraints and connections

Every pair folds as `lo + (alpha + x + beta*y)(lo + hi)`. Given
`x = twiddle(s,j)`, the next point is
`y = (x² + x) g0_inv[s+1]`. Adjacent even and odd pairs have next
points differing by one. They can share the product for the even pair by
adding beta for the odd one. Grouping pairs by 16 and 32 input symbols
keeps all reads within the supported lane strides.

* The first 16Q lanes hold eight symbols each, a product and the first two
  rounds of outputs. The next 8Q lanes store coordinates, products and
  the third round. The following 4Q lanes finish the tree. The two
  challenge lanes each hold seven extension values.
* Call both `emit_rows` and `emit_links`. In the words segment, the low
  19 bits of the raw query give `p`. Here `SW_W_TW0_BASE` includes the
  coset offset, so the word is `(p << 7) ^ (1 << 26)`. The first
  coordinate is linked once per query and expanded by linear differences.
  The returned `tw6_word` holds `twiddle(6,p)` before clearing the four
  low address bits for stage one.
* `WrapFiberPorts` takes segment-relative word offsets. Alphas are spaced
  64 words apart, betas 8, outputs 64 and the exported twiddle 32.
  The dynamic lookup must select symbol `p & 15` in fiber `p >> 4`.
  `unpack` restores repeated draws and transcript order from the merged
  opening. It performs no path verification.
* `leaf_blocks` gives eight disjoint starts in the Keccak input half,
  each with Q consecutive instances. After seven full rate blocks,
  absorb nine symbols, the little-endian tree-zero address, the leaf
  domain in word 10 and the high padding bit in word 16. Chain all
  untouched words. The Merkle mux takes words 0 through 5 of the last
  output. Run the Keccak coprocessor on the same segment.

## Evidence

The `wrap_fiber_matches_native_openings` test compares selected symbols
against `OpenedFibers::rebuild_openings` and all leaf digests against
`hash_leaf_gf64`. It includes duplicate draws, several positions in one
second-stage fiber, both address extremes and changed witnesses. A
one-query instance also runs Keccak and the unified reduction through
a Slab opening, pinning the raw draw, challenges, digest and output as
public words. Fresh candidates with a changed last-round product or
a forged Keccak output fail verification.

A separate local probe replayed the same full-size witness checks using
`inspect_bridge` data from a 616,920-byte SDW1 payment pair. Its
460,200-byte opening contained 14,848 base symbols and 1,740 extension
symbols. All 116 digests and selected fold outputs matched. This run
checked the first-stage constraints on an issued opening. A recursive
proof of the complete SDW1 verifier remains outstanding.

## Second fold and final polynomial

The shared [extension gadget](../../dsig-v2/crates/dsig-sheetpan/src/gadgets.rs)
takes the number of prior base rounds as a type parameter. SSP1 starts
at round 6. SDW1 starts at round 7. Each consumes 16 extension symbols
and four challenge pairs. The SDW1 variant derives the coordinate
multiplying the high coefficient from the fiber's last coordinate.
Twelve Frobenius recurrences take point 11 to point 23. Four intermediate
slots fit beside the low codeword opening, and another seven fit in one
extra lane per query. The combined second stage occupies 814 lanes and
41 row templates for 116 queries.

On the [617,688-byte replay](proof-swarm.md) the recorded-opening test
expands both fibers in transcript order. It independently evaluates the
low and complete final codewords from the transmitted coefficients and
compares all 116 folded values to the latter. Changes to the fiber,
beta, low value, high coefficient and intermediate coordinates fail.
A compensating change to both the high coordinate and low value that
preserves the final product also fails.

The two regions still receive their common values from the replay
harness. The enclosing proof must connect them and bind each incoming
twiddle, leaf, challenge and codeword lookup. This is an arithmetic
differential on a full receipt. Neither test authorizes an SDW1 child.
