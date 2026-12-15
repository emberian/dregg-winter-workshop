# Verify the selected Merkle child in its Keccak input

The depth-16 private paths contain 512 duplicate 64-bit words. I eliminated them from the actual JSP2 word constraints and reindexed the remaining wires so the verifier can evaluate all 32 copies of a path step together. This keeps the current Keccak note and tree preimages, the six private TurboSHAKE derivations, both complete paths, the absolute indices and the same nullifiers. It requires no registry of visible ancestry, alternate membership root or group of users. A wallet with the original private note and authentication path already has the data this representation needs.

The [executable experiment](../../dreggference/scripts/member_cut.py) changes a proof circuit. It has no authority to spend. No active verifier, browser proof or vault key changed.

## The cut

The [current trace](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs) allocates four selector masks and all four 256-bit children per level. The [Lean emitter](../../panzk/lean/PanZk/Authmesh/KeccakChunkBank.lean) enforces strict one-hot masks, two absolute-index bits, 16 masked child-word equalities and the hash. In the emitted quarter descriptor, each hash adds 17 rate packing equations and eight references to the common zero word. Each of the 32 steps costs 51 rows.

Let U[0..16] be the little-endian rate words of a padded quaternary node. Require the low seven bytes of U[0] to equal DRGQN5K and the top byte of U[16] to equal 0x81. The capacity is the implicit all-zero vector. For j from 0 to 15 the eliminated child word is exactly

    child[j] = (U[j] >> 56) XOR ((U[j+1] << 8) mod 2^64).

This is a bijection between the 128 child bytes and rates with those two boundary conditions. The shifted portions are disjoint, so the two linear terms can appear directly in the masked equality row. This preserves the whole 256-bit comparison at the selected position. Retain all eight strict one-hot rows, both absolute-index rows, and all 16 masked rows. Add just the two boundary equations. Each step now takes **28 rows**. The parser first matches the original packing rows against the pinned descriptor and checks that no other equation reads an eliminated child.

## Give repeated work the same coordinates

Number the 32 private hash ports first, by input and level, then the ten note permutations and six short permutations. Use four 32-word rows per logical port. Each row keeps its first 25 lanes for a checkpoint. Place rate words 0 through 15 four per row at positions 28 through 31 and rate word 16 at position 27 of the first row. Place logical port p at 128 times (p XOR 48), leaving the first 2,048 words available for public and ordinary data. The first 44 words keep their public indices.

Retain the two-block sponge linkage. The second note permutation reads the first permutation’s eight final capacity lanes. For each short permutation use the final two six-round segments. In unused logical positions, duplicate a valid active port from 32 places below, including its actual state boundaries. Segment 2 reads an initial rate for a genuine short port and a checkpoint for a full port. The literal checks cover all mixed and padded positions. This layout adapts the [four-by-four rate gather](../../dreggference/scripts/row_uniform.py) to the earlier 48-port wire semantics.

Each step occupies a 32-row block padded with four identically zero rows. Split its location into five local bits, four level bits and one input bit. The grouped public evaluation uses equality for the current state and masks, a four-bit decrement for the previous state, and a separate level-zero term for the second note permutation. The index gates use equality on level bits against the selected bit number. The remaining rows use the [existing sparse rank method](../../dsig-v2/crates/dsig-solana-wire/src/row_bank/word/compile.py). This is related to [Thaler, section 7](https://people.cs.georgetown.edu/jthaler/TimeOptimalIPs.html) on sharing regular wiring. The decrement and level-zero terms are essential because these steps form a chain.

## Evidence and bill

| Quantity | Current descriptor | Repacked candidate |
|---|---:|---:|
| Private quaternary levels | 32 | 32 |
| Hash ports, full + short | 42 + 6 | 42 + 6 |
| Distinct live words | 6,176 | 5,663 |
| SLBC rows including explicit alignment | 2,195 | 1,459 |
| Active candidate rows | — | 1,331 |
| Word map products in isolation | 2,365 | 1,660 |
| Pointer products in isolation | 2,125 | 139 |
| Complete arithmetic graph products | 7,719 | 5,071 |
| Complete arithmetic graph operations | 20,299 | 10,785 |

The [native fixture builder](../../dreggference/scripts/member_witness.rs) generates an ETH transfer, a partial public token withdrawal and a token exit with a dummy second input. All 6,585 original rows and all 4,377 candidate rows passed. Every removed child word reconstructed exactly. The 768 six-round transitions across those three runs all agreed with the original trace states or their specified duplicates. A separate sweep covered 128 position/step combinations and refused 640 changes to padding, domain, selected digest, index and selector.

Direct enumeration of the candidate GF320 word matrices and 12,800 pointer lane terms agreed with the factored arithmetic on the captured transfer, withdrawal and Standard128 challenge tapes. These are evaluated test points. A new proof using a new descriptor will have different coins.

The isolated Osaka GF192 control ran 13 immutable pages on two synthetic tapes. Both matched all 579 host outputs. Deployment used 53,742,380 gas for the pages and 221,448 for the router.

| Measured work | Gas |
|---|---:|
| Word map | 2,314,202 |
| Keccak map | 3,064,750 |
| Pointer | 198,626 |
| Layout | 268,763 |
| Bank | 1,226,599 |
| Total page calls | 7,072,940 |
| Whole arithmetic receipt, 11,872 bytes | 7,283,614 |

The [earlier aligned 43-port control](verification-costs.md) cost 8,348,559 gas. This 48-port candidate saves 1,064,945 gas or 12.8% against that arithmetic control, retaining the old hash functions and full-depth anonymity. This comparison includes a changed allocation and page partition. It does not establish a percentage saving for a funded payment. Most pointer savings already existed in the aligned control. The incremental gain is concentrated in the word equations.

Combining this candidate map with the [six-layer curve reduction](../../dreggference/scripts/row_layers.py) left **3,670 live products and 7,255 operations**. The 4,840-byte advice was generated at the three original public points. All 579 arithmetic outputs matched the *uncombined candidate* and the additional check was zero each time in GF320. This is a graph census with algebraic tests. The Osaka receipt above is for the uncombined candidate.

Keep the quoted distinction between live cells and physical footprint. The host still has 8,192 addresses, including unused locations. The experiment retains the 12-row-bit challenge tape for direct pricing. The candidate also fits an 11-row-bit axis, but shortening the schedule requires a new challenge allocation and hidden-message layout. The descriptor, zkLean relation, proof generator, origin readers and receipt key would need to change together. A full verifier must re-establish masking and boundary conditions and independently recover and spend both notes. The path change by itself leaves per-child authentication, row projection and the terminal scalar due. Even a free path would not establish a $15 spend.

## Reproduce

Run from the repository root with the captured browser exports and warmed Rust and Lean dependencies. Use a matching wire library with the alloc feature and the public layer helper. Omit the two helper flags to run only the path and dense public map checks. Without fixture arguments the command uses a deterministic synthetic point.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
rustc --edition=2024 -O -C codegen-units=1 -L dependency=target/debug/deps \
  --extern dsig_binfield=target/debug/deps/libdsig_binfield-06e621f831cb3f37.rlib \
  dreggference/scripts/row_layer_prover.rs -o /tmp/dww-member-layers
python3 -B dreggference/scripts/member_cut.py --osaka \
  --wire-rlib target/debug/deps/libdreggference_wire-9a89faff95d091f8.rlib \
  --layer-prover /tmp/dww-member-layers /tmp/dww-row-{transfer,withdraw,standard}
```
