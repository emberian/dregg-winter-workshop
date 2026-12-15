# A salted commitment for the 16-word RAM

For the [16-step ELF](rv64-vertical.md), test a **new snapshot type**
and keep the ordered event digest. The current two snapshot openings
cost 204,752 B in the recorded run. A compact hash can replace those
openings only if the caller pins that hash before execution. An existing
Uniform PCS root still requires its opening or a proof converting it.
The following layout is a design and cost calculation, with no measured
proof-size result yet.

## Bind the image to both consumers

Use a separate protocol version and a typed 48-byte root. For example,
let the message be the eight bytes `RV64RAM1`, sixteen little-endian
u64 data words in address order, and a fresh private 32-byte salt. Use
TurboSHAKE256 with domain 0x1f and take the first 48 bytes. Use the
same format at either end so a post-root can become the next pre-root.
The [blinded-port anchor](../../dsig-v2/crates/dsig-slab/src/blinded_port.rs#L1-L20)
is a precedent. It has a different tag and length, and its
[single-block trace](../../dsig-v2/crates/dsig-slab/src/blinded_port.rs#L144-L158)
cannot hold this message.

1. The caller retains the full starting digest and gives the prover the
   image and salt. Generate an independent salt for the final image.
   Bind the new domain, layout, dimensions, profile and both full roots
   before challenges. Pin the starting digest to the request. Feed both
   digests through a domain-separated version of the [existing root
   compression](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L675-L691)
   for SemVM settlement. Check the same roots in the Twist header.
2. For each boundary commit a 32-word slab segment `[M[16], B[16]]`.
   Sample independent uniform blind words B per proof. Wire M to the
   hash input. The salt belongs to the image commitment. B belongs to
   the Twist evaluation and can be resampled on continuation.
3. Use two permutations per image. The first 136-byte rate block is
   exactly the tag and M, with zero capacity. From the first output
   form the second input by XORing the four salt words into lanes 0–3,
   0x1f into lane 4 and the high bit into lane 16. Copy every other lane,
   including capacity. Constrain those XORs in the word circuit, use
   [wiring](../../dsig-v2/crates/dsig-slab/src/wiring.rs#L1053-L1105)
   for copies and constants, and pin the first six output words to the
   corresponding public root. Avoid a 256-bit intermediate digest.
4. Extend the [continuation coprocessor](../../dsig-v2/crates/dsig-slab/src/twist.rs#L388-L440)
   in this mode. Its prover currently returns only trace claims.
   Append `(layout.lift(segment, claim.point), claim.value)` for both
   boundaries. The verifier first [checks the challenge point and
   value](../../dsig-v2/crates/dsig-twist/src/protocol.rs#L2113-L2130)
   and must append the identical lifted points with
   `A::V::from(claim.value)` to the shared claim batch. Require both
   claims, exactly 11 coordinates in bit, address, blind order, and
   nonzero β. Move the [span check](../../dsig-v2/crates/dsig-twist/src/umem.rs#L216-L234)
   out of the discarded PCS verifier. Require rank 640 separately per
   snapshot with independent blinds. Each point
   evaluates `(1 + β) M̃ + β B̃` in characteristic two. A claim against M
   alone is different. The private data used for the first absorb and
   the first half of each segment must agree by constraints.

With this statement the private continuation material is 128 B plus
32 B of salt. A new prover recomputes the pin and supplies fresh proof
blinds. The digest alone cannot recover the memory. An application
needing the existing UMEM handoff can keep that mode separately.

## Fit the checkpointed permutations

[KeccakInPlaceCo::quarter](../../dsig-v2/crates/dsig-slab/src/keccak_in_place.rs#L225-L245)
takes one host with no lane variables and uses eager verification.
A TurboSHAKE port needs 25 input indices, 25 output indices and one
25-word checkpoint after six rounds. The 12-round `checkpointed`
constructor instead pairs halves of a 24-round permutation.

A count of 67 words per slot would save 16,512 words over 64 × 325
when tiled, but needs a 128-word logical stride. The following alternative
uses a single 4,096-word host. Give the GKR 64 explicit ports,
`lane_vars = 0` and `stride_vars = 18` in bits. The [hash lookup
target](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L3464-L3477)
sees the same segment as 64 records of 64 words each.

* In records 0–59 store the message at offsets 0–7, checkpoint at
  8–32 and output at 33–57. The lookup reads 0–7 and 33–36. Build
  the 25 input indices from eight message words and three shared
  constants (0, 0x1f and the high bit) fixed in spare tail space.
  Route 0x1f to lane 8 and the high bit to lane 16. Fill unused normal
  ports with actual permutations of a padded zero message.
* Use the 60 × 6 spare words for the four raw snapshot permutations.
  Map raw state word `j < 300` to `64 * (j / 6) + 58 + j % 6` using
  integer division. Each permutation has 75 words for input, checkpoint
  and output. The remaining space can hold salts and constants.
* Constrain all twelve lookup fields of records 60–63 to equal those
  of record zero. Otherwise a hash lookup could select unchecked data.
  The fixture uses 56 ordinary hashes. Select a larger verifier-bound
  shape whenever more than 60 are needed. Include the new port map and
  snapshot constraints in both proof paths and reject unsupported modes.

The [current sponge](../../panzk/crates/panzk-zkvm/artifacts/sem_vm/turboshake12_64b.wprog)
has 325 words and 317 rows. The [SIMD formula](../../dsig-v2/crates/dsig-slab/src/word_ops.rs#L4802-L4811)
gives 97 sends and one product at 64 instances. The
[quarter GKR](../../dsig-v2/crates/dsig-keccak-gkr/src/proof.rs#L80-L90)
sends `8 + 6 × (16 + 33 + 3) + 22 = 342` elements, plus
[37 for gathering](../../dsig-v2/crates/dsig-slab/src/keccak_in_place.rs#L581-L599).
That is 379 sends and six products, **11,280 B more** in sent elements
at 40 B each. The [mask bank](../../dsig-v2/crates/dsig-slab/src/hidden.rs#L235-L247)
grows from 100 to 397 slots, or 1,485 additional raw words. The sponge
host shrinks by 16,704 words. This leaves a saving of 15,155 words
after the 64 boundary words and extra raw masks, before wiring, added
gates, claim batching and alignment. Neither that saving nor the freed
openings directly predicts the new proof size.

## Test the next size threshold

The guest subtotal becomes 21,327 region words + 4,096 host words +
50 Twist words + 64 boundary words = **25,537 words**. This leaves
7,231 words below 32,768 before omitted tables and masks. Check the
actual reserved layout at 21 and 22 bit variables, with 23 as the
existing fallback. The 21-bit case can fail even when raw data fits.

For the separate theorem, [R4](../../panzk/lean/PanZk/ZkLean/SemVmBook.lean#L1083-L1150)
originally executed 31 expression nodes plus one level and one export.
A cap of 30 + 2 drops a required node. Instead skip a recursive child
when its base index is at least the checked count and the table is
**not** the port tree. Such a child certifies no entries and its result
is unused. Preserve the port tree's padded hash semantics. The ten
expressions omit subtrees [10,12) and [12,16), saving 3 + 7 calls.
The updated Lean book and evaluation proof implement this rule. R4 now
has 23 activations padded to 32 at width 347, giving 11,104 words versus
21,952 previously. The region saves 10,848 words. Both pinned book checks
passed. The Standard128 RV64 mmap fixture measured 977,376 proof-part bytes,
682,832 in openings, in one run. R4 word savings do not directly predict
serialized size. The existing embedded book and digest are compile inputs.

For the first experiment change only the snapshot mode and hash host,
keep the theorem separate, and verify the [ordered join](rv64-ordered-events.md).
Reject mismatched salt or data, a changed blind evaluation, a missing
boundary claim, a forged tail lookup, an invalid checkpoint, and a
missing reload with unchanged endpoints. Compare serialized parts,
aligned mask occupancy and proving time with the original request
semantics apart from the explicitly versioned commitment.
