# Fixed transport for the SCY1 payment cycle

The [payment cycle](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/cycle.rs)
fits a **334,184-byte frame** at the base adapter and every successor.
The frame is the little-endian eight-byte raw length, the raw receipt,
then zero padding. The raw limit is 334,176 bytes. This is a sharp
reservation over possible draw lists for the three-node payment fixture,
with its two intermediate outputs, 207 + 151 anchor coordinates and
224 carry fields. Recompute the fixed terms for another registration.
The step counter is bounded to 32 bits and occupies one word throughout.

## Fixed terms

| Wire component | Bytes |
|---|---:|
| SCY1 tag, count, two states, 582 fields | 23,360 |
| SFP1 tag and four lengths | 40 |
| Packed Keccak proof | 49,776 |
| Five-limb lookup | 6,984 |
| Unified reduction, including five FFT layers | 16,080 |
| Fixed part of the SPO2 opening | 26,016 |
| **Fixed raw bytes** | **122,256** |

SPO2 includes a 48-byte root and one unbatched claim. The opening sends
64 lane values, 21 pairs of sumcheck terms, 12 pairs of fold terms, two
inner roots and 513 final coefficients. Its counts, nonce and empty
canopy marker are included above. The base and step keys need the same
wire dimensions. Their equations may differ.

## Joint maximum

The 27-bit table has 21 word variables. Rate 1/16 adds four bits.
Folding by [6, 3, 3] gives tree heights 19, 16 and 13. Write qᵢ for
the distinct leaves after the corresponding shifts and sᵢ for the
merged siblings. The same 87 draws determine all three sets. In
particular qᵢ₊₁ ≤ qᵢ ≤ 8qᵢ₊₁. Each distinct prior result replaces
one symbol on the next wire. The [PCS serialization](../../dsig-v2/crates/dsig-binfield/src/pcs.rs)
therefore adds

    512 q₀ + 40 (8 q₁ − q₀ + 8 q₂ − q₁) + 48 (s₀ + s₁ + s₂).

Using split depth seven in the [merged sibling bound](merged-frame.md)
gives sᵢ ≤ 128 + (heightᵢ − 8) qᵢ even with repeated draws. Every
coefficient of the qᵢ after substitution is positive. Setting all three
counts to 87 gives sibling counts at most 1,085, 824 and 563, respectively.

A single draw list attains the three maxima simultaneously. Take one
representative in each of the 64 six-bit prefixes. Put another in the
other half of the first 23 prefixes. In the height-19 tree these indices
are `(2*i+j) << 12` with j = 0 for all i and j = 1 for i < 23.
Right shifts of three and six preserve those seven leading bits. All
87 leaves remain distinct at each stage and all subtrees above the
seven-bit cut are occupied. This costs 93,264 bytes of symbols and
118,656 bytes of siblings, hence 211,920 variable bytes. Attainment
describes possible indices, without assuming a particular Fiat–Shamir
transcript generates them.

## Reproduce

Use the output directory of [check-cycle](../../scripts/check-cycle)
to inspect complete Rust receipts. Its default transport uses fixed
frames for every SCY1 handoff. The adapter still reads an ordinary SFQ1
input. Use `--raw` for the unframed SCY1 control at both ends.

The runner's `--negative` mode also starts a fresh lineage from the good
count-zero receipt. At count one it supplies a zero quotient to the
delegated prover. At count two the ordinary prover consumes just the
previous candidate and public request. A separate receiver at each
step must reach the terminal scalar check and refuse there. A parse
failure or failed Slab verification does not pass that test.

In a 14-receipt replay the valid raw lengths spanned 320,928–326,832
bytes. The first three had the following counts.

| Step | Distinct leaves | Siblings | Raw bytes | Padding |
|---:|---|---|---:|---:|
| 0 | 87, 87, 87 | 1,034, 773, 512 | 326,832 | 7,344 |
| 1 | 87, 87, 87 | 1,024, 763, 502 | 325,392 | 8,784 |
| 2 | 87, 87, 86 | 1,009, 748, 491 | 323,104 | 11,072 |

The Rust handoff checks fixed-length round trips. It rejects truncation,
excess bytes, oversized lengths and nonzero padding. Three rejected
wrong-child receipts also fit the frame. Only the registered verifier
decides validity.
