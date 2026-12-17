# Fixed transport for a payment cycle receipt

The [recursive cycle](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/cycle.rs)
running the payment program fits a **334,664-byte frame** at the base adapter
and every successor. The frame is the little-endian eight-byte raw length,
the raw receipt, then zero padding. The raw limit is 334,656 bytes. This is a
sharp reservation over possible draw lists for the three-node payment
fixture, with its two intermediate outputs, 207 + 151 anchor coordinates and
224 carry fields. Recompute the fixed terms for another registration: the
statement tail grows by eight bytes for each state or published word of the
program. The step counter is five words and cannot wrap.

The fixed terms below were measured with a one-word counter. The five-word
counter adds 32 bytes to the first row and to both totals above.

## Fixed terms

| Wire component | Bytes |
|---|---:|
| Tag, count, two states, 582 fields | 23,360 |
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

`cargo test --locked -p panzk-zkvm --test cycle_payment -- --nocapture`
issues a base and four payment blocks, frames each receipt at the fixed
length and has a resumed journal decide them. It prints the raw lengths,
which stayed between 324,888 and 326,760 bytes. The test also proves a
candidate block outside the payment relation and a receipt presented under
other requests, and checks that the receiver decides against each.
