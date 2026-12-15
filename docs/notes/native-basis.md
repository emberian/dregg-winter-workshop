# Keep the Quarter polynomial in one basis

The [isolated tower fold](evm-convolution.md) writes its result back to
the wire field. A whole verifier can compare that result in the tower and
use the same expanded **inputs** again. On the seeded Quarter proof, 58
different opened leaves each need a value of the very same polynomial.

## First keep the existing proof

Run `python3 -B dreggference/scripts/native_basis.py`. The
[comparison](../../dreggference/scripts/native_basis.py) maps the Rust
fixture's 257 coefficients into the tower once. It checks the low MLE
against Rust, then folds all 58 expanded leaves with Rust's challenge
pairs and checks each against its own point evaluation including the high
coefficient. It uses the images of the old domain generators and offset.
This checks arithmetic across both consumers. It takes challenges, indices
and reconstructed leaves as inputs and does no transcript or Merkle check.

Keep the canonical bytes for absorption. Expand into a read-only buffer.
Write the first 128 butterfly results separately and finish in place there.
The low MLE uses eight extension challenges. Each query uses eight base
coordinates and a ninth for the high term. In the
[current reduced path](../../dsig-v2/crates/dsig-binfield/src/pcs_reduced.rs),
reconstruction already evaluates the polynomial. The verifier now carries that computed
value through to the [last fold comparison](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L3200-L3218)
for the same sorted unique index. Keep the pivot, leaf hash and fold
checks. One can stream the reconstruction and comparison per index.

| Work at 58 distinct queries | Count |
|---|---:|
| Low MLE | 255 extension products |
| Point evaluations before reuse, including reconstruction | 116 × 256 × 5 = 148,480 base products |
| Point evaluations with shared results | 58 × 256 × 5 = 74,240 base products |
| Transposed fold for pivots, then ordinary fold | 2 × 58 × 63 = 7,308 affine pair steps |
| Base words supplied and reconstructed | 3,422 + 290 = 3,712 |

These are different workloads. The measured 1,222,467 gas tower kernel
covers only the first row. The query loop can use two expanded components
per limb, deriving their XOR as needed. At 32 bytes per component that
makes 82,240 bytes of coefficients and 40,960 bytes of scratch. Charge
memory expansion, packing and loads. Even here the existing proof needs
a basis map on input and the reconstructed words need the inverse for
hashing. Keep the original bytes for the other 3,422 words.

## Give a new protocol its own coordinates

Encode a base element as two little-endian u32s for a + bt with
t² = t + x²⁵ and x³² = x⁷ + x³ + x² + 1. Keep the five Y coefficients
in order. Every 64-bit pattern represents one element. Interpret transcript
draws directly this way, absorb these same packed field bytes and hash
leaves in that encoding. Keep digest bytes, Keccak state lanes, query
indices and nonces as ordinary bits. The EVM still has to spread each
32-bit component into byte lanes for MULMOD and gather reconstructed
words to hash. The 821,514 gas prep measurement includes such work and
cannot all be credited as a saving. Wire lengths stay fixed at equal
query and sibling counts.

Make the bit numbered u in a table word the coefficient of
x^(u mod 32) t^floor(u/32). This lets raw witness bits, mask-bank limbs
and public word bits use the same packing throughout. In
[ring switching](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L1496-L1678)
the 64 lanes and the 320-bit transpose now refer to that basis and its
five Y copies. Keep the map from basis vector k to alpha^k. Rebuild its
trace-dual tables. If dᵢ is trace-dual to xⁱ over GF(2) in GF32, the
two blocks of the new dual are dᵢ(1+t) and dᵢ. Indeed the relative trace
of a + bt is b. The Y dual is unchanged. A fast prover can keep its old
carryless arithmetic behind an adapter, provided it also translates every
bit extraction, linear map, field constant and field boundary consistently.

## Put the domain in the lower field

For Quarter take the span of 1 through x²² shifted by x²³ **inside GF32**.
This changes the evaluation points. The [domain recursion](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L701-L719)
only divides by nonzero leading elements and applies z² + z after
normalization. It stays in GF32. The latter map has kernel {0, 1}, removing
exactly the normalized first basis direction. The script separately checks
independence including the offset at all 15 steps of this proposed domain.

Every base multiplier in a final point evaluation is now c + 0t. Multiply
a and b separately by c. For the four-MULMOD base kernel, the two passes
would cost 593,920 MULMODs, sharing results gives 296,960, and choosing
the smaller domain gives **148,480**. The beta times coordinate in each
affine step also benefits. Full challenges and values stay in the degree
320 field. These are operation counts for the stated kernels, excluding
elimination, ring switching, transcript, authentication and other checks.

Bind a new version and domain to the statement before drawing coins.
Even the old integer offset 1 << 23 would now denote another field
element. Regenerate proofs and test vectors. Recheck
[uniform hiding](../../dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs#L17-L47)
including both general-position ranks, the five pivot equations per
query, and the concrete security assumptions for these points. The old
fixture checks the transported old domain only. The smaller-domain rank
check covers the coset construction alone.
