# A shorter evaluation domain for 192-bit row challenges

The earlier [GF192 screen](settlement-direct.md) used the native 262,144-point domain. In the conditional [Quarter bound](../../dsig-v2/lean/Dsig/ConcreteSecurity/QuarterRowBound.lean), the cost of exceptional folds grows quadratically in the domain length. At that length even perfect sampling leaves the GF192 calculation short of 80 bits under the workshop's quantum query budget. The [Lean arithmetic](../../dreggference/lean/Dreggference/Evm/RowShort.lean) checks this term alone. Merely increasing the query count on the current domain cannot fix this bound.

## Change the rate and pay for samples

Try 3,072 evaluations, the first three quarters of a 4,096-point domain. Keep 32 rows, use the full 512 columns as novel-basis coefficients, and sample 162 positions. The agreement threshold is 1,462 with multiplicity 3. The list bound is five. For q draws, the numerical screen is

    ε = (5 × 343 × 3072² / (3 × 511) + 5 × 203 + 260) / 2^192
        + (1461 / 3072)^q.

The factors include 191 for ring switching, ten for five quadratic rounds and two for mixing per candidate. The extra 260 is a sensitivity charge sized like the [two additional public checks](row-reduction-budget.md). Re-derive those checks for the cubic field before using them. With 1,024 rounds in the reference envelope, 256-bit digests and no grinding credit, q = 159 fails the quantum inequality and q = 160 passes. At 162 the formula gives about 168.62 interactive bits, 80.28 at 2^40 quantum queries and 104.62 at 2^64 classical queries. The Lean file proves the integer inequalities, not their reduction from a protocol. There is little headroom, the 192-bit interactive screen used elsewhere is missed, and earlier hidden operations still need a joint analysis. No Everyday80 designation follows.

## Masks constrain layout

Use seven fully random physical rows at 0, 4, 6, 7, 11, 13 and 30. Of the other 25 rows, 19 can hold 6,176 live words and six can hold 578 three-word slots. Each starts with 176 reserved coefficients, leaving 336 active positions. There are 14 unused pad coordinates even with 162 distinct samples. This is a capacity count. Real address polynomials, mask dependencies and commitment roots must be rebuilt.

The [Rust rank diagnostic](../../dreggference/scripts/row_short.rs) computes the sampled evaluation kernel, the three-coordinate projection kernel and their joint effect on the 192 packed lane coordinates and ten cubic round elements. The final scalar fixes three components, leaving 219 required dimensions out of 222. On six seeded synthetic trials the original eight row positions produced rank 213. The seven new positions gave 219 on all six. The search used seed 23 for layout selection. The others are checks of that fixed selection. This is evidence for the fixed-coin algebraic shift, with no guarantee for every draw or for the complete transcript. One should check the rank at proving time and separately justify retries. There is no claim of a hiding payment proof at this width.

A Merkle tree on 4,096 slots can carry the unused quarter without sampling there. The six full-column packet estimates range from 82,648 to 84,280 bytes. They include the lane and round messages, full GF64 barycentric weights and an eight-byte nonce. They exclude the earlier proof. A concrete verifier can sample without replacement via bounded rejection of out-of-range and duplicate positions, rejecting if the attempt limit is exhausted. The resulting all-agree probability for a fixed agreement set is bounded by the with-replacement sampling term. This needs no nonce grinding credit.

## What the extra queries cost on Osaka

I measured an [isolated random-matrix opening](../../dreggference/scripts/row_short_price.py). It used the quadratic GF32 tower of the existing GF192 gas control, 32 full 512-coefficient rows and a full 4,096-point committed tree. All 162 columns were sampled from its first 3,072 positions. The EVM derives five row challenges from the root, computes the fold on all 32 words at each position, verifies the shared paths and checks the quotient and barycentric identity. The host independently checked the polynomial evaluation at every sampled point. Changed root, projection, leaf, quotient and final path byte all failed on Anvil.

| Component | Gas |
|---|---:|
| Input decoding and row weights | 295,049 |
| Sample and sort with a 3,072-bit bitmap | 266,363 |
| Read, hash and fold 5,184 base words | 4,632,729 |
| Merkle paths | 317,998 |
| Polynomial and quotient identities | 2,221,161 |
| Intrinsic and remaining overhead | 1,315,071 |
| **Total receipt** | **9,048,371** |

The packet used 81,112 bytes. Its floor was 3,256,060 gas. This version omits the lane claim, sumcheck and nonce, uses four-byte weights for points in GF32, and measures a different tree from the six rank trials. It is a price for one implementation of a common dimension choice. The rank test uses the JSP2 polynomial basis and the gas meter uses two packed GF32 limbs. They do not interoperate at the byte level. No payment was proved or applied. At 25M, 15,951,629 gas would remain. This one component already misses 8M. Repeating the entire check on an optimistic schedule would change the trust model.

The arithmetic and masking controls motivate using short codes selectively. My preference is to try the [binary WHIR commitment](p3-binary-whir.md) for the much larger public verifier table. Charging for every sampled column in full has already consumed half the opening's work.

## Reproduce

Use the warm row-lab library matching the checkout. These commands touch no shared artifacts.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=1
(cd dreggference/lean && lean -j1 Dreggference/Evm/RowShort.lean)
lib=target/debug/deps/libdsig_binfield-06e621f831cb3f37.rlib
out=$(mktemp -d)
rustc --edition=2024 -C codegen-units=1 -O -L dependency=target/debug/deps \
  --extern dsig_binfield="$lib" dreggference/scripts/row_short.rs -o "$out/short"
"$out/short"
python3 -B dreggference/scripts/row_short_price.py
```
