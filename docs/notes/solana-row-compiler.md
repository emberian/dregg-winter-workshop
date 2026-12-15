# Cutting Solana verification work without changing the proof

15 December 2026. All signed figures are local LiteSVM executions. The
[accepted native transfer](solana-rows.md) and [Token-2022 controls](solana-workloads.md)
use the existing descriptors. The 43-port test below is arithmetic only.

## Same 77,072-byte Chrome proof

| Before and after | Previous | New |
|---|---:|---:|
| Stage size, bytes | 260,829 | 221,565 |
| Temporary balance in LiteSVM, lamports | 1,325,661,560 | 1,126,200,440 |
| Signed v1 packets through verification | 54 | 50 |
| Total verification CU | 37,824,647 | 34,435,798 |
| Peak CU | 1,219,544 | 1,315,521 |
| Ordinary and fixed GF64 products counted | 143,962 | 103,634 |

These controls stop before vault effects. Four cranks disappeared at the
cost of higher peak CU. The remaining 84,479 CU at the peak is not an
allowance for arbitrary extra instructions. The final spend runs on a
different packet. Registration, rent and landing costs are separate.

### Evaluate on two cosets

The [field implementation](../../dsig-v2/crates/dsig-solana-wire/src/field.rs)
keeps the original tower. Let w be X₀ and t be X₁. Then w² = 1+w,
t² = 1+wt and t⁴+t = w. Multiplication by either constant is a handful
of bitwise operations on packed limbs. Evaluate a cubic at 0, 1, w and
1+w. The two nontrivial points share the product w(b+c) for coefficients
a, b, c, d. The inverse transform recovers d by XORing all four results.

For GF192, multiply the four evaluations of two quadratics, plus their
leading coefficients. Interpolation on GF(4) folds the degree-four term
into the linear term. Reduce modulo Y³+Y+1, accounting for that fold.
This takes five GF64 products instead of six.

For GF320 let S = Y⁴+Y. Evaluate each quartic on GF(4), on t+GF(4),
and at infinity. The product has a unique representation R + S Q + h S²
with R and Q cubic or smaller. The first coset gives R. Translate the
second cubic back by t to obtain T = R+w Q+w² h. Infinity gives h.
Hence Q = (1+w)(T+R)+wh. In the actual quotient by Y⁵+Y²+1 we get
Y S = 1 and S² = 1+Y³. This makes reduction inexpensive and yields nine
base products instead of thirteen. A twiddle added to the constant
coefficient merely shifts every finite evaluation by the same value.

The test checks each of the 36,864 and 102,400 binary basis pairs
against independent monomial reduction, including the fixed multiplier
and fold shortcut. This establishes the bilinear identity. It adds no
security claim for the surrounding proof. The earlier proof exports
and compiled SBF also cross-check each other across versions.

### Repack work and reuse dead data

The first WordAnd arithmetic page now shares setup. Four Keccak cranks
replace five. The final Keccak linear map leaves room for the first
pointer table. Finally the verifier applies coefficients to transcript
sends as soon as all contributors finish. The pointer still updates
139–142, layer two still updates 244–246, and the last batch still
touches 95, 138, 519 and 538–577. Charging those products before the
last contribution would change the equation. The native differential
checks the entire residual and all 578 coefficients.

The 23,160-byte bank fits over the already consumed sends. The opening
root is saved before reuse. The contiguous bind preimage starts at zero
after preserving just 21 terminal challenge frames. The exact Keccak
preimages and challenge order survive. Working storage falls from
183,160 to 143,896 bytes. The unmodified 509-byte statement and proof
tail remain available through spending. Clients must archive the upload
separately if they want to reproduce it.

## A cheaper 43-port layout, isolated

The [Osaka proposal](settlement-response.md) gives each port four rows
of 32 words. Checkpoints occupy lanes 0–24. Map input j below 16 to
row j div 4, lane 28 + j mod 4. Put input 16 at row zero, lane 27.
Capacity is algebraic zero. The sixteen-word bulk now contracts into
two equality factors and a few selector bits. All 5,031 occupied
addresses are distinct. Logical ports 43–63 reuse ports 11–31.

If p and u are the logical and physical port points, the selector is

    (1 + u[5]) eq(p[:5],u[:5]) + p[5] prefix_eq(p[:5],u[:5],11).

For low addresses 11–31 both possible logical high bits map to high
bit zero. For addresses 0–10 the second term restores the ordinary
high-bit equality. No padding permutation is charged to the address map.

| One signed 2,383-byte v1 packet | Seven words per gap | Four per gap plus singleton |
|---|---:|---:|
| Previous GF320 arithmetic | 444,852 CU | 295,330 CU |
| Nine-product GF320 arithmetic | 383,014 CU | 255,486 CU |

Run `scripts/check-solana-uniform`. The [meter](../../dsig-v2/crates/dsig-solana-sbf/bench/uniform/src/lib.rs)
has no accounts or spend instructions. It receives supplied field
coordinates and compares to the [literal dense sum](../../dreggference/crates/dreggference-sdk/tests/support/uniform_meter.rs).
Both layouts passed six vectors, including boundary ports 42 and 43.
Changing each expected output caused rejection. The meter prices one
boundary calculation. Subtracting its cost directly from today's
payment would assume a matching circuit, hiding construction, descriptor,
browser prover and recursive verifier. None was substituted here.
