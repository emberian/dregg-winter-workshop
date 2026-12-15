# Multipoint evaluation of the row projection

The [standalone Rust experiment](sbf-multipoint.rs) checks the 456 projection
coefficients and every sampled value against both real row fixtures. From
the repository root, pass one or more fixture directories containing
`row-{y,tree,claims}.bin`. The first argument below is a local Everyday80
export (seed 25). The second is the checked-in 56-query control.

```sh
rustc --edition 2024 -O docs/notes/sbf-multipoint.rs -o /tmp/sbf-multipoint
/tmp/sbf-multipoint /tmp/dww-row-everyday dreggference/evm/test/fixtures
```

Counts are mixed products of an extension value by a nontrivial base-field
scalar. Each acts on five 64-bit coordinates. The experiment uses canonical
wire coordinates modulo X⁶⁴ + X⁴ + X³ + X + 1. Direct evaluation interpolates
from the novel basis in 455 such products per point.

| Operation | 42 points | 56 points |
|---|---:|---:|
| Direct | 19,110 | 25,480 |
| Basis conversion by sparse monic polynomials | 7,798 | 7,798 |
| Basis conversion by nested substitution | 6,298 | 6,298 |
| Root division, schoolbook | 17,388 | 22,400 |
| Root division, Karatsuba blocks up to 8 | 8,622 | 10,400 |
| Root division, Karatsuba blocks up to 16 | 7,920 | 9,050 |
| Evaluate root remainder by Horner | 1,722 | 3,080 |
| Split recursively to ≤7 points then Horner, blocks up to 16 | 1,256 | 2,080 |
| **Nested substitution + blocks up to 16 + split** | **15,474** | **17,428** |

For index i the point X comes from five normalized subspace steps on
2²³ + 32i. The basis elements bⱼ follow b₀ = X and
bⱼ₊₁ = sⱼ₊₅(bⱼ² + bⱼ). Absorb the leading coefficients aⱼ into the
input so Lⱼ = bⱼ/aⱼ is monic. Then Lⱼ₊₁ = Lⱼ² + Lⱼ/aⱼ.
Substitute from the top down, replacing each binary power 2ᵏ of Lⱼ₊₁
by just two terms via Frobenius. At j = 0 the scalar is one and only
XORs remain. Both conversions agree on every coefficient.

Schoolbook division by the monic vanishing polynomial and Horner evaluation
already cost Q(456 − Q) + Q(Q − 1) = 455Q before conversion. Faster division
groups the divisor coefficients at descending offsets d into blocks of
size B ≤ d. Every B newly solved quotient coefficients can be multiplied by
the corresponding blocks using Karatsuba before the first affected coefficient
is needed. No reciprocal or relayer hint is required.

These 19% and 32% reductions measure mixed products only. The reference
implementation allocates temporary vectors and omits base-field work such
as forming the vanishing polynomials from the count. The SBF staged direct
path also specializes some products with tables. Compare whole cranks with
scratch storage, XORs and those tables included before selecting a schedule.
