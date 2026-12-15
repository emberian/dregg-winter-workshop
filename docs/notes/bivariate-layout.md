# A bivariate lift for the scalar-only slab

The [no-Y replay](no-y-masks.md) ends at a bit MLE P and a bank query V.
Its 64 lane weights are general binary extension elements. Substituting
powers of X for them would change P. Instead split the **20-bit address**
in half and use the monomial basis only for V.

Let L take the canonical 5 × 64 bits of a binary extension element to its
integer polynomial, with limb l and bit b at X^b Y^l. Compute in the binary
field before applying L to each of these factors.

* A_i = eq(point[0..10], i) for 1,024 low addresses.
* B_j = eq(point[10..20], h_j), where h_j is the original index of the
  j-th occupied aligned 16-word block. The replay has 571 such blocks.
* D_s = μ c_s for the 578 slots, after combining duplicate query terms.

Let F[i,j] be bit i of block h_j. Keep all six inactive words in these
blocks fixed to zero. Let w(s,l) be the compact word index of physical
bank word 5s+l, accounting for the 64-word gap after word 199. Write
f[w,b] for bit b of that same table. Form the integer polynomial

    Z = Σᵢⱼ F[i,j] L(A_i) L(B_j)
      + Σₛₗᵦ f[w(s,l),b] L(D_s) X^b Y^l.

Reducing modulo 2 and the two field polynomials gives P + μV. The first
term uses the product formula for equality on disjoint coordinates. The
second reads the canonical basis of each bank slot. The two contractions
overlap on bank bits and require only one data table.

## The verifier's final sumcheck weight

At (α,β) write a, b, d for the evaluated lifts of A, B, D. For a prime
field sumcheck point r in little-endian order the combined weight MLE is

    (Σᵢ a_i eq(r[:10],i)) (Σⱼ b_j eq(r[10:],j))
    + (Σₖ α^k eq(r[:6],k)) (Σₛ d_s Σₗ β^l eq(r[6:],w(s,l))).

Extend b by zero outside the occupied block list. This uses at most
**2,173 field lifts** and 2,890 bank word positions. The two products
use different splits of the same address. A single rank-one assertion
on the 1,024 × 571 matrix would omit the bank correction. The lift count
excludes constructing the binary factors, the public target and all proof
costs. No gas estimate follows from the count alone.

## Exact bounds and timing

Both summands have bidegree at most (126,8). A coefficient receives at
most 320 contributions per active P bit and one per bank bit, hence at
most 584,320 × 320 + 184,960 = 187,167,360. Divide modulo 2 by
U = X^64 + X^4 + X^3 + X + 1 and then W = Y^5 + Y^2 + 1. For a true
target σ the integer residual Z − L(σ) − U Qx − W Qy is even and at
least −9 coefficientwise, hence at least −8. Add 8 at **every**
coefficient and halve to get unsigned 27-bit carries. The private bits are

| Object | Bits |
|---|---:|
| Qx | 63 × 9 = 567 |
| Qy | 64 × 4 = 256 |
| Carries | 127 × 9 × 27 = 30,861 |
| Total | 31,684 |

Even dishonest bit decompositions keep either side below 2^29.
Bind the map and data before deriving the binary claims. Fix both claims
before μ, then bind the private quotient and carry bits before drawing
independent α and β. With Booleanity and padding enforced, a false mixed
target gives a nonzero difference polynomial over a field of characteristic
above 2^29. Its conditional acceptance probability is at most 134 divided
by the field size. A single 61-bit base-field draw falls short of 128 bits.
Hiding, a second commitment or equivalent binding mechanism, the sumcheck,
PCS and Fiat–Shamir analysis remain protocol work.

The [arithmetic check](../../dsig-v2/crates/dsig-slab/tests/no_y_masks/bivariate.rs)
runs on both the replay and its one-bit bank mutation. It checks integer
division and carry ranges, polynomial evaluation against the selected
bits, and the factored verifier weight against a dense MLE. It uses fixed
base-field coins and synthetic segments with one hidden claim. Run

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dsig-slab --test no_y_masks
```
