# Probability bounds for the native P3 rank screen

Under independent public coins, the gate challenge, low ranks and final
wiring determinant fail with combined probability at most
`4·2^−128 + 59·2^−192` for the current payment plan. The high matrix's
192 endpoint rows have a separate failure bound below `2^−62`.
The two opening triples add failure probability below `2^−54`
conditional on independence of the endpoint and query rows. A bound on
that joint rank, the selected direction's leaf tests and the 8,256-bit
wire rank remains open.

The argument follows
[p3_native_hiding.rs](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/crates/dreggference-p3/src/p3_native_hiding.rs).
Write `K = Poly64`, `F = Poly192`, `k = |K| = 2^64` and `q = |F| = k³`.
The experiment samples every field challenge independently and uniformly
in F and every position independently within its stratum. In particular,
either out-of-domain challenge remains uniform after fixing the gate
and wiring challenges and both query schedules. Relating this experiment
to the hashed packet and its abort behavior requires a Fiat–Shamir argument.

## Low folds and the endpoint

The current plan has no ordinary terms on the 213 gate mask words. Mark
these words used as the diagnostic does. Every logical block has a free
two-dimensional face of the eight-bit index cube on axes (0,1) or (2,3),
numbered from the least significant bit. A scoped scan of
`Plan::used_words` confirmed this on the native compiler's plan, with a
minimum of 16 free words per block and 64 entirely free blocks. It also
confirmed that every block from 224 through 253 is entirely free. To
recheck a plan, enumerate base indices with both axis bits zero and test
whether the four resulting words are free. The first fold's twelve
retained positions contain the face {4,5,6,7} on axes (0,1).

With non-Boolean fold challenges the four face weights are a common
nonzero scale times `1,a,b,ab`, where `a=t/(1+t)` and `b=s/(1+s)`
for the two axis challenges. These span F over K if both a and b lie
outside K. Indeed, if a is outside K and the span has dimension at most
two, then `b=c+da` for some c,d in K. The condition `ab ∈ K+Ka`
forces `d=0` because a has degree three over K. The fractional change
of variable preserves subfield membership away from its pole. Requiring
the first four fold challenges outside K and the last four outside
{0,1} bounds `LowRank` and `FirstFold` together by `4k/q+8/q`.

`GateChallenge` fails with probability `2/q`. For `Endpoint`,
the tested polynomial is `v21·w0+(1+v21)·w1`. The ordinary sparse
coefficients have degree at most 24 in the gate and batching challenges,
from 22 equality factors and at most two powers of gamma. The largest
mask degree is 27, from eta, a suffix of 21 challenges and the first
round's fifth power. The 21 folds producing w0,w1 and the final factor
raise the bound to 49. To certify nonzero, set gamma and eta to zero and
take a Boolean gate point selecting a first Keccak A-side bit. Its 11
rotation terms use distinct words and supply a nonzero input coefficient.
The gate mask terms vanish by this specialization. Boolean values for
v0 through v20 select that input bit and all but the final word index
bit. Choose v21 to select the nonzero member of the resulting weight
pair in the determinant. Schwartz–Zippel gives `49/q`.

## High matrix

The restricted matrix acts on 256 common-share columns S and 64 fully
free logical block columns X. Its rows are the 192 binary endpoint
coordinates, one row for each distinct queried high point, and two
triples of out-of-domain coordinates. Row order does not affect rank.

### Endpoint rows on S

The ninth equality factor cancels since the two shares contribute
`(1+v22)+v22=1`. The remaining equality products convert to square-free
monomial products by an invertible binary change of coordinates. At each
step, the binary span U of subset products grows from U to `U+tU`.
When the current dimension is d, failure to double implies either t=0
or t is a ratio of two nonzero elements of U. This has probability at most
`(1+(2^d−1)^2)/q`. Sum this over d=1,2,4,8,16,32,64 for failure
to reach dimension 128 after seven challenges.

Given dimension 128, the eighth challenge fails to produce all of F only
if some nonzero trace functional vanishes on `U+tU`. Under the
nondegenerate trace pairing this means `a,ta ∈ U^⊥` for some nonzero a.
There are `2^64−1` choices of a and at most `2^64` choices of ta.
This adds no more than `2^−64`. The total bound is below `2^−62`.
Full binary row rank implies full rank over K because binary elimination
already produces 192 pivots.

### Query rows and the joint-rank obstruction

Write `N = 2^16, Q = 74` at rate 5 and `N = 2^19, Q = 49` at rate 8.
These are the high-domain size and the number of draws before deduplication.
The selector at Cantor-domain point x is the vector of `P_i(x)`, where
`P_i` is the product of the basis polynomials corresponding to the
set bits of i. The recurrence in `select` uses `W_0(X)=X` and
`W_(j+1)=W_j²+W_j`, so each `P_i` is binary and monic of degree i.
On S the selector is `(1+W_8(x))·(P_i(x))` for i from 0 through 255.
The Cantor identity `W_8(x(j))=x(j >> 8)` puts the zero scale exactly
at indices 256 through 511. All other distinct query rows are independent
on S by Vandermonde.

The exceptional rows have vectors `P_(224+i)(x)` for i from 0 through
29 on the X columns 224 through 253. Here
`P_(224+i)=P_224·P_i` and `P_224=W_7·W_6·W_5` is nonzero throughout
this coset. Thus up to 30 distinct exceptional rows are independent on
those columns. The probability that r distinct specified points all
appear is at most `(Q/N)^r`. Assign each point to a distinct draw and
union bound over assignments. In a size-2^s stratum family a point is
eligible for exactly one draw, with probability `2^s/N` of hitting it.
The same statement applies after shifting the first query set right
four bits. Summing over the families in both sets gives `Q/N` for each
point. It follows that the probability of 31 or more exceptional
positions is at most `(256Q/N)^31/31!`, below `2^−168` at both rates.
This bounds failure of the query rows on their own.

The two individual rank bounds cannot be combined by a union bound.
In particular, 192 endpoint rows and 74 distinct nonexceptional selectors
cannot fit in the 256 S columns at rate 5. A proof that binary endpoint
row combinations avoid the query span does not exclude K-linear
combinations. The X columns must account for the overlap on S.

There is an exact smaller subproblem conditional on full endpoint
rank on S. Write E and T for the endpoint and query matrices. Compute
the space U of query row coefficients b for which `b·T_S` lies in
the K-span of `E_S`. For each b in U, the corresponding endpoint row
coefficients a(b) are unique. The full endpoint-plus-query rank
condition is injectivity of the K-linear map

    b ↦ b·T_X + a(b)·E_X(v22)

on U. Both U and a(b) are independent of the selector challenge v22.
This is an exact test involving 64 output coordinates over K. It
isolates the selector coin for a possible conditional rank argument.
A bound would need to quantify over K-linear combinations and the
actual distribution of U. A catalog of nonzero minors on saved tapes
does not provide that bound.

### Out-of-domain triples

Conditional on independence of the preceding rows, add the triples one
at a time. Choose three K-independent directions in the restricted
kernel of the preceding rows. Such directions exist since the restricted
domain has 320 dimensions and the full matrix has at most 272 rows.
The embedding into 512 coordinates preserves independence.

The squaring operation that takes each out-of-domain challenge to the
starting value z of its equality powers is a bijection of F. The
equality vector has entry `z^i(1+z)^(511−i)` at index i. Those 512
polynomials have distinct lowest nonzero powers. Thus a direction D
yields the polynomial `sum_i D_i·z^i(1+z)^(511−i)`, and the three
polynomials are K-independent. If the three values span F over K,
the new rows have rank three on those directions. Failure entails one
of `k²+k+1` projective coefficient choices yielding zero. Each
choice is a nonzero polynomial of degree at most 511 and has probability
at most `511/q` of vanishing at z. The two triples contribute at most
`2(k²+k+1)·511/q < 2^−54` after the endpoint and query rows are
independent. The three chosen directions may depend on the preceding
rows, including the first triple when bounding the second.

## Selected direction and wiring

With full high rank, the last free coordinate always exists and the
constructed null direction has all the required queried roots. Its
shared components agree outside completely free blocks. This also
explains why the explicit null-vector check and `BadMaskColumn`
cannot fail on this plan under exact arithmetic.

The remaining `BadRoot` and `RepeatedScale` tests concern this
selected direction's evaluations at unqueried leaves. A determinant
argument for the current pivot rule requires nonvanishing of the Cramer
numerators on each selected pivot branch. A uniform kernel direction
would give probability `1/k` per nonzero forbidden evaluation or
pair-difference functional, once nonzero restrictions to the kernel
are proved. The union bounds for all pairs in that experiment would be
roughly `2^−33` and `2^−27` at the two rates. A salted authenticated
path simulation using independent salts to hide unqueried rows can
dispense with this per-row entropy criterion.

The wire rank test checks an 8,256 × 9,216 binary response matrix built
from just one selected direction and a first-fold kernel. Its minors
include binary coordinate projections of products in F and K and
pivot-dependent inverses from the two eliminations. A field-polynomial
bound would have to account for these projections as linearized
polynomials and prove nonvanishing on the relevant pivot branches.
The total degree of the original field products is insufficient.

The fixed-tape sampler needs surjectivity of the 43 wiring responses
on the opening-preserving mask kernel. It permits corrections using
multiple high kernel directions. A rank check combining several such
directions would distinguish a deficient selected direction from a
deficiency of their span, and could certify additional good tapes.
A general bound would still require an argument for the resulting
wire rank under fresh coins.
