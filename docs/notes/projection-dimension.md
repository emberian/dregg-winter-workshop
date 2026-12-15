# What must cross the wire for one score?

For a fixed public direction c and a private token x, cache the authenticated
vector Wc and take one local dot product per token. This gives the exact
score xᵀWc with no per-token request. For one coordinate, Wc is simply
one column. This is a useful control for a service offering a few named
scores. A consumer that needs every logit or applies a nonlinearity before
combining outputs has a different contract.

## Exact recovery with a cache

Fix an arbitrary k × n matrix W over F_q for the lifetime of the cache.
The client initially knows only S w about the weights, where w lists W
in row order and S describes known linear observations. Both sides know
S and the requested pairs (x,c). Make a row of R for each pair, with
entries xᵢcⱼ in the same order. The answer is R w. For an honest server,
the minimum fixed-length download for exact recovery in the worst case
over W is

    d = rank([S; R]) − rank(S) field elements
    or ceil(d log₂ q) bits with joint encoding.

Indeed, weights consistent with one cache value form a translate of
ker S. Their answers fill a translate of R(ker S), which has dimension
d by rank-nullity. The client must distinguish qᵈ possibilities even
with unlimited computation. Conversely, extend a row basis of S using
d rows from R, return just those scores and reconstruct by elimination.
This counts answer data only. It allows any fixed-length encoding and
assumes zero error. A specific known W, a restricted weight alphabet or
extra model-dependent advice can change the count.

With an empty cache, tokens in the rows of X and directions in the columns
of C, **all pairs** XWC cost rank(X) × rank(C) elements. Basis pairs span
the requests by bilinearity and are independent by applying dual basis
vectors on each side. For a single nonzero token the cost is one element
for one nonzero direction and n for all coordinates. For r independent
fixed directions, each new independent token costs r until the token span
is exhausted. A dependent token costs zero if the client has kept the
previous scores for those directions. For a known activation subspace of
dimension h, caching the h × r table on basis pairs is optimal across all
W for zero further downloads. On unrestricted inputs this takes k r
elements. Choosing a new c after seeing x requires counting the actual
paired requests. A private client can test dependence locally, though
skipping a scheduled request can disclose that dependence.

### The quadratic fixture

In [the 128 × 16 experiment](../foundations/statement-experiments.md#move-one-multiplication-to-the-recipient),
the paired directions are x itself and the effective matrix is A = UᵀV.
Across all x, the 16 diagonal coefficients and 120 sums Aᵢⱼ + Aⱼᵢ suffice.
Queries at eᵢ and eᵢ + eⱼ recover all 136 coefficients by subtraction.
This is the exact dimension for arbitrary A. Even for these ternary factors,
U with an identity in its first 16 rows and V with an arbitrary upper
triangular ternary block there realize 3¹³⁶ distinct score functions.
Conversely, for *every* such pair of factors, the diagonals lie in
[−128,128] and sums in [−256,256]. A reusable integer table therefore
fits in (16 × 9 + 120 × 10) / 8 = **168 bytes** before authentication.
The client evaluates 136 weighted monomials locally. The experiment's
9,320 bytes include a session key and one encrypted call, with a
different division of work. Neither figure includes proving that the
derived coefficients match the registered weights.

## A 2,048 × 6,144 integer control

For independent unscaled ternary entries and all integer tokens including
the basis inputs, these are sizes of reusable summaries for zero further
downloads. The minimum rounds the logarithm of the number of possible
summaries up to whole bytes.

| Requested answer | Possible values per input row | Minimum | Simple encoding |
| --- | ---: | ---: | ---: |
| One named coordinate | 3 | 406 B | 512 B at two bits per trit |
| Sum of all outputs | 12,289 | 3,478 B | 3,584 B at 14 bits per row |

Every integer from −6,144 to 6,144 occurs as a row sum independently.
Basis tokens reveal each sum. All coordinates instead distinguish every
matrix, requiring the information of 2,048 × 6,144 trits. This uses the
[2B dimensions](../../dreggference/scripts/inference_budget.py) before
[group scales, rotations and activation rounding](../../dreggference/README.md).
A fixed linear scale can be folded into W with a new range analysis.
Rounding at an intermediate boundary need not commute with projection.

## Verification and privacy

A secret random projection checks a *claimed* full vector. One uniform
probe over F_q misses a fixed nonzero error with probability 1/q. It
leaves qⁿ⁻¹ candidate vectors for any one consistent nonzero probe. A
public scoring direction cannot stand in for that secret challenge.
For a cached column, authenticate it against the model once. For Wc,
compute it from authenticated weights or check a proof tying the
direction, scales and result to the model. Subsequent local computations
keep x private. A third party settling on the result still needs evidence
binding the authorized x to the score.

[StreamReinsPIRe](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs#L49-L64)
checks the masked reply before decryption. Each secret probe needs both
Wρ and Hᵀρ for the key correction. Those images can persist for the same
layer and parameters until retirement. A fresh token's secret and upload
must follow the [session rules](../foundations/proof-design-map.md#rotate-the-key-switch-calculation).
At Standard128 the upload alone is 237,568 B, shared across distinct
layers. Reducing the answer dimension does not by itself reduce that
cost or the padded ring size. See [the seed boundary](inference-boundary.md).

Run `python3 -B dreggference/scripts/projection_dimension.py`. The
[script](../../dreggference/scripts/projection_dimension.py) enumerates all
81 two-by-two matrices over F₃ and counts distinct answers separately
for each cache value. It also checks three exact integer tokens against
the full output sum on a synthetic sparse layer and computes both byte
bounds. These are recovery checks, with no timing or cryptographic claims.
