# A bivariate lift of one binary matrix scalar

The [Rust example](../../dsig-v2/crates/dsig-binfield/examples/bivariate_lift.rs)
checks a single synthetic scalar σ = λᵀ F w. F has 16 × 576 words, each in
GF(2⁶⁴). Both weight vectors use BinExt. This experiment needs **47,560
auxiliary bits** at uniform width, or 5,945 bytes if tightly packed. This
counts private witness material only. It excludes σ, commitments, openings,
range proofs and any hiding machinery.

The [scalar-only layout](no-y-masks.md) needs two distinct functionals.
P applies equality weights to individual bits on the original cube. Even
within a word those weights generally differ from powers of X times a
single scalar. V folds selected five-word bank slots as extension elements.
A rectangular array of 9,216 words has room for the 9,130 active words,
but reshaping alone does not give either weight factorization. A bridge
must reproduce both functionals on the same bound bits, including the
active-position map and bank basis, before batching.

## Exact arithmetic

Lift bits to 0 or 1 in the integers, retaining their monomials. Form
Z = Σᵢ λᵢ (Σⱼ Fᵢⱼ wⱼ) with no reductions. The bidegree is at most
(189, 8). Use positive integer lifts A = X⁶⁴ + X⁴ + X³ + X + 1
and B = Y⁵ + Y² + 1. Long-divide modulo two by A first, then by B
on the 64 low columns. At each pivot subtract the parity bit times
the shifted integer modulus. Preserve even residuals, including those
at high powers. Subtract the final low 64 × 5 parities σ. This leaves
an even coefficient array, giving the integer identity

    Z = σ + A Qx + B Qy + 2 C.

Qx has 126 × 9 bits, Qy has 64 × 4 bits. At each position the
subtractions total at most eight. A Qx contributes at most five.
B Qy contributes at most three, and at low Y powers it contributes
at most two alongside σ. Thus C ≥ −4 coefficientwise.

The number of ordered triples of exponents in [0,63] summing to k
peaks at k = 94 and 95 by symmetry and unimodality of the convolution
of three intervals. At 94 the count is choose(96,2) − 3 choose(32,2)
= 3,072. At most five Y pairs contribute. Consequently Z ≤
3,072 × 5 × 16 × 576 = 141,557,760 per coefficient. All-one inputs
reach that bound with zero quotient bits since the number of summands
is even. Encode each of 190 × 9 carries as C + 4 in 27 bits. The
bias is subtracted at **every** coefficient during evaluation.

## What a point check buys

The checker reads all bits and tests all auxiliary ranges. It evaluates
the factors at x,y in dsig-field's Fp, contracts the resulting matrix
and compares to the right hand side. Even with arbitrary permitted
carries, each difference coefficient has magnitude below
141,557,760 + 2²⁸ + 16, well below the prime. Hence polynomial equality
implies integer equality and the claimed binary result by reduction.
For inputs and witness fixed before two independent uniform coordinates,
a false polynomial passes with probability at most 197/p by total degree.
One base-field evaluation gives only about 53 bits under that assumption.
The deterministic test coins provide no binding. The data-dependent
convolution and direct reads are suitable for this experiment only.

## Reproduction

    cargo test --release -p dsig-binfield --example bivariate_lift
    cargo run --release -p dsig-binfield --example bivariate_lift

On an Apple M2 Max, 100 iterations on one seeded fixture averaged
7.71 µs for native binary evaluation, 35.77 ms to construct σ and
the witness, and 1.77 ms to check one prime point. These measure
arithmetic with the complete inputs available. The tests compare to
native BinExt on zero, all-one, high-bit and seeded inputs and exercise
changes to σ, F, both quotient arrays and carries. Invalid ranges
are also tested where evaluation alone misses the changed monomial.
