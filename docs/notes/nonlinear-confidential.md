# Keeping the next query polynomial private

Bonsai Algebraic3's quadratic retention has a useful choice of state.
Keep each secret key and value as a factor of the next query polynomial.
The two evaluators can reuse the same masked factors when the next secret
query arrives. Neither needs the clear coefficients or the query. This
requires separate custodians and fresh multiplication correlations. It
doesn't give a single StreamReinsPIRe worker ciphertext multiplication.

For one head, after the public write scale and the two head scalings in
[the clear mixer](../../hfhss/crates/bonsai-model/src/algebraic.rs#L1110-L1205),
the read before the output gate is

    P_t(q) = Σ_{j≤t} γ^(t−j) (qᵀ k_j)² v_j
           = ((qᵀ Kᵀ)² ⊙ decay_t) V.

The square in the matrix expression is elementwise. Appending a row to
each factor updates the polynomial. Old rows need no rewrite because the
public decay vector changes at read time. This is the Algebraic3 mixer,
a different model from original Bonsai's Gated-DeltaNet. The existing
[3PC implementation](../../hfhss/crates/bonsai-model/src/algebraic_mpc.rs#L900-L956)
already buffers 32 writes and keeps older history as masked dense
quadratic coefficients. The alternative here delays that expansion.

## Two cached products and one square

Use [cache_right_a and matmul_cached_right_a](../../hfhss/crates/dark-3pc-core/src/mpc/ringmpc.rs#L2450-L2644)
on immutable blocks of Kᵀ and V. For a secret right operand Y, the
evaluators cache F = Y − B and shares of B. The helper knows B and
must never see F. For each read of X, prepare fresh shares of A and AB,
open E = X − A to the evaluators and compute shares of

    XY = AB + E B + A F + E F.

Reusing A would reveal query differences. For the middle [square](../../hfhss/crates/dark-3pc-core/src/mpc/ringmpc.rs#L974-L1163)
use another fresh mask U and shares of U². With e = x − U, return
shares of U² + 2eU + e². Multiply those shares locally by the public
decays before reading V. Only the test oracle reconstructs the final
vector. The [ggml client hook](../../dark-pouw/dark-nonlin-client.h#L1-L15)
collects all three outputs in one process, so it cannot provide this
separation on an untrusted worker.

Run `python3 dreggference/scripts/nonlinear_retention.py` from the root.
The [deterministic simulator](../../dreggference/scripts/nonlinear_retention.py)
mirrors the value equations over the product of the two 61-bit primes.
It reuses a frozen 32-row prefix at positions 33 and 34, adds a fresh
suffix, and checks all 16 × 128 channels per position. All 4,096 outputs
equal the direct integer sum. Maximum absolute error from rounding
the public decay powers alone was 1.854 × 10⁻⁶ on synthetic Q12 inputs.
Peak magnitude took 67 bits. For inputs and decay bounded by one,
the raw numerator is bounded by T · 128² · 4096⁶, below half the CRT
modulus through T = 8192. Carrying that numerator avoids intermediate
truncation here. Returning to Q12 still needs a private 60-bit shift.
This test excludes the gate, Rust's intermediate rounding schedule,
MACs, sacrifice and transport. It establishes neither model quality nor
a security property of the Python process.

## Where the representation pays

Per 2B layer, counting logical ring elements before masks and MACs,
dense state needs 16 × 128 × 8,256 = 16,908,288. Factors need
2 × 16 × 128 × T, a 129-fold reduction at T = 32 and equal space
at T = 4,128. This compares history representations alone. The current
Rust path also allocates the dense state before the first flush.

| Frozen rows | Factor elements | Cache setup bytes | Two cached products, online bytes per read |
|---:|---:|---:|---:|
| 32 | 131,072 | 8,388,608 | 245,760 |
| 512 | 2,097,152 | 134,217,728 | 983,040 |
| 2,048 | 8,388,608 | 536,870,912 | 3,342,336 |

These are message sizes derived from Rust for one contiguous pair of
matrices per head and pair-held inputs. Setup sends one 32-byte MAC
correction and two 16-byte opening halves per cached element. Each
evaluator sends 48 bytes per left input element per product including
sacrifice, giving 96 × 16 × (128 + T) aggregate bytes. Separate blocks
repeat the query term. The counts omit the square, correlations per read,
possible share handovers, final checks and framing. Newly generated K,V
cannot be cached before they exist, even though setup is labeled offline.
At 32, 512 and 2,048 frozen rows it takes respectively 35, 137 and
161 reads of the same cache to spread setup below one counted read per
use. Run `python3 -B scripts/check-evidence-costs.py` for the integer
ratios. These are byte comparisons. The space crossover alone cannot
choose the fastest flush interval.

## The dense basis used by both MPC implementations

The [floating-point model](../../hfhss/crates/bonsai-model/src/algebraic.rs#L770-L786)
uses √2 on off-diagonal features of both q and k. Rounding √2 to Q12
twice makes the two-coordinate test q = (1,1), k = (1,−1) give
−4417/16777216 instead of zero. Both [MPC paths](../../hfhss/crates/bonsai-model/src/algebraic_mpc.rs#L207-L219)
now store kᵢkⱼ once for i ≤ j and double only the query's off-diagonal
qᵢqⱼ. The contraction yields the exact squared dot over the ring before
truncation, with no extra secret multiplication. The derivative used by
the masked read is 2 S q including the diagonal. Its FLIOP inputs, MACs
and dealer values use that same factor. Rebuild any existing dense MPC
state when switching bases. The floating-point reference stays independent
and [distillation](../../hfhss/distill-bonsai-algebraic/bonsai_algebraic/model.py#L820-L855)
already targets the squared dot directly.

3PC already divides q and k by √hd. Its key features carry 36 fractional
bits, and multiplication by v and decay gives 60. The 48-bit shift
retains 12 bits of state. Query contraction gives 48 bits and shifts by 24.
In the two-seat path, the width-128 head uses the original 55-bit shift
to include division by 128. With raw Q24 query coordinates bounded by
2²⁴, the largest unshifted query feature is 2⁶¹, below the truncation
budget of 2⁷⁶. The key coefficients shrink. The two scale changes cancel
before rounding, but subsequent state rounding can have larger effects
on the doubled cross terms. The bound is conditional and does not certify
a trained model's activation ranges or downstream accumulators.

The script checks the identity at width 128. The Rust test
`dual_retention_matches_squared_dot_before_truncation` uses widths
4 and 128, and `multi_token_chunk_rollover_and_wan_latency_projections`
compares both MPC implementations after a flush to the floating-point
model. The linear [DeferredRmsNorm lemma](../../hfhss/lean/Hfhss/DeferredRmsNorm.lean#L21-L40)
only moves a scalar through a linear map. Scaling q by r scales this
read by r², and a secret r still needs private arithmetic.
