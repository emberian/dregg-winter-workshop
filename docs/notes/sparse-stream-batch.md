# Missing work can be a polynomial zero

A token can have one switching key shared across several distinct layers. Layers share their adjoint maps across tokens. The [complete rectangular contraction](../foundations/proof-design-map.md#one-real-encrypted-projection) costs one terminal dot per trial. Which part of that saving survives a missing layer?

## Choose the weights, preserve the support

Assume a fixed set of authorized jobs J, indexed by token t and layer l. Treat two different key uploads as different rows, even for one token. Split incompatible parameter sets. Let K_t be the upload and v_l = H_lᵀ r_l the adjoint of the layer's fresh output probe. Write d_tl = y_tl − W_lᵀ B_tl. The worker claims d_tl = H_l K_t. All answers, input bindings and the incidence of work must be fixed before sampling.

Pick **any** field matrix C with C_tl nonzero exactly on J. It need not be the 0/1 indicator. Draw independent uniform token scalars a_t and independent uniform layer probe coordinates r_lj. With C = UVᵀ of rank R the check is

    Σ_(t,l)∈J a_t C_tl ⟨r_l, d_tl⟩
        = Σ_{i=1}^R ⟨Σ_t a_t U_ti K_t, Σ_l V_li v_l⟩.

Fix a nonzero error at job (t,l) in coordinate j. In the projected error its variable pair a_t r_lj has a nonzero coefficient. Conditioning on the other row challenges, the coefficient of r_lj vanishes for just one a_t. Otherwise exactly one value of r_lj gives zero after the remaining probes are fixed. The miss probability is at most 2/q − 1/q² per trial. This assumes uniform independent field draws and fixed answers. A three-trial arithmetic bound over the stream field is below 2⁻¹⁷⁰. It excludes transcript reductions, commitment error and the client's separate decryption check.

For fixed nonzero weights on the jobs, no sum of fewer separated token-by-layer outer products gives that matrix. So **the minimum rank among matrices with the right zero pattern** is the exact optimum in this family, for arbitrary key and adjoint vectors and no free advice. A linear combination of gigabytes of vectors can itself be expensive. This dimension counts terminal dot products, not total arithmetic.

[Lean](../../hfhss/lean/Hfhss/SparseStreamBatch.lean) proves the algebraic contraction and the one-hole construction including its exact support. The two-stage probability argument above is still on paper.

## One implementation

Give distinct layers distinct labels z_l. For each token form

    p_t(X) = ∏_{l missing from row t} (X − z_l).
    C_tl = p_t(z_l).

If a token misses at most h layers, put its h+1 coefficients in U and the powers of the layer labels in V. The cost is at most h+1 terminal dots. The transposed construction may give a smaller bound. For an n × n rectangle missing its diagonal, C_tl = z_l − z_t has rank two for n ≥ 2. The raw indicator has rank n for 2 ≤ n ≤ q. No rank-one matrix can have precisely this support. In contrast, any triangular support with its diagonal present forces rank n by its determinant.

[Executable synthetic controls](../../dreggference/scripts/sparse_stream_batch.py) use q = 288230373735792641 and D = 32,768 coordinates. They evaluate the direct sum and the factored check separately. Scalar output layers are sufficient for this identity. No encryption, openings, model proof or payment is exercised.

| 8 tokens × 8 layers | Jobs | Terminal dots | Aggregation terms per key coordinate¹ |
|---|---:|---:|---:|
| Complete | 64 | 1 | 16 |
| Missing diagonal | 56 | 2 | 32 |
| Missing two cyclic diagonals | 48 | 3 | 48 |

¹ Dense upper bound R(T+L) for forming the two sets of vectors. Each terminal dot then takes D products. Combining public coefficient factors, processing responses, forming adjoints and binding the combinations cost extra. If all operands are already available, the third row can cost more than directly doing 48 dots. A verifier must actually benefit from checking a few *authenticated* linear combinations. Simply sending all the keys again defeats the purpose.

Exhaustive enumeration over F₅ on a 2 × 2 grid missing one job gave at most 225 misses among 625 challenges across all 124 nonzero scalar error patterns, attaining the bound.

## Online state for one late result

Use a fixed window of layers with distinct labels. For an active token t with at most h holes, write p_t(X) = Σ_i u_ti Xⁱ. Start inactive rows at the zero polynomial. A missing new layer multiplies p_t by X − z_l. A late arrival removes that factor by exact division. Appending a layer whose answer is already present leaves p_t unchanged. A fixed horizon avoids repeatedly changing every pending row. A dynamic horizon must represent all holes, even temporary ones.

Let s_tl = ⟨r_l,d_tl⟩. Maintain these quantities for i from 0 through h.

    M_ti = Σ_{l received by t} a_t z_lⁱ s_tl
    A_i  = Σ_t a_t u_ti K_t
    V_i  = Σ_{l in window} z_lⁱ v_l

Add a layer to V once. At an arrival, add its one projected answer to each moment M_ti with the indicated weight. Update A_i by a_t (u_new,ti − u_old,ti) K_t. Check

    Σ_t,i u_ti M_ti = Σ_i ⟨A_i, V_i⟩.

If all tokens are complete only i = 0 remains active. With one hole z, the old answers contribute M_t1 − z M_t0. When the hole fills they contribute M_t0 including the new answer. This is why a single running total is insufficient. The endpoint does not need the old ciphertexts for this equation.

[OnlineWindow](../../hfhss/crates/dark-pouw/examples/encrypted_projection_settlement.rs) tests h = 1 on two encrypted Standard128 rows, using layers 11 and 12 with labels 0 and 1. Arrivals are (row 0, layer 11), (1,11), (1,12), (0,12). Each prefix matched. Duplicates left state unchanged, a unit change to the latest projected residual changed the check, and the four checks used 2, 2, 2 and 1 terminal dots respectively. These are the computations executed, not minimum ranks for each prefix. A separate trial derived fresh probes after fixing the full transcript and verified the complete rectangle.

At D = 32,768, four u64 vectors take 1 MiB per trial plus two scalar moments per active token, membership and access to the original K_t on each update. A direct key update can take as much work as a dot. This demonstrates a streaming identity. Benchmark against checking each arrival directly before claiming throughput savings.

* The accumulator uses ciphertexts and public maps. The schedule, labels and polynomial coefficients are visible. A confidential schedule needs padded work or private control flow. The four jobs are projections on independent inputs, with no claim about a downstream activation.
* The example uses deterministic benchmark probes. They are unsuitable for a worker-facing proof. For private online checks use a separately justified secret-probe policy. For a public checkpoint, bind all jobs and responses before sampling. To reuse online work publicly, prove the accumulator updates, retain commitment openings or design a delayed challenge scheme. The current online sums cannot simply be relabeled with fresh coins.
* Keep decryption checks per response. The client still evaluates nonlinear steps, sampling and the next token. Receipt state, model state and the state needed to recover an answer have different lifetimes.

Run from the repository root without exporting fixtures.

```sh
python3 -B dreggference/scripts/sparse_stream_batch.py
DSIG_THREADS=2 cargo run --locked --offline --profile test -j2 -p dark-pouw --example encrypted_projection_settlement -- --batch
(cd hfhss/lean && lake env lean -j2 -DwarningAsError=true Hfhss/SparseStreamBatch.lean)
```

## What is worth optimizing next?

* Models with few **present** experts per token need a different partition. Compare cohorts by expert, dyadic intervals, coloring the complement and an online accumulator. Count proof latency, padded traffic and key retirement.
* Public scheduling can expose expert choice or sequence length. For confidential routing, include the cost of hiding or padding the incidence pattern itself. Otherwise treat it explicitly as public.
* A client may need a verified answer before deciding on the next request. Retain the local pre-decryption gate, then amortize a later public receipt. Make coverage of required jobs part of the public statement. The weighted identity cannot tell a reader which jobs should have been present.
