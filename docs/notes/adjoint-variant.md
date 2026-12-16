# Remove the product commitment by walking backwards

[Runnable experiment](../../scripts/epoch27/adjoint_variant.py) · [Three-sumcheck version](cox-adjoint.md) · [Public Kronecker arithmetic](cox-architecture.md)

The earlier reduction eliminates all intermediate boundaries in three sumchecks, leaving a product opening. Here we trade **interaction for the entire commitment**. The provider proves a scalar assertion about each successive state until the verifier can check the original public input. No product, activation or weight opening oracle appears in the verifier. It does need the public model factors. The argument is interactive and reveals linear combinations of intermediate values. A recorded dialogue alone cannot convince an independent third party.

This is a specialization of [GKR-style circuit checking](https://arxiv.org/abs/1304.3812) to the same field-valued residual architecture as the earlier experiment. The [Catgrad cut](../../scripts/epoch27/catgrad_cut.py) pushes a linear form through the public circuit to reach one authenticated inner product on all writes. Here we push a linear form across **one** gate layer and make it the next assertion. This keeps the width of the current assertion constant while the number of messages grows with depth.

## The two ways to carry a residual

The network on jobs j has U = W₀H, V = W₁H and H′ = H + D(U ⊙ V). All subsequent formulas refer to one layer. E(r,j) denotes the multilinear extension of equality, also written Eᵣ(j). Pin X, Y and the factors of all public maps before challenges. A verifier starts with random points r and q on jobs and hidden coordinates, sets g = E_q and evaluates the supplied answer Y at (r,q).

At each layer backwards the verifier has a claim C on the job-weighted output with hidden coefficient vector g. Define d = Dᵀg and R(j) = ⟨g,H(j)⟩. Route the residual through gate coordinate zero. Its indicator E₀ has a cheap extension, so the skip does not require an extra sumcheck.

    C = Σ_{j,f} Eᵣ(j) [ d(f) U(j,f) V(j,f) + E₀(f) R(j) ].

Sum over Boolean job and gate indices using a cubic sumcheck. At its random endpoint (a,z), request scalars u, v, c for U(a,z), V(a,z), R(a), and check the polynomial evaluation. Fresh random m and k combine the three obligations into one.

    Cnext = (1−m)u + m v + k c
    gnext = (1−m) W₀ᵀ E_z + m W₁ᵀ E_z + k g.

The claimed identity is Cnext = ⟨gnext,H(a)⟩. All three claims use the **same job point**. No branching of pending claims is needed.

* **Direct.** Set r to a, set g to gnext, and continue. The verifier independently carries this vector of hidden coefficients. Each layer computes Dᵀg by a general transposed Kronecker operator. W₀ᵀ E_z and W₁ᵀ E_z use the separable challenge to contract each small factor first.
* **Point.** Run one more quadratic sumcheck over hidden coordinates on the claimed inner product. At endpoint q′, evaluate the coefficient as W(m,z,q′) + k E(q,q′), taking W to include the branch index. Receive one scalar for H(a,q′), check the endpoint product and recurse with r = a and g = E_q′. The verifier never needs a general Dᵀg projection. Its gate check uses D(q,z) and its hidden check uses the W evaluation, both computed directly from the public factors.

Finish by computing the remaining scalar on X. The only accumulated data the proof needs from the forward run are the hidden states, plus optional cached U,V to avoid their recomputation. There is no witness commitment setup. The cost is dependence on prior challenges during the backward pass.

## Exact claim and error

With b job bits, h hidden bits, f gate bits, L layers and p field elements, a fixed wrong output passes the initial multilinear test with probability at most (b+h)/p. A false scalar that survives a cubic sumcheck either incurred a degree-three collision or has at least one false endpoint claim. A nonzero vector of errors in u,v,c gives a nonzero affine polynomial in fresh m,k, with cancellation probability at most 1/p. If using the point variant, a false combined claim survives the second sumcheck only through a degree-two collision or a false next scalar. The input evaluation is exact. This argument uses the unique true H for the registered X at each layer. No other alleged prover tensors need to be fixed.

    Direct error ≤ [ b + h + L(3(b+f)+1) ] / p.
    Point error  ≤ [ b + h + L(3(b+f)+1+2h) ] / p.

This is interactive soundness for fresh uniform verifier challenges. Test code uses OS randomness and retains a local copy of the coins to replay the transcript for timing. The error for eight jobs at p = 2³¹−1 is weak, about 1.65 × 10⁻⁶ direct or 2.42 × 10⁻⁶ point. Stronger fields or repetitions cost additional work. No Fiat–Shamir or zero knowledge claim is assumed.

The output must be fixed before challenges. Once the first coins were visible, a two-coordinate edit preserving that scalar passed with the entire original transcript. Replaying a valid transcript against a different input failed only at the final input check. In a small four-job test with 64 layers, both methods rejected all 64 changes to a preactivation followed by an honestly recomputed suffix and a fresh argument for that changed answer. Both also rejected changes to the public output, each factor bank, a prover message and the initial challenge.

## Execution and crossover

The 64-layer full-shape experiment uses the same synthetic rank-two factors and inputs as the earlier adjoint control. Hidden and gate widths are 5,120 and 17,408, padded to 8,192 and 32,768 for sumchecks. This field-valued model excludes the stock weights, attention, recurrence, normalization, sampler and quantization. It has no demonstrated language-model quality.

To avoid flattering the overhead ratio, we included a faster clear control. For products with signed factors of magnitude at most seven, even the largest absolute prefix sum in the two-stage contraction is bounded by 2 × 17,408 × 49 × (p−1) < 2⁵³. The ordinary FP64 BLAS multiply-accumulate path therefore produces exact integers on these inputs. Cast back to int64 before reduction modulo p. The gate multiplication stays in int64. We compared every hidden word, preactivation and output with the signed int64 kernel. The denominator is a separate warmed clear pass retaining no trace. The numerator includes a forward pass retaining the data used by the proof, then both participants through the final input check.

| Jobs | Variant | Clear | Forward with capture | Argument including verifier | Verifier replay | Total / clear |
|---:|---|---:|---:|---:|---:|---:|
| 1 | Direct | 114 ms | 129 ms | 525 ms | 156 ms | 5.72× |
| 1 | Point | 114 ms | 129 ms | 660 ms | 114 ms | 6.90× |
| 8 | Direct | 876 ms | 998 ms | 1,438 ms | 159 ms | 2.78× |
| 8 | Point | 876 ms | 998 ms | 1,596 ms | 116 ms | 2.96× |
| 8 | Point recomputing U,V | 884 ms | 890 ms | 2,191 ms | 116 ms | 3.48× |
| 8 | Direct recomputing U,V | 885 ms | 890 ms | 2,038 ms | 159 ms | 3.31× |

Individual runs on one hbox CPU core, Python and NumPy, local interactive calls. A repeat of the eight-job tests gave 2.85× direct and 3.04× point with capture, and 3.49× point with recomputation. Eight-job retention fell from 288 to 32 MiB with recomputation. The verifier replay column measures the local verifier on recorded messages and coins. Timings exclude model generation, cross-checks, network and negative controls. Using slower NumPy int64 matrix multiplication for both arms gave 1.46× direct and 1.44× point on eight jobs. Its clear forward alone took 3.932 s. Optimizing the clear denominator changes the conclusion.

| Eight jobs | Prover field elements | Prover messages | Auxiliary authentication |
|---|---:|---:|---|
| Three sumchecks across all layers | 196 | 64 rounds plus four endpoint values | One ideal T opening, 64 MiB padded witness at four bytes each |
| Direct | 3,648 | 1,216 | None |
| Point | 5,376 | 2,112 | None |

Counts exclude verifier coins and public inputs. Direct and point send 14,592 and 21,504 bytes respectively at four bytes per element. WAN latency would dominate these sequential messages. A practical point between these extremes might cut the computation into groups of layers, committing only to group boundaries.

Run the controls and both public arguments with the same environment as the [first experiment](cox-adjoint.md).

```sh
python3 -B scripts/epoch27/adjoint_variant.py --blas
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 SWARM_MEM_MAX=3G
swarm-build taskset -c 17 python3 -B scripts/epoch27/adjoint_variant.py --full 8 --blas
swarm-build taskset -c 17 python3 -B scripts/epoch27/adjoint_variant.py --full 8 --blas --recompute
```
