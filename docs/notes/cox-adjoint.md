# A single residual linkage for a whole stack

[Executable experiment](../../scripts/epoch27/adjoint_chain.py) · [Structured weight arithmetic](cox-architecture.md)

One triangular sum eliminates every hidden residual boundary from the committed witness. The proof reduces an arbitrary number of layers to three cubic sumchecks and three evaluations. Public Kronecker factors let the verifier evaluate both weight queries directly. This leaves **one opening of one committed product tensor**. Our experiment implements all the sumchecks and treats authentication of that opening as an ideal oracle. It has no cryptographic commitment implementation, hiding guarantee or noninteractive transform.

## Precisely which computation?

Work over a field of size p, using column vectors. Index independent inputs by j, layers by i, gates by f and hidden channels by h. These Boolean indices have b, l, g and d bits. Pad unused coordinates by zeros. Stack two input maps in W, with branch index 0 or 1. The recurrence is

    H[j,0] = X[j]
    U[j,i] = W[i,0] H[j,i]
    V[j,i] = W[i,1] H[j,i]
    T[j,i] = U[j,i] ⊙ V[j,i]
    H[j,i+1] = H[j,i] + D[i] T[j,i]
    Y[j] = H[j,L].

This is a finite-field residual architecture with a bilinear gate. We have no claim about its learning quality. The full-width control uses the 64 FFN layers and dimensions of Bonsai 2.5 27B. It changes the weights and gate, omits attention, recurrent layers, normalization, rounding, vocabulary and sampler, and uses independent inputs. No stock transformer output follows from this experiment.

Pin X, Y and model tables W,D. Require a binding multilinear evaluation oracle for T before any challenges. Write a table evaluated at field points for its multilinear extension. Let E(a,i) be the multilinear extension of equality and B(i,q) that of strict unsigned comparison i < q. On each pair of bits x,y, equality contributes (1−x)(1−y)+xy. For comparison accumulate the weight of the first unequal bit being (0,1), multiplying by equality on preceding more significant bits. Both extensions take work linear in index length.

For **any** purported product tensor, the hidden states it implies are already determined.

    H[j,i,h] = X[j,h] + Σ_{k,f} B(k,i) D[k,h,f] T[j,k,f].

Thus each output residual contributes to all future layers with a known influence. The transpose of the prefix sum is a suffix sum. Its evaluation at a random hidden coordinate is B(k,q), computable without building a layer-by-layer dependency matrix. This simple fixed adjoint is why the construction works.

## The reduction

Each sum below ranges over Boolean vertices. Operands inside a sumcheck extend separately. Extending a pointwise product after multiplying would give a different polynomial. The verifier chooses fresh uniform random field elements after each corresponding prover message. A cubic round sends evaluations at 0, 2 and 3. The verifier reconstructs the value at 1 from the running claim and interpolates at a new challenge. Characteristic must exceed three.

1. **Check all gates.** For a random point ρ, sumcheck zero against

       Σ_{j,i,f} E(ρ,(j,i,f)) (U[j,i,f] V[j,i,f] − T[j,i,f]).

   At terminal point (rⱼ,rᵢ,r𝒻), receive claims u, v, t for U, V and T there. Check the final cubic evaluation. Defer even the opening of t.

2. **Check both gate inputs.** After receiving u,v,t choose a random scalar m. Sumcheck (1−m)u + mv against

       Σ_{i,h} E(rᵢ,i) W(i,m,r𝒻,h) H(rⱼ,i,h).

   At terminal point (qᵢ,qₕ), receive c for H(rⱼ,qᵢ,qₕ). Evaluate W(qᵢ,m,r𝒻,qₕ) from the registered model, and check the terminal product. Neither gate input has its own commitment.

3. **Enforce the residual link, output and product opening together.** Put x = X(rⱼ,qₕ) and y = Y(rⱼ,qₕ). The same rⱼ and qₕ are fresh uniform coordinates for testing a fixed output. Draw fresh δ and ε. Sumcheck (c−x) + δ(y−x) + εt against

       Σ_{i,f} [(B(i,qᵢ)+δ) D(i,qₕ,f) + ε E((rᵢ,r𝒻),(i,f))] T(rⱼ,i,f).

   At terminal point (zᵢ,z𝒻), the two remaining queries are D(zᵢ,qₕ,z𝒻) and T(rⱼ,zᵢ,z𝒻). A single T opening discharges both the product claim and the entire weighted history. All three reductions have individual degree at most three, regardless of depth.

The product-only witness has precedent in the [Spartan++ description in Twist and Shout, §9.3.2](https://eprint.iacr.org/2025/105.pdf#page=80). This experiment specializes the wiring to a skip-connected bilinear model and exploits the shared coordinates of the final sum. It makes no priority claim.

## Soundness in the oracle model

Fix a bound T. Define canonical H, U, V and predicted output by the prefix formula. An incorrect trace has a nonzero Boolean gate discrepancy or output discrepancy, since the recurrence is acyclic. Their multilinear extensions at the two test points vanish with probability at most (b+l+g)/p and (b+d)/p respectively. Those output coordinates come from verifier coins, even when the prover chooses messages adaptively. Refusing to complete is a failure.

Each sumcheck on a false scalar claim must either end in a false terminal claim or suffer a degree-three collision at some round. A false u or v survives the random branch mixture with probability at most 1/p. Any false c, y or t surviving to the last reduction has probability at most 1/p of canceling against the other two, since δ and ε are sampled after those values are fixed. The true terminal values are then fixed by the oracles. A union bound with R = (b+l+g) + (l+d) + (l+g) gives

    Pr[accept wrong] ≤ ((b+l+g) + (b+d) + 2 + 3R) / p.

The intermediate U,V,H tables are defined algebraically by the fixed T and model. A prover need not fix separate versions. For example, a wrong u at the endpoint of the first sumcheck is a **scalar claim at an already chosen point**. It enters the fresh branch mixture, then the second sumcheck. The same reasoning applies to the hidden scalar entering the last sumcheck. There is no additional independent random-polynomial test on alleged U,V,H tables. This argument would fail if T or the public output could change after the first coins.

For eight jobs at padded full widths this is 234/(2³¹−1), weak for adversarial deployment. The demonstration uses deterministic test coins. Stronger fields or independent repetitions and actual binding, randomness and query-budget analysis would all have costs. Reusing the verifier coins let a two-coordinate edit of Y pass by preserving its single public evaluation. Fresh coins rejected that edit.

## What breaks if we make it cheaper?

The deliberately weakened control drops c−x and B(i,qᵢ) together. It still tests the products, both learned input maps and the complete final output correction. A provider perturbs one gate's input state, computes the gate honestly on that state, then applies its result to the original residual. Every local product and the final sum agree. **All 64 altered chains passed the weakened control and failed the linked one**, one perturbation per layer on a four-job, 16-gate, eight-channel model. A changed W or D, a changed output, an altered T and an inconsistent T opening also failed the complete check.

## Cost and measured controls

The dense reductions make one contraction over W after the first sumcheck and one over D after the second. This costs one extra pass over 17,112,760,320 unpadded weight entries at the full FFN dimensions, amortized across jobs. Opening the dense model would incur further costs. In the rank-two [Kronecker construction](../../scripts/epoch27/proof_arch.py), the challenge vector factors along both output axes. Contract each small factor first and form the outer product on the input axes. This works for both the prover's projections and the verifier's point evaluations. No expanded model is constructed. The public model has 7,323,648 signed factor entries and each position needs 695,205,888 integer factor MACs plus gates, modular reductions and residual additions.

The tiny rank-two control expanded the entire 64-layer model and compared every hidden vector, every product and every sumcheck message with the factored implementation. All matched. For the larger runs the hidden axes are 80 × 64 and gate axes 136 × 128, padded to 8,192 and 32,768. Each run accepted its honest statement. Replaying the same transcript after changing one W factor, a D factor, one public output, or a T entry failed all four times.

| Jobs | Rounds | Prover field elements | Clear forward | Additional prover + verifier | Total / clear | Verifier alone | Peak RSS |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 61 | 187 | 0.544 s | 1.602 s | 3.95× | 0.172 s | 343,528 KiB |
| 8 | 64 | 196 | 4.641 s | 11.979 s | 3.58× | 0.726 s | 1,257,884 KiB |

First runs on one pinned hbox CPU core with Python and NumPy. Time includes in-process scalar exchanges and all oracle evaluations. The verifier-alone column repeats a recorded transcript locally and should be read separately. In the eight-job run the ideal T opening scanned the full tensor in 0.426 s. W and D evaluations took 0.110 and 0.022 s. These timings exclude model generation, commitment, authentication, transport and negative controls. Wall ratios compare only this arithmetic to its own clear forward.

Moving the T edit from the last padded entry to the first active one also gave four rejections on both repeat runs. The single-job repeat took 0.516 s forward plus 1.573 s for the argument. Eight jobs took 4.749 s plus 12.537 s, for 3.64× combined.

The 196 values would occupy 784 bytes at four bytes each before the T opening, commitment, verifier coins or protocol metadata. T itself occupies 64 MiB when padded at four bytes per field element. The reference prover retains U,V,H alongside T and works in int64. The witness reduction alone does not achieve a streaming prover. Dropping those arrays would require recomputation or a different commitment schedule. Jobs share the model and challenge schedule, so this design favors groups of independent computations.

Run with NumPy and Python 3.10 or later. The no-argument command includes the dense falsifiers and dense-versus-factored transcript comparison.

```sh
python3 -B scripts/epoch27/adjoint_chain.py
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 SWARM_MEM_MAX=3G
for jobs in 1 8; do
  swarm-build taskset -c 17 python3 -B scripts/epoch27/adjoint_chain.py --full "$jobs"
done
```
