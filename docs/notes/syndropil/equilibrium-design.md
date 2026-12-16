# One equilibrium residual with changing feedback

[Executable](../../../scripts/epoch27/syndropil/equilibrium_design.py) · [One-state gap](../equilibrium-gap.md) · [Integer fast path](../signal-machine.md) · [Attention and memory](attention-dynamics.md)

**Transport the proposed solution and its error bound, then decide the gates again.** One evaluation of an eight-dimensional operator covered 64 decisions and 1,269 changes of binary gates in a synthetic 64-layer recurrence. Holding the initial gates fixed gave 55 wrong IDs, starting with the second. This requires designing the slow input channel. It gives no shortcut for the existing [Bonsai trajectory](../trajectory.md).

## What the model promises

Register a private matrix M = μI + S with S skew and μ > 0, a thin matrix U of width d, and B = MU. Derive S from its upper triangle or check skewness. Check the matrix identity at registration, including numerical ranges. The block begins with an authenticated fast state, last token and base drive b₀. At each draw form a d-vector c from that state and token, then use the unique solution

    b = b₀ + Bc
    x ≥ 0,    Mx − b ≥ 0,    xᵀ(Mx − b) = 0.

Each layer receives one threshold bit of x. It may change its weights or routing as a function of that bit. The fast path computes the next state and ID under fixed arithmetic, tie and stopping rules. All layers can contribute to the next c. Only the bits cross from x into this computation. A frozen modulator is the special case c = 0 throughout the block.

The fast solver proposes any y for b₀, with no trace obligation. The relation computes R = My − b₀ once. On every draw take p = y + Uc. Whenever p ≥ 0,

    Mp − b = R
    ⟨R,p−x⟩ = μ‖p−x‖² + ⟨Mx−b,p⟩ ≥ μ‖p−x‖²
    ‖2μx − (2μp − R)‖² ≤ ‖R‖².

This is the shifted inclusion bound. It does **not** require a fixed active set. For a gate xᵢ > θ compute z = 2μ(pᵢ−θ) − Rᵢ. Accept the sign of z only when |z| ≥ ρ for a positive integer ρ with ρ² > RᵀR in common ticks. One radius check covers all coordinates, times and adaptively chosen thresholds. For a linear readout replace Rᵢ by aᵀR, pᵢ by aᵀp and the strict squared threshold by ‖a‖²‖R‖². If p is infeasible or a margin fails, abstain or check an exact rational solution n/q with q > 0, n ≥ 0, Mn − qb ≥ 0 and nᵀ(Mn − qb) = 0. Use the registered tie rule there.

Induct on the consumed prefix. Given the true start, the computed c is authentic. Every admitted gate has its mathematical value. Replaying or proving the fast transition with those gates fixes the next state, greedy ID and feedback, establishing the next premise. The same argument crosses blocks if every continuation wire is bound. One residual removes solver iterations from the relation. All 4,096 layer transitions, gate connections and 64 head decisions still need checking.

A more flexible version transports the slack too. Register B = MU − L. Take v = v₀ + Lc, R = My − b₀ − v₀. Check p ≥ 0, v ≥ 0 and pᵀv = 0 on each draw. Then Mp − b = R + v. The same proof gains the nonnegative term vᵀx. For example, force U and y to vanish on one subset of coordinates and L and v₀ on its complement. This can fit an equilibrium with many zero coordinates without making a large slack inflate the radius. It costs another thin lift and requires the feasibility checks. This variant was not used in the measurements.

There are two distinct failure modes.

* If b also contains an unmatched term e, use R−e on that draw, with a fresh norm and margins. A stored norm alone is unsafe. In one dimension take M=1, b₀=y=1 and θ=1/2. Feed the first true bit back by setting b to 1 minus that bit. Now x=0 although the original residual was zero.
* A certified sign does not certify a continuous carry. For M=1, b=1, y=1.1, the shifted interval [1,1.1] proves x>1/2. If the next readout tests the carried value against 1.05, substituting y changes the answer. Prove the later readout too or remove the continuous wire. Greedy bits likewise give no probability law or solver trace.

## Closed-loop control

Run `python3 -B scripts/epoch27/syndropil/equilibrium_design.py`. It imports the workshop's width-eight skew example and its independent rational active-set oracle, plus the 128-amplitude Walsh recurrence. It uses 44 ticks per unit. In units, b₀ = M(5,…,12)ᵀ. The proposal perturbs the first coordinate by two ticks, giving RᵀR = 44 ticks squared. The two columns of U are alternating ±1 and Mᵀe₀/11. The latter maps to e₀ since MMᵀ = 11I.

Let k be the previous ID, s the sum of the first outputs of all 64 preceding layers, initially zero. Use c = (((s+k) mod 9)−4, A((k mod 3)−1)). For each threshold 5.5 through 12.5, test all eight coordinates in order. Gate j reverses the sign of the first mixer input of layer j when true. The old token rotation and lowest-index greedy rule remain. The sign flip preserves the fast energy exactly.

The three variants move the proposal along zero, one or both columns. Omitted directions enter the residual as unmatched terms. Cells give positions certified on the reference path and the uninterrupted prefix in parentheses. The last column counts further dense applications in a separate run that checks exact witnesses only on failed rank-two draws.

| A | Fixed proposal | One column | Both columns | Exact fallbacks |
|---:|---:|---:|---:|---:|
| 0 | 1 (0) | 64 (64) | 64 (64) | 0 |
| 1 | 1 (0) | 50 (7) | 64 (64) | 0 |
| 2 | 1 (0) | 39 (6) | 64 (64) | 0 |
| 4 | 2 (0) | 34 (2) | 64 (64) | 0 |
| 8 | 4 (0) | 40 (2) | 59 (19) | 5 |
| 16 | 7 (0) | 39 (2) | 51 (2) | 13 |
| 32 | 5 (0) | 35 (2) | 55 (6) | 9 |

All seven runs with fallback matched all oracle IDs, terminal amplitudes and feedback sums. The code also checks every one of 27 feedback slots per amplitude and rejects a one-tick alteration in each rational witness. Coverage varies nonmonotonically because the gates alter later inputs. At A=8, reporting 59 verified tokens without the fallbacks would miss the break at draw 20.

## Costs and custody

For n slow coordinates, count d dense column applications once per release, one per new base drive and one per exact fallback. Charge nd scalar multiplications per draw for the lift Uc, plus n positivity and 64 gate tests here. With no fallbacks the dense and lift terms total 64 + 64·16 = 1,088 scalar multiplications versus 64·64 = 4,096 for one fresh dense residual each draw, excluding registration and all other work. Batched column applications may share a weight read. A dense check of a rational witness also needs the scale, the dot product and range checks. The code uses unbounded integers. A field proof needs signed bounds before reduction.

A compact illustrative encoding uses 16-bit words for the two 8×2 bases (64 bytes together), b₀, y and R (48 bytes), a temporary eight-word p (16 bytes), a two-byte radius and eight bytes of live gates. Each exact fallback takes 18 bytes for eight numerators and a denominator in this fixture. Accumulators need wider types. Energy 10,723 bounds fast amplitudes by 103. Two byte buffers use 256 bytes. Across blocks carry one 128-byte buffer, a two-byte sum and one byte for the last ID, plus position, release, request and any base-drive state. The answer fits 32 packed bytes. Deterministic replay can regenerate gates from the start, proposal and fallback witnesses. Retaining every fast layer output instead takes 524,288 bytes. These are payload counts, excluding other weights, solver, commitments, proof workspaces and runtime overhead.

Here the base drive is constant and there are just 27 possible feedback slots. **An exact precomputed gate table is only 216 bytes.** It can also amortize across requests. Prefer that control for this toy. A practical test needs many distinct base drives or a larger feedback alphabet, and must compare private selection costs. When all exact solutions are interior, a verified exact base solution and U give an affine layer directly. The residual method earns its keep only if approximate proposals are cheaper, the certified margins survive and exact exceptions stay rare.

The fixture is plaintext. For receipt privacy let one provider and its machine operator see weights, prompt, proposals and states. The client sees its input and output. A zero-knowledge verifier could see the release commitment, request binding, permitted IDs and continuation commitment. Bind the initial and final states, graph, hidden model openings, proposal, ordered outputs and any fallback choices in the same relation before randomized checks. A variable fallback count can leak information. Padding to a public cap costs its maximum and requires an explicit failure rule above it. A noninteractive receipt could accompany the answer in one request and response. No proof, proof bytes, private timing or end-to-end speedup were measured here. A confidential prompt or a model hidden from the machine operator needs separate protected execution. No receipt establishes which physical solver ran.

## Where to test it next

[Astrocytic attention](https://pubmed.ncbi.nlm.nih.gov/37579149/) motivates shared modulation and [FiLM](https://arxiv.org/abs/1709.07871) gives an architectural precedent for conditional gains. The uniqueness assumption comes from [monotone equilibrium networks](https://arxiv.org/abs/2006.08591). [Chen et al.](https://arxiv.org/abs/2106.01453) study robustness and propagation through semialgebraic ReLU equilibria. Here the uncertainty comes from an untrusted solver at an authenticated input. The [Based study](https://arxiv.org/abs/2402.18668) motivates retaining a separate fast local memory and measuring recall as the shared channel shrinks.

The [WikiText-2 control](../../../scripts/epoch27/syndropil/training.py) shows why a redesign matters. Its fixed embeddings feed four copies of this skew block. Across 1,024 held-out windows of 64 contexts the median numerical rank of the changes in b was 32 of 32. The median adjacent pair changed support on 15 coordinates. Even starting from the exact anchor solution, adding M⁻¹(b−b₀) was feasible in just 580 of 64,512 comparisons, all repeats of the anchor context. Zero of 63,932 changed contexts passed this particular feasibility test. The comparison uses observed text contexts, not sampled rollouts.

Test a trained model with an explicit narrow B and a separate fast path. Compare quality, drive rank, feasible translated proposals, uninterrupted prefixes and fallback counts against unconstrained drives at equal width. A full-rank change in b or frequent crossings of the orthant boundary can erase the proposed savings before any cryptography enters.
