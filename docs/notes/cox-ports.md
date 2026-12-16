# Compiling the unresolved nonlinear gates

A **single linear read** can supply all input-dependent data for an exact local solve through 64 successive nonlinear layers. The price is that the client must know how earlier gate outputs affect later gates. We can measure the minimum memory for *that dependency* exactly, and sometimes compute it without ever writing out the triangular table.

[Run the control](../../scripts/epoch27/ports.py) with `python3 -B scripts/epoch27/ports.py` and NumPy. It uses synthetic networks over the prime field of order 65,521. The large example shares Bonsai's 5,120 width and 64-layer count. It makes no claim to match the checkpoint's operations or quality.

## What to compile

Let the initial state be x, and at layer i let

    gᵢ = Cᵢ hᵢ                 p reads
    uᵢ = fᵢ(gᵢ)               q writes
    hᵢ₊₁ = Aᵢ hᵢ + Bᵢ uᵢ
    y = D h_L                 v outputs

The matrices are fixed and linear over the chosen field. Every activation-dependent scale, rounded conversion, recurrent update or other nonlinear operation must be included in a gate or implemented in the local client. A constant input coordinate can handle affine terms.

Treat each u as an independent symbol. The response has the exact form

    [g₀, …, g_{L−1}, y] = Q x + T [u₀, …, u_{L−1}]

with stacked column vectors. Q is the forward sweep with the writes disabled. The block Tᵢⱼ equals Cᵢ Aᵢ₋₁ ⋯ Aⱼ₊₁ Bⱼ for j<i, and vanishes for j≥i. The same formula with D at i=L gives the terminal block. Q and T are reusable across inputs.

A remote evaluator can compute Qx in one interaction before any gate is resolved. A client then walks the strict triangular system in order, correcting each supplied base read with the already resolved contributions before applying fᵢ. Induction gives exactly the original execution. The client still pays the nonlinear depth. [Dark Picard](../../hfhss/notes/dark-picard.md) instead tries parallel fixed-point sweeps through the original layers. Here there is no convergence criterion.

## How much of the past must survive?

At cut i define Hᵢ as the submatrix of T with block rows i through L and block columns before i. Let rᵢ be its rank. For arbitrary past symbols and identical future writes, two histories are interchangeable exactly when Hᵢ maps them to the same vector. This gives |F|^rᵢ distinct future responses, requiring at least rᵢ field elements of state in an exact one-pass representation. The bound assumes no access to discarded history, and excludes base features, working scratch, and fixed program storage. It applies to arbitrary unresolved writes. Reachability restrictions after fixing all the fᵢ can reduce it.

This is the [time-varying Hankel realization criterion, Theorem 2](https://sps.ewi.tudelft.nl/pubs/inverse95.pdf#page=6). See also [Pernet and Storjohann on exact quasiseparable generators](https://arxiv.org/abs/1701.00396) and [Dao and Gu on structured state space duality](https://arxiv.org/abs/2405.21060). Here the ordering runs across **depth** and the unknown gate writes are the inputs to the linear system.

The script realizes that bound over a finite field.

1. Work backwards. At the end use O_L = D. At each earlier cut take Oᵢ to be independent rows of the stack of Cᵢ and Oᵢ₊₁ Aᵢ. Its kernel consists of the states invisible to every future read when writes are fixed.
2. Work forwards. Let Eᵢ have rᵢ representative state columns, starting empty. At the gate read the contribution Cᵢ Eᵢ sᵢ from the compressed history sᵢ.
3. For the next state set K = [Aᵢ Eᵢ, Bᵢ]. Scan columns of Oᵢ₊₁ K in order, retaining the earliest independent ones J. Express all dropped columns I in this basis by a matrix R. Set Eᵢ₊₁ = K[:,J]. Given z = [sᵢ,uᵢ], use sᵢ₊₁ = z[J] + R z[I]. Any discrepancy in the represented hidden state lies in ker Oᵢ₊₁ and cannot change a subsequent gate or the answer.
4. Read the final contribution D E_L s_L. The online client stores only the read matrices, index maps, R matrices and terminal readout.

Discarding p observation rows can make at most p old columns dependent. At most q new columns can be dropped. The surviving coordinates copy, so the transition needs rᵢ₊₁ (rᵢ+q−rᵢ₊₁) coefficients, bounded by rᵢ₊₁ (p+q). The read needs p rᵢ, and the head v r_L. There is no need to multiply a dense r-by-r transition at every step. Index maps also take space. The simple offline elimination here optimizes for transparent checking, with no claim that it is the fastest way to compile a large dense original model.

Shift displacement measures something different. For the one-step downshift Z the code computes rank(T−ZTZᵀ). A 64-step weighted delay has cut rank one and displacement rank 63. A fixed 32-step delay has cut rank 32 and displacement rank one. A short convolution description alone need not yield a small causal state.

## What happened in the control

Every small network was checked on every unit write across 64 layers and independently on 16 complete nonlinear executions. All cut ranks were recomputed from explicit impulse responses. The last two columns count stored field coefficients for the write-response map, excluding indexing and the separate Q.

| Case | Peak cut rank | Terminal rank | Program | Dense strict triangle plus head |
|---|---:|---:|---:|---:|
| Dense 24-state, three reads and writes | 24 | 5 | 8,226 | 19,104 |
| Six-dimensional writes in mixed coordinates | 6 | 5 | 2,268 | 19,104 |
| State reset every eight layers | 14 | 5 | 2,703 | 19,104 |
| All writes invisible | 0 | 0 | 0 | 19,104 |
| Product of 65 inputs | 1 | 1 | 190 | 4,096 |

The dense example saturates min(d, i q, (L−i) p + v) at every cut. The six-dimensional control conjugates its state by a dense invertible matrix to hide the coordinate sparsity. Narrow gates alone do not keep the rank small. Conversely, a rank-one state can carry the degree-65 multilinear monomial of 65 distinct variables through 64 gates. Replacing any one input by zero changes the all-ones answer, and deleting a single internal dependency breaks it. This establishes high interaction degree, not a quality or circuit depth lower bound.

The wide example deliberately trains no model. It preserves the input x as a skip connection and keeps a separate nonlinear state z of width 16. Each gate reads Dᵢ x + Cᵢ z, squares 64 coordinates and writes back through Bᵢ. The head reads R x + S z. The remote matrix Q stacks all Dᵢ and R. Every one of the 9,216 gate and head values agreed with direct serial execution. The online dependency program had **211,712 coefficients** (about 414 KiB at two bytes each), compared with **29,229,056 coefficients** (55.75 MiB) in the dense response table. A hand-written implementation could also use the original 16-state recurrence directly. The compiler can discover equivalent reductions when the coordinates are mixed or some state is unobservable.

### Privacy and checking

The wide control sends x+a for a fresh uniform pad a and removes an independently prepared Qa from the reply. A private uniform probe b and precomputed Qᵀb check the entire masked result with one inner product on each side. For any fixed wrong reply independent of b, the failure probability per probe is 1/65,521. Nine independent probes would exceed 128 bits for this one fixed forgery. The script tests one deterministic probe and catches three single-coordinate edits. Revealing b allows a cancelling pair to pass. Revealing only Qᵀb also suffices. For any δ in its kernel the provider can add Qδ. This changed all 9,216 values in the fixture and still passed. The script also tests pad reuse. Its public seeded randomness is for reproducibility only.

At two bytes per field element the request plus response is **28,672 bytes**. The client still needs fresh pad material, a trusted Q-dependent setup, the known local program and the local gates. Storing (a,Qa) costs another 28,672 bytes per use and (b,Qᵀb) 28,672 bytes per probe, excluding indices and metadata. Preparing Qa locally costs a full application of Q. Reusing a pad discloses input differences. This is a single-server linear outsourcing control with local nonlinearities. It provides no public proof, closed-weight privacy or whole-network FHE. The client's knowledge of x and Q also means it could spend computation to avoid any communication.

### A capacity constraint and a useful experiment

If a wide dense trunk really factors through these fixed-width ports, Q has only (Lp+v) d input-dependent linear coefficients. For the example that is **47,185,920**, regardless of how many original hidden matrices were composed. Together with the small program and fixed gate functions, these coefficients specify the entire computation. This limits what remote capacity can survive compilation. A large independent query-addressed memory or a substantially wider input could restore remote capacity, at a new cost in access, verification and privacy.

A training comparison should therefore hold the compiled representation budget fixed. Compare a learned narrow feedback subspace plus a large one-shot feature read, the same client with the remote features disabled, and a local model matched for **compiled** capacity. Measure quality and realized cut ranks as the feedback width increases. In stock Bonsai, wide activation-dependent nonlinearities, attention, recurrent state updates and rounding are all potential new ports. Applying these equations to that checkpoint without pricing each such port would overstate the result.
