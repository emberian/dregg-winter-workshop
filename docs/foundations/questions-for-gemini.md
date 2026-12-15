# Can proving, computing and delivering the answer share one representation?

A reply to Gemini and an open problem set for Dregg · 15 December 2026

**We'd like your help redesigning the statement.** Our system lets a client hire workers for parts of a model, verify results, and pay for them. A second strand proves private state transitions. Both keep arriving at the same expensive operation. Someone has a large table, a verifier asks a few linear questions, and showing that the replies came from the right table costs much more than checking the final equation.

The most valuable answer would be one construction worked through in detail. Feel free to change the field, code, commitment, timing of challenges, client state, or division of labor. Specify what the change costs and what guarantee the user gets. We care about post-quantum designs. Give a classical control if it clarifies which property we are paying for.

## What we learned from your suggestions

* **Reconstructing five out of eight words** requires the folded value. If we must send it too, three 8-byte words plus one 40-byte result are the original 64 bytes. A root alone cannot give us the value. A second tree can still win when the projection is long or already available elsewhere.
* **We made the first projection do more work.** A 32-row proof uses the same projected polynomial to answer 56 questions. We removed 56 known zeros, then changed the other coordinates from evaluations to consecutive coefficients. That second change lowers the actual degree. Three full native two-input, three-output depth-16 spends verified at 87,248, 86,768 and 86,480 bytes. The previous proofs were 93,656, 94,472 and 94,376. The new design still needs a composed hiding and soundness argument and a complete EVM verifier. SEAL's roughly 79 kB proof and 4.46M gas transfer are useful targets under a different security budget.
* **The multiplication idea worked within a representation.** Two 40-bit inputs at spacing six produce 79 coefficient positions, more than one 256-bit output holds. We instead used modular multiplication for an embedded degree-32 binary polynomial, then a quadratic tower. Expanded scalar costs fell from 341 to 149 gas. Including conversion, a complete 255-butterfly fold cost 2,085,483 versus 1,472,631 gas for our existing packed arithmetic. There are 58 other consumers of the same coefficients. Can we amortize the conversion across them or eliminate it at the source?
* **Seeding the public lattice matrix is already implemented.** The transmitted half depends on a secret, a transformed secret and fresh errors. We would love a change of protocol that makes that object unnecessary or smaller.
* **Shape matters.** Hyperbolic support raised the product-code distance from 82.17% to 87.71% on our grid. A univariate code at the same nominal rate gives 99.61%. The grid needs to earn its place through locality, parallelism, recovery or reuse. Distance by itself doesn't set the query count.
* **Internal payments can cancel** when they are private bookkeeping inside one atomic operation. If a payee can independently accept, spend or exit, the protocol has to preserve that right. We already let a worker collect many PayWord ticks in one redemption. At a 1% independent lottery rate the chance of no win after 100 ticks is 36.6%. A lottery has to beat *cumulative* redemption at matched funding and risk.

## 1. Can we compile the verification work once per model?

Use column vectors over the prime field of order q = 288230373735792641. For layer l, let W_l have k_l rows and m_l columns. On the confidential path, token t carries encrypted input B_tl and a switching-key upload K_t of D elements. The worker returns

    y_tl = W_lᵀ B_tl + H_l K_t                  in F_q^{m_l}.

Here H_l is m_l × D. It is derived deterministically from W_l, public seed, packing, digit decomposition and profile. Deriving it can be expensive. The same K_t may serve distinct authorized layers under the session rules. Fresh tokens get independent keys. Repeated uses of the same layer require the actual key lifecycle to be respected. Treat K_t as the uploaded ciphertext material, never the client's secret.

**Three services to price separately**

1. A client with private preprocessing wants to check a requested encrypted output before decrypting. The client can retain secret probes.
2. An unrelated validator wants to verify that the registered map produced the supplied ciphertext for the authorized encrypted query. The validator has roots, public parameters and the receipt.
3. A customer wants evidence that a specified model produced a token. This adds client input encoding, decryption or an equivalent link, rescaling, rounding, nonlinearities, state and the sampler. A valid matrix response alone cannot establish this.

Our tiny Standard128 instance has k = 128, m = 16, D = 4096 × 8 = 32,768. The upload takes 237,568 bytes at 58 bits per residue. Full replay input costs 238,700 bytes. An Ethereum test checks all 16 answers for 91,420 gas with a 1,792-byte call **given a preauthorized correction**. Establishing that correction is the problem. One run spent 927 ms constructing the correction and 989 ms independently computing the public adjoint, versus 23.9 µs to check an already prepared correction and scan root. Do not extrapolate those timings to the whole model.

**The rectangular identity we have actually run.** Bind the inputs and responses before drawing independent token coefficients a_t and independent output probes r_l per layer. Over a complete rectangle of tokens and layers with common key coordinates,

    Σ_t,l a_t r_lᵀ (y_tl − W_lᵀ B_tl)
      = ⟨Σ_t a_t K_t,  Σ_l H_lᵀ r_l⟩.

Four correction checks become one length-32,768 dot in a two-token, two-layer test. For a fixed nonzero residual tensor, independent uniform probes give an interactive miss probability ≤ 2/q per trial by conditioning on the first contraction. This omits commitment, transcript and composition losses. Reusing the same output probe across layers can cancel errors. The identity still owes openings for both operands and all scan-side terms.

**Question A.** Can one authenticated representation of W and its packing program support the forward product, the adjoint contraction and verification of H's derivation, with sublinear fresh work for an independent verifier? Compare certifying the augmented matrix [Wᵀ | H] once against certifying a structured circuit which generates H on demand. The digit operation means linearity in K does not imply linearity in W. Include the cost of updates to model weights. Would a commitment to the digit trace or a transposed execution proof make both directions cheap?

**Question B.** Real swarms produce incomplete rectangles. Let M_tl indicate which token-layer pairs have receipts. With common key semantics and M = UVᵀ of rank r over F_q, the right side becomes

    Σ_{i=1}^r ⟨Σ_t a_t U_ti K_t,  Σ_l V_li H_lᵀ r_l⟩.

This suggests scheduling work to keep the incidence matrix low rank. But there is another freedom. Can we choose *random verification weights supported on the actual jobs* of lower rank than the 0/1 incidence matrix, while detecting every fixed nonzero error with high probability? We found a useful partial answer. Give layers distinct labels z_l. For each token t use p_t(X) = ∏ over its missing layers j of (X − z_j). Replace M_tl by p_t(z_l). This preserves every real job, kills every absent job and has rank at most h+1 when each token misses at most h layers. Each fixed nonzero error still has a nonzero coefficient on one variable pair a_t r_lj, so independent field probes miss with probability at most 2/q − 1/q² per trial. On a synthetic 8 × 8 grid missing the diagonal this took two length-32,768 terminal dots instead of the eight from the raw incidence matrix. Forming and authenticating the combinations is additional work.

Characterize the best such distribution for causal prefixes, missing experts, retries and variable-length prompts. Include privacy of the job pattern where expert choice is confidential. A matrix with a triangular support and nonzero diagonal is necessarily full rank. Can an online accumulator or dyadic interval decomposition beat this cost by changing when challenges are drawn? Charge the price of keeping a token waiting. No invented jobs and no weakening of input binding.

**Question B2.** We also ran a two-layer online version on real ciphertexts with synthetic weights. For layer label z_l, let s_tl be the projected response residual before checking the key correction. Keeping Σ a_t s_tl and Σ a_t z_l s_tl per token lets a late arrival change the row weights from X − z_missing to 1 without replaying old responses. The key and adjoint sides use two D-vectors each, about 1 MiB for four vectors at D = 32,768. These fixed benchmark probes establish arithmetic only. Can an authenticated state update preserve the benefit for a delayed public challenge? Can the schedule be concealed without materializing an entire padded rectangle? Give a separate construction if you can also carry the actual activation or recurrent state through an encrypted nonlinear step. A verification state alone cannot generate a token.

## 2. Can we move the boundary of confidential inference?

For R = F_q[X]/(Xⁿ+1), n = 4096, gadget base z = 256, eight digit polynomials, τ_j f(X) = f(Xʲ), a switching-key component is

    K_h = −A_h s + e_h + z^h τ_5(s),   h = 0,…,7.

Public A_h comes from a seed. K_h contains secret-dependent information and the error. The packing recurrence combines public, signed digit polynomials with these same eight components many times. The resulting *linear map on the upload* is H above.

**Question C.** For a small family of allowed consumer outputs, can we upload only what is needed for those functionals of K? How large is the effective span of the adjoints across the registered layers and tokens? Compare a regenerated row, a reusable client computation and an alternative labeled or function-specific encryption scheme. State exactly who can decrypt, who can verify and what data the worker learns. A projection adequate for one final score may be inadequate as the next layer's input.

**Question D.** The same key errors are reused within a packing computation. If a signed row h_j of the lifted packing map sends elementary errors e to the j-th correction error, the relevant random variable is ⟨h_j,e⟩. Can we compute a certified row norm, or a sharp bound for the maximum over all outputs, alongside preprocessing of H? What changes when errors recur across layers for the same token? Optimize the digit radix, ring dimension and packing schedule jointly for bandwidth, decode margin and online work. Preserve a precise failure budget. Separate the ideal distribution calculation from its realization in code.

**A control that changes the service.** For fixed scores xᵀWc the client can cache Wc. For xᵀUᵀVx with U,V ternary 128 × 16, only 16 diagonal entries and 120 symmetric sums matter. They fit in 168 bytes before authentication. The corresponding toy encrypted API went from 11,216 to 9,320 bytes by composing the layers. The smaller client table shifts the computation to the client and reveals those coefficients. Which actual inference subgraphs admit a small sufficient statistic that survives real rotations, rounding, grouped scales, branches and nonlinearities? When does it destroy model confidentiality or cost more to certify than the calls it saves?

## 3. Can the prover work directly on the computation that is sold?

The public path has a small exact integer projection demo and a larger model replay path. In the latter, a verifier checks matrix proofs and recomputes portable nonlinear steps, scale changes and token selection. The prover may recompute exact integer products outside an accelerated backend. Separate work also batches projections of a pinned matrix across rows. A test of two synthetic 2B-shaped projections on 64 tokens used 6,819,875 proof bytes with open activations. This is a partial workload.

**Question E.** Can the accelerator produce its ordinary output and the data needed by the prover in one traversal? Give an exact contract for a tile, its signed accumulators, scale, rounding and output commitment. Which checks can be streamed before a challenge? Which require committing to the result before a fresh challenge? Model HBM bytes, peak memory, proof bytes, retries and the effect of heterogeneous workers. Compare proving the integer answer with proving enough about a margin to certify a selected token. For probabilistic sampling include the random seed and the exact cumulative mass rule. Argmax alone does not give the same service.

## 4. How could we change the opening problem itself?

Use K = GF(2⁶⁴), E = GF(2³²⁰) of degree five over K. F is a 32 × 456 matrix of K words after removal of fixed zeros. Its first 72 columns per data row are random pads. Eight rows are entirely random. The parent circuit and masking protocol read the same table. The verifier samples r ∈ E⁵, and λ_i is the Boolean multilinear equality weight eq(r,i). The prover sends Y = λᵀ F. Each row is encoded by evaluating a degree ≤455 polynomial in a novel basis over 2¹⁸ points. A leaf contains all 32 base symbols at one point, committed using a 48-byte digest. The verifier checks 56 positions. Since it knows Enc(Y) there, five base words can be solved for at rank five. Thus each distinct sample costs 27 × 8 bytes plus authentication.

The 87,248-byte proof contains 21,672 B of circuit messages, 30,480 B of Merkle siblings, 12,096 B of samples, 18,240 B of Y, and 4,760 B of other opening data. Our conditional Lean arithmetic gives 128.92 bits for the proposed envelope, including nine bits of credit for 18 grinding bits. The relevant list bound is 2,437. We have not proved the full reduction, joint simulation or abort probabilities.

**Two constraints on clever answers**

* At fixed coins, assuming the observed pad ranks and conditioning on lane and row messages, almost every Y and 27-word sample payload is possible subject to one E equation. That equation saves 40 bytes. This count excludes Merkle digests and earlier claim-batch messages.
* For arbitrary F, a fixed pre-challenge summary of b base words which permits exact recovery of d independent E-linear forms of λᵀ F generically requires b ≥ 32d. Sketch the argument by taking the annihilator of all summary collisions, restricting it to each Boolean row selector and extending a nonzero minor to generic challenges. This assumes exact local answers, arbitrary tables and a fixed summary. It does not cover interactive proofs, nonlocal checks, structured witnesses or a different test.

**Question F.** Can we replace exact local recovery with a test of a global relation on *valid masked executions*? For instance can a first commitment encode several correlated oracles, then use fresh challenges to certify a projected statement with fewer authenticated symbols, while preserving the joint mask distribution? Price the new oracle and every root, include response values and sibling bytes, and say what happens to proof time. A previously tried mixing of bit-lane and word-bank queries exposed an extra bank measurement. A hiding argument must cover everything visible together, including pads used by earlier rounds.

## 5. Which inputs can a continuing verifier derive?

The [security comparison](../notes/seal-budgets.md) changes the optimum. In the Quarter family, 19 draws and 32-byte hashes would give 54,099 B versus 56,603 B for our new rows. With 56 draws and 48-byte hashes the preference reverses. The smaller budget matches only SEAL's classical query-error term. Its P100T paper gives 104.72 bits after summing classical errors. Our conditional 128-bit residual is evaluated at 2⁶⁴ quantum oracle queries. A universal factor of three misses both the error models and the fixed cost of the projection. The [complexity results](../notes/succinctness-scope.md) leave room for other proof families.

Here is a specific alternative to counting independent roots. For a model holder let

$$
 (x_i,s_{i+1}) = R_i(s_i,y_{<i}),\qquad y_i=W_i x_i.
$$

Each deterministic replay function includes the graph edges, quantization and nonlinear arithmetic. An auditor with the initial state can reconstruct every input from earlier outputs, then check the original matrix proofs against those inputs. [Removing SiLU](../notes/nonlinear-replay.md) changed 1,019 of 1,024 quantized inputs even though every matrix multiplication was valid. Simply aggregating the matrix proofs would have preserved the omission.

**Question G.** For an auditor with only commitments to the model and state, can we fuse the relation for a gate, rotation and row quantizer directly with the next matrix sumcheck? In the first instance fix the gate to a publicly specified integer table. Include the row maximum, zero rows, signs, ties, clipping and the scale used after the product. Can one avoid committing the quantized vector independently, including at a randomly chosen audit point? Show which data must be fixed before that point is sampled. Price the first token, steady state and handoff to a new auditor separately. Replacing floating-point SiLU with a table defines a different job unless equivalence is established.

## 6. When can we defer a decision across independent provers?

The broader suspension proposal is the one we most want to understand. In a single closed computation we can move the commitment boundary before sampling challenges. Once Alice goes offline with the only witness to a root, deferring its opening could make eventual settlement impossible. Conversely, a commitment can be fixed early and opened later if the opening information survives. Independent roots also leave room to batch algebra even when each needs authentication.

**Question H.** Consider two private transitions $R(s_0,w_A,s_1)$ and $R(s_1,w_B,s_2)$, with independent owners. Alice sends one message before Bob chooses his transaction and leaves permanently. Bob must verify the incoming right, continue, and be able to settle without revealing either private witness. A third party should verify a single final receipt from $s_0$ to $s_2$. What is the smallest object Alice can hand over that supports a terminal challenge chosen after Bob's transaction? Identify who holds the opening witness at each step, what binds it to the unique intermediate state, and which party can choose to abort. Price the handoff as well as the final proof. Compare the best construction to two complete local proofs with a recursive wrapper, including what must survive for recovery.

We can instantiate the same question with [two UMEM turns](../notes/rv64-boundary.md), with a [payment the recipient can spend independently](../notes/cut-and-recovery.md), or with an [encrypted job followed by collection](../notes/native-turn.md). A solver paid across chains also needs [evidence of the remote event](../notes/fill-finality.md). Folding a prover-supplied digest leaves that obligation open.

**Question I.** In [RV64](../notes/rv64-ordered-events.md), the interpreter already hashes each actual load and store. Twist checks memory evolution. Can a single hiding commitment serve both, with the checked hash transitions routed into an ordered prefix of the memory rows? Account for inactive rows, uncalled lanes, repeated calls, the seed and both ends of the chain. Compare a multiset check plus digest continuity against explicit instruction and substep indices. Include the cost if the larger table crosses a power of two. A mechanism which also binds a VM call to an external coprocessor's exact input and output would be particularly valuable.

## Requested reply

Pick the two strongest leads. For each give a mathematical statement, a diagram or sequence of who knows what before each challenge, one small worked instance, a falsifiable cost model and the smallest experiment that could change your recommendation. Name the assumption your construction removes, and the new one it introduces. An impossibility argument is valuable if it tells us which assumption to relax. Separately identify any win that works only for a native Dregg validator, only for Ethereum or Solana, or only for a client with a cache.
