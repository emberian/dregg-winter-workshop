# What can a slower attention check certify?

**Slowing the feedback supplies no certificate by itself.** A projected row can check every read and the outgoing state of a causal feature-attention model. In a related associative-memory model even a global minimum can leave the decision ambiguous.

## Three different results

* [Kozachkov, Kastanenka & Krotov, PNAS 2023, Eqs. 7–11 and 15](https://cap.csail.mit.edu/sites/default/files/research-pdfs/Building%20transformers%20from%20neurons%20and%20astrocytes.pdf#page=4) write a matrix Σᵢ vᵢ φ(kᵢ)ᵀ and a vector Σᵢ φ(kᵢ), up to scale. At read time each acts on φ(q). The second result divides the first. The feature inner product **approximates** exp(kᵀq). The spatial average supplies the normalizer. The construction uses write and read phases and assumes the averaging transient has settled.
* [Kozachkov, Slotine & Krotov, PNAS 2025, Eqs. 5–10](https://pmc.ncbi.nlm.nih.gov/articles/PMC12130835/) obtain a common energy E under reciprocal symmetries including Tᵢⱼₖₗ = Tₖₗᵢⱼ. For states a = x,s,p, the rate −dE/dt sums quadratic forms in each velocity with Hessian ∇²Lₐ and factors τₙ, τₛ/2, τₚ/2. Convex **activation potentials** Lₐ give descent. The joint E includes interactions. Section 3.1 takes *fast* synapses and processes to eliminate them. Positive time constants drop out of the stationary equations but can affect which memory a trajectory reaches.
* [Kozachkov, Lundqvist, Slotine & Miller, PLOS Computational Biology 2020](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1007659) study neural and synaptic dynamics, including particular plasticity and leak rules. Contraction compares two trajectories under the same drive. For example, a uniform bound (J + Jᵀ)/2 ≼ −cI, c > 0 on a convex invariant domain gives Euclidean distance decay at rate c. Slow feedback alone supplies no such Jacobian bound. Even a contracting flow needs a separate check of finite steps, rounding and the drive.

**Where the two stories meet.** Section 3.2.3 of the 2025 paper does give a stable approximation to attention. [Appendix C of the preprint, Eqs. 18–26](https://arxiv.org/pdf/2311.08135#page=22) specializes the general dynamics separately from the energy model. For n processes, τₚ ṗᵢ = n(p̄ − pᵢ). Disagreements decay at rate n/τₚ while the initial mean p̄ is conserved. The synapses settle to C/p̄ and the readout to CI/p̄ for fixed bias matrix C, input I and p̄ > 0. Two runs with different means stay apart. The conserved mean encodes the denominator, exactly the quantity a verifier must authenticate.

There are genuine **conditional** variational principles. The readout uniquely minimizes p̄‖x‖²/2 − ⟨CI,x⟩ with p̄,C,I fixed. For fixed scores f and temperature T > 0, the simplex objective T Σ pᵢ log pᵢ − pᵀf has excess over its minimum exactly T KL(p ‖ softmax(f/T)), by substitution. [Vivet & Arenas, 2026 preprint, Eqs. 9–11](https://arxiv.org/pdf/2604.25481#page=3) couple such gains to retrieval. At an interior equilibrium f itself depends on the unknown state.

## Opposite decisions at the same global minimum

Take one unit in the 2025 paper's Eq. 6. Set q = tanh x, g(s) = s, ψ(p) = p, λ = 1/8, α = 2, γ = 1 and the interaction tensor to zero. Then

    τₙ ẋ = −x/8 + sq        τₛ ṡ = −2s + q² + p        τₚ ṗ = −p + s
    E = (xq − log cosh x)/8 + [(p−s)² + (s−q²)² − q⁴]/4.

Differentiating in q,s,p gives the three right sides after multiplying by −1,−2,−2. All three activation Hessians are positive for finite states. At fixed q the minimum requires p = s = q². The remaining even function is zero at 0, negative at 0.9 (the first term is at most log(2)/8), and increasing near 1 since its derivative is atanh(q)/8 − q³. Hence it has opposite nonzero global minimizers. Both are stationary at every positive choice of clocks. A sign readout distinguishes them. To certify retrieval from a cue one must also establish basin selection, or design for [a unique equilibrium](../equilibrium-gap.md).

## Check the memory by projecting a row

Use [causal linear attention](https://proceedings.mlr.press/v119/katharopoulos20a.html) as the registered model. Let kₜ,qₜ denote m-dimensional features and wₜ = (vₜ,1) have length D. In exact arithmetic the provider updates a D × m matrix. Its raw read zₜ contains D−1 numerators and their common denominator.

    Sₜ = Sₜ₋₁ + wₜ kₜᵀ            zₜ = Sₜ qₜ

Bind the release, request, initial S₀, ordered feature and value wires from the actual prefixes, all claimed zₜ and the outgoing S_end before a fresh uniform u ∈ Fₚᴰ. For one probe run

    h₀ = uᵀ S₀
    hₜ = hₜ₋₁ + (uᵀ wₜ) kₜᵀ       require hₜ qₜ = uᵀ zₜ at every t
    require h_T = uᵀ S_end.

Induction gives hₜ = uᵀ Sₜ for the true recurrence on the bound operands. Stack all read errors and all outgoing matrix error columns into R. Acceptance is exactly uᵀR = 0, with probability p^(−rank R). Keep the outgoing check even when the last read is correct. The next query can use a direction this one missed.

**Finite control.** Over F₅ start with S₀ = I₂. Use (v,k,q) = (1,(1,2),(1,0)), then (2,(2,1),(0,1)). Reads are (2,1),(4,4) and the final rows are (1,4),(3,4). Enumerating all 25 probes accepted the honest run 25 times, opposite ±1 edits to the first read coordinate 5 times, a lone +1 at final row 2 column 1 also 5 times, and both edits together once. A sum of the read errors misses the opposite pair every time.

**Cost per head.** For T = 64, D = 129, m = 128, a dense update and read use 2,113,536 scalar product terms. One probe uses 2Dm + 2T(D+m) = 65,920 including both boundary scans. These counts include multiplication by one. At four bytes per word h takes 512 bytes, u takes 516, and the carried matrix takes 66,048. Retaining both matrices and all v,k,q,z costs 263,424 bytes before commitments. Independent probes can share the challenge round. A rank-one error over a 31-bit field gets only about 31 bits of protection per probe.

This checks the memory subroutine. Separately enforce positive denominators, integer ranges without field wrap, the quotient or its rounding, and every downstream choice and feedback edge. [Rounded Bonsai GDN](../chunk-factors.md) has cuts inside the recurrence that obstruct this projection. A clear checker sees the operands. To hide them the provider must prove the checks on linked private wires. That alone leaves the provider and its machine operator able to read a plaintext prompt. Proof bytes, additional rounds and wall time remain unmeasured.
