# What can a private block reuse across experts?

A block can share a projection of each expert matrix while testing every invocation separately. **Keep the random coefficient on the original token and route slot.** Giving the two branches of one token the same coefficient can hide opposite errors, even when the errors change the gated result.

Run `python3 -B scripts/epoch27/route_cost.py` from the repository root. The [script](../../scripts/epoch27/route_cost.py) enumerates two small mathematical controls and prints scenarios. It uses no model data. The counts below describe a proposed verification pass over coefficients. They say nothing yet about proving seconds, proof bytes or the throughput of autoregressive generation.

## Size of the target

[Qwen's Max release](https://qwen.ai/blog?id=qwen4-max) and [Alibaba's architecture summary](https://www.alibabacloud.com/blog/qwen4-max-explained-what-alibaba-clouds-new-flagship-model-can-do_603825) give a 2.4T backbone with 71B parameters active per token and **another 328B** in an N-gram table. They describe three Gated DeltaNet layers per sparse attention layer, selection of context micro-blocks, four gated residual branches and an N-gram lookup at the second layer. They leave the exact Max router dimensions and numerical contract unspecified.

Treat those rounded counts as exact inputs for a thought experiment. Suppose an independent projection charges one visit to each of 71B active backbone entries per position. At 64 positions that gives 4.544T visits. Scanning even the entire backbone once for the block would cost 2.400T visits, a ratio of **1.893**. Charging the entire additional embedding table once on the block side and no lookups on the other side gives **1.666**. At one byte per entry the latter block scan alone would read 2.728 TB. A private authenticated lookup could instead charge for selected rows and paths. A parameter count does not establish a precision, access pattern or number of passes. Some parameters could need very different checks.

## How much depends on the routing law?

For T positions, E equal-size experts per layer and k distinct selections per position, let U be the number of distinct selected experts in a layer. Then

    k ≤ U ≤ D = min(E, kT)
    E[U] = E · (1 − (1 − k/E)^T)     under independent uniform k-subsets

Repeated selections attain the lower bound. Taking consecutive groups of k from a cyclic list of E IDs attains the upper bound. For the mean, sum the probabilities of ever seeing each ID. Uniform marginal probabilities alone are insufficient. Draw one random subset and reuse it throughout the block and the mean stays at k. The script enumerates all route sequences for E from 2 through 5, every valid k and T from 1 through 3, checking both extrema and the mean.

Let C be common parameters touched every position and M the size of one expert summed over routed layers. We assume the same E,k at each such layer and count each layer's weights separately. Separate scans cost T(C+kM). A pass paying for the actual union costs C plus the sum of layer-specific expert sizes times their respective U. A fixed schedule with D slots per layer costs C+DM. It requires a way to select matrices privately when D < E.

* The [Qwen4-35B-A3B card](https://huggingface.co/Qwen/Qwen4-35B-A3B#model-overview) gives 40 layers, hidden width 2,048, expert width 512, 8 of 256 routed and one shared. Count three matrices per expert, so C = M = 40 × 3 × 2,048 × 512 for the **expert matrices only**. The remainder of the model is excluded.
* For two **hypothetical** backbones solve C+EM = 2,400 and C+kM = 71 in billions. A uses E = 512 and k = 10, as in the [older Qwen3.8 config](https://huggingface.co/Qwen/Qwen3.8-2.4T-A95B/blob/main/config.json). B uses E = 1,024 and k = 8 to test sensitivity. These yield C = 24.606B and 52.661B. Using 8 of 256 for Max in this model would require at least 75B active even at C = 0. The script rejects that fit.

| Scope | T | Separate (B) | Repeated (B) | Uniform mean (B) | Fixed cap (B) | Separate / cap |
|---|---:|---:|---:|---:|---:|---:|
| 35B expert matrices | 16 | 18.119 | 1.132 | 12.956 | 16.232 | 1.116 |
| 35B expert matrices | 64 | 72.478 | 1.132 | 28.116 | 32.338 | 2.241 |
| Scenario A | 16 | 1,136 | 71 | 667.490 | 766.916 | 1.481 |
| Scenario B | 16 | 1,136 | 71 | 329.498 | 346.079 | 3.282 |
| Scenario A | 64 | 4,544 | 71 | 1,727.804 | 2,400 | 1.893 |
| Scenario B | 64 | 4,544 | 71 | 979.060 | 1,226.331 | 3.705 |
| Scenario A | 128 | 9,088 | 71 | 2,209.780 | 2,400 | 3.787 |
| Scenario B | 128 | 9,088 | 71 | 1,539.847 | 2,400 | 3.787 |

The two fits disagree by nearly a factor of two on the 64-position cap. Both saturate at 128. **A fixed full scan is worth testing against private selection** once the cap reaches E. A trace-dependent union length on a public receipt discloses routing information. Neither the ideal sparse mean nor its advantage over a fixed schedule is guaranteed in a hiding system.

## One projected vector per expert

For one family of same-shaped field maps, bind all rows before sampling challenges. Row i has immutable source coordinates (job, layer, projection, position, route rank), expert eᵢ, input xᵢ and claimed pre-rounding output yᵢ = xᵢ W[eᵢ]. Layer and projection are also part of the matrix address. Draw one uniform vector v on the output dimension and an independent uniform scalar rᵢ per row. Check

    Σᵢ rᵢ ⟨yᵢ, v⟩ = Σₑ ⟨ Σ_{i with eᵢ=e} rᵢ xᵢ, W[e] v ⟩.

The right side projects each matrix once. The token-side work still scales with kT times the input and output widths. For a fixed nonzero residual matrix R with rows yᵢ − xᵢ W[eᵢ] over a field of order q, the miss probability is

    Pr[rᵀ R v = 0] = 1/q + (1 − 1/q) q^(−rank R) ≤ 2/q − 1/q².

Indeed, v lands in the kernel with probability q^(−rank R). Otherwise one linear constraint on r remains. More positions can raise the rank but correlated errors can stay rank one. A block supplies no automatic exponential amplification. This is an interactive field identity conditional on binding. Integer ranges, nonlinearities, rounding, commitment security and challenge generation are separate obligations.

In the script two positions each use two experts. One coordinate on the first position's two outputs changes by +1 and −1. If their gate coefficients differ, this changes their weighted sum. A random scalar per **token** accepts every such pair. Over the field of order five all 15,625 draws accept with tied coefficients, counting repetitions. Independent slot coefficients accept 5,625 draws, exactly 9/25. The script also swaps expert assignments across time while preserving the entire expert histogram. Comparing the tagged rows catches the swap.

## A fixed public shape for a private witness

1. Prove top-k selection, ties, distinct IDs, gates and input linkage against the pinned router. Construct exactly kT source records per layer, with hidden coordinates, gate, input and result bound together. Tag each record by its original position and rank.
2. Inside the proof, match that multiset to records sorted by private expert ID. Constrain order, equality boundaries, and a running sum of rᵢ xᵢ reset at each new ID. A terminal row supplies one sum per live group. Check the permutation including multiplicity and value linkage. Prove that every result returns through its original gate in the prescribed numerical order.
3. Pack the terminal records into D slots with constrained live bits and neutral dummies. Prove one-to-one matching with all live terminals. For D < E use hidden membership against the registered model, binding the matrix, layer and ID, with indistinguishable dummy work. At D = E scan the canonical bank with zero totals for absent experts. Both retain kT real invocation rows. Padding **each** expert to T rows would instead cost ET, since a single expert can receive all T positions.
4. Hide all intermediate openings, projections, routing, group boundaries, paths and counts. Bind the release, initial state, ordered tokens, decoding rule, fresh request and final state. Include recurrent transitions, residual branches, N-gram lookups and the sparse attention indexer's actual selection. A correct computation on a chosen subset alone does not justify that choice. Count private reasoning positions too if the statement covers them. [Max's service](https://www.alibabacloud.com/help/en/model-studio/qwen4-max) supports thinking and sampling, so a greedy visible-token experiment covers a narrower contract.

This is a design proposal. The executable checks plaintext equality and finite arithmetic. It supplies no hiding multiset proof, authenticated model projection or private memory protocol. A useful next benchmark is to compare a canonical scan and a fixed-cap private selection on the same small pinned matrix bank. Hold the public statement shape fixed across repeated and cyclic traces. Measure prover work, peak memory, transcript lengths and observable timing, then check swapped assignments and paired errors.

## What SL5 would require us to distinguish

[RAND's SL5 benchmark, Figure 6.1 and Table 6.5](https://www.rand.org/content/dam/rand/pubs/research_reports/RRA2800/RRA2849-1/RAND_RRA2849-1.pdf#page=32) concerns the whole system's ability to withstand highly prioritized operations by leading state actors. A proof can aim to hide the witness from the receipt verifier. [Outputs still carry information](sealed-decision.md). Fixed proof lengths alone leave timing, retries, support-dependent interconnect traffic and storage accesses observable to other parties. A prover holding plaintext weights and trace remains inside the custody boundary. Any claim beyond receipt privacy needs an explicit observer model and separate evidence for execution, key custody, retained copies, infrastructure and operations. No SL5 assessment follows from these counts.
