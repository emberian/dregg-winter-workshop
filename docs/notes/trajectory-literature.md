# What a whole trajectory can tell a verifier

**Use steering to choose the cases a verifier must survive.** A smooth path can be the result of an intervention. A single wrong update followed by faithful computation can move every subsequent state while leaving just one broken equation. Locate that equation before deciding how unusual the answer looks.

## Three meanings of trajectory

* **Vary the intervention.** [Wurgaft et al., §§3, 8 and App. A.2, A.6](https://arxiv.org/html/2605.05115v1) replace Llama 3.1 8B's layer-28 last-position residual at successive waypoints and average output distributions over prompts. Paths through a fitted activation manifold produced natural-looking transitions on structured concepts such as weekdays. Those waypoints are separate forward passes. Nothing requires consecutive generated tokens to follow that curve. [Huang et al., §4](https://arxiv.org/html/2505.22411v1) use the same name for projecting a steering direction onto leading principal components to change reasoning length.
* **Vary depth at a token.** [Mothukuri and Parizi, §§3–4](https://aclanthology.org/2026.acl-long.1582.pdf) measure curvature and path length through layers at selected decision points. Signal varies by task, with little for instructed deception. [Finlayson et al., §§2–3](https://arxiv.org/pdf/2610.04183) find that later layers can bring synthetic activations' norm growth closer to natural values. Some experiments remove most context. Retain local measurements, including immediately after an intervention. Their natural-versus-synthetic classifier supplies no estimate of the probability of detecting a wrong execution.
* **Vary decode time.** Hold the verified starting state fixed and check each edge on the supplied prefix, including the sampler and outgoing continuation. [Portable and Vulkan replay](whole-bonsai.md) show why the arithmetic schedule belongs in that claim. A difference between adjacent layers is an ordinary update. A defect is the difference between the claimed update and the specified update on its claimed inputs. [Chow and Willsky's analytical redundancy](https://willsky.lids.mit.edu/publ_pdfs/43_pub_IEEE.pdf) separates generating such consistency residuals from deciding what they mean. A [subspace embedding](https://arxiv.org/abs/1308.3280) preserves real geometry on a fixed subspace and gives no blanket guarantee about arbitrary execution errors.

## One weight scan, separate tests for coherent changes

Consider a shared **linear** operation before rounding. Fix authenticated field tables X (T tokens × m inputs), W (m × n) and claimed Y (T × n) before drawing challenges. Write E = Y − XW. Checking every row of Yr = X(Wr) with independent uniform entries of r misses a fixed E with probability q^(−rank E) over F_q, by counting its kernel. [Roche, §4](https://arxiv.org/pdf/1802.02270) uses this kind of row identification. An intervention E = u vᵀ repeated across time has rank one however long u is, even if its signs alternate.

Try [Gąsieniec et al.'s vertical strips, §5](https://researcher.itu.dk/ws/portalfiles/portal/82367778/210583dcf7d6eb50d1c9aa65099011e66b17.pdf#page=9). Partition output columns into b groups. Keep the same independent coins but check each group separately at **all T rows**. The exact miss probability conditional on the partition is

    ∏_g Pr[E_g r_g = 0] = q^(−Σ_g rank E_g) ≤ q^(−rank E).

The groups have independent coins and their column spaces together span the original. For rank one, the exponent counts groups touched by v. A single changed column still costs a full baseline repetition budget. A fresh random partition after binding can spread clustered changes. Averaging over partitions requires averaging probabilities, not exponents.

Each entry of W and Y contributes once. Dense field product counts are mn + Tn + bTm versus Tmn for direct multiplication. Relative to one ordinary probe the extra cost is (b−1)Tm and additional accumulators. This counts no binding, memory layout, proof or transfer costs. In particular it assumes access to the matrices. For private weights, keep group values and failures inside the sealed computation, charge for proving their linkage and disclose only the agreed verdict. A [rounded recurrent update](chunk-factors.md), a missing mixer equation or an unbound input is outside this test.

I enumerated all 625 vectors over F₅⁴, checking both rows, with groups (1,2) and (3,4). Counts include the zero probe.

| Rows of E | Misses together | Misses split |
|---|---:|---:|
| (1,1,1,1), its negative | 125 | 25 |
| (1,0,0,0), zero | 125 | 125 |
| (1,0,1,0), (0,1,0,1) | 25 | 1 |
| (1,0,0,0), (0,0,1,0) | 25 | 25 |

## Test the premise on a small model

The [27B head trial](trajectory-strips.md) now measures the arithmetic on three 24-draw tables, including a swap of real rows. Whether steering at an internal layer produces a wrong equation with this support remains an empirical question.

Fit a cyclic weekday path on one set of templates. On held-out templates compare a nearby waypoint, a norm-matched random displacement and an untouched run. Use the same fixed prefixes first, then let generation branch. Include a genuine state from another weekday as a hard control for naturalness. Record where the first wrong equation occurs, which decisions change and whether the continuation changes despite identical IDs. Score depth geometry at the edit and later, at a fixed clean **block** false-alarm rate. Compare to a simple norm-growth score.

For changes at the checked linear boundary, measure ranks **after** exact field encoding. Compare one probe, four strips and four independent full probes, including layout and verifier time. Reject the performance hypothesis if the extra accumulators erase the gain over independent scans. Reject the proposed link to steering if effective changes land chiefly outside these equations or occupy one strip. Neither result justifies thinning checks on uncommon prompts or treating plausible geometry as proof.
