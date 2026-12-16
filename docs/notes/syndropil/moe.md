# What does a secret expert address cost?

**Use two schedules.** If there are fewer calls than experts, authenticate a small coded slice at each call's hidden address. Repeated addresses are legal. If there are at least as many calls as experts, authenticate a column of the entire bank in public expert order and group the **inputs** privately. With T positions and k selections among E experts per position, both schedules use exactly min(kT,E) slices per sampled column. Neither needs a proof of the exact number of distinct experts.

[Plaintext controls](../../../scripts/epoch27/syndropil/moe.py) · [Routing scenarios](../route-cost.md) · [Open projection baseline](../coded-open.md) · [Private release contract](../closed-weight-boundary.md) · [Alternative scalar openings](weight-openings.md)

This is a proposed integer relation for verifying **every** routed product in a block. The provider and machine operator see the model, prompt, routing and trace. The intended receipt verifier sees a release identifier, agreed request metadata, designated outputs and state commitments. A private argument would have to enforce the relation below. The experiment checks the algebra and counts words. It generates no zero-knowledge proof.

## Pin the selection, including ties

Fix a simple router with E experts, k distinct choices, bounded b-bit integer scores z shifted into [0,2ᵇ), larger wins, smaller ID first on ties. Prove every score from the registered router, including its scale, bias, clipping and rounding. Define

    Kₑ = E zₑ + E − 1 − e
    B = 2^(b + ceil(log₂ E)).

For each token supply k slots in strictly decreasing K order. Let c be the last slot's key. Constrain c and every slot key to [0,B). For every candidate e, supply a Boolean mₑ, require Σmₑ = k and range-check

    mₑ (Kₑ − c) + (1 − mₑ)(c − Kₑ − 1) ∈ [0,B).

Take p > 2B, so a negative slack cannot wrap into range. Then m selects exactly the keys at least c. Match the multiset of k (token, expert, score) slots to the candidate tuples with multiplicities m. The candidate expert is its canonical column ID. Distinct keys, multiplicities and strict order force the ranked list. Constrain ordering by the same unsigned range on adjacent key differences minus one. For E=256, b=16 the comparisons need 24-bit slacks, for example three byte lookups each. At T=64 over 40 layers this is 655,360 cutoff comparisons plus 17,920 adjacent comparisons, excluding score computation, bit checks and multiset costs.

[Sable §6.6](https://arxiv.org/html/2611.14083v1#S6.SS6) uses threshold flags, a dynamic multiset and a gathered sumcheck over stacked weights. Packing the tie rule into K removes the separate equal-score case here. [zk-Sable](https://arxiv.org/abs/2612.01392) keeps the weights public. [ZK-DeepSeek §§3.7, 5](https://arxiv.org/html/2511.19902v1) describes sorting and a grouped selector. A grouped policy needs its actual intermediate scores and selections proved. Substituting this flat top-k would change the contract. Even a monotone gate transform can create ties after rounding. Prove selection on the values the release specifies and compute mixture coefficients by the prescribed normalization, including any unselected terms in its denominator.

## Register the expensive part once

For W of shape d × n, encode each row by the same systematic Reed–Solomon map C with expansion factor a on a × n distinct field points. Here n values are evaluations of a degree < n polynomial at the first n points. The remaining (a−1)n evaluations are parity. Use the same ordered point set for all experts of a given family. A systematic symbol can retain its signed byte encoding if the proof decodes it canonically. A parity symbol generally needs a full field word.

For each layer, matrix family and column j, build a tree over E leaves in expert order. A leaf commits to the d symbols C(Wₑ)[:,j], with independent private salt and a domain including release namespace, layer, family, shape, expert and j. Commit to the column roots in a second tree in j order. Bind scales and the ordered tree roots in the signed manifest. Require a trusted independent registration check or a one-time proof of **exact equality of the whole encoding** to the pinned model. This costs at least a pass over all weights and the encoded payload. A provider-supplied second root alone lets it choose a different matrix. A malformed encoding with one bad systematic entry and parity from another model could then pass almost every probe against that other model.

[FlashProve-Next §5](https://arxiv.org/pdf/2611.33741) also hides static column openings. It allows disagreement outside a common set established at setup and charges for that slack. The bounds here assume zero disagreement and an already bound complete input/output trace. They cannot be used with that weaker setup unchanged. We use the pre-rounding outputs themselves to determine the folded target. This removes any freedom to pick a folded target after seeing column positions.

## One post-commitment challenge

The fast path binds the entire ordered trace, actual token feedback, release and job, incoming and outgoing state, all route slots, gates and pre-rounding x,y records. Archive or regenerate the witness. For each layer and family index calls by i = (position, rank). Bind exactly N=kT real calls. Concatenate gate and up matrices horizontally **only if their input vectors agree**. Check the down projection separately, linking its input to the activation and product of the two branches. Bind scales and rounding at each consumer. For each independent group draw fresh uniform rᵢ in the field for every original slot and s fresh independent uniform column positions j with replacement. These draws may arrive together. For every j separately require

    C(Σᵢ rᵢ yᵢ)[j] = Σₑ ⟨Bₑ, C(Wₑ)[:,j]⟩,
    Bₑ = Σ_{i routed to e} rᵢ xᵢ.

* **N < E.** Expand the right side directly over i. For each of N slots verify the d-word slice against the column root, with the path direction bits tied to the selected expert's ID. The j path from the column root to the family root is shared. Repeated choices incur repeated proof work. This avoids padding the distinct set or sorting private IDs.
* **N ≥ E.** Open all E slices inside the argument and reconstruct the column root. Privately permute the calls together with one end marker per expert into expert order, end marker last within its ID. Enforce order, marker uniqueness and the full permutation including source IDs, inputs and the original challenge assignments. Reset the running sum after each marker. An empty group emits zero. The markers are in canonical expert order, so the dot products have fixed wiring. Reuse the same ordering across groups. Return each y through its original gate in the prescribed arithmetic order.

All comparisons, permutations, membership paths, salts, symbols and folded values stay **inside** a hiding argument. An ordinary public Merkle path reveals expert addresses and linear information about weights. Even a hidden path leaves the operator's memory traffic visible. A malicious prover must be unable to adapt any x, y, score, gate or assignment after the draw. A single challenge exchange suffices for the displayed algebra, with separate rounds or a justified transcript transform for the proof backend.

### Why five groups in a small field?

For a fixed erroneous record array R with rows yᵢ−xᵢW[eᵢ], the folded error rᵀR vanishes with probability p^(−rank R) ≤ 1/p. Otherwise its encoding has at most n−1 zero coordinates. Thus g independent groups have miss probability at most

    [1/p + (1 − 1/p) ((n−1)/(an))^s]^g.

One bad family suffices for this bound when the entire trace is fixed and all families must pass. One batch of r with arbitrarily many probes still has a 1/p floor in the rank-one case. At p=2,013,265,921 take g=5 and s=26 for doubling or 13 for quadrupling. Both bounds are below 2^(−129.76). This lets each sampled weight multiply a **single base-field value**. Five input and output folds replace using a multi-limb random coefficient on every sampled weight. Sharing a coefficient between slots allows opposite errors to cancel identically. A separate single 31-bit random multiset check could dominate the whole error budget. The probability excludes proof and commitment errors, repeated attempts, challenge grinding and any semantics errors.

For the illustrated signed INT8 inputs and weights, 2,048 terms have absolute sum ≤ 33,554,432. Range-check the claimed integer accumulators too. Separate no-wrap arguments are needed for rescaling, nonlinearities and merge operations. Real floating-point kernels need their own exact semantics.

## What this buys at one public shape

Use the [Qwen4-35B-A3B dimensions](https://huggingface.co/Qwen/Qwen4-35B-A3B#model-overview) with hypothetical INT8 arithmetic. Only the 40 × 256 routed experts are counted. Each has a 2,048 × 1,024 joint gate/up map and a 512 × 2,048 down map. Exclude the shared expert, router matrices, attention, embeddings, output head, MTP and every other operator. This is a shape proxy. [The two Max scenarios](../route-cost.md#how-much-depends-on-the-routing-law) disagree even on whether N ≥ E at T=64. At that length scenario A uses the canonical schedule (640 calls, 512 experts), while scenario B uses hidden membership (512 calls, 1,024 experts). The unknown widths prevent transferring the GiB estimates.

| Positions | Per-call raw GiB | Raw at fixed cap GiB | Doubled code mean GiB | Quadrupled code mean GiB |
|---:|---:|---:|---:|---:|
| 16 | 15 | 15 | 3.967 | 2.579 |
| 64 | 60 | 30 | 7.935 | 5.157 |

These are logical payload reads for a verification pass, with repeated draws charged repeatedly. A full canonical raw scan costs 30 GiB for either length. The per-call column also counts clear expert MACs in units of 2³⁰. Caches and grouped execution can reduce physical reads. Coded reads count 40 min(N,E) × 2,560 × gs symbols with expected width (1+4(a−1))/a bytes. The **persistent payload** rises from 30 GiB raw to 150 or 390 GiB including systematic symbols, before tree storage. If moving to quadrupling requires writing 240 GiB of extra parity once, even the 2.78 GiB per-block reduction at T=64 takes 87 blocks to cover those writes alone. A separate inference layout adds another copy. Re-encoding on demand reintroduces matrix reads. Even the 150 GiB option requires 62,914,560 leaf salts and their tree, about 1.875 GiB for 32-byte salts alone.

At 64 positions the doubled scheme checks 3,407,872,000 sampled weight products, 576,716,800 input/output fold terms and 2,662,400 slice hashes, plus internal nodes, encoding folded outputs and the rest of the proof. At 16 positions it checks 1,331,200 slices with eight private sibling hashes each, 325 MiB of sibling data before any sharing. Sequential processing needs 2.5 MiB for one layer's B arrays at 64 positions. Saving the routed x and y records as INT8 and INT32 costs 50 and 240 MiB respectively across the block if duplicated per slot. This excludes live inference state, openings, proof workspace and other trace values. Only the registered cache and continuation state need persist after acceptance if no later reopening is required.

**Decision.** At 64 positions test the doubled cache against a canonical raw scan first. The 3.8× payload ratio leaves room for authentication to erase the saving. Quadrupling buys only another 2.78 GiB of expected reads for 240 GiB more resident payload. Neither wall time nor proof bytes follow from these counts. Benchmark both with the same hidden proof and release binding, repeated and cyclic routes, equal receipt shapes, measured device traffic, peak memory and final drain time. A provider who also must remain blind to the prompt needs [separate private computation](confidential-input.md).

Run `python3 -B scripts/epoch27/syndropil/moe.py`. The two schedules agree with direct multiplication on all 1,364 assignments of one to five calls to four experts, including 84 per-call cases and 1,280 canonical cases. A malformed six-symbol word agrees with the wrong message on five symbols. The checker exhausts 16,384 distinct-ID order candidates including score ties, rejects duplicate and altered-score controls, checks two address mutations on a two-leaf tree, and enumerates all 49 pairs of slot coefficients for opposite errors over F₇. Two draws in one group miss with probability 5/21, two independent such groups with 25/441, and tied slot coefficients always miss. The code uses plaintext tuples and an unsalted toy hash. It implements neither the release proof nor private lookup.
