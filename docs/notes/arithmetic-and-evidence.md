# Designing inference arithmetic and its evidence together

16 December 2026 · [Catgrad construction](cox-catgrad.md) · [Experiments on the complete checkpoint](whole-bonsai.md) · [What can we forget?](../../hfhss/lean/Hfhss/BonsaiContinuation.lean)

Two circuits may return the same token while disagreeing on every intermediate step. Conversely, two honest schedules of the same weights may return different tokens. Both happened in the [layer substitution](sparse-bonsai.md) and [Vulkan](epoch27-vulkan-varied.json) experiments. The research question is which arithmetic lets the computation and the evidence for its result share the same work.

See [the subsequent decision and security round](decision-research.md) for the Catgrad model bridge, exact certificates, security theorems and negative results.

## A common construction

Cut the computation at nonlinear operations. Call their unresolved outputs z. Everything between cuts is a linear program in the inputs and z, with a constant wire for affine terms. There are three uses for the same representation.

* **Evaluate forward.** Compile all future gate reads into g = Qx + Tz, where T is strictly causal. Q depends only on the model. A single encrypted or masked linear read can supply Qx, then the client resolves the small nonlinear system in order. At each cut, the minimal state for arbitrary past writes is the rank of their map into future observations. The [compiler](cox-ports.md) found a width-16 state in a 64-block synthetic network with 5,120 input coordinates. It reproduced 9,216 values and stored 211,712 coefficients instead of 29,229,056 in a triangular table. The one-use private control still needed a full offline application of Q. Compressing Q to only 47.2 million coefficients also limits how much independent remote capacity survives.
* **Check backward.** Give every shared vertex one formal variable, then transpose the linear program between cuts. A check on the output and on the two inputs of every product becomes a single linear query on the unresolved z. The [Catgrad example](cox-catgrad.md) instantiates one sumcheck and one real linear opening. No Jacobian approximation is used.
* **Choose what to remember.** Include the allowed evidence queries in the map of future observations. For linear future reads S and checks E, the minimal state dimension is rank([S; E]). The cost added by verification is the rank increase. The [Lean result](../../hfhss/lean/Hfhss/BonsaiContinuation.lean) proves the underlying equivalence criterion for arbitrary relations. A late, arbitrary exact opening can force retention or reconstruction of the whole witness. If the evidence factors through what inference already remembers, no extra distinguishing state is necessary. This alone gives no cryptographic integrity guarantee.

A nonlinear interface of low rank can carry very high algebraic degree. One example multiplies 65 independent inputs across 64 successive rank-one updates. Low degree is a different design constraint. It lets a [hidden interpolation check](cox-quotient.md) survive an entire 64-layer network with a fixed degree budget. That example keeps degree at most four by restricting how nonlinear registers can feed later products. Its 1.755× ternary MAC count at batch 32 includes fresh trusted setup, but excludes a large cost in extra field additions and products. It is not a time ratio.

## Experiments that change the design

| Question | Evidence | Limit |
|---|---|---|
| Can we decide without computing every exact score? | [Exact readout](cox-decision.md) used a signed eight-bit dense pass, five private checks and just 84 ten-bit row dots across 72 whole-model decisions. A deterministic upper bound determines which rows require refinement. | The 17.6% saving is for the expanded CPU head in batches of eight. The verifier needs trusted hidden inputs, weights and scales. |
| Can rounding slack carry a secret signal? | [Measured on Bonsai](epoch27-slack.json) with [the instrumented helper](../../scripts/epoch27/slack.rs). Over 19,464,192 ten-bit inputs, the alternate FP32 representatives carried 333,333,978 bits in total before quantization. The quantizer erased every bit. | Different payloads in the same cell leave all 35,094,528 projected words unchanged. Changing just exact tie choices changed 1,241,586 of 1,241,600 final logit words, with all five greedy IDs unchanged. |
| Can the hardware computing the ordinary projections also issue tags? | [Packed trit experiment](#authentication-as-extra-ternary-outputs) added 3.94% warm time including local checks in a paired full 27B run. | Private verifier with visibility of projected inputs and results. No public proof or hidden input. |
| Can multiplication preserve coding and exact rounding? | [Coefficient rounding](cox-codes.md) kept fourteen parity checks on every one of 78,336 synthetic Walsh tiles. The one-bit rescale variant needs no separate rounding witness. | Input support and model change. Checking authenticated ranges and openings is still essential. |
| Can all hidden state drop out of the committed witness? | [Three sumchecks](cox-adjoint.md) on [factored weights](cox-architecture.md) only commit to gate products. The 64-layer, 5,120→17,408→5,120 synthetic network passed with eight inputs. Deleting one link admitted 64 corrupted chains in the small control. | 196 fields plus one **ideal** opening. The padded product table is 64 MiB. Combined execution took about 3.6× forward on one CPU thread before real commitment cost. This uses new arithmetic, without attention or a language quality result. |
| Can arithmetic on encrypted or tagged words carry the evidence itself? | [Coset experiment](cox-cosets.md) extracts activation and both check coefficients from a single wide multiplication. [Noise experiment](cox-noise.md) transports a private evaluation point through one unrefreshed product. | Wider operations and fresh correlations are costly. A modular alias defeated every repetition of one rounding check. Discarding low digits during rescale erased the other construction. |
| Can we glue a hidden model to an encrypted answer? | [Catgrad registration and private selection](cox-catgrad.md) share the same table commitment. Tests cover same-output model substitution, edits preserving the answers, and valid lookups against the wrong release. | Two possible inputs, exponential enumeration in query bits. Composed security remains open. |

## Authentication as extra ternary outputs

[Source](../../scripts/epoch27/trit_tags.rs) · [Full-model measurements](epoch27-matched.json) · [Prior private check](bonsai-gluing.md)

For each integer matrix W define five secret column probes b over M31. For each probe independently mask Wb with a uniform vector r, producing t = Wb + r. Use the same prefix of a hidden probe across matrices, with independent masks by matrix and lane, within one fixed authenticated setup. Never expose the checks or reuse a mask across releases. This adapts [network-coding authentication](https://crypto.stanford.edu/~dabo/papers/hommac.pdf) to a packed ternary layout.

Each centered component of t fits in 20 balanced ternary digits because (3²⁰−1)/2 exceeds (2³¹−1)/2. Append the 100 digit columns to the actual matrix using group scales of one and pad to a 16-column tile. The same VNNI scan computes the projection and every digit dot. Fold the outputs in radix three before applying floating scales. The verifier checks

    folded_tag = y b + x r     where y = xW.

Every digit sum is at most 17,408 × 511 in magnitude. Horner evaluation fits signed i64. This avoids a separate tag kernel and a second pass over x on the provider. A direct field dot uses less storage. The reason to try this layout is to use the ordinary matrix engine without adding another kind of multiply.

With independent ideal masks, public tags hide the probes. For a single fixed false row and proposed tag independent of the probes, the chance that all five equations hold is at most (2³¹−1)⁻⁵. One wrong coordinate suffices by conditioning on the other challenge coordinates. No multiplication by the number of checked rows is justified. The seed expander, repeated requests, interactive feedback, malicious ordering, trusted setup and job binding need separate treatment. A valid projected pair reveals neither which physical weights were loaded nor whether the same y fed the next operation.

All seven complete requests matched the original portable transcript. In the warmup all 2,304 row tags agreed with separate scalar products. A changed last coordinate, a changed tag and the old three-trit edit were rejected. Median across three warm trials per arm was 2.977 s clear and 3.095 s checked. The private verifier spent 82.5 ms and provider folding 1.09 ms at their medians. The packed scan took 1.476 s clear and 1.517 s augmented. Added matrix payload 62,562,304 bytes (1.00%). Five returned u32 tags per projected row amount to 46,080 bytes on top of the answers. Setup added 14.94 s. The benchmark also holds uncompressed helper and mask tables for controls. It neither hides the projection inputs from the helper nor checks nonlinear linkage remotely.

## What to measure next

Train with a budget on the rank of the *combined* inference and evidence interface. Compare the same nonlinear state capacity with unrestricted, rank-limited and query-addressed linear capacity. Account for any extra witness needed after late challenges. A quality comparison must control for the size of the compiled operator, not just the nominal number of original layers. A useful negative control would match token quality while making the cut ranks saturate.

For the existing checkpoint, integrate the [exact winner test](cox-decision.md) with an authenticated final hidden row. A coarse pass and a few exact rows suffice for the decision in the measured examples. Binding the chosen rows to the model without transferring the score vector, and avoiding leakage from the accessed indices, remain separate problems. The [whole-model timings](whole-bonsai.md) keep the open, confidential and fully encrypted workloads distinct.
