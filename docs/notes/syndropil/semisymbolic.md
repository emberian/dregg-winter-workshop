# Which nonlinearities can go home in one message?

**All 64 can, if the client can see their inputs and run their mutual linear dependencies.** A one-round construction uses one dense private-input product plus a small public program. The same construction gives the client more information than even a full logit oracle. An exact check of the product cannot remove that disclosure.

[Executable](../../../scripts/epoch27/syndropil/semisymbolic.py) · [Earlier compiler](../cox-ports.md) · [Keeping the reads hidden](confidential-input.md)

## Exact round cost at a specified interface

Write the state as an affine expression in unresolved gate outputs. Through a static map W the pair (a,B) advances to (Wa,WB). Give each new nonlinearity its own output symbol instead of expanding it. Eliminate the static wiring once to obtain

    g = Qx + Tu
    uᵢ = fᵢ(gᵢ).

Here g stacks the ordered gate reads followed by terminal scores. Each gate row of T reads only earlier writes. All data-dependent rounding, scale selection, state updates and addressing must be included among the gates or implemented separately. The equalities use field arithmetic.

For one batch I of consecutive gates, let J contain all earlier writes. The provider computes

    bᵢ = Qᵢ x + Tᵢ,J u_J                  for every row i in I.

The client adds the contribution of the writes from inside I in order, running each gate as its read becomes available. Induction on rows proves exactness. Static regions can use the [cut-rank compiler](../cox-ports.md#how-much-of-the-past-must-survive) to apply the within-batch operator without materializing a triangle. Rank bounds the memory for unresolved writes. It does **not** bound the number of interactions with an owner who withholds the operator. A weighted one-step delay has rank one at every interior cut and a secret edge at every step.

Here is a precise disclosure constraint. Suppose a client can copy its state after the reply and resolve **arbitrary** within-batch writes into all reads without further messages. Zero writes give the base b. Subtract this from a replay with each single unit write. The differences give every column of the within-batch operator. Its action is therefore disclosed even if the implementation uses a compressed representation. For an arbitrary dense family with k independent field entries, the client state including setup and reply must distinguish at least |F|ᵏ operators for fixed b. This counts information accessible to the client, including any model-specific preprocessing. Requiring the client to follow one fixed gate law inside a secure computation changes the premise.

If some dependencies are public, assign each gate the earliest round allowed by its predecessors. A public dependency costs zero extra rounds, an undisclosed dependency costs one, and an input-dependent remote base first arrives in round one. This longest weighted path is tight for the stated interface when the provider can answer all ready rows together, all required past writes are available, and no hidden same-round action may be disclosed. Count only dependencies that survive elimination. Speculation, a different encoding of the observations, secure gate evaluation and time spent applying a public operator all fall outside this round count.

## The 64-gate control

Use 5,120 inputs, 64 scalar square gates, four final scores and first argmax on canonical residues in the field of order 65,521. Q has 348,160 entries. T has 2,016 internal and 256 terminal entries. For a fixed partition, a batch of m gates discloses m(m−1)/2 independent internal coefficients plus 4m if the batch contains the head. The head can have a round of its own. Minimize the sum by taking the minimum over the last batch start for each prefix length and round count. This is exact for a dense independent T and the replayable interface above. It prices within-batch actions, **excluding what the actual reads reveal**.

| Rounds | Local T coefficients | Provider coefficients applied online | Online bytes |
|---:|---:|---:|---:|
| 1 | 2,272 | 348,160 | 10,376 |
| 2 | 1,116 | 349,316 | 10,444 |
| 4 | 538 | 349,894 | 10,478 |
| 8 | 250 | 350,182 | 10,494 |
| 16 | 106 | 350,326 | 10,502 |
| 32 | 35 | 350,397 | 10,504 |
| 65 | 0 | 350,432 | 10,504 |

The table counts logical 16-bit values. At one round the client stores 4,544 bytes of local coefficients. Each schedule applied the same total 350,432 coefficients as the clear solve and returned exactly the same 68 reads and winner. The client still takes 64 dependent nonlinear steps. There is no language-quality measurement.

### Private inputs and a delayed private check

Split T into local within-batch entries S and remaining entries R. Let h be the number of gates completed before the last batch. A trusted setup tied to the release gives the client one-use uniform pads a and c for x and the first h writes, plus Qa + Rc, with c extended by zeros. The client sends x+a once. As each batch finishes it sends the newly resolved masked writes needed later. The provider caches these values and computes the requested rows on them. The client removes the corresponding correction and applies S locally. The provider and its machine operator know the model and see masked inputs at fixed sizes. The client is trusted to keep the pads and checks private. Fresh uniform pads hide each upload even for adaptively changed replies under this fixed schedule. Stops, error responses, released IDs, timings and retries can leak information separately.

Check every linear equation together after the client fixes the entire trace. The trusted client already computed the nonlinearities and applies the final decision rule itself. Give it a fresh secret uniform vector r and both transpose products at setup. Test

    rᵀ g = (Qᵀr)ᵀ x + (Tᵀr)ᵀ u.

The check is delayed until the last reply. No result or probe-dependent feedback is sent earlier. For any fixed nonzero residual independent of r, one probe misses with probability 1/65,521. Nine independent probes give less than 2⁻¹²⁸ for one such forgery. The public seed in the script tests the algebra with one probe. All 21 single-coordinate edits were rejected. This requires private authentic setup and a trusted client. Proof bytes are zero because there is **no transferable receipt**. An outside verifier cannot accept a client-reported pass bit.

The pad inventory costs the same 2(5,120+h+68) bytes as the online traffic. The provider retains up to 2(5,120+h) masked bytes until the final batch. One probe costs 10,504 bytes privately. A straightforward client retains 264 bytes of reads and writes for checking in addition to x, the setup, the program and scratch. The code uses wide integers and dense arrays for testing. These are packed accounting figures. Pad preparation costs another remote-sized application. Each dual probe costs one full transpose application. All setup products can share a weight traversal, with separate arithmetic. The online path makes one traversal split over the rounds. Nothing needs to survive the isolated decision except the release and reusable program. New queries require fresh material. Network time, cryptographic setup and speed relative to clear kernels are unmeasured.

[Slalom, Fig. 1](https://arxiv.org/pdf/1806.03287#page=5) uses masked linear layers and private checks in trusted hardware. Here the check covers a compiled block and the client sees the reads. [PILLAR](https://www.usenix.org/conference/usenixsecurity24/presentation/diaa) uses single-round protocols for polynomial activations in a different model. A round for an activation does not resolve all dependent layers in one round.

## What leaks even at 65 rounds?

Flip the sign of **both** the Q row and T row feeding square gate 32. Its write is identical for every input because (−g)² = g². Every later value and every logit is identical. The gate read itself changed on all 5,120 unit inputs in the fixture. This is extra information even for a client entitled to the probability law. The sign symmetry gives a direct counterexample independent of how the remote linear map is encrypted.

More generally, stack allowed inputs and their resulting writes as the columns of a matrix [X; U]. The client sees G = QX + TU. Full row rank determines all 350,432 free coefficients uniquely even with **no** local T. The synthetic fixture used the 5,120 basis vectors and the first 64 doubled basis vectors. Subtract twice each corresponding unit column from its doubled column. The input part vanishes and the remaining 64 by 64 write matrix has rank 64. Thus the full rank was 5,184. Repeating the same 64 inputs instead gave residual rank zero. This result depends on permitted queries, the field model and clear observations. Token inputs, masked shares or ID-only answers do not automatically provide these equations.

For an ID-only private model, [mask the base and keep the correction program and gate solve inside secure computation](confidential-input.md). This retains the useful split into one large, input-dependent linear job and a small sequential job. The second job must bind the same release, masked base, local gate law and output. For continued generation it must also bind cache outputs to later inputs and condition each next step on the accepted token. A whole-model proof, encrypted state storage and physical execution evidence do not follow from this experiment.

## What survives on the 27B graph?

The script checks the pinned [Catgrad graph](../../../scripts/epoch27/bonsai_catgrad/graph.json) against the [existing five-draw trace](../epoch27-graph-trace.json) and propagates round numbers along the actual wires. At this interface the client handles the mixer, normalization, residuals, SwiGLU, head and sampling. Each remote fused trunk projection consumes its concrete rotated and quantized input, and its result is required before the next projection input exists. All 256 lie on one path. Grouping the five prefill rows is already included. The trace has five sequential passes. Given all claimed IDs for checking, the recorded batched pass has 256 calls across nine rows. Generating without the claims took 1,280.

For this whole-projection partition, keeping at most r calls remote forces at least 256−r projections local. The cheapest such choice by raw entry count moves the smallest matrices first.

| Remote calls per pass | Local trunk entries | Calls across five draws |
|---:|---:|---:|
| 256 | 0 | 1,280 |
| 128 | 7,214,202,880 | 640 |
| 64 | 12,918,456,320 | 320 |
| 8 | 22,900,899,840 | 40 |
| 1 | 24,148,705,280 | 5 |

The full trunk has 24,326,963,200 such entries. These are graph counts, not measured ranks, bytes or a lower bound for arbitrary protocols. This pass reused the trace without rerunning the model. A useful falsifier would exhibit a smaller exact action on the reachable write domain, including the actual rounding and state updates, and match the [portable trajectory and cache](../trajectory.md). For a new architecture, train and measure the capacity of Q plus the affordable local program. A large original trunk that compiles away need not leave a large remote function.

Run from the repository root with Python 3.10+ and NumPy.

    python3 -B scripts/epoch27/syndropil/semisymbolic.py
