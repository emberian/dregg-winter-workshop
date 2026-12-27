#import "_style.typ": *
#import "_diagrams.typ": *

= Verifying a sampled token from public weights <ch-dreggference>

Take the last vector before the vocabulary head of a language model and negate it. Multiply by the right matrix, prove the multiplication and draw a token from the resulting distribution. Every product can be right. Whose prompt did the model answer?

The Bonsai node has a test that makes exactly this substitution. A verifier given the projection proofs accepts them. A second verifier starts from the buyer's prompt, reconstructs the input to each projection and catches the sign change at the head. The difference determines what a worker can sell.

#manual-table(
  (99pt, 1fr, 1fr),
  [*Buyer asks for*], [*Who sees the inputs*], [*Evidence for accepting the work*],
  [A sampled token], [The registered worker sees the prompt. The buyer has the model.], [The buyer checks 97 proofs, replays the intervening operations and verifies the draw.],
  [Encrypted projections], [The buyer keeps the activations. The worker has the public weights.], [Private probes check 96 encrypted products during one continuation. The buyer runs the head locally (@ch-confidential-tensors).],
  [An audit of a matrix product], [An auditor can have the weights or a public checkpoint.], [A sumcheck and authenticated evaluations establish a relation between specified tensors.],
)

The first two purchases can start with the same model file and use the same payment system. They use different integer representations of weights, different sampling rules in the measured runs and different conditions for earning a tick. @ch-purchase follows the money through an interruption, worker departure and recovery. Here we follow the values that cause the buyer to authorize payment.

== What the buyer registers

The native loader `PaidModel::load` in `dreggference-node/src/paid_service.rs` accepts `Ternary-Bonsai-2-2B-PTQ1_0.gguf`. It requires a regular file of 429,183,456 bytes, hashes the bytes and parses that same buffer. The expected architecture has 24 layers and hidden width 2,048. These are the two pins in `paid_service.rs`.

```text
GGUF SHA-256
36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa
Configured projection commitment (REGISTERED)
24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e
```

The file digest covers everything the buyer needs to run locally, including embeddings and normalization tensors. The second digest commits to an ordered sequence of layer names and per-matrix weight commitments. Each layer contributes a fused mixer input, a mixer output, a fused gate and up projection, and a down projection. Counting the vocabulary head gives $24 dot 4 + 1 = 97$. Swapping two equal-shaped matrices changes the ordered digest.

To register a release from scratch, `StapledReplayModel::commit` packs and commits the matrices. With an authenticated file and its previously established digest, `from_registered_commitment` can instead build just the scale tables and check the count. That shortcut trusts the association between the two pins. The buyer must get it independently of the worker. The local execution plan also binds how a fused output splits into branches, the activation precision and the recurrent state configuration. These details matter when reconstituting a prefix.

The 97-matrix digest above was reproduced on 15 December (`docs/notes/paid-bonsai-windows.md`). Revision `640dd2ed3c` subsequently changed the commitment labels. The file hash alone cannot confirm that the configured digest still matches. Worker preparation checks the digest even when restoring cached rows and refuses a mismatch. The registered purchase timings below are from the earlier runs.

== How one projection gets its meaning

Write a batch of $T$ positions as rows. A projection has $K$ inputs, $N$ outputs, and a public weight array with one output per row. For an input $h$ the model specifies either the identity or a signed block rotation. In a block of width $b$ the latter gives $z = H_b (epsilon dot.o h) / sqrt(b)$ in column notation. $H_b$ is the unnormalized Walsh–Hadamard matrix. Apply the following rule to each rotated row.

$ m_t = max_k abs(z_(t k)), quad a_t = m_t / 511, quad
X_(t k) = "clip"_([-511,511]) ("round"(z_(t k) (511 / m_t))). $

The bound of 511 comes from ten signed bits. `quantize_activations_absmax` uses `f32`, rejects nonfinite inputs, rounds halfway cases away from zero and assigns a zero row both zero integers and zero scale. It computes $511/m_t$ directly. In floating point, inverting the stored $a_t$ can round differently.

=== The registered product

Each `PTQ1_0` group of 128 inputs has a finite binary16 scale $s_(i g)$ for output $i$ and trits $D_(i k) in {-1,0,1}$. The prover lifts the scale exactly and accumulates signed integers in `i128`.

$ M_(i g) = 2^24 s_(i g), quad W_(i k) = D_(i k) M_(i,floor(k/128)), quad
Y_(t i) = sum_(k=0)^(K-1) X_(t k) W_(i k). $

`StapledBonsaiBackend` continues from this product. When an inner floating-point backend also runs, its returned vector is checked for shape and finiteness. The proof concerns the integer computation. It supplies no evidence of which physical accelerator did the work.

The proof checks the product modulo $p = 2^61 - 2^54 + 1$. Replay takes the centered representatives of the outputs. To identify a field equality with the integer equality one needs a range argument. For example $511 sum_k abs(W_(i k)) < p/2$ suffices for output $i$ by the triangle inequality. Adding $p$ to an accumulator would otherwise leave every field check unchanged.

`stapled_dequantize_proved_output` promotes the row scale to binary64, multiplies it by $2^(-24)$, multiplies by the accumulator cast to binary64 and rounds to binary32. For the final sampling scale it first floors the activation scale at $10^(-12)$, multiplies by $2^(-24)$ and stores the resulting binary32 bits. The verifier checks those bits and derives logits from that scale and the centered last output row. The exact scale encoding makes this procedure reproducible even though the model still rounds its activations.

#example-box("A scale that separates the two purchases")[
  Suppose an output has two nonzero group scales $1$ and $1/2$. Choose one nonzero input in the second group with trit $+1$ and integer activation $511$. Registered replay uses $M=2^23$, so after removing $2^24$ its contribution is $255.5$ times the activation scale.

  The encrypted worker in @ch-confidential-tensors uses `ColMaxNorm7`. With maximum scale 1 it assigns that group the multiplier $"round"(127/2)=64$ and step $1/127$. Before floating-point rounding the contribution becomes $511 dot 64 / 127 approx 257.51$ times the same activation scale. Both workers can pass all their checks and still produce different inputs to the next layer.
]

=== Binding the next input

Let $P$ stand for a projection including rotation, quantization, multiplication and dequantization. In the stock feed-forward block the post-attention residual $h$ determines the next residual by

$ v = "RMSNorm"(h), quad
h' = h + P_"down" ("SiLU"(P_"gate"(v)) dot.o P_"up"(v)). $

The fused projection shares $v$ across two branches. The down projection consumes their transformed product. A proof for the down matrix by itself leaves its input free. More generally, `DirectChain` records an equality of endpoints, while `UnprovedTransition` commits to both endpoints and leaves the operation between them for replay.

#manual-table(
  (98pt, 1fr, 1fr),
  [*Encoding*], [*What travels*], [*What a verifier does*],
  [`DRGSTPL1` full bundle], [Projection input and output vectors, commitments, proofs, links and sampling material. Scale tables can come from the verifier.], [Check each projection on its supplied inputs. A full bundle can also be replayed with an independent model.],
  [`DRGRPLY2` compact replay], [The input commitments remain. The response omits the input vectors and sends exact signed output blocks.], [Reconstruct each input locally and resolve the public scale tables. Check the resulting proofs before accepting the step.],
)

`StapledReplayVerifier` starts with the prompt and a fresh model state. It performs the embedding lookup, normalization, mixer operations, residual updates and requantization in the portable forward pass. At each call it checks the name, order and dimensions. It compares or reconstructs the quantized input and uses the supplied projection output to continue. In compact mode the state can therefore depend on an unchecked output during replay. Once the forward pass begins, a failure poisons that verifier. Recovery must start from authenticated state. A successful step advances the token chain and keeps the key/value cache and recurrent state for the next step.

#counterexample-box(
  "The last input has the wrong sign",
  [The tiny Bonsai test proves the altered head input from the opening example. The projection verdict `AuditableSpotCheckProjections` succeeds. The payment gate refuses that verdict. Replay of the altered generation fails, while two honest steps pass through both full and compact replay with the same `VerifiedReplay` verdicts and final chain.],
  src: "dreggference-node/src/bonsai_engine.rs · stapled_four_russians_and_vrf_bonsai_tiny_test_end_to_end_and_payword_gate",
)

The portable nonlinear functions fix reduction and evaluation order for `exp`, `ln`, `softplus` and `sin_cos`. A related facility for `bf16` products illustrates why the ordering matters. `ziv_canonical_bf16_matmul` accepts a fast accumulation when its certified error interval lies inside one rounding cell and falls back to a 640-bit Kulisch accumulator near a midpoint. `ziv_cross_hardware_bit_deterministic` in `ZivCanonicalMatmul.lean` establishes agreement under the error bounds (#link(<appD-numerics>)[Appendix D]). The registered PTQ1 products above use their own integer rule.

== Replaying the draw

A correct distribution still leaves a choice of draw. For positive temperature $theta = "temperature_q16" / 65536$, `quantize_logits_to_vrf_probs` subtracts the largest logit, divides by $theta$ and uses the portable exponential. In the ordinary finite case it assigns integer masses

$ d_i = (l_i - max_j l_j) / theta, quad
w_i = cases(0 & d_i < -700, exp(d_i) & "otherwise"), quad
m_i = "round"(2^32 w_i / sum_j w_j). $

Rounding the masses individually means the verifier must use their actual sum. At temperature zero the greedy winner gets all $2^32$ units. Each internal node of a Merkle-sum tree commits to both children's hashes and masses. Replay derives the masses itself and checks the root and total.

The draw uses the client nonce, a server nonce checked against its prior commitment, the model and step-chain binding, temperature, probability root, total mass and step index. `stapled_vrf_binding_digest` excludes prover-selected proof encodings. Otherwise equivalent proofs could give a worker extra draws. The server has to commit before learning the client's fresh randomness for that protection to hold. The inverse-CDF protocol uses rejection sampling on 128-bit hash outputs to obtain $u_t$ uniform on $[0,sum_i m_i)$ under the random hash model. A worker can still withhold a reply.

For token $j$, summing left siblings along the opened path gives $c_"lo" = sum_(i<j) m_i$. The verifier checks $m_j>0$ and $c_"lo" <= u_t < c_"lo" + m_j$. With a non-power-of-two vocabulary, a second opening at the last real leaf checks that all right siblings there are canonical zero-mass subtrees.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let lx = (0.9, 2.65, 4.4, 6.15, 7.9, 9.65, 11.4, 13.15)
    let masses = ("3", "1", "4", "1", "5", "0", "0", "0")
    let lw = 0.72
    // leaves
    for (i, x) in lx.enumerate() {
      let is-pad = i >= 5
      let is-tok = i == 2
      let is-bnd = i == 4
      let fillc = if is-tok { rgb("#d6e4f2") } else if is-bnd { rgb("#f8e6cf") } else if is-pad { luma(240) } else { white }
      let st = if is-pad { (paint: luma(140), thickness: 0.6pt, dash: "dashed") } else if is-tok { 1.0pt + rgb("#1f4e78") } else if is-bnd { 1.0pt + rgb("#9c5a12") } else { 0.6pt + luma(70) }
      rect((x - lw, 0), (x + lw, 0.62), radius: 0.08, fill: fillc, stroke: st)
      content((x, 0.31), text(size: 7.2pt)[#if is-pad [pad 0] else [$p_#i = #masses.at(i)$]])
      content((x, -0.25), text(size: 6.6pt, fill: luma(80))[leaf #i])
    }
    // level 1
    let l1 = ((1.775, "4"), (5.275, "5"), (8.775, "5"), (12.275, "0"))
    for (j, (x, s)) in l1.enumerate() {
      let st = if j == 3 { (paint: luma(140), thickness: 0.6pt, dash: "dashed") } else { 0.6pt + luma(70) }
      rect((x - 0.62, 1.35), (x + 0.62, 1.9), radius: 0.08, fill: if j == 3 { luma(240) } else { white }, stroke: st)
      content((x, 1.62), text(size: 7.2pt)[$Sigma = #s$])
      line((lx.at(2 * j), 0.62), (x, 1.35), stroke: 0.5pt + luma(110))
      line((lx.at(2 * j + 1), 0.62), (x, 1.35), stroke: 0.5pt + luma(110))
    }
    // level 2
    let l2 = ((3.525, "9"), (10.525, "5"))
    for (j, (x, s)) in l2.enumerate() {
      rect((x - 0.62, 2.6), (x + 0.62, 3.15), radius: 0.08, fill: white, stroke: 0.6pt + luma(70))
      content((x, 2.87), text(size: 7.2pt)[$Sigma = #s$])
      line((l1.at(2 * j).at(0), 1.9), (x, 2.6), stroke: 0.5pt + luma(110))
      line((l1.at(2 * j + 1).at(0), 1.9), (x, 2.6), stroke: 0.5pt + luma(110))
    }
    // root
    rect((7.025 - 1.9, 3.85), (7.025 + 1.9, 4.45), radius: 0.1, fill: rgb("#eaf0f6"), stroke: 0.8pt + rgb("#1f4e78"))
    content((7.025, 4.15), text(size: 7.4pt, weight: "bold")[root: prob\_root, $Sigma = 14$])
    line((3.525, 3.15), (7.025, 3.85), stroke: 0.5pt + luma(110))
    line((10.525, 3.15), (7.025, 3.85), stroke: 0.5pt + luma(110))
    // annotations
    content((2.0, 3.6), box(width: 3.4cm, {
      set par(justify: false, leading: 0.4em)
      text(size: 6.8pt, fill: rgb("#1f4e78"))[token 2 path: left sibling $Sigma = 4 => c_"lo" = 4$, $c_"hi" = 8$; $u_t = 6$ lands inside]
    }))
    content((12.4, 3.65), box(width: 3.6cm, {
      set par(justify: false, leading: 0.4em)
      text(size: 6.8pt, fill: rgb("#9c5a12"))[boundary opening at leaf 4: right siblings leaf 5 and node $[6, 7]$ must be zero-mass canonical padding]
    }))
  }),
  kind: image,
  supplement: [Figure],
  caption: [Merkle-sum tree for a five-token vocabulary padded to eight leaves. The uniform draw $u_t$ picks the token whose cumulative interval contains it; the boundary opening proves that padding carries no mass.],
) <fig-vrf-tree>

#example-box("Checking one draw by hand")[
  Let the integer masses be $(3, 1, 4, 1, 5)$, so `total_mass` is 14, and pad to eight leaves (@fig-vrf-tree). The cumulative intervals are $[0, 3)$, $[3, 4)$, $[4, 8)$, $[8, 9)$ and $[9, 14)$. Suppose the hash gives $u_t = 6$. The prover claims token 2 and opens leaf 2 with mass 4. Its siblings are leaf 3 ($Sigma = 1$, on the right), node $[0, 1]$ ($Sigma = 4$, on the left) and node $[4, 7]$ ($Sigma = 5$, on the right). The verifier sums the left siblings to get $c_"lo" = 4$, sets $c_"hi" = 4 + 4 = 8$, and checks $4 <= 6 < 8$. Recomputing the root from the path must give mass 14 and `prob_root`. The boundary opening at leaf 4 checks that leaf 5 and node $[6, 7]$ are zero-mass canonical subtrees. Had the prover tried to insert mass 2 at padding leaf 6, the root mass would read 16 and the boundary check would refuse.
]

=== The cost of a complete check

In the `verified_purchase` example the buyer paid for a sampled pass from locally recovered auction proceeds. Two registered one-token jobs with a warm row cache took 271 and 275 seconds on the same CPU host, including funding, generation, proof checks, replay and acknowledgment. The worker claim and withdrawal ran separately. Those clocks measure the purchase through acceptance. A second verifier needs authentic pins, the prompt, the agreed sampling context, the prior state or a way to reconstruct it, and the retained proof bytes. A token ID or a payment record by itself carries very little of that information.

The native `paid-inference` tool also pairs a local worker with a replaying buyer. `check` validates configuration offline. `start` and `resume` keep the controller checkpoint under an independently retained pin. The tool reads a trusted non-mainnet RPC and requires an external wallet to fund its channel. Collection and refund preparation produce packages for separate submission. The deployment and the ordering of spends remain distinct questions from proof validity. See `docs/notes/market-native.md` and `docs/notes/paid-inference-cli.md` for the two procedures.

== Sharing a weight evaluation across positions

The registered service's `stapled` profile uses per-matrix `Standard128` OuterLab71 openings. To see where time goes, isolate the projection. Suppose the same matrix acts on $T$ rows. Zero-pad each dimension to a power of two and write a tilde for multilinear extension. Bind $X$ and $Y$ before drawing token and output points $bold(r)_t, bold(r)_n$ in the degree-five extension of $FF_p$. If $d=ceil(log_2 K)$, the claim is

$ tilde(Y)(bold(r)_t, bold(r)_n) = sum_(k in {0,1}^d)
 tilde(X)(bold(r)_t, k) tilde(W)(bold(r)_n, k). $

Each inner variable contributes degree at most two. In a round the prover sends a quadratic by its values at $0,1,2$. The first two must sum to the current claim. Evaluating at a fresh challenge gives the next claim. After $d$ rounds the verifier checks one product of evaluations at $bold(r)_k$ (#link(<appB-sumcheck>)[Appendix B]). Even 64 positions have produced only one weight claim. An auditor holding the model can evaluate it directly with `verify_batched_prefill_four_russians_open_weight`. The other option below is to open a joint checkpoint.

A prefill supplies many rows naturally. Drafted continuations can also supply a batch provided a separate procedure checks the causal prefix and discards everything after the first disagreement. This prefix check is an additional obligation.

=== Four Russians with group scales

The prover repacks four successive *output rows* at a fixed input column into one base-three index. A byte can represent all 81 combinations. For strip $m$ and input group $g$ define $e_i = "eq"(bold(r)_n,4m+i) M_(4m+i,g)$, using zero for padding. An 81-entry table of all $sum_(i=0)^3 t_i e_i$ with $t_i in {-1,0,1}$ serves all 128 columns in this group.

#pseudocode("Evaluating all columns of one scaled group")[
  acc[0..128] = 0\
  for each batch of at most seven strips:\
  #h(1.2em);for each strip m in the batch:\
  #h(2.4em);e[i] = eq(r\_n, 4m+i) \* M[4m+i, g] for i in 0..4\
  #h(2.4em);lut = all 81 signed sums of e\
  #h(2.4em);for j in 0..128: acc[j] += lut[packed[m][128g+j]]\
  #h(1.2em);reduce the five limbs of each accumulator modulo p\
  return acc
]

A reduced limb plus seven additions fits in an unsigned 64-bit word because $8p < 2^64$. For unscaled trits the same table serves *every* column of a strip. With group scales, reusing a table across group boundaries would change the answer. `eval_w_mle_four_russians` implements both loops in `bonsai-model/src/four_russians_sumcheck.rs`.

#example-box("Exact dyadic scale and one packed byte")[
  The `f16` bit pattern `0x2E66` has sign 0, exponent field $01011_2 = 11$, and fraction $1001100110_2 = 614$. The integer rule gives $M = (1024 + 614) dot 2^(11 - 1) = 1638 dot 1024$, or 1,677,312, and $M dot 2^(-24) = 0.0999755859375$ is exactly the value the `f16` encodes. A strip whose four trits for column $k$ are $(+1, 0, -1, +1)$, read as base-3 digits $(2, 1, 0, 2)$ with $-1, 0, +1 |-> 0, 1, 2$, packs to index $2 + 1 dot 3 + 0 dot 9 + 2 dot 27 = 59$. The kernel reads $"LUT"[59] = e_0 - e_2 + e_3$, one addition per column per strip.
]

*How to read the figures.* The prefill and per-matrix timings below come from an earlier edition of this manual. No raw run log accompanies them in the repository. They illustrate the comparison, but cannot establish current performance.

At $T = 64$ the earlier table gives open-weight proving times of `7.21 ms` on the `2048 × 2048` attention shape and `15.58 ms` on the `6144 × 2048` MLP shape. It gives verification times of `7.18 ms` and `15.55 ms` respectively. Against the reported native GEMV cost of the same 64 tokens ($64 times 0.670 = 42.9$ ms for attention, $64 times 2.624 = 167.9$ ms for the MLP), proving added 16.8% and 9.3%. The auditor must hold the weights for this comparison.

=== The self-adjoint Hadamard path

The field model of `Ternary-Bonsai-2.5-27B` rotates activations using $z = (1 / 32)(I times.o H_(1024))(s dot.o x)$, where $s$ is a sign vector and $H_(1024)$ is ten stages of Walsh–Hadamard butterflies $(a, b) |-> (a + b, a - b)$. A prover that commits every butterfly wire would pay for ten extra layers per projection. `prove_bonsai_public_optic` (`dsig-hypergraph/src/ternary_bonsai.rs`) relies instead on $H_(1024)^top = H_(1024)$. It pulls the output cotangent $"eq"(bold(r)_"out", dot)$ back through the `g128` scales ($N K / 128$ multiplications, $128 times$ fewer than $N K$), scatters it across the trits with bit-mask loops (additions and subtractions only), and then applies the same ten butterfly stages and $32^(-1) dot s$ to the cotangent. The proof ends in one WHIR opening on $x$, with zero butterfly multiplications, zero trit multiplications and zero committed butterfly wires. The same file has a committed-weight variant (`prove_bonsai_witness_trits`) that checks the cubic trit constraint by the sum $sum_e "eq"(tau, e) W(e)(W(e) - 1)(W(e) + 1) = 0$. Including the equality factor gives degree four in each round. `panzk-zkvm/src/zkml_oracle.rs` uses the public optic as a third-party caveat discharge, optionally chained into an `Optic + Shout` lookup step for the nonlinearity (#link(<appB-lookups>)[Appendix B.3]).

This transform example uses generated weights and operates in a field. The node rounds after rotation. Omitting that quantizer changes the statement even if every butterfly is exact.

== A verifier without the weight file

For one matrix at $T=1$, the earlier manual reports 355 ms to prove and 38.3 ms to verify for attention, 998 ms and 69.6 ms for the MLP, including the projection proof. A checkpoint lets one proximity proof serve several projection claims. It changes both the commitment and what the verifier must have in hand.

=== One table for a set of projections

`WhirModelCheckpoint` (`four_russians_sumcheck/whir.rs`) lays a chosen set of projections into one multilinear table over $FF_(p_(61))$. Each cell holds the effective dyadic weight $T[r, k] dot M[r, floor(k / 128)]$, so the separate degree-3 scale-product sumcheck disappears. `TableLayout::plan` places matrices largest first, each in a power-of-two slot aligned to its own size. Cell $(r, c)$ of slot $i$ sits at index $"offset"_i + r dot 2^("col_vars") + c$. A claim on matrix $i$ at $(bold(r)_n, bold(r)_k)$ is therefore a claim on the table at the point $[bold(r)_k, bold(r)_n, "bits"("offset"_i >> "vars"_i)]$, with the slot's high variables fixed to constants. The lifted WHIR plan splits the table into eight rows under one 50-byte root (#link(<appB-rs-whir>)[Appendix B.2]). That root selects points outside the domain. The 32-byte `WhirCheckpointPublic::digest` binds the layout, root and rows' values at those points. Anyone with the weights and layout can recompute the checkpoint.

#figure(
  bitfield-ruler(
    (
      (16, [mlp 6144 × 2048], [rows padded to $2^(13)$; slot $2^(24)$], rgb("#d6e4f2")),
      (4, [attn], [], rgb("#f8e6cf")),
      (12, [zero cells], [outside every slot], luma(235)),
    ),
    unit-name: "Mi cells",
  ),
  kind: image,
  supplement: [Figure],
  caption: [`TableLayout` of the benchmark checkpoint: both Bonsai-2B shapes in one $2^(25)$-cell table. The MLP slot sits at offset 0 and the attention slot at $2^(24)$, so an attention claim fixes table variables 22, 23 and 24 to $(0, 0, 1)$.],
) <fig-table-layout>

#example-box("Mapping a claim into the joint table")[
  The MLP matrix has $N = 6144$ rows, padded to $2^(13)$, and $K = 2048 = 2^(11)$ columns. Its 24 variables occupy a slot at offset 0. The attention matrix has $2^(11) times 2^(11)$, 22 variables, and is placed at offset $2^(24)$. Then $"offset" >> 22 = 4 = 100_2$, so table variables $22, 23, 24$ are fixed to $(0, 0, 1)$. An attention claim $tilde(W)_"attn" (bold(r)_n, bold(r)_k)$ becomes the table claim at $(bold(r)_k [0..11], bold(r)_n [0..11], 0, 0, 1)$. An MLP claim fixes only variable 24 to $0$. Both land in the same opening, so the block pays for one proximity proof however many projections it contains. The test suite checks the mapping against `eval_w_mle_point` for four matrices, including ragged shapes, with and without scales.
]

#figure(
  diagram(
    spacing: (14pt, 16pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#f5f8fc"), inset: 5pt, corner-radius: 4pt, width: 92pt)[
      #set par(justify: false, leading: 0.42em)
      *Float draft*\
      #text(size: 7pt)[speculative decode drafts $T$ tokens; prefill rows $X_(T times K)$]
    ],
    node((1, 0), fill: rgb("#eef4fa"), inset: 5pt, corner-radius: 4pt, width: 104pt)[
      #set par(justify: false, leading: 0.42em)
      *Sumcheck per projection*\
      #text(size: 7pt)[$tilde(Y)(bold(r)_t, bold(r)_n) = sum_k tilde(X)(bold(r)_t, k) tilde(W)(bold(r)_n, k)$; 81-LUT kernel]
    ],
    node((2, 0), fill: rgb("#fdf8f2"), inset: 5pt, corner-radius: 4pt, width: 98pt)[
      #set par(justify: false, leading: 0.42em)
      *Weight claims*\
      #text(size: 7pt)[one $tilde(W)_i (bold(r)_n, bold(r)_k)$ per projection, placed in the joint table by its layout]
    ],
    node((3, 0), fill: rgb("#f3f7ee"), inset: 5pt, corner-radius: 4pt, width: 92pt)[
      #set par(justify: false, leading: 0.42em)
      *One WHIR opening*\
      #text(size: 7pt)[row values per claim, one set of rounds for the whole batch]
    ],
    node((1, 1), fill: rgb("#fcf6f6"), inset: 5pt, corner-radius: 4pt, width: 104pt)[
      #set par(justify: false, leading: 0.42em)
      *Activation binding*\
      #text(size: 7pt)[_Opened_: hashed tables shipped; _WhirCommitted_: one ZK-WHIR commitment, opened at $(bold(r)_t, bold(r)_k)$ and $(bold(r)_t, bold(r)_n)$]
    ],
    node((3, 1), fill: rgb("#eaf0f6"), inset: 5pt, corner-radius: 4pt, width: 92pt)[
      #set par(justify: false, leading: 0.42em)
      *Verifier*\
      #text(size: 7pt)[checks both openings against the claims and the pinned checkpoint]
    ],
    edge((0, 0), (1, 0), "->"),
    edge((1, 0), (2, 0), "->"),
    edge((2, 0), (3, 0), "->"),
    edge((1, 0), (1, 1), "->"),
    edge((1, 1), (3, 1), "->", label: text(size: 6.8pt)[2 evals / projection]),
    edge((3, 0), (3, 1), "->"),
  ),
  kind: image,
  supplement: [Figure],
  caption: [Joint-opening pipeline. Every projection of a prefill block contributes one weight claim, and all of them are discharged by a single transparent opening of the checkpoint, whose transcript is chained into the outer sumcheck transcript.],
) <fig-gear3-pipeline>

The prover chains the weight opening into the outer sumcheck transcript. Activations have two modes. In `Opened` mode they travel with the proof and are hashed under `ACTIVATION_COMMIT_DOMAIN`. In `WhirCommitted` mode every $X$ and $Y$ table of the block goes into one zero-knowledge WHIR commitment, absorbed before any challenge, and the activation opening covers two claimed evaluations per projection. The sumcheck round messages remain visible, exposing $O(log K)$ field elements per projection. Hiding the tables alone therefore falls short of zero knowledge.

#counterexample-box(
  "A forged scale under an honest checkpoint",
  [One test gives the prover a forged group scale, then makes its transcript absorb the *honest* checkpoint digest. Every sumcheck round is internally consistent, so `RoundSumMismatch` never fires. The forgery surfaces only as `WeightOpeningMismatch` when the single WHIR opening is checked against the honest checkpoint. The same forgery is caught by the open-weight auditor. Separately, a forged output in batch slot 13 is rejected in all four mode combinations, and editing $y_(13)$ after the fact in the opened tables yields `InitialClaimMismatch`.],
  src: "hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir/tests.rs",
)

The test `vrf_inverse_cdf_boundary_tamper_after_batched_block_is_rejected` uses a separate sampler demonstration bound to the block transcript. It catches a changed boundary leaf or sibling, a missing boundary proof, a shifted interval and a different transcript.

=== Historical batching costs

The table and proof sizes below reproduce the text of manual revision `e239972f29`. That revision contains no benchmark output. The test `bench_three_gear_batched_prefill` in `bonsai-model` exercises these shapes, but the figures predate lifted openings and the change of commitment labels. Proving and checking exclude computing the supplied products. The manual describes a benchmark with `--release` on a 12-core desktop CPU (P-cores only, AVX2). It uses Bonsai-2B shapes with synthetic `PTQ1_0` effective weights (random trits and `f16` group-128 scales), and both matrices share one $2^(25)$-cell checkpoint. Prove and verify times are separate minima over five runs. GEMV is the average per token. Commitment and per-matrix comparison times are single measurements, all in milliseconds. Machine load rose during the last rows. The one-time checkpoint commit took `4,836 ms`, against `254 ms` and `645 ms` for the two per-matrix commits.

#{
  set text(size: 7.6pt)
  manual-table(
    (34pt, 18pt, 42pt, 36pt, 38pt, 40pt, 46pt, 1fr, 54pt),
    [*Matrix*], [*$T$*], [*GEMV ms/tok*], [*Open prove*], [*Open verify*], [*WHIR prove*], [*WHIR verify (opened)*], [*WHIR bytes (weight opening)*], [*WHIR + ZK acts verify*],
    [attn], [1], [0.921], [2.00], [2.27], [10,888], [6.62], [561,869 (527,594)], [7.64],
    [attn], [16], [1.214], [4.15], [4.26], [11,326], [7.89], [1,053,339 (527,544)], [8.32],
    [attn], [64], [0.670], [7.21], [*7.18*], [11,261], [*11.82*], [2,624,653 (525,994)], [*9.82*],
    [mlp], [1], [3.719], [6.80], [5.45], [11,483], [7.04], [592,237 (525,194)], [7.82],
    [mlp], [16], [3.459], [10.76], [10.83], [11,411], [9.49], [1,576,577 (526,494)], [9.59],
    [mlp], [64], [2.624], [15.58], [*15.55*], [10,998], [*17.51*], [4,721,605 (525,794)], [*9.77*],
  )
}

The reported open-weight proof sizes at $T = 64$ are `2,098,659 B` (attention) and `4,195,811 B` (MLP), dominated by the shipped activations. With ZK-WHIR committed activations, the checkpoint proofs are `732,458 B` and `792,880 B` per block, and the prover takes `11,636 ms` and `12,269 ms`. A joint block covering attention and MLP at $T = 64$ each, with two sumchecks and one weight opening, proves in `11,429 ms` and verifies in `22.95 ms` with opened activations, at `6,819,875 B`.

The two benchmark inputs are generated independently. A joint opening authenticates both uses of the table. No link between the two activation traces follows from that fact. The 9.77 ms cell covers one synthetic MLP at 64 positions, with the products already supplied. The verifier with open activations spends more time hashing and evaluating the tables as the batch grows. With committed activations the prover still opens the $2^25$-cell checkpoint and keeps gigabytes of state. At the $2^30$-cell implementation limit, even four padded $17408 times 5120$ matrices of a 27B model fill a checkpoint.

A succinct proof of the sampled generation would also have to rule out the negated head input. It would need to enforce the shared normalized feed-forward input, the rounded SiLU product, the rotation and quantization at the down matrix, the residual and every state transition through the vocabulary head. Bounds on a floating approximation would have to guarantee identical integer masses. Changing a single mass can change the tree root and hence the draw.

=== A release read one tile at a time <sec-segmented-release>

A checkpoint table holds every matrix it commits, so its prover needs memory in proportion to the model. `segmented` cuts each matrix into row tiles instead and commits to the release with a Merkle tree over the tiles. A leaf fixes the matrix (layer, slot, expert), its shape and tiling, the tile's place, a digest of its blocks under the name of their format, a bound on its weights, and any optional WHIR or tensor ZODA commitments. The protocol is `dsig-projection`'s and takes any packed format that can fold a tile's rows: `PTQ1_0` here, and `MXFP4` below.

Split the row point as $bold(r)_n = (bold(r)_"lo", bold(r)_"hi")$, with $bold(r)_"lo"$ the variables inside a tile. Then
$ tilde(W)(bold(r)_n, bold(r)_k) = sum_i "eq"(bold(r)_"hi", i) thin tilde(W)_i (bold(r)_"lo", bold(r)_k), $
so one sumcheck covers the projection, the proof carries one value per tile, and prover and verifier each hold one tile at a time. The verifier can recompute each tile's value from published bytes, check a WHIR opening, or check sampled strips of its prime-field tensor commitment.

Manual revision `55e60b7ef4` describes the following release, tile and routing comparisons without a run log. Its `segmented_release gguf` example used the 5.9 GB Ternary-Bonsai-2.5-27B file. It covered every `PTQ1_0` projection of the 64 trunk layers and the output head (401 matrices, 25,598,361,600 weights, 10,021 tiles of at most $2^22$ padded cells). For one token, with the verifier recomputing from the bytes, the manifest took 115 s, all proofs 163 s, all checks 163 s. The proofs total 2,469,518 bytes and the activations 56 MB at eight bytes each. The process, holding prover and verifier, peaked at 109 MiB. A layer took about 2 s each way, and layer 0 at 64 tokens took 2.0 s and 2.1 s. The 24-thread workstation was shared, at a load of 33 to 65, so the times include contention. The weights are real and the activations are generated 8-bit integers.

Opening every tile separately is expensive. By the same account, a tile of $2^22$ cells took 0.5 s to commit and 2.0 s to open, with a 394 KB proof on a 16-thread server. At that rate the 10,021 tiles would take about 7 hours to commit and open and 3.9 GB of proof, so a verifier who can read the release should recompute. These proofs cover the projections. The activations between them are inputs, and the nonlinear steps that produce them are checked elsewhere or not at all.

A mixture-of-experts router needs one more argument. Rank experts by logit, ties to the smaller index. For $k > 0$, a set $S$ of $k$ distinct experts is the top $k$ exactly when some $t in S$ makes all $E$ integers $(g_e - g_t) E + (t - e)$ for $e in S$, and $(g_t - g_e) E + (e - t) - 1$ otherwise, nonnegative (`threshold_characterizes_topK`), and that set is unique (`topK_routing_sound`). The verifier checks the logits as a projection, checks each token's $E$ integers, and then checks only the experts used. In that comparison with generated weights and $E = 128$, one token at the shape of Qwen3-30B-A3B ($k = 8$, $2048 times 768$) proved in 43.5 ms against 850 ms for all experts, and one at the shape of Llama 4 Maverick (one shared and one routed expert, $5120 times 8192$) in 334 ms against 22.2 s. Each covers the router and the two projections of an expert that read its input. The saving is per distinct expert: eight tokens at the first shape used 54 experts and saved a factor of 3.

=== A single opening for a group

A verifier without the weight file can pin a 32-byte group digest (`segmented::folded`). It covers the lifted WHIR root, the out-of-domain row values and a sorted roster of matrix names, dimensions, tile sizes and scale bounds. The publisher computes it from the intended weights. The verifier must get this digest independently of the proof. A group can contain the whole roster or a particular routed set. Changing the roster changes the digest.

Consider 768 rows. The first 512 have high bit zero. The remaining 256 have high bits 10. Each range is a Boolean subcube. Split both dimensions this way, then place the rectangles largest first in a single table. Each rectangle starts at a multiple of its size, so the high bits of its offset select it. Each projection sumcheck leaves one equation. Weight each rectangle's evaluation by the equality factors of its fixed row and column bits, then add. The result must be the weight evaluation in that equation. One WHIR opening checks all the rectangle evaluations at their respective points.

The prover reads the source by tile and holds a codeword for the group. It may reuse that checkpoint across batches. The verifier needs the public activations. For a routed block it recomputes top-$k$ from the router logits and checks the projections for exactly those experts. When supplied, down-projection inputs are public too. The proof covers the matrix products. The nonlinear step producing those inputs and the final weighted combination need separate checks.

Manual revisions `bb987872a1` and `b924030eb3` give the following figures for the earlier, plain WHIR groups. Neither includes a run log for the times or byte counts. On `blk.3.attn_k.weight` from the 27B file, the two tile openings together with the sumcheck cost 787,536 bytes. With one group opening the proof was 433,578 bytes and took 9.46 ms to decode and verify. A generated Qwen3-30B-A3B shape with one token, 128 logits and eight selected experts used a precommitted group of 25 matrices (router, gate, up and down). Its proof was 627,864 bytes and took 19.37 ms to decode and verify, with another 295,936 bytes of public activations. The example `segmented_release` runs these checks in modes `layer` and `qwen-group`. Use `proof_bytes_bound` on shapes and projection names for the current format.

For one token at layer 0 of the 27B file, the second revision reports one proof covering the six `PTQ1_0` projections (382,730,240 weights across 150 tiles). The proof took 901,696 bytes, including 890,710 bytes for WHIR. The verifier decoded and checked it in 43.04 ms using the 32-byte pin and 843,776 bytes of public activations. The bound including Merkle siblings was 934,296 bytes. On a shared workstation, committing the $2^29$ table took 322.5 s and proving took another 399.7 s. Peak process memory was 26.7 GiB. In that comparison the group saved verifier bandwidth at a substantial cost in prover memory.

=== The steps between the products <sec-moe-receipt>

`dreggference-moe-verify` closes the gap for a network of routed blocks with `MXFP4` weights. The network is a program that asks for matrix products and computes the rest itself, in integers with every rounding fixed. The prover computes the answers using the weights. The verifier runs the same program, answers from the receipt and keeps each answer as a claim. Its routes, norms, SiLU values, gates and residuals are its own, and the input of each product is what its own run makes of the products before. If the claims are the weights' products, its outputs are the network's (`Receipt.replay_exact`). The claims are then proved as above, by tiles or by one opening of each group.

An `MXFP4` block is 32 elements of four bits and a scale $2^(b - 127)$. Twice an element is an integer of magnitude at most 12. For a nonzero block the decoder requires $103 <= b <= 131$, so every weight is integral in units of $2^(-25)$. An all-zero block still excludes $b = 255$. The verifier bounds each claimed magnitude and the product of input maximum, width and weight bound strictly below $floor(p / 2)$. Thus equal residues give equal integers (`Mxfp4.residue_is_integer`).

The rows of one proof may belong to different requests. For a batch of independent requests the sumcheck starts at one random point of the product table. The prover folds a matrix's rows once for the batch. Tables that differ anywhere agree on at most $n |E|^(n-1)$ of the $|E|^n$ points (`Window.window_bound`). The SolanaSquared gate test `a_window_of_sixteen_settles_by_one_receipt` does this for a demonstration withdrawal screen.

The verifier takes the initial rows separately and reconstructs the intermediate activations from the products in the receipt. This is for public weights. If the rows of $X$ span the input space over the rationals, $X$ and $X W^top$ determine $W$ (`PublicRows.rows_determine_weights`). The blocks have no attention.

== Making public weights available

Before an auditor can rerun any of these checks, someone must serve the release. A file hash tells a downloader when it has the right bytes. A Merkle root adds range authentication. Neither arrangement by itself gives a short evaluation proof for a multilinear extension or a way to recover withheld pieces. Storing a multi-gigabyte ternary model in a prunable transaction history leaves future readers dependent on archives.

`TensorZoda` explores a different publication format. A publisher encodes the weights for recovery and samples the encoded data for both availability and evaluation. This combines two uses of a commitment. It still costs storage, bandwidth and computation. The registered GGUF buyer above uses the pinned file and ordered commitments. The following construction is independent of that purchase.

=== The tensor ZODA commitment

`TensorZoda` (`dsig-binfield/src/zoda.rs`, after ePrint 2025/034 and the follow-up *The Accidental Computer*, ePrint 2025/918) combines encoding and evaluation. Treat the data as a matrix $tilde(X) in "GF"(2^64)^(n_r times n_c)$ with $n_r = 2^(k_r)$ and $n_c = 2^(k_c)$. Encode it twice with the additive Lin–Chung–Han Reed–Solomon code on the `BinPcs` coset domains (#link(<appB-rs-whir>)[Appendix B.2]): column-wise by a code $G$ of length $m_r = 2^(k_r + R_r)$, and row-wise by $G'$ of length $m_c = 2^(k_c + R_c)$. Encoding produces three matrices.
$ X_"enc" = G tilde(X) quad (m_r times n_c), quad quad Y_"enc" = tilde(X) G'^top quad (n_r times m_c), quad quad Z = G tilde(X) G'^top quad (m_r times m_c). $
Each is committed into a 48-byte addressed Merkle tree with its own tree identifier (`TREE_ZODA_X = 0xD0`, `0xD1`, `0xD2`). The commitment $(r t_x, r t_y, r t_z)$ is exactly `144 B` (`ZODA_COMMITMENT_BYTES`). It involves no pairings and no verifier challenge, so it can be frozen into a block header before any proof work begins.

The field decides what an evaluation is good for. The binary code recovers packed bytes. Its multilinear extension differs from the effective weight polynomial over $FF_p$. For a tile of 573,440 bytes, the earlier manual (`55e60b7ef4`) reports `segmented_release zoda` sizes of 1.19 MB at `Das80`, 1.83 MB at `Das128` and 3.15 MB at `Qrom128`.

For a projection, `Manifest::build_fp_zoda` commits the effective weight table, including the exact group scales and zero padding. `FpTensorZoda` encodes each axis at rate $1/4$ by evaluating the entries as coefficients on a multiplicative coset over $FF_p$. The three addressed TurboSHAKE256 roots cost 150 bytes per tile. Any quarter of the authenticated rows or columns suffices to recover the effective weights. They need not determine the original file encoding.

`TileAuth::FpZoda` checks both partial evaluations over `Ext5`, the sampled strips, their re-encodings and intersections. The resulting value is exactly the sumcheck's tile evaluation. The verifier can skip the GGUF download, though the strips themselves can be large. On the first tile of that 27B key projection manual revision `bb987872a1` reports a 13.71 MB `Das80` sample for `fp-zoda`. No raw output accompanies either set of sample sizes. Use a fresh verifier challenge for a separate availability audit.

`Dsig.Infer.FpTensorZoda` specializes the identity below and bounds the sum of the two miss probabilities and the field term for each axis up to $2^24$ data cells. With 196, 312 or 644 independent draws per axis the respective bounds are $2^(-80)$, $2^(-128)$ and $2^(-265)$. The last is the round-by-round budget for `Qrom128`. The calculation assumes uniform sampling and leaves the hash and Fiat–Shamir analysis separate.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let c = 0.44
    let ox = 0.6
    let oy = 0.4
    // 8x8 grid: rows 0..7 top to bottom, cols 0..7 left to right
    for i in range(8) {
      for j in range(8) {
        let col = rgb("#eaf0f6")
        let x0 = ox + j * c
        let y0 = oy + (7 - i) * c
        rect((x0, y0), (x0 + c, y0 + c), fill: col, stroke: 0.3pt + luma(150))
      }
    }
    // sampled rows S = {2, 6}, sampled cols S' = {1, 5}
    for i in (2, 6) {
      let y0 = oy + (7 - i) * c
      rect((ox, y0), (ox + 8 * c, y0 + c), stroke: 1.1pt + rgb("#8a2424"))
    }
    for j in (1, 5) {
      let x0 = ox + j * c
      rect((x0, oy), (x0 + c, oy + 8 * c), stroke: (paint: rgb("#1f4e78"), thickness: 1.1pt, dash: "dashed"))
    }
    for i in (2, 6) {
      for j in (1, 5) {
        circle((ox + j * c + c / 2, oy + (7 - i) * c + c / 2), radius: 0.085, fill: black)
      }
    }
    // labels
    content((ox + 4 * c, oy + 8 * c + 0.28), text(size: 7.4pt, weight: "bold")[encoded columns of $Z$])
    content((ox - 0.35, oy + 4 * c), angle: 90deg, text(size: 7.2pt)[encoded rows of $Z$])
    content((ox + 4 * c, oy - 0.3), text(size: 7.2pt, fill: luma(60))[$Z = G tilde(X) G'^top$, $m_r times m_c$ (rate $1 / 2$ shown)])
    content((ox + 8 * c + 0.45, oy + (7 - 2) * c + c / 2), text(size: 7pt, fill: rgb("#8a2424"))[$S$])
    content((ox + 8 * c + 0.45, oy + (7 - 6) * c + c / 2), text(size: 7pt, fill: rgb("#8a2424"))[$S$])
    // right-hand explanation panel
    let px = 5.2
    rect((px, 0.35), (15.4, 4.05), radius: 0.12, fill: rgb("#f5f8fc"), stroke: 0.6pt + rgb("#c5d5e6"))
    content((px + 5.1, 2.2), box(width: 9.8cm, {
      set par(justify: false, leading: 0.5em, spacing: 0.6em)
      set text(size: 8pt)
      [*Commitment* `(rt_x, rt_y, rt_z)` = `144 B`: rows of $X_"enc"$ under $r t_x$, columns of $Y_"enc"$ under $r t_y$ and rows of $Z$ under $r t_z$.\
       *Sampling.* Re-encode rows opened under $r t_x$ (red) and columns under $r t_y$ (dashed). Check the rows under $r t_z$ and compare at the dots.\
       *Fusion.* With $g_r = "eq"(bold(r)_"col", dot)$ and $g'_(r') = "eq"(bold(r)_"row", dot)$ the prover sends $y_r = tilde(X) g_r$ and $w_(r') = tilde(X)^top g'_(r')$. The checks $X_("enc", S) g_r = (G y_r)_S$, $(Y_("enc", S'))^top g'_(r') = (G' w_(r'))_(S')$ and $g'^top_(r') y_r = w^top_(r') g_r$ leave the verifier holding $tilde(X)(bold(r)_"row", bold(r)_"col")$.]
    }))
  }),
  kind: image,
  supplement: [Figure],
  caption: [Tensor ZODA as a two-dimensional code. One set of sampled rows and columns serves both purposes. It samples for withholding and with equality-tensor check vectors yields an authenticated multilinear evaluation of the committed matrix without a second commitment.],
) <fig-tensorzoda>

A light client draws $s$ row and $s'$ column indices with replacement. The proof opens each distinct index once. The client checks membership, re-encodes each row and checks it against $r t_z$, then checks the re-encoded columns at the crossings. For a fixed set of at least $q$ withheld rows, each independent uniform row draw hits it with probability at least $q / m_r$. All $s$ draws miss with probability at most $(1 - q / m_r)^s$.

The *Accidental Computer* observation is that this check already contains a polynomial opening. ZODA's randomness check multiplies the committed rows by a short random vector. If that vector is the equality tensor $g_r = "eq"(bold(r)_"col", dot)$, then $y_r = tilde(X) g_r$ is the partial evaluation of $tilde(X)$ in the column variables. Likewise $w_(r') = tilde(X)^top "eq"(bold(r)_"row", dot)$ is the partial evaluation in the row variables, and the bilinear identity
$ g'^top_(r') y_r = w^top_(r') g_r = tilde(X)(bold(r)_"row", bold(r)_"col") $
gives the full multilinear evaluation (#link(<appB-sumcheck>)[Appendix B.1]). So the data-availability check and the PCS opening are one computation, and there is no duplicate `BinPcs` commitment. `zoda_tensor_check_equals_mle_eval` proves the identity over any lawful integral domain, for any matrix shape.

#invariant-box(
  "The tensor check is a multilinear evaluation",
  [For every matrix $X : {0,1}^(k_r) times {0,1}^(k_c) -> R$ and points $r'$, $r$ of lengths $k_r$, $k_c$, the left side $g'^top_(r') y_r$ equals the right side $w^top_(r') g_r$, and both equal `mle (r ++ r') (flatMatrix kc X)`. Separately, `zoda_matrix_vector_exact` shows that for a distance-$d$ linear code, if $Y$ differs from $G tilde(Y)$ in fewer than $q$ rows, $Y g$ differs from $G y_r$ in fewer than $q$ entries and $2q <= d$, then $tilde(Y) g = y_r$. The statement assumes that encoding commutes with multiplication by $g$.],
  src: "dsig-v2/lean/Dsig/Crypto/TensorZoda.lean (zoda_tensor_check_equals_mle_eval, zoda_matrix_vector_exact, unique_decodability_ball)",
)

=== Security tiers and sample counts

A `TensorZodaPlan` fixes rates, a proximity radius, and one of three targets. `Das80` and `Das128` target $2^(-80)$ and $2^(-128)$ for the classical sampling calculation. `Qrom128` sizes the samples for a 128-bit target in `accounting::qrom_bits` at $t = 2^64$ random-oracle queries. These calculations budget one component of a recursive verifier's soundness. The radius defaults to the general-code bound $q = floor((d - 1) / 3)$ (`GeneralCodeThird`). The Reed–Solomon unique-decoding bound $floor((d - 1) / 2)$ is available as `ReedSolomonHalf`. Optional proof-of-work grinding can reduce the sample count. Under `Qrom128` the calculation credits half its bit count rounded down.

#example-box("Sample counts at rate 1/4")[
  Take $n = 256$ data rows encoded to $m = 1024$, so the column code has distance $d = 769$ and the general-code radius is $q = 256$ ($3q = 768 < 769$). A single row sample misses a set of 256 bad rows with probability $1 - 256 / 1024 = 3 / 4$. Here are sufficient counts from the Lean inequalities. The binary planner chooses its own counts.
  - $(3 / 4)^(196) approx 2^(-81.3)$. Doing the same on the column side and adding the field term $(8 dot 257 + 8 dot 257 + 16) / 2^(320) approx 2^(-308)$ puts the total under $2^(-80)$. `zoda_das_80_rate4_bound` checks exactly this inequality with 196 row and 196 column samples.
  - With 312 samples per side the total is below $2^(-128)$ (`zoda_das_128_rate4_bound`).
  - With 644 per side the round-by-round error is below $2^(-265)$, which clears the approximately $2^(-264.35)$ threshold in the `Qrom128` accounting at $t = 2^(64)$ (`zoda_qrom128_rbr_rate4_bound`).

  At rate $1 / 8$ ($m = 2048$, $d = 1793$, $q = 597$) each sample misses with probability $1451 / 2048$, and 164 samples clear $2^(-80)$ while 260 clear $2^(-128)$ (`zoda_das_rate8_bounds`). Lowering the rate cuts the sample count by about 16%, at the price of doubling each encoded length and quadrupling the size of $Z$.
]

#counterexample-box(
  "A light-client sample has a limited lifetime",
  [It is tempting to let a recursive state-transition proof lean on the light clients' $2^(-80)$ sampling once the shards are gone. The inequality $2^(-128) < 2^(-80)$ shows only that the quoted bound is insufficient. Two other examples in Lean separate the checks. Withholding three rows of a toy $[4, 2, 3]$ MDS code leaves one row, on which the distinct messages $[1, 0]$ and $[0, 1]$ agree, so the data cannot be decoded. For the bilinear identity, taking the all-ones matrix on the left and the zero matrix on the right gives different values at zero. This example compares two expressions. It says nothing about passing the other checks.],
  src: "dsig-v2/lean/Dsig/Crypto/TensorZoda.lean",
)

=== Publishing and serving the release

The on-chain `ModelRecord` uses `ptq1_merkle_root` for the weights or a manifest of up to 512 matrices, with `w_mat_root` and `h_mat_root` for the dispute protocol. A `WhirModelCheckpoint` has its own 32-byte digest over the layout and lifted commitment. Registering a 150-byte prime-field tensor commitment for distribution and evaluation would require a registration rule that pins its shape and effective weights. The field and layout must match the proof being checked. Sampling evidence is also time-dependent. Successful queries now cannot compel an operator to serve bytes next year.

`AvailabilityAndIcGames.lean` models one payment per forwarded stripe. If each tick is paid and exceeds the forwarding cost, dropping at stripe $s$ loses $T - s$ ticks less the costs saved (`perStripe_relay_payword_forwarding_ic`). For positive cost and a nonempty job, a prepaid relay earns more dropping immediately than forwarding all. In the $(k + r)$-shard reverse auction, assume the other asks set a clearing threshold and ties go against the bidder. Paying the lowest rejected ask makes bidding cost weakly dominant (`kPlusOne_uniform_shard_clearing_truthful_dominant`). With pay-as-bid a bidder with room below the threshold can profit by raising its ask.

#spec-card(
  "Tensor ZODA commitment and fused evaluation",
  tag: "TensorZodaPlan / commit_zoda / open_zoda_mle",
  purpose: [Commit a $2^(k_r) times 2^(k_c)$ matrix over $"GF"(2^(64))$ so that one sampling procedure both detects withholding and yields an authenticated multilinear evaluation over $"GF"(2^(320))$.],
  inputs: [Row and column variable counts (1 to 20 each), base-two logs of inverse rates (1 to 4), positive radii, target `Das80` / `Das128` / `Qrom128`, radius mode, optional grinding bits (at most 32); evaluation point $(bold(r)_"row", bold(r)_"col")$.],
  outputs: [`ZodaCommitment` `(rt_x, rt_y, rt_z)` of `144 B`; sampled rows and columns with Merkle paths; partials $y_r$, $w_(r')$; the value $tilde(X)(bold(r)_"row", bold(r)_"col")$.],
  law: [The planner allows a margin on each axis and increases counts until the combined row, column and field estimate clears the target. The bilinear identity equals the MLE (`zoda_tensor_check_equals_mle_eval`).],
  refusals: [`MerkleX/Y/Z`, `IntersectionMismatch`, `ColumnCodeConsistency`, `RowCodeConsistency`, `BilinearConsistency`, `Pow`. Erasure decoding also checks for `DuplicateIndex` and `IndexOutOfRange`.],
  proof: [dsig-v2/lean/Dsig/Crypto/TensorZoda.lean (unique decodability, DAS bounds at rates 1/4 and 1/8, round-by-round bound at 1/4, accidental-computer identity, split-prefix folding)],
)

#spec-card(
  "Batched prefill over a joint WHIR checkpoint",
  tag: "WhirModelCheckpoint / prove_batched_prefill_four_russians_whir",
  purpose: [Prove a block of projections $Y_p = X_p W_(i_p)^top$ with one inner-dimension sumcheck each and one weight opening for the whole block.],
  inputs: [Checkpoint (layout, 50-byte root and row evaluations) or public weights. Up to $2^(15)$ projections `PrefillProjection { matrix_idx, t_tok, x, y }` with $T_p <= 2^(16)$; `WeightAuth` (`WhirCheckpoint` or `OpenWeight`); `ActivationBinding` (`Opened` or `WhirCommitted`).],
  outputs: [`BatchedPrefillProof` and verifier verdict. The sampler test binds the draw to the block transcript.],
  law: [`TableLayout` maps each weight claim to one table point. Each verifier refuses the other weight authentication mode. Prover and verifier transcript digests agree.],
  refusals: [`RoundSumMismatch`, `InitialClaimMismatch`, `FinalEvaluationMismatch`, `WeightCommitmentMismatch`, `WeightOpeningMismatch`, `ActivationOpeningMismatch`, table larger than $2^(30)$ cells.],
  proof: [Tests in hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir/tests.rs (four modes, slot-13 forgery, forged scale under honest root, VRF boundary tampering)],
)
