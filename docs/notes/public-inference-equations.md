# What would prove the next Bonsai token?

Suppose a verifier knows the prompt, a model identifier, a sampling rule and the previous tokens. A server negates the last row entering the vocabulary projection, then computes every matrix product and sampling proof correctly for the values it supplies. The [node test](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L16843-L16889) accepts the projection proofs and rejects the generation on replay. That example separates two useful statements.

* **Projection correctness** says that the supplied tensors satisfy each named linear map.
* **Generation correctness** also determines which tensors enter those maps. The verifier must follow embeddings, nonlinearities, scales, residuals, attention and recurrent state from the agreed prompt to the next draw.

The node already does this by replay. Can a public verifier establish the same result given commitments in place of the model and state?

## The arithmetic that replay connects

Use rows for tokens. For $T$ token positions, $K$ inputs and $N$ outputs, the [PTQ1 projection](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck.rs) uses trits $D_{ik}\in\{-1,0,1\}$ and one finite half-precision scale $s_{ig}$ per output and group of 128 inputs. Define

$$
 M_{ig}=2^{24}s_{ig}\in\mathbb Z,\qquad
 W_{ik}=D_{ik}M_{i,\lfloor k/128\rfloor},\qquad
 Y_{ti}=\sum_{k=0}^{K-1}X_{tk}W_{ik}.
$$

The sumcheck proves this identity over $\mathbb F_p$, $p=2^{61}-2^{54}+1$. The integer encoding of each scale is exact. Interpreting a field output as the original integer also needs a range argument. For example, with $b$ signed activation bits, $q=2^{b-1}-1$, a sufficient per-row condition is $q\sum_k |W_{ik}|<p/2$. This matters because the prover dequantizes an integer accumulator and replay dequantizes a centered field representative. A proof of the field identity alone cannot distinguish integers differing by $p$.

Given the rotated floating-point input $z_t$, the [quantizer](../../hfhss/crates/bonsai-model/src/fast_lm_head.rs#L413-L466) finds $m_t=\max_k |z_{tk}|$. For nonzero rows it computes $a_t=m_t/q$ and $X_{tk}=\operatorname{clip}_{[-q,q]}(\operatorname{round}(z_{tk}(q/m_t)))$. Zero rows give zero data and scale. The grouped projection returns approximately $a_t 2^{-24}Y_{ti}$, with the [specified casts and rounding](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L5991-L6018). Matching replay requires reproducing the floating-point operations in order.

For example, in the [stock feed-forward block](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L10549-L10585), let $P_i$ include rotation, quantization, the product and dequantization. If $h$ is the post-attention residual and $v=\operatorname{RMSNorm}(h)$, the next residual is

$$
 h'=h+P_{\rm down}\big(\operatorname{SiLU}(P_{\rm gate}(v))\odot P_{\rm up}(v)\big).
$$

The two branches share $v$. The down projection consumes their transformed product. Checking three independent products misses both constraints. The algebraic model variant in this function uses a bilinear gate instead of SiLU.

## What runs in the node

[StapledBonsaiBackend](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L5821-L5904) calls the underlying backend, recomputes the proved product with a clear 128-bit integer accumulator, and continues from the latter. It checks the underlying answer's length and finiteness. The receipt therefore attests the arithmetic independently of which worker performed it. It carries the input and output field vectors and per-matrix OuterLab71 weight openings.

[Projection verification](../../dreggference/crates/dreggference-node/src/verifiable_math.rs#L2713-L2867) checks every sumcheck against the ordered model commitments. An explicit `UnprovedTransition` records the two endpoints. The verifier derives integer masses $m_i$ from the final row, supplied logit scale and temperature. It checks that the token $j$ satisfies

$$
 \sum_{i<j}m_i\le u<\sum_{i\le j}m_i.
$$

The draw uses client and precommitted server randomness, the mass root and total, step index and a [binding to model, step chain and temperature](../../dreggference/crates/dreggference-node/src/verifiable_math.rs#L2016-L2040). Prover-selected proof encodings are excluded from this binding. A correct draw still depends on the correctness of the masses.

[VerifiedReplay](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L6083-L6249) uses a local model, recomputes each expected quantized input and final scale, and carries key/value and recurrent state across steps. The [HTTP payment path](../../dreggference/crates/dreggference-node/src/http_node.rs#L7725-L7769) verifies all supplied steps before releasing one tick for the response. The following demonstrations address parts of that workload separately.

## Reusing a weight opening across tokens and projections

In the [batched WHIR implementation](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs), a tilde denotes the multilinear extension of a zero-padded array. Bind the tensors before drawing token and output points $r_t,r_n$ in the degree-five extension field. For each projection check

$$
 \widetilde Y(r_t,r_n)
 =\sum_{k\in\{0,1\}^{\lceil\log_2 K\rceil}}
 \widetilde X(r_t,k)\widetilde W(r_n,k).
$$

Each round sends a quadratic at $0,1,2$. Its values at $0,1$ must sum to the current claim. Evaluation at a fresh challenge gives the next claim. The final product needs one evaluation of $X$ and one of $W$ at the resulting inner point $r_k$. Thus 64 tokens sharing $W$ already cost one weight claim. An auditor holding the weights can evaluate it directly. Otherwise the prover opens all the block's weight claims together against a single WHIR checkpoint. Committed activations hide the tables, while unmasked sumcheck messages still reveal information.

[Recorded best-of-five CPU timings](../manual/ch13-verifiable-inference-and-zoda.typ#L384-L409) for [synthetic 2B shapes](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir/tests.rs#L285-L373) use $T=64$. The MLP is $6144\times2048$ and attention is $2048\times2048$. Checkpoint creation took 4,836 ms once. Timings exclude computing the supplied products.

| Claim and verifier | Prove ms | Verify ms | Proof bytes |
|---|---:|---:|---:|
| MLP, auditor with weights, open activations | 15.58 | 15.55 | 4,195,811 |
| MLP, checkpoint, open activations | 10,998 | 17.51 | 4,721,605 |
| MLP, checkpoint, committed activations | 12,269 | 9.77 | 792,880 |
| Attention and MLP, checkpoint, open activations | 11,429 | 22.95 | 6,819,875 |

The two benchmark inputs are independently generated. Sharing an opening gives no evidence that one computation feeds the other. Each dimension is rounded up to a power of two. The benchmark table has $2^{25}$ cells. The implementation caps a table at $2^{30}$. One $17408\times5120$ Bonsai 27B gate or up matrix already takes $2^{15+13}=2^{28}$ cells, so at most four fit.

## A public projection that includes the rotation

The [Bonsai optic](../../dsig-v2/crates/dsig-hypergraph/src/ternary_bonsai.rs#L561-L641) uses a different field statement. For a column $x$ of length 5,120, sign diagonal $S$, block Walsh–Hadamard matrix $H=I_5\otimes H_{1024}$ and public group-scaled trits $A$, it checks $y=AH Sx/32$. For a random multilinear output evaluation vector $c$, symmetry gives

$$
 c^\top y = (S H A^\top c/32)^\top x.
$$

The verifier reads the public weights, applies the transpose with signed additions and 696,320 group scale products for 17,408 outputs, and reduces the right side to one WHIR opening of $x$. No butterfly wires need commitments. The [full-size test](../../dsig-v2/crates/dsig-hypergraph/src/ternary_bonsai.rs#L1176-L1215) uses generated weights. [PanZK](../../panzk/crates/panzk-zkvm/src/zkml_oracle.rs#L369-L424) can pin the input commitment and output digest and check a lookup graph on a specified output prefix or its low bits. This field rotation omits the node's intervening floating-point quantization.

## A public projection returned by a droplet fleet

In the [six-worker TCP example](../../dragons-breath/crates/dragons-breath-condenser/tests/proved_projection.rs), the public statement is $(y,x)=(Ax,x)$ for a synthetic $24\times16$ integer up projection. The workers compute masked row products over $\mathbb F_{2^{31}-1}$. The [client check](../../dragons-breath/crates/dragons-breath-core/src/spray.rs#L179-L201) tests a returned row $v$ for query $d$ by $vr=d(A^\top r)$ with secret probes $r$. The [bridge](../../dragons-breath/crates/dragons-breath-condenser/src/hypergraph_bridge.rs#L107-L139) requires $\sum_j |A_{ij}|\max_t |X_{tj}|<2^{30}$ for every output before converting the centered result into the larger field.

The host then proves the decoded trace with the [adjoint verifier](../../dsig-v2/crates/dsig-hypergraph/src/optic_adjoint.rs#L320-L368). For public output challenges $(c,e)$ and committed input $x_{\rm com}$, the reduction is $c^\top y+e^\top x=(A^\top c+e)^\top x_{\rm com}$. Exposing the echoed input binds the agreed vector. This aggregate proof says nothing about individual workers, subsequent dequantization or token selection. [One TestFast run](../foundations/proof-design-map.md#L50-L60) recorded five droplets, 384 B uploaded and 48,372 B returned for a 96 B result in 7.63 ms excluding startup. The separate 3,309 B proof took 3.65 ms to produce and 0.119 ms to verify.

## Two questions for a proof designer

1. **Can one replace replay for the feed-forward block?** Give a relation from committed $h$ to committed $h'$ enforcing shared normalized input, both branches, rounded SiLU product, down-input rotation and quantization, and residual addition. State the integer range and floating-point assumptions explicitly. Can it reuse the existing projection openings and extend through the vocabulary head to reject the negated-input example without local model evaluation? If an approximation is essential, can certified intervals guarantee identical integer masses? Changing even one mass can change the tree root and hence the draw itself.
2. **What extra reuse is possible for a repeated matrix?** For $L$ equal-shaped applications of the same $W$, bind all input/output pairs and their state transitions first. At a fresh $\lambda$, check $(\sum_{j=0}^{L-1}\lambda^j X_j)W^\top=\sum_{j=0}^{L-1}\lambda^j Y_j$. For fixed tensors with a nonzero residual, one nonzero coordinate polynomial bounds cancellation by $(L-1)/|E|$ over challenge field $E$, before sumcheck and commitment errors. Can this save a weight scan or opening beyond stacking the rows already supported, while still releasing each autoregressive token promptly? Quantify the delay, state carried between releases and work to authenticate each folded activation. Distinct layer weights require a different argument.
