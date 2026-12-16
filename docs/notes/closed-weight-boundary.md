# A closed-weight inference contract

The [sealed decision experiment](sealed-decision.md) exercises the same private-weight computation with PanZK and dsig-slab. The [rounding band](band-head.md) carries the exact full-vocabulary decision relation in the arithmetic of dsig-field. The bridge between the two is open.

The provider sees the prompt. The buyer pins a model release before sending the request. The provider returns tokens and proves execution under that release while keeping weights and intermediate values private. The privacy target permits what the advertised outputs themselves reveal. It offers no guarantee against model extraction through ordinary black-box queries.

## A disclosure in an otherwise valid projection proof

The [Four Russians WHIR path](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs#L8-L30) uses deterministic public weight commitments. Its committed-activation option hides the activation tables, but [the projection proof](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs#L394-L404) still transmits the inner sumcheck triples and direct evaluations of X and W.

The [executable probe](../../scripts/epoch27/closed_weight.rs) calls the actual prover and verifier with `WhirCheckpoint` and `WhirCommitted`. Four identical ternary rows begin with (1, σ) and continue with zeros, with σ either +1 or −1. The group scale is one in dyadic integer units. The input is the first basis vector, so every output is one for both models. For every output challenge, folding the identical rows still yields (1, σ, 0, …). In the [first sumcheck round](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs#L513-L543), the transmitted evaluation at 2 is

    q₂ = (2 · 0 − 1)(2σ − 1) = 1 − 2σ.

Both proofs verified. Swapping checkpoints or changing q₂ failed verification. Reading q₂ alone correctly distinguished both signs, with 3 for −1 and −1 for +1. This small diagnostic demonstrates a protocol disclosure. It does not recover arbitrary 27B weights. A hiding commitment alone would leave this distinguisher intact.

With a compatible built `bonsai-model` library, run from the workspace root:

```sh
D=target/release
out=$(mktemp -d)
rustc --edition=2021 -L dependency="$D/deps" \
    --extern bonsai_model="$D/libbonsai_model.rlib" \
    scripts/epoch27/closed_weight.rs -o "$out/check"
DSIG_THREADS=2 RAYON_NUM_THREADS=2 "$out/check"
```

The same probe checks [table planning](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs#L89-L119) across all 256 trunk matrices and the untied 27B output head. The head alone rounds to 262,144 × 8,192 = 2³¹ cells, exceeding the shipped 2³⁰-cell table cap. Two half-heads fit separately. The padded trunk and head require 66,571,993,088 cells, or 62 full tables' worth, before embeddings, other learned parameters or hiding overhead. This count applies to that layout. It is neither a lower bound on other encodings nor a whole-model proof measurement.

## Candidate construction

1. Publish a signed release with a randomized hiding commitment to a canonical ordered model manifest. Bind architecture, tensor shapes and order, exact arithmetic, quantization, embedding and readout, normalization parameters, rotations and recurrent coefficients. Keep all commitment randomness private. A buyer needs an independently pinned release identifier. A commitment alone cannot establish a claimed model's quality or training provenance.
2. Make the model and trace private witnesses to an end-to-end proof. Link the per-job randomized witness commitments to the persistent release inside the proof. Constrain the prompt, incoming state commitment, all layer transitions, exact sampling policy, emitted tokens and outgoing state commitment. Any sampling randomness that the provider must not choose needs a binding protocol before the draw.
3. Reuse the [randomized projection reduction](epoch27-proof.md) with a critical change. The provider proves the equality with **both** the weights and their challenge projections Wb hidden. Publishing Wb or querying the provider's raw weight multilinear extension reveals linear information. Bind the trace before sampling the challenges. Avoid revealing local logits, partial sums, intermediate hashes or unmasked final evaluations. Specify the allowed leakage and test repeated proofs under the same release.
4. Prototype the relation with [dsig-piop's hiding mode](../../dsig-v2/crates/dsig-piop/src/zk.rs#L1-L44). It has column blinding, Libra round masking and hiding WHIR. Its own header identifies missing composition and soundness results. The hiding [WHIR implementation](../../dsig-v2/crates/dsig-whir/src/zk.rs#L1-L25) preserves claimed evaluations, so exposed claims must themselves be masked or kept inside another proof. Neither component currently establishes the proposed release-to-token claim.

A first acceptance test should reject a substituted checkpoint, a different quantization path, an omitted gate and a changed sampling result while exposing only the agreed public outputs. Check the disclosure example above even if the model commitment format changes. Passing that test closes a specific leak. It does not replace a simulation argument for the complete proof.

## When the provider must also be blind to the prompt

The joint target is maliciously secure two-party evaluation of a committed function. The buyer learns only the agreed outputs and public metadata. The provider learns only the agreed request metadata. The buyer can check the answer before decrypting it. This is stronger than encryption of the prompt alone. [Malicious circuit privacy](https://web.cs.ucla.edu/~rafail/PUBLIC/172.pdf) addresses what a recipient with the decryption key learns about the computation. [Verifiable FHE](https://arxiv.org/abs/2301.07041) addresses malicious evaluation. A public proof needs its own witness-hiding property.

A client holding the key can decrypt any intermediate ciphertext it receives. Sending every encrypted layer back to that client would defeat the intended release boundary. In the single-server design the provider can keep its own weights in plaintext, keep encrypted activations and caches internal, select a token inside the protected computation, and sanitize the returned ciphertext under a scheme-specific circuit-privacy argument. Bind the exact request, state, model opening, sampling policy and sanitized output to the proof. A proof that only authenticates unsanitized intermediate values can itself disclose information. Validate keys, evaluation material and the input domain against a malicious buyer. Avoid revealing secret-dependent timing or routing if the chosen contract hides those facts.

[oblivious_lookup.py](../../scripts/epoch27/oblivious_lookup.py) isolates the release boundary. Run `python3 -B scripts/epoch27/oblivious_lookup.py` with the libsodium dependency of [the linear control](../../scripts/epoch27/hidden_linear.py). The buyer encrypts one choice x with exponential ElGamal and proves the plaintext is a bit using a disjunctive equality-of-discrete-logs proof, a technique also used in [ElectionGuard](https://eprint.iacr.org/2024/955.pdf#page=12). The provider knows a two-entry table w and its commitment opening. It computes the encrypted value of w₀ + (w₁−w₀)x and proves that the same coefficients occur in the release commitment and the two output ciphertext components. The verifier supplies the expected release and job independently.

The key observation concerns the encryption coins. For a query encrypted with r and table difference d, the raw output has effective randomness dr. Even on input zero, the first output point d(rG) distinguishes candidate d values. Adding a fresh encryption of zero changes that randomness to dr+u. For any alternate difference d′ giving the same answer, choosing u′ = u + (d−d′)r yields the identical ciphertext. Translation permutes the fresh uniform coins, so the ciphertext distributions match exactly for a fixed valid query. This is a ciphertext calculation, independent of the additional proof-privacy obligation. Do not transfer this argument automatically to lattice FHE.

The tests exercise both choices, compare two tables returning the same first answer, and reject altered ciphertext, release, statement and malformed proof controls. The request proof is 128 bytes, the returned ciphertext 64 bytes and its proof 160 bytes. This is an educational additive group example, with an assumed valid enrolled release. It has no proof of composed malicious security, post-quantum security, constant-time implementation or performance claim for neural networks. Two permitted queries can disclose both entries. That is inherent in this output policy.
