# Where the DCR and LPN ladder helps neural inference

**Keep the current 27B engine.** The useful idea in Gupte, Ragavan and Vaikuntanathan's [December 16 preprint, v2](https://hexagonmath.org/2612.02770v2) is a choice of what to precompute. The dictionary spans products of fixed secret variables. Future ciphertexts determine the public coefficients of a gate. This is a different object from a [basis of future activations](future-basis.md), which empirically saved almost no work in the recorded 64-position trace.

## The original construction

In [§2.2](https://hexagonmath.org/pdf/2612.02770v2#page=23) a bit is encoded as about half a turn modulo one. The current Paillier exponent is hidden by sparse masks over small odd prime fields. The evaluator turns the subset product into linear reads and uses randomized lifts and interpolation to obtain a low-degree representation in mask indicators. A doubled product of two lifted phases, subtracted from a half turn, computes NAND up to controlled error. The next key already encrypts a dictionary of the needed products. Expanded decryption circuits and replicated voting lanes refresh correctness. Those lanes represent redundant versions of a single bit.

Theorem 1 gives **one-hop levelled** encryption under specified subexponential hardness assumptions on both DCR and low-noise LPN. Further composition with one fixed key requires the additional joint key-cycle assumption of §10. The second family, Theorems 3 and 4, uses a quantum evaluator even when the keys and ciphertexts are classical. Its own key cycle and the further quantum-data extension are separate results. The [formal library](https://github.com/sragavan99/fhe-dcr-lpn-groupactions) and its [correspondence notes](https://github.com/sragavan99/fhe-dcr-lpn-groupactions/blob/main/lean/CORRESPONDENCE.md) distinguish mathematical statements and the scope of the execution-cost formalization.

## A concrete stop test

[Run the integer count](../../../scripts/epoch27/syndropil/hexagon_cost.py) with Python 3. For the published example template (9/2, 4, 3/5) take v = ceil(log₂(λ+2)). These are diagnostic inputs to a construction parameter. They are **not** achieved security levels. For each field r count at most one nonzero indicator per coordinate, as in [Lemma 6.3](https://hexagonmath.org/pdf/2612.02770v2#page=51). The dictionary size for a transition is

    J = ∏ᵣ Σⱼ₌₀…gᵣ binom(dᵣ, j) (r−1)ʲ.

| λ | Test 7 left side | Required maximum v | log₁₀ J if forced | Fixed-width packing of the A matrices for one transition |
|---:|---:|---:|---:|---:|
| 128 | 161,065 | 8 | 46,005.50 | 14.75 GiB |
| 256 | 189,252 | 9 | 54,194.65 | 52.06 GiB |

The two rows matched the [authors' parameter helper](https://github.com/sragavan99/fhe-dcr-lpn-groupactions/blob/main/scripts/v2_threshold_p1.py) field by field, including degrees, caps and the left side. Only the sizes were computed. No dictionary was allocated. At λ=128, even the first field alone has 131,073 coordinates and allows degree 683. Its entry count takes 6,840 bits just to write in binary. Each entry would be a separate Paillier unit. The matrix column excludes this dictionary.

[Remark 8.3](https://hexagonmath.org/pdf/2612.02770v2#page=63) and the [published threshold computation](https://github.com/sragavan99/fhe-dcr-lpn-groupactions/blob/main/scripts/v2_threshold_p1.out) put the first passing example at log₂ v ≈ 400.174. In [Construction 8.8](https://hexagonmath.org/pdf/2612.02770v2#page=65) and the closed version, parameter test failure selects **cleartext**. Trying a small instance would therefore time cleartext. A private application would have to stop before accepting input. These are the paper's specific parameters and proof conditions. They are no impossibility theorem for other schemes under those assumptions.

## A small dictionary that can actually run

The [64-decision proof](prefix-receipt.md) compiles a public sufficient predicate for a fixed answer. Every prefix of length k is a product of k literals of the private signs. Instead of encrypting every low-degree monomial, register the **mutually exclusive** leaves of a public depth-D binary prefix tree. This is a prototype for public verification of a private adapter. It uses hiding commitments and proofs, with no encrypted gate evaluation.

The [implementation](../../../scripts/epoch27/syndropil/decision_dictionary.py) starts from the enrolled sign commitments. For each i below 2ᴰ, commit to a bit ℓᵢ with fresh randomness and prove it is a bit. Prove that Σℓᵢ = 1 and that Σiℓᵢ equals the big-endian integer in the first D enrolled signs. Both checks are linear Schnorr relations after subtracting public constants or the corresponding sign commitments. Each honest witness is the difference of blinding factors. The bit, sum and index conditions force one hot leaf under the registration and group assumptions, since the relevant integer ranges are below the scalar modulus. The verifier adds children to obtain every internal node.

For each new public answer, derive disjoint sufficient prefixes from independently replayed features. Ignore unsupported prefixes longer than D. Sum the node commitments for the remaining cases and prove that the sum opens to one. The statement binds the job, model, original registration, table and public predicate. This yields **one 64-byte proof regardless of the number of retained prefixes**. A provider cannot simply send one opening scalar, since repeated linear disclosures require separate analysis. The experiment uses fresh Schnorr randomness. It does not prove composable zero knowledge or protect the client's input.

Run `python3 -B scripts/epoch27/syndropil/decision_dictionary.py --full`. The test uses the numerical subsets of the two archived 64-position public reranker runs. D was chosen after seeing the fixtures. Terms present in the release are independent of the prompt. The match rate on new requests is unknown.

| Fixture | D | Extra enrollment | Build / check | Receipt | Warm issue / check |
|---|---:|---:|---:|---:|---:|
| v1 | 9 | 82,048 B | 0.201 / 0.131 s | 64 B | 18.4 / 18.7 ms |
| v2 | 14 | 2,621,568 B | 6.697 / 4.341 s | 64 B | 18.6 / 18.4 ms |

These local Mac timings exclude 20,480 B of common enrollment and full public replay. There were five warm calls per row. Both instances had two supported cases. The test also issued and checked a second receipt with a new nonce under the same enrollment. Checks refused a different pin, depth, job and altered enrollment proofs. Relative to two direct OR branches, the extra enrollment of 160 × 2ᴰ + 128 bytes breaks even on wire at 1,282 and 40,962 successful answers respectively, assuming a single verifier caches enrollment. At depth 14 the verifier can retain 32,767 points (1,048,544 compressed bytes) instead of the enrollment proofs. An answer with one supported prefix needs only 64 bytes in the original protocol too. The table makes more sense for many disjoint cases or many checks against the same release. The direct OR path remains the simpler baseline.

## Further transfers

* [Syndrome masks for public weights](dcr-setup.md) omit the Paillier part when the buyer can remove its own mask and handle nonlinearities. The [full-projection benchmark](dcr-setup.md#measured-follow-up-on-all-256-public-projections) found a 1.99× slowdown at d = 512 before setup. A large hint and private local memory traffic remain.
* [Endpoint decoding and degree](dcr-basis.md) gives one exact encrypted zero test for a nonnegative intersection. A general signed argmax is much less favorable under that particular decoder.
* [Caching key derivations and checking randomness](dcr-contract.md) addresses a reuse question in Remark 10.4. The conditional calculation saves repeated derivations. It leaves the transition dictionary, the fresh reads of every slot and the parameter test intact. No implication of the paper certifies the weights used, hides circuit constants from a decrypting client or establishes a proof of inference.
