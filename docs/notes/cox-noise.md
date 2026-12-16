# Can the encryption error carry authentication?

**Yes for an exact phase through a product, with a severe width penalty.** A sub-digit of the raw decryption phase can act as the second coefficient of a polynomial authenticator. The cheapest version uses the actual sampled encryption error. It shifts the verifier's work back online. Moving verification work to preprocessing costs fresh hidden randomness and a much wider digit.

This is a scalar algebra experiment. It does not secure production C127, implement bootstrapping or establish that a new encryption profile is safe. The polynomial authenticator is related to [VERITAS, §V](https://arxiv.org/pdf/2207.14071#page=7). The experiment makes the phase itself a signed integer evaluation of that polynomial. [The cryptanalysis of interactive re-quadratization](https://arxiv.org/pdf/2502.12628#page=21) motivates testing the limited one-shot statement separately.

## One verifier, one untrusted evaluator

The owner knows the inputs and encryption coins, holds the decryption key and privately pins the public circuit F. The evaluator returns one immutable ciphertext. No challenge-dependent data, malformed-output feedback, intermediate decryption or reuse of the private pads. The claim concerns a wrong *decoded integer*. It says nothing about canonical ciphertext provenance, evaluation cost, model secrecy or public verifiability. Never expose the raw phase. A malicious-ciphertext-safe decryption interface remains a separate requirement.

For a scalar with exact phase b + as = Bx + t, regard x + tZ as the hidden polynomial. Choose a radix B large enough for carry-free centered low digits. Without relinearization, multiply the two linear ciphertexts as polynomials in s. Decryption at s yields

    (Bx + t)(By + u) = B² xy + B(xu + yt) + tu.

The output digits therefore represent C(Z) = xy + (xu + yt)Z + tuZ². Biases must be lifted to the same radix degree, as must the short branch of a residual. Require no plaintext wrap and bounds on the output and every digit. In particular the range of legal main digits must be injective modulo the challenge prime p.

* **Direct.** Set t to the encryption error e. After receiving the answer, choose λ uniformly in the nonzero elements of F_p and check C(λ) against F(x + λe) for the whole input vector. This check generally costs another circuit evaluation. For a cheap linear checker one can already check the raw phase directly. The low digit is useless as an independent integrity check if the main digit is never tied to it. Adding B² changes xy by one while preserving both low digits.
* **Offline.** For each input choose a fresh private uniform r in F_p and precompute F(r). Pick a common fresh λ as above. After drawing the ordinary bounded encryption error e, set v = center((r − x)/λ − e mod p). Encrypt Bx + v with that same e. Then t = v + e and x + λt = r mod p. The input tag accounts for e exactly. For fixed x, e and λ, the map r ↦ v is a permutation. Thus v is uniform independent of the error and λ, and this ideal input distribution is also obtained by encrypting an independently dithered message. The single-use condition applies even across coordinates. The sender must control encryption coins. An API that adds unknown error after choosing v cannot use this argument.

For either version, condition on the input, slopes, key material, coins, transcript and submitted phase, leaving λ uniform. In the offline version the hidden r is determined by λ after conditioning and never published. For the first wrong output, C(Z) − F(x + Zt) has a nonzero constant coefficient. A degree-d polynomial has at most d roots. The misacceptance probability is at most d/(p−1). The verifier must actually check the whole returned vector against the private target. Reusing r for different x can make the conditional argument false. For x = 0 and 1, the difference between the two low slopes is λ⁻¹. The script recovers λ in all 930 cases **given the two phases**. This illustrates the limit of the proof and does not recover phases from ciphertexts.

A final additive phase perturbation η with |η| ≤ H can be absorbed in the lowest digit if B also covers this slack. Check whether

    center(λ^(−d) (C(λ) − F(r)) mod p) ∈ [−H,H].

For a wrong high digit each possible η still leaves a nonzero polynomial. A union bound gives min(1, d(2H+1)/(p−1)). This applies to a terminal additive error in the same units. Dropping a prime with rounding or discarding low digits resets the arithmetic contract. A [TFHE lookup-table bootstrap](https://docs.zama.org/tfhe-rs/get-started/security-and-cryptography) seeing only x cannot reconstruct arbitrary t. Preserving it by allocating a larger message space charges the radix width to the bootstrap.

## Controls and cost

[noise_auth.py](../../scripts/epoch27/noise_auth.py) checks 13,230 scalar products and 39,690 variants with η in {−1,0,1}. Keeping only the primary digit rejected 12,746 honest products. At p = 31 and an honest zero phase, exhaustive changes across every legal wrong output and both low residues reached exactly 2/30 for H = 0 and 6/30 for H = 1. Omitting the signed range check admitted an offset of p for all 30 keys. These are small exact counts on a deterministic grid.

The [three-block synthetic FFN](../../hfhss/crates/dark-pouw/examples/pipeline_ffn.rs) has 64 inputs, 128 hidden units, trits divided by 96 and biases in thousandths. Integerizing the input on a 1/2000 grid and keeping every denominator through the product gives the following *sufficient* signed phase widths. Each column selects a common radix for a circuit ending at that depth. This deliberately omits transform growth, ciphertext noise after encryption and the cost of retaining high-degree ciphertexts.

| Mode | One block | Two | Three |
|---|---:|---:|---:|
| Native error bounded by one | 108 bits | 484 bits | 1,980 bits |
| Offline with p = 2²⁵⁵ − 19 | 1,098 bits | 4,400 bits | 17,556 bits |

Even the first row soon exceeds the [C127 fixture's ten data primes](vfhe-ffn.md). Its CKKS encoder works on coefficients, so a bounded coefficient error cannot be assumed to be a bounded integer error in each slot. The FHE schedule also switches keys and rescales. These are research boundaries for an alternative arithmetic.

Run `python3 -B scripts/epoch27/noise_auth.py`. With the [clear FFN script's dependencies](../../scripts/epoch27/tpu_clear_ffn.py), add `--fixture` to exercise the actual synthetic trits, biases and first and last packed positions through **all three blocks**. Each variant reproduced all 384 integer outputs and polynomial checks and rejected a unit main-digit change at each. This optional control simulates phases with unbounded integers. It does not run encrypted kernels or the 27B model.

The open question is how to replace degree growth and classical radix packing with a bounded-width recurrence that preserves an independent hidden evaluation through each reduction. The verifier's F(r) is also a full circuit pass per inventory. Both costs matter even if the evaluator performs only one multiplication.
