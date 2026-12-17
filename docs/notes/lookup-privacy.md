# Privacy under repeated, adaptive lookup

The coupling tests used Python 3.10+ and libsodium with Ristretto255. They exercise [registration](../../scripts/epoch27/catgrad_hidden.py), [two-choice lookup](../../scripts/epoch27/oblivious_lookup.py), [the signed recurrence](oblivious-variant.md) and folded responses.

The two privacy questions have different answers. For a client issuing well-formed adaptive queries, the entire provider transcript admits an **exact same-answer coupling**, even with a fixed hash. Hiding the client's query from an arbitrary issuer instead calls for a computational encryption assumption and a simulation argument for the input proof. Neither statement establishes malicious execution integrity.

## Client learns no more than the authorized answers, conditional on query validity

Consider two fixed valid models with the same public architecture. An honest publisher draws independent uniform commitment blinders for each fresh release and honest provers draw independent fresh masks and output randomizers. A client sees the pins and registration certificate. It may choose keys, encrypted inputs and subsequent requests as a function of the entire transcript. Couple the client's random tape across the two worlds. After identical preceding transcripts it sends the **identical complete original request** in both worlds, including recipient key, nonce/job, ciphertext vector and validity proof. That request may depend on the entire common history. The game restricts such requests to those with an equal authorized answer under both models. It does not assert transcript equality for two independently chosen requests merely because their answers coincide. The predicate includes only bits for the first circuit and Boolean suffix parities for the signed recurrence. Every parity vector has a legal preimage. Repeated requests may share the same key or job label.

Observe the protocol bytes including the public hash, excluding implementation leakage, timing, raw coins, signatures over additional model metadata and feedback beyond the specified protocol. No independently leaked model hash or opening can accompany the pins. Under these conditions, the client view has the same distribution in both worlds. Here is the argument. P is the prime scalar order. All translations below are modulo P.

### Registration

Each Pedersen vector commitment has the form C = Σ wᵢGᵢ + sH. Since H generates the group, for any fixed C and alternative vector w′ there is exactly one s′ opening C to w′. Uniform s therefore couples bijectively to uniform s′. Apply this separately to model weights, compiled outputs and auxiliary wires. The statement and folded-equation challenge ρ now coincide for the two valid witnesses X and X′.

For a mask k and the actual hash-derived challenge c, set

    k′ = k + c(X − X′).

Translate each linear first-message blind by c times the difference of the corresponding opening blinds. All linear first messages and responses stay fixed. For the compiled-output port this uses linearity after cutting multiplication outputs and homogenizing the constants.

Let R be the homogeneous quadratic relation at ρ. Each honest witness has R(X,1) = 0. Denote R(k+cX,c) = q₀+cq₁ and similarly for k′ and X′. Since the masked responses coincide, q₀+cq₁ = q₀′+cq₁′. Open the two original coefficient commitments to q₀′ and q₁′ using their unique compensating blinds e′,f′. The equality of the combined values implies equality of the combined blinds e′+cf′ = e+cf. This follows by cancellation in the group. All hash inputs are unchanged, so c really is the same in the second execution. The inverse transformation swaps the worlds. This last step is essential because the translation depends on the original random tape.

Both models must satisfy their own registered relations, including all range checks. The argument is a distributional equality between honest executions over different releases. It does not give an efficient method to change an opening against a previously fixed pin.

### Response

Write a valid encryption of bᵢ as (rᵢG, rᵢK+bᵢG) under any nonidentity key K. Both protocols return an encryption of y = α+Σβᵢbᵢ. In the two-choice case α is the first label and β is the label difference. The effective randomizer is u+Σβᵢrᵢ, with uniform provider coin u. For the same y, set

    u′ = u + Σ(βᵢ−βᵢ′)rᵢ.

The complete ciphertext is identical. This calculation needs the mathematical existence of the openings, without access to the recipient secret key. Omitting the uniform u can reveal even an unselected coefficient.

The answer proof uses a linear image L of a witness V including compiled values, commitment blind and u. Both witnesses now have the same image: the compiled pin and the two encrypted output components. Translate the Schnorr mask by c(V−V′) using the actual proof challenge. The first message L(k) and vector response k+cV are identical. Every subsequent folded cross term is a deterministic function of those public data, the common response and hash. This is a bijection for any fixed hash, too.

Condition on the identical prefix and couple the client's coins identically. Its next query is identical. Repeat the response argument with fresh provider coins. Consequently arbitrarily many equal-answer adaptive requests have zero distinguishing advantage in this restricted game. Malformed requests that both reject without consulting private data add no difference. To extend this argument to an unrestricted malicious client, charge the probability of *accepting* an invalid input in each world. The corresponding knowledge or soundness reductions for the hashed input proofs are additional obligations. The algebra alone does not bound those probabilities. More precisely, let badᵢ be the event of accepting an invalid request in world i before the first authorized-answer difference. Coupling the valid prefix bounds the byte-view distinguishing gap by Pr[bad₀] + Pr[bad₁]. If the next attempt has conditional bad probability at most ε after every history, T attempts give a conservative bound 2Tε. No independence between attempts is assumed. This formula does not supply ε for the actual verifier. The game also gives no efficient ideal-world simulator, issuer authentication or resistance to post-compromise leakage.

### Executable checks

The test draws Ristretto generators with explicitly known coordinates relative to H **only inside a local test context**. This permits computing the compensating blinds and makes the test unsuitable for measuring binding. The mathematical bijections above exist even when those coordinates are unavailable. All ordinary hashes remain unchanged in this test. Both registration tapes invert exactly. All certificate bytes agree. Four two-choice replies agree under recipient keys including one with no known secret key. Three recurrence queries adapt to the previous folded proof. All reply points, rounds and final scalars agree.

The stateless protocol also accepts both legal choices under one job label. This distinguishes two models that differ on the second choice. It is intended function access. A nonce alone cannot implement a one-query policy. [The recurrence](oblivious-variant.md) similarly admits recovery of all 65 observable coefficients with 65 legitimate queries. If the intended function is too revealing, transcript privacy cannot rescue it.

## Issuer sees encrypted inputs, conditional on the observation channel

For each honest request let the client choose its own fresh nonidentity public key and independent nonzero encryption coins. Fix public dimensions, length, prior history and schedule. An adversarial provider may supply a release or issue any response. A no-feedback game reveals the encrypted request and input proof, with no subsequent client action depending observably on the secret result. The following hybrid is a route to a proof in a classical programmable random oracle model.

1. Simulate the input proof from the ciphertexts. For [the bit proof](../../scripts/epoch27/oblivious_lookup.py) draw a 64-byte hash answer and split its residue into two random complementary branch challenges. Draw both responses uniformly. Reconstruct both first messages and program their hash. For legal statements this has the honest distribution at a fresh hash point. For the vector proof, keep the actual ρ. Draw the same rejection-sampled nonzero challenge as the code, choose the key, blind and vector responses uniformly, and choose the committed linear coefficient uniformly in the group. Reconstruct all first messages including the committed constant term. Program the challenge hash, including the preceding rejected samples. For a true statement the masked responses are uniform for fixed c, and the independent coefficient blinds make the linear commitment uniform.
2. Charge oracle collisions. For each candidate bit-proof challenge point, at least one reconstructed first component is uniform over the group conditional on the previous history and the chosen challenge. In the vector proof the reconstructed key mask is uniform for the same reason. With q preceding hash inputs, q/P per point is a conservative collision bound. The vector challenge sampler uses at most 256 hashes and can fail with probability (1−(P−1)/2²⁵³)²⁵⁶. The coupling test installs these hash entries only for testing. Both ordinary ciphertexts and random-payload hybrids passed the original verifier predicates under the programmed oracles.
3. Replace one DH pad rᵢK at a time with a uniform group element using the [standard ElGamal DDH hybrid](https://cr.yp.to/bib/2004/shoup-games.pdf#page=6). Proof simulation must now accept those hybrid statements without knowing any opening. With independent pads the data components hide every bit. Reverse for the other input. Price both directions, adaptive requests and any difference between nonzero and unrestricted exponent sampling. This outline needs an explicit hash and adversary model before claiming a security level.

For example, in the single-key-per-request game, suppose at most B bit proofs and V vector proofs cover at most M encrypted coordinates in total. Let Q_H bound the number of entries already defined in the oracle table at any step, including earlier honest operations. Write δ for a per-pair DDH distinguishing bound with the same **nonzero** exponent convention and interactive reduction cost. With domain-separated oracle inputs, fixed public lengths, and fresh challenge inputs for the unprogrammed vector fold ρ, the preceding hybrid would charge at most

    2 M δ + 2 (B + 256 V) Q_H / P + 4 V (1 − (P−1)/2²⁵³)²⁵⁶.

The last conservative term charges both vector coins, on both sides. If ρ inputs are not fresh, model its failures identically in every hybrid or separately charge prequeried inputs and hash collisions. Fresh exponents let one embed a challenge in the selected pair and generate all other honest pads under that key from the public key. This is conditional accounting for oracle simulation, not a proof for a concrete hash, prior key leakage, session-level abort handling or the implementation.

This hybrid does not handle an output oracle. For example, one honestly certified table translates bit 0 to 0 and bit 1 to 255. A single observable client flag for “decoded output equals 255” discloses the bit. The test constructs the table and checks both answers with valid proofs. The decoder's early-exit search also has data-dependent iteration counts, with no timing-security claim. A fixed schedule, retained query and pin checks, uniform failure treatment, application behavior and side-channel-resistant decoding must be addressed separately. These tests used no live traffic, model weights or cloud resources.
