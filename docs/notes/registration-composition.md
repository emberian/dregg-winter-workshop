# Joining registration and encrypted selection under one provider

[Catgrad graph and equations](cox-catgrad.md) · [Single-proof games](cox-security.md) · [Lean algebra](../../hfhss/lean/Hfhss/BonsaiQuadratic.lean) · [Joint extraction test](../../scripts/epoch27/registration_composition.py)

The important quantifier is **one table opening in one accepted exchange**. Two stand-alone knowledge extractors could output different adaptive statements. The following classical random-oracle reduction uses one initial accepting run, then forks two different prefixes of that same run. The full transcripts in the forks need not agree. The oracle inputs fix the join.

## Game

A challenger fixes the well-formed 64-block [graph](../../scripts/epoch27/catgrad/chain.json), scalar field of prime order P, indexed commitments, and the authentic pin W=Com(w,b) for known release weights w. Both graph outputs on 0 and 1 are bytes. The reduction knows w and b, and can even give them to the provider. The provider may choose the table commitment T, registration transcript, answers and their order adaptively. All prover work, setup, retries, earlier requests and final verification are included in the measured oracle budget. The whole experiment can be reset with fixed random tapes. Advice may depend on the release, but cannot contain unaccounted answers to the challenge oracles. A previously published, separately trusted T with a known opening to the correct answers only needs the online part of the reduction.

The client selects bit j, draws fresh nonzero s,r, and keeps its own nonce, public key K=sG, ciphertext (A,B)=(rG,rK+jG), and bit proof. Here G is the lookup message point. It calls [receive_registered](../../scripts/epoch27/catgrad_hidden.py) with these local inputs and the same graph, W and T at both stages. The reduction can run the honest client, including a polynomial number of previous and interleaved requests. Stop at the first accepted incorrect response. The winning event E is that both checks accept a reply (D,E′) with

    E′ − sD ≠ graph(j,w) G.

This includes an accepted point outside the byte decoding table. Refusals and malformed inputs that abort are outside this integrity claim. The game does not cover a server-supplied replacement for the client's local request, compromised publisher, data-dependent execution leakage, privacy or liveness.

## Oracle keys actually used

[Registration](../../scripts/epoch27/catgrad_hidden.py) and [lookup](../../scripts/epoch27/oblivious_lookup.py) use length-prefixed byte strings via [hidden_linear.py](../../scripts/epoch27/hidden_linear.py). The following are logical oracle keys, with W, T and Z canonical Ristretto encodings. Z commits to the products and byte digits.

| Challenge | Tag and key excluding the common domain | Largest atom |
|---|---|---:|
| ρ | registration `equations`, graph digest, W, T, Z | 1/N |
| c | registration `step`, same four fields, then A_w,A_z,A_t,D₀,D₁ | 1/N |
| e | lookup `answer`, including T, job digest, K,A,B, original bit proof, D,E′ and all three reconstructed first messages | μ |

N=P−1 and μ=⌈2⁵¹²/P⌉/2⁵¹². In the code the lookup domain, T, job and query precede the `answer` label. The lookup challenge uses a 512-bit reduction modulo P, including zero. The bit proof has a separate `bit` label. The job digest covers a fixed domain, graph digest, W, T and 32-byte nonce. The reduction uses the complete answer-oracle key, never just that digest. A fixed trusted graph and request are enough for the point equation. Generalizing to externally selected graphs or identifying jobs by digest alone also needs collision-resistant pinning and unambiguous encoding.

Model SHA-512 on these disjoint domains as a classical random oracle. Each registration challenge tries up to 256 independent 253-bit candidates, accepting the first in [1,P). Its abort probability per new key is below 2⁻²⁵⁶. Couple to an ideal uniform oracle by charging aborts separately. On the first raw request for *any* counter of a logical key, sample the index of first success with the conditional truncated geometric distribution, independently of the uniform field challenge. Earlier candidates are uniform rejects, the successful candidate is that field challenge, and later candidates are unrestricted. Sample the unused hash bits independently. This also handles out-of-order counter queries. Keep the entire indexed block consistent on repeats.

Normalize a first request for c by privately sampling its ρ parent first if needed. The step key contains the full parent key, so this does not change the adversary's view. This ordering matters when rewinding. A first raw answer-hash request similarly samples a full 512-bit word, exposing an e with maximum atom μ. Count distinct logical samples, including proactive parents and verifier calls when the prover skipped a hash. Let the respective worst-case counts be Qρ, Qc and Qe. The probability charged for rejection-sampling aborts is at most (Qρ+Qc)2⁻²⁵⁶. Additional hash domains keep independent lazy tables. Fixed public generators are covered by the explicit relation assumption below.

## Joint extraction bound

Assume the only acceptable computational failure is finding a nonzero relation among H and the first 144 indexed generators used in the vector commitments. Such a relation is publicly testable. This assumption concerns the actual generated points. For ideal independent uniform nonidentity generators, one can embed a discrete-log instance at a random index and know the logs of all other points. A relation with a nonzero coefficient there reveals that log. This observation alone does not prove security of a particular hash-to-group implementation.

**Conditional reduction.** Let ε=Pr[E]. Choose positive δ and 0<η<1. Define

    θρ = 145/N + δ,   θc = 2/N + δ,   θe = μ + δ
    L = Qρ θρ + Qc θc + Qe θe + (Qρ+Qc)2⁻²⁵⁶.

For the game above, a resettable classical reduction obtains a nonzero generator relation with probability at least max(0, ε−L)(1−η). It uses at most

    K = ⌈log(4)/δ⌉,   M = ⌈2 log(147/η)/δ⌉
    1 + M + 146 M (1+2K)

runs or suffix replays, with natural logarithms. This is a conservative direct reduction. Its running time can be enormous. If ε exceeds the base terms by an inverse polynomial and the query counts are polynomial, choose δ below half the gap divided by the total query count. The loss includes the time of that reduction when comparing to a computational assumption.

**Prefix argument.** Condition on fixed machine tapes, including the honest client, all previous oracle answers and the exact input about to get a new answer. For a particular successful run, “selected” means that this input is the oracle key used in the final checked bad exchange. A key occurs at its first sampling even if the verifier later reads it from cache.

1. A c prefix is heavy when the conditional probability of E selecting that very c key is at least θc. Use the analogous definition for e. Discard E runs selecting a light c or e prefix. Their combined probability is at most Qc θc + Qe θe by conditioning at each possible query index.
2. A ρ prefix is heavy when E selecting this ρ key **and** selecting a heavy c prefix has conditional probability at least θρ. Discard runs with heavy selected c and light selected ρ. This costs at most Qρ θρ. The remaining anchor runs provide all three heavy prefixes. Heaviness is used only in the analysis.
3. Rewind just before the selected e sample and resample the oracle suffix, including that sample. The probability of E selecting this key with a different e is at least θe−μ=δ. M tries suffice with failure ≤η/147. The e key fixes the answer statement and first messages of the anchor, regardless of how the registration was produced in this replay.
4. Rewind before the anchor's ρ sample. To obtain a new branch, at most 145 ρ values have already been used. With probability at least θρ−145/N=δ, E selects this same key, a new ρ and a heavy child c prefix. Whenever E selects a new branch, try to complete that child. Rewind at the selected c sample and require E selecting that c key with a new c. Each of two additional challenges has success probability at least θc−2/N=δ at a heavy child. K tries per challenge give completion probability at least 1/2. Discard incomplete branches. The reduction never needs to decide whether a prefix is heavy.
5. Each attempt therefore adds a complete branch with probability at least δ/2, conditional on any previously collected branches. M attempts per branch and a union bound over 146 branches and the online fork give the stated η. These two extraction procedures refer back to the same anchor. Neither requires e to occur before or after registration in the adversary's query order.

This direct argument avoids composing independent marginal probabilities. For the separate special-sound registration benchmark, compare [Attema, Fehr and Klooß, Definition 11 and Theorem 4](https://link.springer.com/article/10.1007/s00145-023-09478-y). Their adaptive Fiat–Shamir theorem motivates binding the full prover prefix. It does not by itself establish the joint selection event above.

## From forks to one answer

For each ρ the three c responses yield slopes opening W,Z,T. Different openings on any branch give a generator relation. Otherwise the slopes are common across all 146 branches. The intercepts also open A_w,A_z,A_t by linearity. The scalar openings computed from the responses have a second divided difference committing to the identity. Either that difference yields a generator relation, or the quadratic term vanishes and the scalar intercept and slope open D₀,D₁. This recovers the five masking openings at each sampled ρ. The same degree-at-most-145 residual vanishes at 146 distinct points, forcing every equation and legal byte. See the [extractor](../../scripts/epoch27/challenge_game.py) and [Lean roots and byte realization results](../../hfhss/lean/Hfhss/BonsaiQuadratic.lean). The proof here uses the 146-by-three tree directly. It does not try to trigger the looser 147-times-cardinality count theorem using a sparse tree of 438 leaves.

For the online fork subtract the two response vectors and divide by the difference of e values. The first messages cancel. The resulting (v₀,v₁,b_t,u) satisfies the lookup image equations

    T = Com([v₀,v₁], b_t)
    D = (v₁−v₀) A + uG
    E′ = (v₁−v₀) B + v₀ G + uK.

The anchor fixes T in both extracted statements. Compare these openings for T and compare the registration opening for W with the authentic release. A discrepancy gives a generator relation by subtraction. Otherwise vⱼ=graph(j,w), whence E′−sD=vⱼG. That contradicts the anchor's winning event. No decryption or assumption about the privacy of the client's bit is required for this identity. For an honest client there is also no need to extract the OR proof of bit validity.

## What ran

Run `python3 -B scripts/epoch27/registration_composition.py` with libsodium. The local test prover uses a reproducible mask tape to create controlled forks. The anchor goes through the ordinary hashed verifier and the opposite answer challenge is accepted only under a locally programmed oracle. The extractor checked **438 registration leaves, 730 mask openings and two online answers**. It recovered the same table values and blinder and verified the exact ciphertext equation. A repeated answer, an independent valid proof for the same query and a 145-branch registration tree all failed as extraction inputs.

This exercises transcript algebra with chosen forks. The heavy-prefix reduction above is a mathematical argument, not an implementation that rewinds a deployed prover or a machine-checked security theorem. The printed example for 2⁴⁰ queries of each class has base term 2.249×10⁻⁶² before δ, runtime and the generator assumption. It is not a security-level estimate. Never recycle the demonstration masks in a real registration.
