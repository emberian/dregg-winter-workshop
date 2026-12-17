# Reusing the DCR evaluator across a whole answer

**The closed evaluator can amortize its encrypted key-bit derivations across gates and across adaptive requests.** Cache a small collection of independently derived rows, then sample a row independently for each lane. The calculation below bounds the chance of a bad cache once, separately from the chance of a bad gate. It also lets several output bits share one Boolean computation.

This is a proposed variant of Part I of Gupte, Ragavan and Vaikuntanathan, [*Fully Homomorphic Encryption from Circular Variants of DCR and LPN, or of Group-Action Diffie–Hellman*, v2](https://hexagonmath.org/pdf/2612.02770v2). [Remark 10.4, p. 76](https://hexagonmath.org/pdf/2612.02770v2#page=81) leaves sharing across gates unanalyzed. The argument here is on paper, conditional on their lemmas. Their Lean results cover neither this modification nor a verifiable inference service. Page numbers below are printed pages, five behind the PDF viewer.

## What counts as an output?

[§§4.1–4.2, pp. 31–34](https://hexagonmath.org/pdf/2612.02770v2#page=36) specify one output bit per circuit. A gate can feed many consumers. The ν lanes of an evaluated ciphertext vote on **one** bit. On the ordinary branch one fresh input costs 4t bits and one evaluated result costs 4tν bits, where t is the prime bit length. There is no SIMD packing of ν different answers.

* **Bounded depth.** [Construction 8.8, pp. 60–62](https://hexagonmath.org/pdf/2612.02770v2#page=65) takes fresh encryptions under M₀ to an output under M_L. Levelization inserts identity gates, including padding outputs to L. The same evaluation key can serve many fresh jobs. Reapplying this API to an evaluated output is unjustified. The evaluator even reads only the first 4t bits of each input. Unroll a bounded generation inside the circuit, or separately justify another boundary. For m fixed output circuits on the same fresh inputs, Theorem 8.13 gives the union bound m(L+1)Δcor. Lemma 8.10 allows the setup failure to be charged just once.
* **Closed key.** [Construction 10.2, pp. 73–75](https://hexagonmath.org/pdf/2612.02770v2#page=78) takes fresh or previously evaluated ciphertexts under one modulus. [Definition 4.3](https://hexagonmath.org/pdf/2612.02770v2#page=39) even allows an unbounded strategy that sees the secret key, repeats earlier operands and chooses later circuits adaptively. The strategy chooses requests. The algorithms supply their fresh coins. With tests passing and at most q calls to Eval, [Lemma 10.8, pp. 78–79](https://hexagonmath.org/pdf/2612.02770v2#page=83) bounds any bad produced ciphertext by (q+1)·2^−(log₂ λ)². Security of this version uses the separate key-cycle assumption (10.9), beyond the acyclic DCR and LPN argument.

For [64 Bonsai reranker decisions](bonsai-engine.md), a 248,320-way ID takes 18 bits. A literal terminal ID vector requires 1,152 scalar outputs, even if only one network reply is sent. A rank among 128 candidates plus refusal fits in eight bits, or 512 outputs, **only if** the recipient can reconstruct each shortlist. The recorded public-engine replay can. A secret prompt inside the whole encrypted model changes who can reconstruct it. Releasing 64 IDs also omits stop and continuation data. Every bit of mutable state carried through the scalar Eval interface counts again, even if the ciphertext stays server-side. Internal state inside one unrolled circuit is gate work instead.

## A reusable cache for the closed scheme

Fix a passing parameter set and a closed key (Definition 10.1). Let v = ⌈log₂(λ+2)⌉. As in [Definition 8.1, pp. 55–57](https://hexagonmath.org/pdf/2612.02770v2#page=60), let ν_D round 4096(D+v²+1) up to a power of two and ν = ν₀. A bundle is good for b if at least 7/8 of its entries are units decoding to b.

1. Once per key, build B = ν/1024 independent rows. A row is the full set of 4t derived encryptions in Lemma 10.3, using disjoint fresh randomness. These encrypt bits of the modified decryption exponent. They are independent of the model and the operands given the evaluation key.
2. In every closed lane, replace step 3 on p. 74 with an independent uniform **row index** in this cache. Sample with replacement, using fresh bits. Keep the 33 independent samples per operand and every slot's fresh lift coins. Use disjoint randomness for every lane and gate. No test for a clean row is needed at runtime.
3. To return m bits, evaluate the union of their ancestor gates once. For G distinct internal NAND or identity gates set D = ⌈log₂(G+1)⌉, use ν_D lanes internally and append m identity gates of ν lanes each. Return only those m bundles. Fix each graph and its inputs before its gate coins are drawn.

**Claim.** For at most Q adaptive calls to this vector evaluator with at most M output bits in total, on inputs from fresh Enc or earlier outputs, the probability any produced bundle is bad is at most

    2 exp(−8v²) + 2^(−B/4) + (Q+M) exp(−28(v²+1)).

This includes dummy key generation. The bound holds for strategies that see the cache. It is negligible for polynomial Q and M, uniformly in the internal circuit sizes. The fixed key and cache are sampled once.

**One row.** Call a row clean when every derived unit encrypts its intended bit with phase error at most 1/(2N*). By [Lemma 10.3, pp. 75–76](https://hexagonmath.org/pdf/2612.02770v2#page=80) and the capped-draw accounting in [Lemma 10.6, p. 77](https://hexagonmath.org/pdf/2612.02770v2#page=82), its failure probability is less than 1/1024. Specifically, 4t exact reads cost at most 8t/Ξ in interval failure and at most 4tV capped field draws cost at most 4tV·2^(−t²). These are subsets of the bounds 3/8192 and 2/8192 in that proof. This step uses the **clean input** conclusion of Lemma 10.3(b), stronger than simply decoding one bit correctly.

**One cache.** With Z unclean rows, independence given the closed key yields

    E[64^Z] ≤ (1 + 63/1024)^B ≤ 2^(B/8)
    Pr[Z ≥ B/16] ≤ 2^(B/8) / 64^(B/16) = 2^(−B/4).

The middle inequality follows by raising 1087/1024 to the eighth power. B ≥ 4(v²+1). Fix the entire cache, including its bad indices, outside this exceptional event. No union bound over reuses is needed for this event.

**One gate.** Condition on the entire preceding history with good operands. The next lane selects an unclean row with probability at most 1/16. An operand majority among 33 samples is wrong with probability below 1/1000 per operand as on p. 78. For a clean selected row and fixed operand selections, Lemma 10.5 identifies the decoder's value and [Lemma 8.9, p. 63](https://hexagonmath.org/pdf/2612.02770v2#page=68) bounds fresh slot error by 1/2048. That lemma accepts fixed clean input units and transition keys, including the same closed transition at every level. Thus

    p_lane ≤ 1/16 + 2/1000 + 1/2048 < 0.065.

Even two lanes that happen to select the same row are functions of separate fresh random tapes and the fixed cache and history. Conditional independence therefore holds **before** their row indices are drawn. By [Lemma 4.15(a), p. 39](https://hexagonmath.org/pdf/2612.02770v2#page=44), the probability an n-lane gate is bad is at most exp(−n/144), since 2(1−7/8−0.065)² > 1/144.

**One graph, then the session.** Charge the first bad gate in topological order. All of its operands must be good. The probability for this graph is at most

    G exp(−ν_D/144) + m exp(−ν/144) ≤ (1+m) exp(−28(v²+1)),

using G ≤ 2^D and 4096/144 > 28. Condition on the history before each graph as in Lemma 10.8, sum these charges, then add the single cache event and the two prime sampler failures from [Lemma A.4(a), p. 145](https://hexagonmath.org/pdf/2612.02770v2#page=150). This proves the claim. The argument also works with fresh derivations throughout by using the original lane bound and dropping the cache event.

### What the saving buys

For S = Σ(Gν_D + mν) lane executions the fresh version of this graph schedule needs 4tS derived reads. The cache needs 4tB once, 16t²B additional bits for stored units and one random row selection per lane. All S lane circuits remain. A lane still prepares up to 66 selected operands and runs up to H slots with fresh reads ([Appendix C, p. 153](https://hexagonmath.org/pdf/2612.02770v2#page=158)). The improvement is in **derivations**, with no measured wall-time ratio. All cache entries are polynomial-time public postprocessing of the evaluation key, so an IND-CPA adversary can simulate the cache by itself. This argument uses the unconditioned distribution, with no oracle identifying clean rows.

A passing parameter set is essential. [Remark 8.3, p. 58](https://hexagonmath.org/pdf/2612.02770v2#page=63) reports that the example template fails test 7 below roughly log₂ log₂ λ = 400. On failure the specified algorithms send bits in clear. A confidential service would have to refuse before accepting data. The derivation saving leaves this obstacle intact.

## What a verifier must still establish

**Counterexample to checking only a good input and existence of a legal evaluator tape.** Take a ν-lane input with ν−1 canonical encryptions of zero and one canonical encryption of one, using the constants on p. 74. This is good for zero. Apply the original closed evaluator to the identity circuit with that input as the output wire. For the appended identity, there is a legal selection tape choosing the unique one on all 33 draws in each of ν lanes. Its probability is ν^(−33ν). Conditional on those selections, every lane's decoder circuit targets one. By Lemma 10.6 and independence of the remaining lane coins, there is positive probability all lanes decode to one. The resulting ciphertext passes an existential check of that computation and decrypts to the wrong value.

This refutes a **local** proof rule. The example does not establish that this bundle occurs in an honest Enc history or that finding a bad tape on such a history is efficient. It illustrates why an honest-coin correctness bound alone cannot justify letting the prover choose the coins. A verifiable design must bind the starting ciphertexts, circuit, weights, state and successor, and either enforce the required randomness law or prove correctness by another argument. The same obligation applies to any cached setup. A short seed expansion would need its own computational justification.

The provider can use private weights as circuit constants, but IND-CPA hides client messages from the evaluator. It gives no circuit privacy against a decrypting client. Encrypting weights under that client's key and handing them the ciphertexts exposes the weights. Keep unreleased wires server-side and require a circuit-private release or joint decoding, plus a proof tied to the enrollment and verified before any decryption reaction. The [rolling verification design](confidential-input.md) tracks these separate obligations.

### Arithmetic check

The following exact checks cover the constants above. They do not implement DCR or check the paper's parameter tests.

```python
from fractions import Fraction as F
from math import comb

assert F(1087, 1024)**8 < 2
p33 = sum(F(comb(33, i) * 7**(33-i), 8**33) for i in range(17, 34))
assert p33 < F(1, 1000)
assert F(1, 16) + F(2, 1000) + F(1, 2048) < F(65, 1000)
assert 2 * (1 - F(7, 8) - F(65, 1000))**2 > F(1, 144)
assert F(4096, 144) > 28
```
