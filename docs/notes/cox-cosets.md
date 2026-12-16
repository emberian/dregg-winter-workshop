# Can an equivalent representative carry evidence through a nonlinear gate?

Yes for an exact bilinear gate. The catch is that a representation can transport evidence through a multiplication even when binding the result to the next gate still needs fresh correlations. This [executable control](../../scripts/epoch27/cosets.py) combines [Kronecker substitution](https://people.eecs.berkeley.edu/~fateman/papers/polysbyGMP2.pdf) with the degree-two check underlying [QuickSilver](https://eprint.iacr.org/2021/076.pdf). The experiment tests a way to implement that algebra. It offers no general proof system or claim of novelty.

## The integer product

Define the new model over the centered field of order p = 1021. A wire carries a semantic value x and a mask t, both in [−510,510]. With R = 2²⁰, represent x by any word t + R x. Centered rounding recovers x independently of t. Multiplying two such words gives

    (t + R x)(s + R y) = ts + R(ty + sx) + R² xy.

The largest absolute mixed coefficient is 520,200, below R/2. Each signed digit is recoverable with shifts and centered remainders. A signed 64-bit product suffices. Reducing the top digit modulo p yields the next semantic value z. Subtract a fresh tag h from the middle digit to get the linear coefficient of the gate check below. Even in the integer implementation, the semantic contract is the finite-field product. An unconstrained integer quotient or a floating-point activation would change that contract.

One shift less already fails on x = y = s = t = 510. A carry increases the decoded semantic product by one. More generally, symmetric carry-free extraction for all masks and inputs of magnitude at most T requires R/2 > 2 T². Here two separate 10-bit symbols become one **30-bit** signed word. One wide product supplies all three coefficients, at a storage penalty over the separate symbols. Only the constant coefficient can be entirely precomputed at a gate.

For a public integer linear map W, the low coefficient is Wt. A 128-trit group fits the low digit since 128 × 510 < R/2. Unpack before multiplying by each group's scale. For a full dot with signed weights up to 127 the low digit can overflow. The worst 17,408-wide example produces carry 1,075. If the untrusted evaluator knows its tags offline, it can precompute c = round(Wt/R). Subtract c from the high digit and restore Rc to the low digit before field reduction. Putting data in the low digit would make this correction input-dependent. Caching Wt itself is a serious competitor whenever the tag transform is static. No speedup or reduction in memory traffic has been measured.

## A private check and its cost

Assume one untrusted evaluator, known weights independently pinned by the verifier, fixed public input and claimed final output, and an ideal supply of fresh vector oblivious linear evaluation (VOLE) correlations. A designated verifier has a hidden uniform field key α. For the initial state and each fresh product wire the evaluator receives uniform independent u,t. The verifier gets k = t + αu. Once the evaluator sends d = x − u, the verifier can form K = k + αd = t + αx.

1. Propagate t, u and k through every public linear map, including residual additions. The latter two transforms can be prepared offline. A verifier can compute Wd directly. Alternatively, the evaluator sends a proposed correction e = Wx − Wu. The verifier checks λ·e = (λW)·d for a fresh secret uniform vector λ, with λW prepared offline. Derive the output key from Wk + αe. Never expose the checking coins or intermediate verdicts to the evaluator.
2. Once **all** corrections, endpoint tags and the claimed output are fixed, reveal independent uniform field weights ρ for the product gates. Require endpoint keys to match the supplied endpoint tags plus α times the public endpoint values. The evaluator sends the two weighted sums A = Σρ ts and B = Σρ(ty + sx − h). The verifier tests

       Σρ (Kx Ky − α Kz) = A + α B.

   Indeed Kx Ky − α Kz has quadratic coefficient xy − z. The fresh h at z resets degree after every gate. The evaluator must retain the coefficients, reconstruct them or use another commitment mechanism to answer a late challenge. A new key and correlations are required for each independent experiment.

If the fixed corrections violate any linear equation, one such hidden test misses with probability 1/p. Otherwise all internal values are defined by the corrections and the offline masks. A false public endpoint with a fixed supplied tag passes at most one key. If both endpoints bind and there is an incorrect product, the weighted quadratic coefficient vanishes for a fraction 1/p of ρ. For all remaining ρ, any two response coefficients supplied independently of α fit at most two keys. The worst bound for one execution is (3p − 2)/p². It assumes no pre-verdict leakage and a transcript fixed in the stated order. It concerns output consistency with a known field circuit. It says nothing about physical execution, public verification, zero knowledge or hiding the weights.

The script exhaustively achieves 3,061 false accepts among 1,042,441 challenge/key pairs by guessing two roots. This gives only 8.412 bits per check. Sixteen independent complete instances would clear 128 bits of this algebraic bound, with corresponding extra expense. Two broken variants accept a wrong two-gate readout for every one of the 1,021 keys. Announcing ρ early allows two product errors to cancel. Omitting a linear correction check allows the evaluator to change an input to a perfectly consistent product.

## What was exercised

Run `python3 -B scripts/epoch27/cosets.py` with NumPy. The control checks 64 synthetic residual FFN blocks with 5,120 channels, 17,408 gates and nine positions, totaling **10,027,008** bilinear gates. Every signed projection, semantic product, residual state and gate authentication equation is checked against its separate arithmetic. The maps use sparse signed taps. Attention, learned weights, stock activations, samplers and model quality are outside this experiment.

The control shares one process, uses deterministic test coins and checks the linear corrections exactly. It evaluates late-challenge algebra in lockstep to save the tape, so it exercises neither transcript binding nor the operational cost of a late response. The example schedule sends d for the initial state, both projected branches and each product, and computes the sparse down correction locally. This already costs 30,127,104 field symbols (37,658,880 bytes at ten bits) before endpoint tags, challenges or correlation generation for one instance. A delegated dense down correction would take another 3,686,400 bytes. The two response elements alone conceal that cost.

## Why rounding has to be designed with the proof

Try to replace the field gate with a fixed-point gate xy = 512z + r, where r is in [−256,255]. At xy = 0 the wrong pair (z,r) = (2,−3) has perfectly legal ranges and satisfies the equation modulo 1021. Every challenge accepts. Repeating the same field check cannot repair this. For shared integer witnesses of magnitude at most 510 and a correctly ranged remainder, the discrepancy is bounded by 510² + 512 × 510 + 256. A second field of order 1031 would bring the combined modulus above this bound. One must still authenticate the ranges and the equality of witnesses across the two fields. The script tests both the alias and the range calculation.

The most useful open problem is to build the freshness and degree reset into a numerical operation the model already needs. Numerical redundancy by itself supplied the coefficients. It did not supply a binding challenge, a fresh mask, or an authenticated rounding rule.
