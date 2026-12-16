# How much does challenge timing buy?

[Catgrad equations](cox-catgrad.md) · [Executable games](../../scripts/epoch27/challenge_game.py)

Run `python3 -B scripts/epoch27/challenge_game.py` with libsodium. The test generates its own local arithmetic fixtures. Repeated masks in hypothetical forks are intentional. Reusing them in a live protocol would expose the witness. These experiments give nearly tight interactive field examples, a registration extractor and an inner-product extraction lemma. They do not forge either hashed transcript.

Let P be the Ristretto255 scalar prime and N=P−1. All interactive challenges below are uniform on the nonzero field elements. The public sumcheck analysis idealizes the opening as binding to the product vector chosen before any challenge.

## Hidden registration

The statement fixes the ordered circuit, model commitment W and two-byte table commitment T. The first prover message fixes the product and bit commitment Z. The 64-layer graph has 2(64+8+1)=146 scalar constraints. After ρ the prover sends five masking commitments, then answers c. Keep all public pins and Z identical across ρ, and all five masks identical across c at each ρ.

A precise augmented extraction relation permits either of two outputs. The first is a common opening of W and T with both correct evaluations, together with the auxiliary opening of Z in the transcript. The second is any nonzero coefficient vector and blinder committing to the identity under the fixed indexed generator family. The latter is a computational failure event. A bare assertion that a Pedersen opening exists says nothing about the hidden value.

The test implements the following extraction on a tree of **146 distinct ρ, each with three distinct c**.

1. For two accepting responses, subtract and divide by the difference of their c values. The weight and auxiliary subvectors with their blinder slopes open W and Z. The output of the linear cut circuit on these slopes, with homogenizing constant 1, and its blinder slope open T.
2. Different openings at any node, including across different ρ, yield a generator relation by subtraction. Otherwise the unblinded response coordinates are affine in c at each node and have the same slopes everywhere.
3. At a node take the second divided difference of the scalar residual commitment. The right-hand side D₀+cD₁ gives the identity. The left-hand side opens that identity with coefficient R_ρ(w,z,1) by homogeneity, and the second divided difference of the last blinder. A nonzero coefficient or blinder gives a generator relation.
4. Otherwise the same residual polynomial of degree ≤145 vanishes at 146 points, so every coefficient is zero. The bit constraints enforce the byte range in this large prime field. The measured 438-leaf tree recovered all three openings and the direct execution witness exactly.

### A nearly tight counterexample

Set every parameter pair to (0,−1), so the recurrence is squaring and the correct table is [0,1]. Change branch 0 product 4 to 1 and branch 1 product 63 to −1, counting from zero. All other products are zero. The wrong table [1,0] has legal decompositions. Only two constraints fail, giving

    R(ρ) = ρ¹³⁶ − ρ⁴ = ρ⁴(ρ¹³² − 1).

Since 132 divides N, this has **exactly 132 nonzero roots**. The program enumerates them. For each other ρ, a dishonest prover can interpolate a line through the quadratic check at c=1 and c=2. The error is proportional to (c−1)(c−2). This strategy succeeds with probability 1−(1−132/N)(1−2/N), about 1.852×10⁻⁷⁴ per interactive play. The tree knowledge error is κ=1−(1−145/N)(1−2/N), about 2.031×10⁻⁷⁴. These numbers concern algebraic challenges alone. Attacks on curve assumptions require a separate work estimate.

### Hashing and adaptive statements

For the augmented relation with independent ideal field oracles, the (146,3) tree matches the special-sound protocol framework of [Attema, Fehr and Klooß, §2.6 and Theorem 4](https://link.springer.com/article/10.1007/s00145-023-09478-y). Their classical adaptive Fiat–Shamir knowledge-error expression is (Q+1)κ for Q oracle queries, capped trivially at 1. Both registration hashes include the statement and all preceding prover messages. An explicit copy of ρ in the second hash is unnecessary for that formulation.

This is a conditional application to the idealized registration protocol. The implementation hashes an encoded graph digest and canonical points, with separate labels, and samples each challenge by 253-bit rejection. Each trial accepts with probability N/2²⁵³ > 1/2 under independent random outputs. The 256-trial abort probability is below 2⁻²⁵⁶ per new prefix. A concrete reduction would account for all adaptive raw hash queries, graph-digest collisions, aborts, and generator independence. To simulate the rejection prefix from a field oracle, sample the first success index independently, populate earlier slots with uniform rejected strings, encode the oracle element in the successful slot and sample all later slots freely, even if queried out of order. Real SHA, joint extraction with the encrypted lookup and quantum adversaries are separate questions.

## Public circuit

One wrong first product in the same squaring circuit maps x=0 to y=1. The remaining 63 products agree with their inputs. The initial weighted error vanishes exactly when one of six ρ coordinates is 1. At each sumcheck round let δ be the claimed sum minus the actual sum over the forced trace. Change only the cubic's sample at zero by δ. The verifier reconstructs the true sample at one. The discrepancy polynomial is −δ(t−1)(t−2)(t−3)/6. If any round hits one of these three roots, finish with the true tips and an honest opening of the committed, inconsistent trace. The experiment exercises all 24 single-root cases and one case with none.

The attained probability for this strategy is 1−(1−1/N)⁶(1−3/N)⁶, about 24/N. With an ideal opening, a union bound gives 25/N, from six multilinear coordinates, six cubic rounds and a possible cancellation among the final combined claims. The last bound holds because the tip claims are fixed before drawing the three independent mixing coefficients. The executable samples public challenges by reducing a 512-bit hash, so a formal translation must price bias as well as the sequential hash schedule.

### What the last six rounds establish

For the inner-product argument put Bᵢ=Gᵢ+fᵢU, with f the public query and U the fresh group point. The parent point is S. For any child opening vₜ, multiplying the folded equation by t gives

    L + tS + t²H = ⟨t vₜ,B_left⟩ + ⟨vₜ,B_right⟩.

Interpolate the coefficient of t from three distinct nonzero t. This gives a parent opening with no access to the original product vector. Recursing required 3⁶=729 leaves in each of two tested trees. Adding (t−1)(t−2)U to the left side, including the parent term, passed at t=1,2 and failed at t=3.

Two independent U forks with fixed commitment C, target a and f yield

    C = ⟨v₁,G⟩ + (⟨v₁,f⟩−a)U₁ = ⟨v₂,G⟩ + (⟨v₂,f⟩−a)U₂.

Either the openings agree and satisfy the target or subtraction gives a nontrivial generator relation. The test recovers the same vector in both forks. This lemma leaves the cost and validity of obtaining independent forks of the actual hash-to-group output open. In particular, it does not turn the ideal 25/N bound into a security theorem for the concrete public argument. The public proof is deterministic and non-hiding.

## Joining the two hidden stages

An online answer proof must establish an opening of the same T as registration. If an extractor produces two inconsistent openings, subtract them. If they coincide, the online relation uses the registered answers. Establishing both extractions in the same adaptive execution is still required. A successful run of the interactive simulator alone proves no such property.

The test issues two legal independent choices under the same graph, model, nonce, table and client key. Each complete pair passes. Using the other response with the original locally retained request fails. The client must keep its actual request and proof alongside the nonce and public key. Replaying a complete valid exchange remains possible at the level of these equations. There is no freshness ledger or provider attribution. Querying both choices legitimately reveals both answers. Preserving the provider's other secrets and the client's choice under repeated adaptive use requires separate privacy arguments, including composition of the encrypted-query proof, output rerandomization and registration transcript.
