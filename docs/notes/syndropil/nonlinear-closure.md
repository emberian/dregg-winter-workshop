# Can every intermediate read disappear?

**Yes for some private models. The dense 64-square control needs all 68 linear coordinates even to choose one ID.** Those two facts suggest a test before investing in a compiler. Look for translations of the input that preserve the whole decision function, then ask whether the surviving coordinates interact. A small state across one cut answers neither question.

[Executable](../../../scripts/epoch27/syndropil/nonlinear_closure.py) · [Original control](semisymbolic.md) · [Private inputs](confidential-input.md) · [Linear cuts](../cox-ports.md)

Use the same prime p = 65,521, D = 5,120 inputs, 64 square gates and four scores. Maximize canonical residues, breaking ties by first index. Inputs range over the entire field vector space. The results below concern an isolated decision. A restriction to reachable prompts, floating-point rounding or a continuation with hidden cache would change the problem.

## Exact minimum for a single projection

For any function f on a prime-field vector space, its periods

    H = {v | f(x+v) = f(x) for every x}

form a linear subspace by composition and repeated addition. A factorization f(x) = g(Ax), even with both A and g private and g unrestricted, requires ker A ⊆ H. Conversely, take any quotient matrix with kernel H. The output is constant on each fiber, so a decoder exists. **The exact minimum rank is codim H.** This is a statement about factorization, independent of the efficiency or privacy of the decoder.

In the seeded [graph](../../../scripts/epoch27/syndropil/semisymbolic.py), the first 68 columns of Q are invertible. Thus all bases (a,b) ∈ F⁶⁴ × F⁴ are available independently. In base coordinates,

    gᵢ = aᵢ + Σ_{j<i} Tᵢⱼ uⱼ      uᵢ = gᵢ²
    scores = b + C u.

1. First argmax has no nonzero period h over four free scores. At the all-equal vector with value −h₀, index zero must still win after translation. Its translated score is zero, forcing every hᵢ = h₀. A common nonzero shift c changes the winner on (0,−c,0,0) from 1 to 0.
2. For a period on bases, the change in scores depends on a alone. Vary b freely. By step 1 that change must vanish identically.
3. If any read changes, take the **last** such gate i and a prefix witnessing a nonzero read difference δ. Vary aᵢ. Earlier writes stay fixed on each side and later writes agree across sides. Yet the difference in uᵢ has slope 2δ in aᵢ. Column i of C is nonzero in the fixture, contradicting step 2. So all reads agree, which forces the entire base translation to be zero.

Consequently H = ker Q and **rank 68 is necessary and sufficient**, including for ID alone. The script checks both matrix hypotheses and exhibits an ID change for each unit base shift. The argument excludes every nonzero combination of shifts. It places no bound on arbitrary secure protocols, nonlinear encoders, or the number of network rounds.

## A closure with only fifteen nonlinear features

Let u₀ = z and uᵢ = (sᵢ uᵢ₋₁)² for 64 private scales, with four private weighted sums over **all** writes. In F, xᵖ = x. Reduce a positive exponent e to 1 + ((e−1) mod (p−1)), retaining the value at zero. Doubling first visits 2,4,…,32,768, then returns to 16 since 65,536 − 65,520 = 16. The orbit closes forever.

Track c₀ = 1 and cᵢ = (sᵢ cᵢ₋₁)². Accumulate each head column times cᵢ into the bin for its reduced exponent. The entire score function is now a secret 4 × 15 matrix times fifteen powers of z. These independent monomials are also necessary for a universal **linear** readout with arbitrary heads, since a head can select any one. The control matched all 262,084 scores over the whole field. Preparing the matrix takes 64 scale products, 64 squares and 256 tap products. Online, 15 squares and 60 products suffice after z. This is an exact instance of [finite-field linear representations, §§2 and 5](https://arxiv.org/html/2010.14601), distinct from the fitted dynamics measured by [Kayal and Dashti](https://arxiv.org/abs/2611.29113).

Two boundaries matter.

* Translate z by one before the first gate with unit scales. The fifteenth write now distinguishes 1 and −1, impossible for any combination of the fifteen even powers.
* If z = qᵀx for a **private arbitrary** q, the fifteen features are themselves private. A fixed public feature vector of x with only a linear model-dependent readout must span (qᵀx)³²⁷⁶⁸ for all q. This family spans all homogeneous monomials of that degree. Their multinomial coefficients are nonzero since the degree is below p, and their coefficients as functions of q are linearly independent by polynomial uniqueness on the field grid. Hence the public feature count is at least binom(5,120 + 32,768 − 1, 32,768), a 21,638-bit integer. A protected projection followed by protected squarings remains possible.

## One masked request, one checked ID

There is a different way to handle secret q. Suppose the **authorized ID itself** has the form

    k = Σᵢ fᵢ(qᵢᵀ x) ∈ {0,1,2,3}.

The sum is in F. Stack the w secret rows in A. Each fᵢ may be arbitrary. For w = 1, replace Q by an outer product while keeping the original dense T and compute the winner for every scalar base. For w = 3 the executable counts three private binary votes derived from the same graph on different projections. The client is entitled only to the count. Neither example implements the original dense Q.

Use **trusted, release-specific preprocessing** with private authenticated delivery to each party. The dealer knows the model, binds A and the tables to the registered computation and must never collude with the evaluator or client. Only the provider and client participate online. The provider and its machine operator may know the model. The following construction uses a shifted lookup, related to [ROTL, §5](https://petsymposium.org/popets/2026/popets-2026-0058.pdf), with a private check over the addresses and aggregate. ROTL studies a different setup and public tables.

Draw independent uniform a ∈ Fᴰ, r ∈ Fʷ, α ∈ F⁹ˣʷ, E ∈ F⁹ˣᴰ, β ∈ F⁹ excluding the zero vector, and independent eᵢⱼ ∈ F⁹ for each row i and address j ∈ F.

* Give the client a, α, β, E and e. Give the provider the following single-use material, with αᵢ denoting column i.

      d = r − Aa
      M = αA + E
      tᵢⱼ = αᵢ dᵢ + β fᵢ(j−rᵢ) + eᵢⱼ

* Client sends m = x+a. Provider returns the masked indices j = Am+d and one aggregate tag u = Mm + Σᵢ tᵢⱼᵢ.
* Check canonical shapes and residues. Accept the unique k in the allowed set satisfying

      u = αj + βk + Em + Σᵢ eᵢⱼᵢ.

The indices equal Ax+r, so the identity follows by substitution. Keep the tags aggregated. Separate component tags would reveal votes. Both parties must retire the material on first use, even on failure, with no second attempt or acceptance feedback. A real service would need durable single-use enforcement and authenticated release and session identifiers.

**What each side sees.** Independent masks make d, M and the full t uniform and independent of a, α and β for fixed model. Thus m is uniform to the provider, including given its setup. For a client making one request, even an arbitrary m specifies x = m−a. Given its setup, j is uniform and the reply tag can be simulated from j and just the authorized ID by the check equation. The honest provider must respond once. Reusing material discloses x′−x to the provider and A(x′−x) to the client. Timing, abort behavior and information in the ID oracle are separate concerns.

**One-attempt integrity.** Condition on the provider's material and m. Let j denote the correct address vector. For a claimed j′ subtract Mm and the genuine table tags at j′ from the claimed tag. To accept k′ the chosen residual must equal

    α(j′−j) + β(k′−Σᵢ fᵢ(j′ᵢ−rᵢ)).

For j′ ≠ j, even fixing a, r and β leaves α uniform. At j′ = j, a wrong k′ requires guessing a nonzero multiple of uniform nonzero β. A union bound gives at most 4/(p⁹−1) < 2⁻¹²⁸ per attempt. The dealer's correctness is assumed. There is no public receipt, no attestation and no guarantee of service.

### Cost and falsification

At two bytes per field element the one-use inventory and traffic are

| Width | Client setup | Provider setup | Upload | Reply incl. tag |
|---:|---:|---:|---:|---:|
| 1 | 1,281,814 B | 1,271,540 B | 10,240 B | 20 B |
| 3 | 3,640,606 B | 3,630,300 B | 10,240 B | 24 B |

The provider additionally holds A (2wD bytes). One pass over A and M costs (w+9)D field products plus w tag reads and additions. The client spends 9D products on E, 9w on α and up to four nine-word candidate tests. Both can stream the request, keeping the one-use inventory and O(w+9) working field words. There are no online gate reads. The 18-byte private tag is the only check traffic. There is no slower replay. Dealer preparation includes Aa, αA, and writing 9wp masked table words **per use**. A reusable scalar winner table for the dense T costs p(68 + 2,272 + 64) = 157,512,484 field products including squares plus 3p comparisons by direct enumeration, versus 2,404 products after a single clear projection. A Cartesian table for just two coordinates already takes 4,293,001,441 rows. No end-to-end timings or distributed setup were measured.

**Can many cheap tables recover the dense ID?** Even an unlimited sum of functions of affine projections of rank at most two fails here. Restrict the free bases to zero gates and scores (0,x,y,z). Every such summand sums to zero on F³ since each nonempty fiber has size divisible by p. ID 0 wins only at the origin. ID i > 0 wins

    Σ_{a=1}^{p−1} a^(i−1) (a+1)^(3−i)

times, by counting ties. These counts reduce to −1,0,0 respectively since sums of first and second powers vanish. The ID sum is −1, and even an injective field recoding gives code(0)−code(1) ≠ 0. A nonlinear decoder after the sum changes this premise.

Run with Python 3.10+ and NumPy from the repository root.

    python3 -B scripts/epoch27/syndropil/nonlinear_closure.py

Both examples returned ID 1. Nine single-word edits per example, a wrong address in each coordinate and a different request's reply failed. Removing address authentication let each wrong-row substitution change the accepted ID. Reuse exposed both differences. The script uses public seeded coins and in-process arrays for algebra checks. It supplies no secure randomness, transport, durable state or trusted dealer implementation.
