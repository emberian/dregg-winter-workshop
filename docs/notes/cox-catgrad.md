# One Catgrad graph, two checks

[Source and build instructions](../../scripts/epoch27/catgrad/README.md) · [Public experiment](../../scripts/epoch27/catgrad_cut.py) · [Hidden experiment](../../scripts/epoch27/catgrad_hidden.py) · [Lean interface theorem](../../hfhss/lean/Hfhss/BonsaiContinuation.lean)

The same [Catgrad](https://github.com/hellas-ai/catgrad/tree/7629a506680fdd9380706bd31b43017d1bf153fc) circuit drives both experiments. It has 64 scalar residual blocks over the Ristretto255 scalar field. It is a test of composition. The field operations differ from Catgrad U32 machine arithmetic and from Bonsai inference.

    h[i+1] = h[i] + (h[i] + a[i]) (h[i] + b[i])

The compiler first identifies shared wires. The interface of an open hypergraph consists of ordered input and output ports mapped into its vertices. Tensor puts graphs next to one another. Composition takes a quotient that identifies the output and input vertices along the join. In the [local open-hypergraphs implementation](https://github.com/hellas-ai/open-hypergraphs/blob/d746affdc347b9a6137f34feeaf4bd97c4a8334b/src/strict/open_hypergraph/arrow.rs#L131-L150), the two cospan legs are coequalized. Assignments to this quotient are precisely pairs of assignments agreeing at the interface. This is the pullback on valuations. Forgetting internal assignments takes the image at the public boundary. See [Spivak on wiring diagrams and relations](https://arxiv.org/pdf/1305.0297#page=11).

Our adapter checks that direct compilation, either association of three blocks of depths 17, 29 and 18, and both compositions after compilation give the same graph. A skip rewire at block 37 changes only one operand. A control setting the two possible source values equal makes *all* wire values agree. Even here, a proof for one pinned graph fails on the other.

## What can be forgotten?

Let S(b,c) describe every allowed future observation c from state b. Replace b by a label π(b) before joining the two graphs. In general that allows the prefix and suffix to choose *different* representatives with the same label. Lean proves the criterion for preserving the relation for every prefix.

    π(b) = π(b′)  implies  ∀c, S(b,c) ↔ S(b′,c).

This is an exact semantic statement. With gate and readout observations linear in unresolved writes, it gives the [quotient by the kernel of the future response matrix](cox-ports.md). Add evidence observations E and the linear case becomes the quotient by ker S ∩ ker E. A later request for an arbitrary exact dot product separates every pair of distinct vectors. So do all multilinear evaluation queries, because Boolean vertices recover individual entries. A prover answering those queries from its summary alone needs an injective summary. The theorem does not preclude a short public commitment, witness recomputation, restricted checks, or probabilistic acceptance.

A commitment is a different kind of interface. A Pedersen group element has openings to every scalar in an existential model. A computational binding or extraction argument must tie openings together. The experiments therefore use *one shared witness variable* per wire, and glue before hiding. Fresh masks and challenges are separately scoped protocol resources. Applying a graph copy operation to a secret one-time pad would need a separate justification.

## Public arithmetic with one linear opening

Cut every product output into a formal symbol z. The left inputs u, right inputs v, and final output y now form a linear map L of the input, weights and z. Each product has a local obligation uᵢvᵢ = zᵢ. All other wiring is exact by substitution.

1. Commit to z as C = Σ zᵢGᵢ before the challenges. Use a random multilinear equality weight and a cubic sumcheck on u·v − z, where the dot here means **coordinatewise** product. Six rounds reduce 64 equations to three claimed evaluations ũ(r), ṽ(r), z̃(r).
2. After those claims are fixed, select random coefficients a,b,c. The combined claim a ũ(r) + b ṽ(r) + c y + z̃(r) is linear. Push the first three coefficients back through L. Addition duplicates its coefficient, copy sums its incoming coefficients, and a product is a cut. Its output coefficient belongs to z, while the two input coefficients are injected independently. This is a transpose of the cut graph, not differentiation of the original polynomial.
3. Subtract the contribution of the public inputs and weights. One linear claim ⟨q,z⟩ = t remains. Use a fresh hash-derived point U and fold Gᵢ + qᵢU against the target C + tU. The prover supplies two cross terms per round, then a final scalar. The verifier never calls an ideal table oracle.

This is a specialization of established [sumcheck and R1CS techniques](https://www.microsoft.com/en-us/research/publication/spartan-efficient-and-general-purpose-zksnarks-without-trusted-setup/) and [inner-product folding](https://crypto.stanford.edu/bulletproofs/). The 1,120 bytes include the product commitment, 18 sumcheck scalars, three endpoint scalars, 12 curve points and the last scalar. The verifier still walks the linear circuit and folds all generators. The claim is compact communication. No verifier speedup, witness hiding, post-quantum security, or formal Fiat–Shamir reduction follows. The [larger synthetic experiment](cox-adjoint.md) takes a different approach with structured model queries and one ideal opening.

Tests altered each product in turn, recomputed all later gates and produced a fresh proof attempt. All 64 attempts failed. Dropping accumulation at fanout broke the transpose test. Substituting the graph with genuinely equal wire values failed because the graph pin also enters the challenge.

## Oblivious query against a hidden circuit

This second experiment uses the certificate in [catgrad_hidden.py](../../scripts/epoch27/catgrad_hidden.py), not the public proof above. The private model is the vector of 128 field weights. The permitted input is a bit and the answer is a byte. The model owner can therefore evaluate **both** possible inputs before any query exists. We deliberately choose the last two weights to produce test labels 37 and 173. This tests the algebra, without a training or utility claim.

During registration the owner commits separately to the weights W, the two answers T and the product wires and output decomposition bits Z. Both branches use the same W. Each branch contains 64 product constraints, eight Boolean constraints and one recomposition constraint. Additions and the answer ports are evaluated by substitution. The client must independently pin the ordered graph, field, roles and model commitment.

Homogenize the constraints with a variable t. A product becomes uv − tz, a bit d becomes d(d−t), and byte decomposition becomes t(y−Σ2ʲdⱼ). The initial input is 0 or t. After the three commitments, fold the 146 residuals into R with powers of a challenge ρ. A fixed nonzero discrepancy polynomial has at most 145 roots. This bound assumes a fixed witness before ρ. Both ρ and c are sampled from nonzero scalars by hashing with rejection. The separate fixed-polynomial collision terms are bounded by 145/(P−1) and 2/(P−1), where P is the scalar modulus.

Take a fresh mask k on the secret vector s = (W,Z). The polynomial in c

    R(k + cs, c) = q₀ + cq₁ + c²R(s,1)

has degree at most two. Commit to the masks of W, Z and their linear answer port, and to q₀,q₁ with separate blinders. After c, send k+cs and four combined blinders. The verifier checks the three linear openings and the commitment identity for q₀+cq₁. The last check fails on a nonzero quadratic coefficient except for the corresponding challenge collisions or binding failures.

The code also constructs an accepting transcript for specified interactive challenges using only public commitments. Three distinct responses to the same initial commitments at fixed ρ allow a useful extraction argument. Taking second divided differences of the response openings gives either affine responses or a generator relation. In the affine case the quadratic coefficient has to vanish by the same binding assumption. The executable flips a valid digit to break one byte decomposition. A dishonest linear polynomial through the values at c=1,2 passes both interactive checks and fails at c=3. This demonstrates why two responses alone do not suffice. A full argument would have to extract consistently across ρ, justify challenge generation under adaptive use and compose with the online proof. This simulator and the negative tests do not establish general zero knowledge or malicious security.

For each query the [existing lookup](../../scripts/epoch27/oblivious_lookup.py) proves an encrypted bit is legal and returns a randomized encrypted selection with an evaluation proof. The combined `receive_registered` entry point derives the job context from the same graph, model and table, checks registration and verifies the original query and reply before decryption. A valid lookup proof for an uncertified table fails that join. A different model with identical authorized results fails the model pin.

| Component | Bytes |
|---|---:|
| Registration proof | 9,024 |
| Model and table pins | 64 |
| Query including fresh client public key, ciphertext and bit proof | 224 |
| Reply including encrypted answer and evaluation proof | 224 |

Sizes exclude graph description, transport, nonce, version agreement and publisher authentication. This demonstrates a way to separate reusable model certification from input-oblivious selection. It has exponential table cost in the number of unrestricted input bits. Querying both choices reveals the entire permitted function. There is no protection from inference using legitimately obtained outputs, side channels or a malicious implementation. This is variable-time educational code with no deployed service changes.

## Host cost

On an M2 Max, Python 3.15.2 and libsodium, the [small timing control](../../scripts/epoch27/catgrad_bench.py) measured a 0.073 ms clear pass, 14.80 ms proving and 4.99 ms checking the public argument. Hidden registration took 31.09 ms and checking it took 15.02 ms. These are medians of five iterations after one warmup. Public proving takes an existing trace. Registration takes an existing two-input witness, excludes generation of that witness and does not include any online lookup. The proof costs dwarf the computation on this example. The datum to carry forward is the shape of the shared relation, not a speed claim.

## Reproduce

Use Python 3.10 or later with libsodium providing Ristretto255. The Rust bridge also needs the two Hellas checkouts. The checked-in graph lets the Python controls run without rebuilding Rust.

```sh
python3 -B scripts/epoch27/catgrad/check.py
python3 -B scripts/epoch27/catgrad_cut.py
python3 -B scripts/epoch27/catgrad_hidden.py
python3 -B scripts/epoch27/catgrad_bench.py
(cd hfhss/lean && lake env lean Hfhss/BonsaiContinuation.lean)
```
