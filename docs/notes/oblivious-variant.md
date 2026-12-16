# Private evaluation by compiling signed state transitions

Can an encrypted client query a hidden model on 64 private bits without either enumerating all answers or sending back every activation? In one restricted architecture, yes. The [executable control](../../scripts/epoch27/oblivious_variant.py) compiles 128 hidden weights into 65 hidden coefficients. A client encrypts a reversible change of coordinates on its 64 bits. The provider answers with one randomized encrypted integer and a proof against the compiled commitment.

This mutates the [Catgrad two-choice construction](cox-catgrad.md). It reuses the registration checker, the exponential ElGamal operations and the folded representation proof. The new graph is defined directly by a recurrence in Python. It has no Catgrad lowering or language-model quality claim. [Evaluating Branching Programs on Encrypted Data](https://www.iacr.org/archive/tcc2007/43920574/43920574.pdf) is prior work on a broader class. The point here is to determine what restrictions permit a single, directly authenticated affine evaluation.

## A class closed under composition

Fix n, public transition order and initial state h₀ = 0. At each step choose one of two hidden translations uᵢ,vᵢ in {0,1,2,3}. The second choice also reflects the incoming state.

    xᵢ = 0  ⇒  hᵢ₊₁ =  hᵢ + uᵢ
    xᵢ = 1  ⇒  hᵢ₊₁ = −hᵢ + vᵢ

Equivalently the step is an affine map h ↦ sh+t with s in {−1,1}. Composition gives (s₂s₁,s₂t₁+t₂). The sign acts on every preceding translation, so the original input variables interact over arbitrarily long suffixes. Each block can be composed independently. The final authorized output is the integer hₙ in [−3n,3n].

Let bᵢ be the XOR of xᵢ through xₙ₋₁, and set bₙ = 0. Every Boolean b is legal because xᵢ = bᵢ XOR bᵢ₊₁. A client can compute these parities without weights. The sign on the translation at i is 1−2bᵢ₊₁. Using xᵢ(1−2bᵢ₊₁) = bᵢ−bᵢ₊₁, its contribution is

    uᵢ + (vᵢ−uᵢ)bᵢ − (uᵢ+vᵢ)bᵢ₊₁.

Summing gives hₙ = α + Σ βᵢ bᵢ, where α = Σ uᵢ, β₀ = v₀−u₀ and βᵢ = vᵢ−uᵢ−uᵢ₋₁−vᵢ₋₁ for i>0. This is a public nonlinear feature map followed by a hidden linear head. Arbitrary hidden transition slopes would make the suffix feature depend on the model, losing this simplification. A model that required the input to be a previously committed x would also need a proof linking that x to these parities.

## A concrete privacy limit

This representation is optimal in dimension among exact linear heads over fixed public features for the unrestricted weight family. Models with one unit vᵢ and all other weights zero realize bᵢ−bᵢ₊₁. These span all n coordinate functions. Setting uₙ₋₁ = vₙ₋₁ = 1 and all others zero realizes the constant 1. Hence the function span has dimension n+1. This dimension argument is **not** a lower bound on the bandwidth of arbitrary encryption schemes.

Even a perfectly private protocol exposing only hₙ lets a client recover the entire compiled function using n+1 legitimate requests. Query b = 0 for α and each unit vector for one α+βᵢ. The test reconstructs the coefficients from the serial evaluation oracle, without spending time generating 65 cryptographic transcripts.

The original 2n weights have additional degrees of freedom. Add δ to both translations at i and compensate with −δ and +δ on the respective branches at i+1. The intermediate state shifts by δ and the following state returns exactly. These n−1 independent shifts span the kernel over the field. The bounded labels can restrict the allowed shifts. The test gives two *legal* distinct releases with the same compiled coefficients for every input. Each registers correctly against its own model commitment. Swapping the model commitment rejects the other certificate.

## Registration and query

1. The publisher pins the recurrence, its ordered input convention and a blinded vector commitment to all 2n labels. The [masked quadratic protocol](../../scripts/epoch27/catgrad_hidden.py) uses 4n auxiliary bits to check the label ranges and binds the linear image (α,β) to a second commitment. The customer needs an independently authenticated original pin.
2. The client sends a fresh ElGamal key and encrypts each parity with fresh coins. One proof covers knowledge of the decryption key, opening of every ciphertext and the Boolean constraints. After fixing all encrypted pairs, fold bᵢ(bᵢ−1) with powers of ρ. Apply the same homogeneous degree-two check to masked bits z = m+cb at t = c. The response carries one commitment to the linear coefficient, the challenge, a key response, a blind response and two response scalars per encrypted parity. The verifier reconstructs the remaining commitments.
3. With ciphertexts (Aᵢ,Bᵢ), message generator G and client key K, compute D = Σ βᵢAᵢ + rG and E = αG + Σ βᵢBᵢ + rK. The [folded proof](../../scripts/epoch27/hidden_ports.py) authenticates the opening of the compiled commitment and both ciphertext equations using the *same* vector of coefficients, commitment blind and fresh r. A digest binds the pins, nonce, original ordered query and its proof.
4. The client checks registration, the retained query and the reply before decryption. The checker decodes only the bounded signed range. Exponential ElGamal makes arbitrary wide outputs impractical here.

For the isolated interactive algebra, holding openings fixed, the registration fold has 6n equations, hence at most 6n−1 roots for a nonzero discrepancy. The query fold has n equations, hence at most n−1 roots. For either fold with nonzero residual, a fixed dishonest line fits the quadratic at at most two challenge points. With independent uniform nonzero coins the respective one-attempt error bounds are at most (6n+1)/(P−1) and (n+1)/(P−1) for scalar order P. These are *conditional* algebraic bounds, not security bounds for the hashed or folded protocols. There is no proof here of joint adaptive extraction, zero knowledge under repeated use, generator binding, or a Fiat–Shamir reduction.

With honest client encryption, secrecy of the bits additionally needs the appropriate group assumption and privacy of the query proof. Reusing one coin reveals the difference between the corresponding bits. With a well-formed query the unrandomized reply can distinguish two models returning the very same authorized answer. For ciphertext coins kᵢ and two sets of slopes β and γ giving that same answer, translating r to r+Σ(βᵢ−γᵢ)kᵢ yields identical ciphertexts. This is a permutation of the entire scalar space and proves equality of the ciphertext distributions *alone*. Tests cover both controls. Commitments, proofs, variable-time Python execution, logging, traffic patterns and repeated-query leakage need separate treatment.

## Reproduce

Run `python3 -B scripts/epoch27/oblivious_variant.py` with libsodium providing Ristretto255. The control exhausts 32,768 combinations at n=3. Add `--extended` to run 24 more cryptographic examples across depths 1, 2, 3, 7, 12, 16, 31 and 64 covering signed output and proof padding changes. At n=64 the encrypted result 10 matched direct recurrence. Tests reject a changed answer, a changed job, swapped encrypted positions, malformed bits constructed with fresh proof attempts, altered decomposition witnesses, a different model pin and truncated folds. A deliberately predictable choice ρ = −1 admits the illegal pair (2,2) in the Boolean fold.

| Item at n=64 | Bytes |
|---|---:|
| Two reusable commitments | 64 |
| Registration certificate | 12,608 |
| Fresh public key and 64 ciphertexts | 4,128 |
| Joint query certificate | 4,224 |
| Encrypted reply | 64 |
| Seven-round folded certificate | 1,472 |

The request totals 8,352 bytes and the reply 1,536 bytes, excluding context, nonce and framing. A separate OR proof per bit in the first control took 12,320 bytes per complete request. A single illustrative local execution measured 71 ms for registration plus its check, 18 ms for a query, 141 ms to respond and 72 ms to receive including checking registration again. There is still linear group work at both ends. These are variable-time Python measurements on a tiny scalar task. No cloud, neural model, trusted hardware or FHE was involved.
