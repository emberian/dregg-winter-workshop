# L25: homomorphic secret sharing and pseudorandom correlations, for function release and for ML-KEM key generation

Lane report for ember, 2026-12-21. Read-only on all repositories.

Tags: [READ] source and section, read by me in this lane; [RAN] script in `scripts/`, output in `numbers.out`; [INFERRED] my reasoning, not checked by anyone else. "L13", "L14", "L18" are the earlier lane reports under `dregg-winter-workshop/docs/papers/consensus-release/lanes/`.

Terms used throughout.
- n validators, at most f corrupt, n = 3f + 1. A *release* is one message per validator, posted after a consensus outcome, that anyone can combine.
- *Homomorphic secret sharing* (HSS): each share holder applies a local map to its input shares and gets a share of the function value. No messages between holders.
- *Pseudorandom correlation generator or function* (PCG, PCF): short correlated seeds that each party expands locally into many correlated values (triples, shared random values) with no further messages.
- *Pseudorandom zero sharing*: parties derive, from shared keys and a public label, values that sum to zero and look random otherwise.
- *Degree d sharing*: Shamir sharing with a polynomial of degree d; d shares reveal nothing, d + 1 reconstruct.

---

## 0. Answers in brief

**Cold question, part 1: which part of a confidential clearing can validators compute locally on shares without interaction?**

1. **Everything linear in what the owners shared, at full privacy f, with error correction.** That is route M: aggregate demand and supply per tick, and the Lyapunov aggregate if owners share whole tables [READ L13 §2.4; pqtr-a-2 §4].
2. **Degree 2, in one release, at privacy f/2 with error correction, or at privacy f with error detection only.** A product of two degree-d shares is a degree-2d share. Correcting f wrong shares among n = 3f + 1 needs 2d ≤ f [INFERRED, §1]. Degree 2 covers:
   - input validity of an order (the shared vector is 0/1 and monotone), revealing nothing when valid;
   - matching scores and other inner products;
   - the Lyapunov aggregate of a two-good dot book at any public price, from orders of 2·(2T + 2) shares per dot instead of T² [RAN `sims.py` S2].
   In general degree K costs privacy ⌊f/K⌋.
3. **Not the crossing search.** A comparison is not a low-degree polynomial of the shares, and no known homomorphic secret sharing fixes that for a threshold set of validators:
   - lattice-based schemes without full homomorphic encryption are two-party [READ 2019/129 abstract; 2023/1593 abstract and §2.1];
   - the one scheme that works over Shamir shares at any threshold (sparse LPN) has input shares quadratic in the LPN dimension and no concrete parameters [READ 2023/1593 Thm 1.3, Remarks 5.2–5.3];
   - function secret sharing for a threshold of validators either has key size exponential in n [READ arXiv 2607.27696 Thm 3.6] or, in a July 2026 result, polynomial keys but reconstruction that needs every validator [READ 2026/1970 abstract, Thm 5.1, definition of additive reconstruction].
4. **What does work for "price only", and is new in this report (§3.4, design C3).** Validators keep their route M shares of excess demand E(p) and never release them. For each tick they release three linear, degree-f, error-corrected messages: a uniformly masked E(p) + r, four Beaver differences, and one bit [E(p) ≥ 0]. The bit comes from two shared one-hot tables of the digits of r and two triples, all produced beforehand by the validators' own multiparty computation. The public learns the sign pattern, which for monotone books is the crossing tick and nothing else [RAN `sims.py` S3: 400/400].
   - Orders are unchanged from route M.
   - Cost is preprocessing: about 8–15 kB per validator per comparison for aggregates up to ±262,143, so 64–117 kB per batch for an 8-step bisection, or 2–4 MB for all 256 ticks at once [RAN `cost_model.py` D].
   - This is multiparty computation with preprocessing, spread over three release rounds. It is not homomorphic secret sharing. It is the cheapest thing I found that keeps privacy f and error correction.

**Cold question, part 2: is there any known way to cut exact ML-KEM key generation below 10 kB per validator per key at threshold Θ(n)?**

No known way from pseudorandom correlations. Every threshold PCG or PCF in the literature needs t = O(1) or n − t = O(1) [READ 2026/255 Thms 23, 25, "Future directions"], and the symmetric-key route needs one key per minimal-support codeword, which is C(n − 1, f) = 2⁸⁷ per party at n = 100 [READ 2026/1355 abstract; RAN `cost_model.py` C]. I looked for 2026 follow-ups and found none [RAN searches q1, q7, q8].

What I can construct, on the unpacked protocol in `pqtr-mpc` (38.5 kB measured [READ pqtr-mpc-fix §3.1]):

| Step | Per validator per key | New assumption | Status |
|---|---|---|---|
| As built | 38.5 kB measured; 37.9 kB in my model | — | [READ], [RAN] |
| D1: replace the dealt degree-2f zero masks by pairwise-PRF additive zero masks, and let only the 2f + 1 basis members send squares | **21.1 kB** | a PRF (hashing) and pairwise keys; post-quantum | [RAN] correctness and an exact small-field view check; no proof |
| D2: on top of D1, stretch 1,536 dealt sharings linearly into the 6,144 square-root inputs | **10.0–10.8 kB** | binary-error LWE with 8 samples per dimension, inside a structured subspace, with the public key as a hint; **not a standard assumption** | [RAN] an attack that breaks any stretch with at most 768 seeds; the 1,536-seed version is a hypothesis |
| D3: any f + 1 validators run an additive protocol with silent square pairs, then convert to Shamir | 8.6–8.8 kB average on paper | LPN-type PCG over GF(3329) among f + 1 parties | [RAN] arithmetic only; I do not recommend it |
| Packing (the Carbon lane's subject) | 8.2 kB at n = 100, 0.55 kB at n = 2,000 in L14's model | none; spends the slack n − 3t | [READ L14 §0]; soundness open [READ pqtr-mpc-fix §5] |

So: **21 kB is available now from symmetric cryptography alone. About 10 kB is reachable only under an assumption that nobody has studied. Below 10 kB at full privacy f needs packing, or D3's heavy machinery.** D1 stacks with packing only for two or three packed slots (§4.3).

The single most useful finding for the build is D1. The single most useful warning is the attack in §4.4: the ML-KEM public key is linear in the sign bits, so any linear generator for the square-root inputs must have more than 768 seeds, or the public key alone gives away the secret key [RAN `stretch_attack.py`].

---

## 1. Setting: what a validator set can do locally

Owners share inputs by Shamir at degree d among the n validators and wrap each share to that validator's slot key, as in route M [READ L13 §2.4]. After the batch root finalises, each validator computes on the shares it holds and posts one value.

**Decoding rule.** If N values are posted, e of them wrong, and the correct ones lie on a polynomial of degree D, then unique decoding needs N ≥ D + 1 + 2e. In the worst case all n post and f are wrong, so D ≤ n − 1 − 2f = f. With only detection (no wrong value tolerated, f silent), D ≤ 2f [INFERRED; standard Reed–Solomon bounds; the degree-1 case is pqtr-a-2 §4 "Privacy threshold"].

**Consequence for local evaluation of a degree-K polynomial.** Shares of degree d give an output share of degree K·d.

| K | Privacy d with error correction (K·d ≤ f) | Privacy d with detection only (K·d ≤ 2f) | n = 100 | n = 2,000 |
|---|---|---|---|---|
| 1 | f | 2f | 33 / 66 | 666 / 1,332 |
| 2 | ⌊f/2⌋ | f | 16 / 33 | 333 / 666 |
| 3 | ⌊f/3⌋ | ⌊2f/3⌋ | 11 / 22 | 222 / 444 |
| 4 | ⌊f/4⌋ | ⌊f/2⌋ | 8 / 16 | 166 / 333 |

This is the information-theoretic limit for linear schemes: the standard scheme for degree-K polynomials with t-privacy needs K·t + 1 servers, and the best download rate is 1 − K·t/k [READ 2021/1532 §1; 2023/1593 §1.1 "optimal for HSS in which both the sharing and the reconstruction are linear"].

**Masks.** A product of shares is not a uniformly random share of the product. Before posting, each validator adds a share of zero of the output degree. The owners can deal these (one extra share per output value); a batch with one honest owner then has a uniform mask [INFERRED]. An owner cannot use a non-zero "zero share" to cancel a failed validity check, because the check's coefficients come from a beacon fixed after the order is committed [INFERRED].

**With detection only, a wrong output cannot be attributed.** A bad share could come from a validator or from an owner who dealt badly. L13 lists verifiable sharing as open for route M for the same reason [READ L13 §2.4]. At privacy ⌊f/K⌋ the decoder corrects f validators, so a failure to decode points at the owner [INFERRED].

---

## 2. Literature, per mechanism

### 2.1 Shamir-based homomorphic secret sharing (information-theoretic)

- Fosli, Ishai, Kolobov, Wootters, eprint 2021/1532 [READ abstract, §1].
  - Linear schemes for degree-d polynomials: the optimal download rate is characterised by the distance of a linear code; for many outputs Shamir's scheme achieves it.
  - Standard instantiation: k = d·t + 1 servers; rate 1 − d·t/k with more servers.
- Use for us: the table in §1. Nothing here beats local multiplication of route M shares; the paper's contribution is rate for many outputs, which matters if a release carries many values (256 ticks) and bandwidth on the chain is the constraint.

### 2.2 Lattice-based homomorphic secret sharing without full homomorphic encryption

- Boyle, Kohl, Scholl, eprint 2019/129 [READ abstract, Thm 1, §1 "Comparison to SHE-based solutions", §4.2, and the document-matching example in the applications section].
  - Two-party, public-key, for polynomial-size branching programs, from any encryption scheme with nearly linear decryption; needs B ≪ p ≪ q/B, so a superpolynomial modulus-to-noise ratio.
  - A multiplication costs about two decryptions, "roughly one order of magnitude faster" than somewhat homomorphic multiplication; no key switching; no noise growth.
  - Example: 5,120 multiplications at depth 13 with log q ≈ 137 and ring degree 4,096, share size about 210 kB, estimated 2.5 s against 300 s for BFV.
- **Why it does not serve a validator set** [READ 2023/1593 §2.1: the rounding step "for some (not so) coincidental reason works specifically for two parties"; INFERRED detail]. Each party rounds its share of Δ·m + e locally. With two parties the two rounding errors sum to an integer in (−1, 1), which is 0 unless the value sits next to a boundary. With k additive parties the sum of errors is an integer in (−k/2, k/2), which is usually not 0. With Shamir shares the Lagrange coefficients are arbitrary field elements, so the errors are multiplied by large numbers.
- Later two-party work that I read only at abstract level: succinct shares (2024/814), SIMD packing (2026/1569, 2026/485), multi-key from DCR at 5 ms per multiplication (2025/1803, not post-quantum) [READ abstracts or first pages].
- One related use worth knowing: eprint 2026/1854 builds a distributed key generation for NTRU whose core step, multiplicative-to-additive conversion, has a lattice HSS instantiation; "actively secure with abort", not threshold [READ abstract].

### 2.3 Multi-party homomorphic secret sharing

- **Dao, Ishai, Jain, Lin, eprint 2023/1593** [READ abstract, Thms 1.1 and 1.3, §2.1, Remarks 5.2–5.3]. This is the only non-FHE scheme that fits a threshold validator set.
  - Any number of parties N, any privacy threshold t < N, polynomials of degree O(log λ / log log λ) over any field F_q, from sparse LPN.
  - Built "on top of any linear secret sharing scheme": output shares are shares of the output in that same scheme with probability 1 − ε, ε = 1/poly. So with Shamir at degree f the output stays at degree f and is error-correctable, with no loss of privacy threshold. This is exactly what §1 cannot give.
  - Cost: the input share of m field elements is m(n′ + 1)((n′ + 1) + |LSS|) elements, where n′ is the LPN dimension, "n = λ^c′ for a sufficiently large constant". The authors give no concrete parameters ("there have been little work on determining concrete parameters").
  - The sublinear protocol built from it is semi-honest [READ Thm 1.2]. For the HSS itself, wrong output shares are handled only by the decoding of the underlying linear scheme [INFERRED].
  - Verdict: feasibility at our threshold, unusable sizes. An order of 256 ticks would be 256·n′² elements.
- Couteau, Kumar, Ye, eprint 2025/966 [READ abstract, §1.1, lines stating "for any constant N number of parties"]: negligible-error multi-party HSS, distributed point functions and PCGs for constant-degree polynomials from LPN plus MQ, for a constant number of parties. Not applicable at n = 100.
- **LWE plus share conversion** [READ 2026/255 §1.1, Table 1]: "generic multiparty additive HSS from LWE" (spooky encryption) combined with the conversion from replicated to Shamir shares gives linear-output correlations "whenever the share-conversion overhead is efficient, in particular in the threshold regimes considered here", that is t = O(1) or n − t = O(1). Replicated sharing has C(n, t) pieces [READ 2026/255 §5.3].

### 2.4 Function secret sharing and distributed point functions for many parties

- Survey: Boyle, Gilboa, Ishai, Scholl, arXiv 2607.27696 (saved to `~/paperbin`) [READ §I-D, §III-B, §III-E, open problems].
  - Full threshold (t = m − 1) from one-way functions: key size with square-root dependence on the domain; beating it "is open even for three parties".
  - With a gap m = d·t + 1 (Thm 3.6): key size O(2^{n/2d} · 2^{C(m,t)/2} · …), exponential in the number of parties.
  - Information-theoretic schemes exist for t < m/2 with key size N^{1/Θ(m)} (Thm 3.7).
- **Shi, Gu, Zheng, Yang, Liu, Fu, eprint 2026/1970** [READ abstract, Thm 5.1, §2.2]. For m > (1 + ε)·D·t parties and constant D ≥ 2, a distributed point function from one-way functions with share size Õ(N^{(1+ε)/(2D)}), and an information-theoretic one with Õ(N^{1/D}). The dependence on m and t is polynomial ("an exponential factor improvement"). With t = m/3 this allows D = 2. Reconstruction is additive over all m parties.
  - For us: one silent validator blocks the output, and at T = 256 a key of about N^{1/4}·polylog is no smaller than the unary vector of 256 shares that route M already uses. For K = 2 goods (N = 65,536) the unary degree-2 route of §3.3 has the same robustness limits and no cryptographic assumption.
- Boyle, Gilboa, Ishai, eprint 2019/1095 [READ abstract]: secure computation with preprocessing where the parties open a masked wire value and evaluate a function-secret-sharing key locally; "a generalization of the TinyTable protocol". Comparison gates then cost one opening online. Efficient keys exist for two parties. Design C3 below is this pattern with a shared table in place of a key, because threshold keys do not exist.
- A DDH-based honest-majority scheme with N^{1/3} keys exists (arXiv 2603.17453) [READ abstract]. Not post-quantum.

### 2.5 Threshold fully homomorphic encryption

- Tulva, arXiv 2610.20521 [READ abstract, §2.2 key generation; other numbers READ in L13 §2.4].
  - Asynchronous t-of-K decryption, one message per party, 6–25 bits of partial decryption per plaintext bit; 3.7 ms and 0.5 ms for the 16-of-512 profile after 0.5 s of public preprocessing per ciphertext.
  - "A trusted dealer first generates the FHE key pair."
  - For a 67-of-100 quorum L13 found that only the K = 128 parameter set applies: modulus 2³²⁹, public key 4.75 MB, partial decryption 2.5 kB; and evaluation of a median of 128 small values takes 28 s.

### 2.6 Pseudorandom correlations beyond additive sharing

- **Couteau, Koch, Melissaris, Scholl, Servan-Schreiber, Ye, eprint 2026/255** [READ abstract, §1.1–1.3, Table 1, §5.3, Thms 23 and 25].
  - Thm 23: degree-t Shamir shares of constant-degree correlations when n − t is constant, from LPN and MQ, seed size O(C(n, t)^d · k^d · λ³).
  - Thm 25: constant t, a composed linear threshold sharing that is not Shamir.
  - "Natural directions for future work include … obtaining threshold-shared PCGs for more general corruption thresholds."
  - Seeds come from a single algorithm PCG.Gen that outputs all parties' seeds [READ §3 definitions]; a search of the text for a distributed setup found none [RAN grep]. L14 read the same.
- **Ishai, Krawczyk, Rabin, eprint 2026/1355** [READ abstract, §1 related work]. Any linear correlation C can be compressed with PRF keys replicated among parties; "the PCF key size scales with the number of minimal-support codewords in C". This is the cleanest statement of the wall, and of the door in §4.3:
  - random degree-f Shamir sharings: minimal-support codewords have n − f non-zero positions, C(n, f) of them [INFERRED from the criterion];
  - additive zero sharings: minimal-support codewords are pairs, C(n, 2) of them.
- Benhamouda, Boyle, Gilboa, Halevi, Ishai, Nof, eprint 2021/1223 [READ abstract, Thm 1.1 as quoted in my search results]. Pseudorandom sharing for degree-d polynomials with privacy t < d from covering designs. Examples: (n, d, t) = (49, 23, 8) needs 57,281 seeds per party against a baseline of 3.7·10⁸. It helps when privacy is far below the degree. At privacy Θ(n) it is still exponential [INFERRED: a (n, d + 1, t)-cover has at least C(n, t)/C(d + 1, t) blocks].
- **Jain, Lin, Sun, eprint 2025/2305** [READ abstract, §1.1, §2.1, §2.2, §2.6, §6.1, §6.3, §8].
  - A "noisy PCF": each party holds additive shares of two LPN secrets and their tensor product, evaluates sparse inner products locally and adds *its own* noise. Triples are wrong with a tunable probability.
  - Semi-honest; setup by a dealer ("Given reusable initial preprocessing").
  - §6.1: a pseudorandom zero sharing with O(log λ)·N/(N − t) PRF calls per party when a constant fraction is honest (Thm 6.1); about 130 PRF calls at 1,000 parties with 800 corrupt.
  - §6.3: with an honest majority the LPN secrets can be Shamir-shared and the product computed by multiplying shares. The outputs are still additive triples.
  - §2.6: in the honest-majority case "ATLAS requires about 20 bits per party per gate, compared with about 56 bits per party per gate for our estimate" at N = 1,000. Open questions listed there: "Can Bernoulli errors be generated efficiently in a distributed manner in the multi-party setting?"
- Braun et al., eprint 2025/1644 (sparse-LPN PCFs, two-party) and Agrawal et al., eprint 2026/3065 (post-quantum public-key PCFs for oblivious transfer, 208k OTs per second, keys of 188 MB and 66 MB) [READ abstracts]. Both are pairwise. They would feed design D3, not a threshold design.

### 2.7 Binary-error LWE (needed for §4.4)

- Sun, Tibouchi, Abe, eprint 2020/666 [READ abstract, §1, §1.1]. With errors in {0, 1}: polynomial time given about n²/2 samples (Arora–Ge); as hard as standard LWE given n + O(n/log n) samples (Micciancio–Peikert); subexponential with n^{1+α} samples. For m = c·n samples, "it is neither captured by the Micciancio–Peikert security proof, nor within reach of our subexponential algebraic attack".
- Albrecht, Cid, Faugère, Fitzpatrick, Perret, eprint 2014/1018 [READ the theorem at eq. (9)–(11)]. For m = C·n the Gröbner attack costs 2^{ω·n·(1+β)·H₂(β/(1+β))} with β = C − 1/2 − √(C(C − 1)), under a semi-regularity assumption. For m = 2n this is 2^{0.43·ω·n}.

---

## 3. Function release: designs and costs

### 3.1 Linear: aggregation (route M), plus a validity check it lacks

Nothing to add to route M for the aggregate itself. It is the degree-1 case and it is optimal: information-theoretic, privacy f, error-corrected, 4 bytes per tick per validator [READ pqtr-a-2 §4].

**F1: input validity by a degree-2 zero test** [INFERRED; not built]. Route M leaves "nothing proves a tick is in range" open [READ pqtr-a-2 §4]. For a unary demand vector G (G[x] = 1 if the limit price is below x):
- after the batch closes, a beacon gives coefficients γ_x, γ′_x;
- each validator posts its share of Σ_x γ_x·G[x]·(G[x] − 1) + Σ_x γ′_x·(G[x+1] − G[x])·(G[x+1] − G[x] − 1), plus the owner's zero share;
- the value is 0 for a valid vector and a uniformly random non-zero value otherwise, except with probability 1/|F|.
This reveals nothing about a valid order. It runs at privacy ⌊f/2⌋ with error correction, which also settles who is at fault (§1). At privacy f it only detects.

### 3.2 Degree 2: matching scores and second moments

**F2** [INFERRED]. For shared vectors a, b the validators post shares of ⟨a, b⟩ plus a zero share. Uses: a match score between a bid's attribute vector and an offer's; Σ quantity × indicator when both are shared; the product of two aggregates. Cost: one field element per output per validator. Privacy and robustness as in the K = 2 row of §1.

If privacy f with error correction is required, use one preprocessed triple per product and two linear releases instead of one (§3.4 explains where triples come from). That is no longer non-interactive in the strict sense, but every message is still a release vote.

### 3.3 The demand-types Lyapunov aggregate at a public price

L18 found that sharing the indirect utility as a table costs T^K per order and that evaluating dots at a queried price "is K comparisons per dot and is no longer a linear release" [READ L18 §3.1 path variant, §3.5].

**F3: unary dot shares, degree K** [RAN `sims.py` S2: 40/40 correct for K = 1, 2, 3; INFERRED design]. For a positive dot b = (b₁, …, b_K) and integer prices,

    max(0, max_i (b_i − p_i)) = Σ_{s=1..T} ( 1 − Π_i G_i[p_i + s] ),   G_i[x] = 1 if b_i < x.

The owner shares the K vectors G_i, each of length 2T + 2. At any public price p every validator evaluates the right-hand side on its shares: T products of K shares. The sum over dots plus p·supply is the Lyapunov function L(p).
- Order size: K·(2T + 2) shares per dot per validator. For K = 2, T = 256: 1,028 shares, against 65,536 for the table.
- Privacy ⌊f/K⌋ with error correction. For K = 2 that is f/2.
- It reveals L at each queried price, so it serves the path variant (a3) of L18: release L on the neighbours of the current price, move, repeat. L18's analysis of what that reveals stands [READ L18 §3.1].
- Negative dots need the per-owner validity argument of L18 §3.3; I did not design it.

### 3.4 The crossing search

Let E(p) = demand(p) − supply(p), shared as in route M and never opened. For a valid one-good book E is monotone, so the set of signs {[E(p) ≥ 0]} is exactly the crossing tick.

**Ladder of designs**, from most to least revealing:

| | What the public learns beyond p* | Releases | Preprocessing | Privacy | Status |
|---|---|---|---|---|---|
| C0 route M | E at all T ticks (for K = 1, the anonymised book [READ L18 §3.1]) | 1 | none | f | built |
| C1 bisection | E at log₂T ticks | log₂T, adaptive | none | f | [INFERRED] |
| C2 bisection, sign-preserving product ρ·E with a shared small positive ρ | signs and rough magnitudes at log₂T ticks | log₂T, degree 2 | shared ρ | f/2 or detect-only | [INFERRED]; leaks, not recommended |
| **C3 table comparison** | nothing | 3, all linear | two one-hot tables and two triples per comparison | f, error-corrected | [RAN] logic; cost modelled |
| C4 threshold FHE tail | nothing | 1 after evaluation | a threshold FHE key | t of the key | Tulva: dealer, seconds to minutes [READ L13] |
| C5 online MPC by custodians | nothing | many rounds | optional | the custodians | the paper's deferred path [READ L18 §3.2] |

**C3 in detail** [RAN `sims.py` S3; INFERRED security argument].

Field: a Mersenne prime P = 2^b − 1 with 2B + 1 ≤ P, where B bounds |E|. Random b-bit strings are then uniform in F_P except for one value.

Preprocessing, independent of the batch, per comparison:
- a uniform r in F_P, shared at degree f;
- one-hot vectors of its two digits, r = r_h·L_l + r_l, shared at degree f (L_h + L_l entries);
- two multiplication triples.

Online, per tick:
1. Release c = E(p) + r. It is uniform.
2. E ≥ 0 exactly when r lies in the cyclic interval [c − B, c]. That is a difference of two thresholds [r < a] with public a, and [r < a] = [r_h < a_h] + [r_h = a_h]·[r_l < a_l]. The three brackets are sums of table entries selected by the public digits of a, so they are linear in the shares. The one product uses a triple: release the two masked differences.
3. Release the bit.

All three messages are degree-f shares, so each is decoded with f errors corrected, and no validator talks to another.

What is revealed: c and the Beaver differences are uniform; the bit is the output. If the book is not monotone (an invalid order), the sign pattern has more than one flip and leaks more; F1 prevents that.

Volume: one more linear release of demand(p*).

Costs [RAN `cost_model.py` D]. One-hot vectors of length L take about L multiplications to build from log₂L shared bits (double the vector once per bit). A multiplication in the validators' unpacked protocol costs 2.2 to 4 field elements per validator, depending on whether D1 of §4.3 is applied.

| Range of E | Field | Tables | Per comparison | All 256 ticks | 8-step bisection | Release per comparison |
|---|---|---|---|---|---|---|
| ±4,095 | 2¹³ − 1 | 64 + 128 | 0.7–1.3 kB | 0.18–0.32 MB | 6–10 kB | 10 B |
| ±65,535 | 2¹⁷ − 1 | 512 + 256 | 3.6–6.5 kB | 0.9–1.7 MB | 29–52 kB | 13 B |
| ±262,143 | 2¹⁹ − 1 | 1,024 + 512 | 8.0–14.6 kB | 2.1–3.7 MB | 64–117 kB | 14 B |
| ±2³⁰ | 2³¹ − 1 | 65,536 + 32,768 | 0.8–1.5 MB | too much | 6.7–12 MB | 23 B |

For scale: one comparison at ±262,143 is 1,538 multiplications, about a quarter of the 6,144 squarings in one ML-KEM key.

Variants.
- **More digits, more rounds.** With d digits the tables are d·P^{1/d} entries and the products nest, so releases grow to about 2 + log₂d. Fully bitwise (b random bits, about 2b triples, about log₂b + 2 releases) costs 0.3–0.5 kB per comparison at 2¹⁹ − 1 [RAN]. The table version buys three rounds for about 25 times the preprocessing.
- **One round fewer at half privacy.** Skip the triples and post the degree-2f product directly: two releases, privacy f/2 with correction or f with detection.
- **K goods.** Murota's local test says p minimises L iff L(p) ≤ L(p ± χ_S) for all subsets S [READ L18 §1.5]. With F3 giving shares of L at those 2(2^K − 1) neighbours, C3 turns each inequality into a sign bit. For a candidate p* all bits equal to "≥ 0" certify it. Finding p* by steepest descent needs the minimising subset at each step, which is an argmin over 2^K − 1 shared values, hence more comparisons and a revealed path. I did not work out what the path leaks beyond L18's remark that its length adds nothing.

**Why not hand the comparison to an owner-dealt table.** A table dealt by one party lets that party learn E(p) from the public c. Tables dealt by several parties cannot be combined without multiplications (the one-hot vector of a sum is a convolution). So the tables must come from a computation in which no one knows r, which is the validators' own protocol [INFERRED].

### 3.5 Against route M, threshold FHE and multiparty computation

| Task | Best tool | Why |
|---|---|---|
| Sum, histogram, aggregate curve | Route M | Degree 1, privacy f, no assumption beyond the transport KEM |
| Is this order well-formed | Degree-2 release (F1) | One element per validator per order, reveals nothing; beats a zero-knowledge proof by the owner in size, loses in that it needs privacy f/2 for attribution |
| Inner products, scores | Degree-2 release (F2) at f/2; or triple-based at f | Threshold FHE would need a long-lived key and megabyte public keys for one multiplication |
| Lyapunov value at a queried price, K = 2 | F3 | Order shrinks from T² to 4T shares; threshold FHE not needed |
| Crossing tick only | C3 if 3 release rounds and megabytes of preprocessing are acceptable; C1 if 8 aggregate values may leak | Threshold FHE (Tulva) wins only where the validators cannot run a preprocessing protocol at all; it then costs a dealer or a key-generation protocol nobody has, 4.75 MB keys and seconds to minutes of evaluation [READ L13] |
| Ties, fills, payments | Not covered here | L18 §2.3, §3.4 |

Where homomorphic secret sharing proper (one local step, no preprocessing) stops: at degree 2 for full usefulness, because each further degree divides the privacy threshold. Where it would not stop, if sizes were sane: the sparse-LPN scheme of 2023/1593 keeps privacy f at any degree up to log/loglog. A concrete parameter study of that scheme for degree 2 to 4 over a 32-bit field is the one piece of the HSS literature that could change this section.

---

## 4. Key generation: can it be made silent or low-communication at threshold Θ(n)?

### 4.1 Where the 38.5 kB goes

Per key the protocol needs 6,144 uniform sign bits. For each bit [READ pqtr-mpc-fix §1, §3.1; `protocol.rs` lines 438–476]:
- a random degree-f sharing x, obtained by dealing and Vandermonde extraction: n/(n − f) ≈ 1.5 elements per validator;
- a random degree-2f sharing o of zero, obtained the same way: 1.5 elements;
- every validator sends x² + o to the row's collector: 1 element. The collector interpolates from "the first 2f + 1 members' shares, in member order" and flags a complaint if one is missing.
- Then 768 coefficients of t̂ are posted: 1,152 B.

In bytes: 13.8 kB + 13.8 kB + 9.2 kB + 1.15 kB = 37.9 kB [RAN `cost_model.py` A], against 38.1–38.6 kB measured.

### 4.2 Three walls in front of a threshold PCG

1. **Symmetric keys.** Pseudorandom Shamir sharings of degree f need a key for each of C(n, f) sets; each party holds C(n − 1, f) = 2⁸⁷ of them at n = 100 and 2¹⁸²⁹ at n = 2,000 [READ 2026/1355 abstract for the criterion; RAN the counts]. Covering designs help only when privacy is far below the degree [READ 2021/1223].
2. **Sparse noise.** LPN-based generators need a secret-shared sparse vector in compressed form. For a threshold sharing that is a threshold distributed point function. Known ones have exponential keys [READ arXiv 2607.27696 Thm 3.6], or polynomial keys with outputs that are additive over all parties [READ 2026/1970], which is not a Shamir sharing. 2026/255 reaches Shamir outputs only through replicated sharing [READ §5.3–5.4].
3. **Rounding.** LWE-based homomorphic secret sharing gives additive output shares by local rounding, which fails for Shamir coefficients (§2.2). The generic LWE route in 2026/255 Table 1 therefore also passes through replicated shares.

No impossibility is proven. The authors of 2026/255 list t = Θ(n) as open.

### 4.3 D1: the zero masks do not need to be Shamir sharings

**Observation** [INFERRED; RAN `sims.py` S1, S4]. The mask o is used once, inside a value that only ever enters one public linear combination: y = Σ_{i∈S} λ_i·(x_i² + o_i), with S the collector's basis of 2f + 1 members and λ_i the Lagrange coefficients. Any values z_i with Σ_{i∈S} z_i = 0 and otherwise random do the same job if each sender posts λ_i·x_i² + z_i. That correlation is an additive zero sharing, whose minimal-support codewords are pairs. So it can be generated from pairwise PRF keys with no messages:

    z_i = Σ_{j∈S, j>i} F(k_ij, label) − Σ_{j∈S, j<i} F(k_ji, label),   label = (session, attempt, row).

**Argument.** The honest members of S number at least f + 1 and share keys the adversary does not know. Their z_i are pseudorandom subject to one linear constraint, so the adversary's view of their messages is determined by the sum Σ_{honest} λ_i·x_i², which equals y minus terms the adversary can compute from its own shares. I checked this exhaustively in F₇ with n = 4: for each corrupt share and each y, the two candidate secrets x and −x give identical view distributions [RAN S4: 21 classes, 0 differences]. S1 checks correctness at n = 10 in GF(3329): 200 of 200 rows.

**What changes in the protocol.**
- The o family, its dealing, its extraction and check C2 disappear: 13.8 kB saved.
- Only the 2f + 1 basis members send squares; the other f messages are unused today [READ `protocol.rs` 454–474]. Rotating the basis per row spreads the load. 3.0 kB saved on average.
- Total 21.1 kB at n = 100 and at n = 2,000 [RAN `cost_model.py` A].
- Check C3 (the batched test that y = x²) is unchanged and still catches a sender who shifts its message.

**What it needs.**
- Pairwise keys among validators, once per epoch: one ML-KEM ciphertext per ordered pair, so 1,088 B × n per validator per epoch (109 kB at n = 100, 2.2 MB at n = 2,000) [INFERRED]. A sparse key graph cuts this to O(log λ) keys per party when a constant fraction is honest [READ 2025/2305 Thm 6.1], but the honest members of each basis must stay connected in it.
- Dispute replay must be able to recompute z_i. Each pair therefore needs per-session subkeys that can be opened one at a time and checked against something both members signed at setup, for example a Merkle root over the session subkeys [INFERRED; not designed]. Opening a subkey exposes only masks of a batch that the dispute already discards.
- If a basis member is silent, the row is rerun with another basis and a fresh label. Each run reveals only y, because any 2f + 1 points give the same value at 0 for a polynomial of degree 2f [INFERRED].
- A PRF. Hashing suffices; this is post-quantum.

**With packing.** For ℓ packed slots the collector needs ℓ linear combinations of the same messages, so the masks must vanish under ℓ functionals. Minimal-support codewords then have ℓ + 1 positions. Each basis member holds C(2f, ℓ) keys: 2,145 for ℓ = 2 and 45,760 for ℓ = 3 at n = 100; 886,446 for ℓ = 2 at n = 2,000 [RAN `cost_model.py` C]. So D1 composes with packing for two or three slots at n = 100 only. For larger ℓ the masks must be dealt, but then they cost 1.5/ℓ elements per bit, which is small anyway [INFERRED].

### 4.4 D2: stretching the square-root inputs linearly, and the attack that bounds it

**Idea** [INFERRED]. Deal only k random sharings s₁ … s_k per key and set x_m = Σ_l A_{m,l}·s_l for a public matrix A. Shares of x_m are local. The adversary sees y_m = x_m², and the sign σ_m = x_m/√y_m is the key bit. Dividing row m of A by √y_m gives a matrix A′ with A′·s ∈ {+1, −1}^m. That is LWE with binary error and no other noise. This is hypothesis X6 of L14 turned around: instead of our bits supplying noise to an LPN generator, the bits *are* the noise.

**Attack** [RAN `stretch_attack.py`]. CBD₂ is linear in the signs (a coefficient is (σ₁ + σ₂ − σ₃ − σ₄)/2), and t̂ = Â·ŝ + ê is linear in the coefficients. So the public key is t = G·σ for a public G, and σ = A′·s. The public key is therefore 768 linear equations in the k seeds. If k ≤ 768 the seeds, every sign bit and the secret key follow by Gaussian elimination. The script recovers the seed in toy sizes whenever k ≤ (number of public-key coefficients) and fails to when k is larger.

**Repaired version.** Take k = 768 + k′. The public key removes 768 dimensions; what remains is: find w ∈ F_q^{k′} with σ₀ + N·w ∈ {±1}^{6144}, a binary-error LWE instance of dimension k′ with 6,144 samples.

| k | k′ | Samples per dimension | Algebraic attack, ACFP formula, ω = 2 | Algebraic attack, Hilbert-series degree, ω = 2 | x dealing | Total with D1 |
|---|---|---|---|---|---|---|
| 1,280 | 512 | 12 | 2⁸⁹ | 2¹³⁷ | 2.9 kB | 9.5–10.2 kB |
| 1,536 | 768 | 8 | 2¹⁸⁹ | 2²⁵¹ | 3.4 kB | 10.0–10.8 kB |
| 1,792 | 1,024 | 6 | 2³²³ | 2³⁸⁶ | 4.0 kB | 10.6–11.3 kB |

[RAN `ag_estimate.py`, `cost_model.py`; the two total figures are with t̂ posted by f + 1 validators only, and by all.] The two algebraic columns differ because the closed formula uses the leading-order degree of regularity; I report both and would trust neither without a cryptanalyst.

**Why this is a hypothesis and not a design.**
- The reduction target is not standard. Binary-error LWE is proven hard only for n + O(n/log n) samples; a constant number of samples per dimension is the unstudied middle [READ 2020/666 §1.1].
- The matrix N is not uniform. It spans a random k′-dimensional subspace of the kernel of G, and G has the structure of CBD and of the negacyclic Â [INFERRED].
- Lattice attacks: after scaling by 2 the errors are ±1, the same standard deviation as CBD₂, at dimension k′. I expect the primal attack to cost about what it costs against ML-KEM-768 when k′ = 768, but I did not run an estimator [INFERRED].
- The key is no longer exactly CBD-distributed; it is pseudorandom under the assumption above. FIPS 203 itself expands a 32-byte seed, so this is not a break of compatibility, but it is a different claim from the present one [INFERRED; I did not open FIPS 203 in this lane].
- Seeds must be per key. A released key gives linear equations on its seeds, so a seed shared between two keys released at different times would expose the later one [INFERRED].

### 4.5 D3: any f + 1 validators as a dishonest-majority committee

[INFERRED; arithmetic RAN in `cost_model.py` B.] Any set of f + 1 validators contains an honest one. No sampling is involved, so the committee-size problem of L14 §0 item 4 does not arise.
1. The committee holds the bits additively. A random additive x costs nothing. Squaring needs a square pair (a, a²): open x − a, then open the masked product share. Two elements per bit per member, 18.4 kB per key per member, 6.1–6.3 kB averaged over all validators if the committee rotates.
2. The square pairs come from pairwise PCGs for oblivious linear evaluation over GF(3329), programmable so that each member's a_i is the same against every partner: 2f seeds per member.
3. Conversion to Shamir at degree f: all n validators deal random sharings R (1.5 elements each after extraction); the committee members hold additive shares of R by Lagrange coefficients; they open ŝ − R; everyone sets [ŝ] = (ŝ − R) + [R]. About 2.1 kB per key.
4. Total about 8.6–8.8 kB on average.

What blocks it:
- A PCG for oblivious linear evaluation over a 12-bit prime field with malicious security and distributed seed generation. Constructions over small fields exist in the literature (I have 2025/1223, 2026/196 and 2022/712 in `~/paperbin` and did not read them). X²⁵⁶ + 1 does not split into linear factors modulo 3329, so the ring-LPN construction that wants a fully splitting ring does not apply directly [INFERRED from q − 1 = 2⁸·13].
- At n = 2,000 each member runs 1,332 pairwise expansions per batch.
- Any committee member can abort. Identifiable abort for PCG outputs is not something `resolve_dispute` covers.
- It saves 12 kB over D1 for a second cryptographic stack. Packing saves more with none.

### 4.6 Verdict on hypothesis X6 (CBD bits as LPN noise)

As stated, it fails [READ 2025/2305 §2.2, §2.6, §6.3; INFERRED].
- In the noisy PCF the noise is added by each party to its own additive share. No distributed noise is needed there. The open question in §2.6 concerns removing the factor N in the noise rate.
- To get *Shamir* outputs the noise would have to be Shamir-shared. Each noisy output then needs a shared Bernoulli sample. Our generator pays one opening per uniform bit, and a Bernoulli sample of rate ε needs about log₂(1/ε) bits and as many multiplications. The noise costs more than the output it protects.
- Compressing shared sparse noise is wall 2 of §4.2.
- The honest-majority variant of that paper is slower than plain honest-majority protocols by the authors' own estimate (56 against 20 bits per party per gate).

What survives is D2: use the sign bits as the noise and accept the assumption that comes with it.

### 4.7 Other routes in the brief

- **Pseudorandom secret sharing variants.** Covered in §4.2 item 1. The usable part is the additive zero sharing of D1.
- **Packed PCGs.** I found none for threshold sharing [RAN search q7]. 2021/1223 gives pseudorandom *linear* correlations for packed sharing ("correlations for locally converting between slot configurations") when the privacy threshold is small [READ abstract]. That is the regime of 3 to 8 corruptions among 49, not ours.
- **Committee, then expand.** L14 showed sampled honest-majority committees need 850 or more members. The deterministic f + 1 committee of D3 avoids sampling but needs dishonest-majority machinery.
- **Fewer openings per bit.** GF(3329)* has a subgroup of order 256, so a uniform x splits as a public part times a uniform 256th root of unity once x²⁵⁶ is opened. That would give 8 bits per opening, but computing x²⁵⁶ takes 8 squarings and extracting bits from a root of unity takes more multiplications. No gain [INFERRED].

---

## 5. Open problems

1. A proof for D1 in the model of pqtr-mpc-fix §3: simulation of the Square round with pairwise-PRF masks, including reruns with a new basis and the dispute path.
2. Cryptanalysis of the D2 assumption: binary-error LWE at 6 to 8 samples per dimension, with the matrix confined to the kernel of the ML-KEM key map. Either an attack below 2¹²⁸ at k′ = 768, or a reduction from a named problem.
3. A threshold PCG or PCF at t = Θ(n). Open in the literature. The specific sub-question our setting suggests: random degree-f Shamir sharings that need only be pseudorandom *given that the adversary sees their squares*, which is weaker than a PCG.
4. Concrete parameters for sparse-LPN homomorphic secret sharing (2023/1593) at degree 2 to 4 over a 32-bit field. If the LPN dimension can be a few hundred, it gives degree-2 release at privacy f with error correction.
5. A function secret sharing scheme for comparisons whose keys are polynomial in n and whose outputs can be reconstructed from any 2f + 1 parties. 2026/1970 has the first property only.
6. For C3: a cheaper way to make a shared one-hot vector of a uniformly random index than L multiplications; and what a steepest-descent path leaks in K dimensions.
7. Attribution of a bad degree-2 release at privacy f (owner or validator), which is route M's verifiable-sharing problem again.

## 6. First experiments

1. **D1 in `pqtr-mpc`** (a build lane, not this one). Replace the o family by a PRF mask over `com.members[..2f+1]`, send squares from the basis only, delete C2, and rerun `mpc_bench` and the regression tests named in pqtr-mpc-fix §2.1. Control: bytes per party per key drop from about 38.5 kB to about 21 kB at every n; `fuzz_arbitrary_deviations_never_blame_honest` still passes once replay knows the subkeys.
2. **D2, attack side only.** Extend `stretch_attack.py` to k = 768 + k′ at toy size and run a lattice reduction on the residual instance to see whether the structured subspace is weaker than a random one. Do not build D2 before this.
3. **C3.** Implement the two-table sign test over the route M field in `pqtr-sched` behind the existing `release_sum` discipline, with tables from a trusted test dealer first. Measure release size and combine time at n = 100 for 256 ticks.
4. **F1.** Add the degree-2 validity release to route M orders at privacy f/2 and measure the order-size increase (one zero share per order).

## 7. What I did not read

- Cramer, Damgård, Ishai (TCC 2005). Used only through 2026/255 §5.3 and 2026/1355.
- Bunn, Kushilevitz, Ostrovsky (the compiler behind 2026/1970 Thm 5.1); Goel, Wang, Wang (CRYPTO 2025); the proofs in 2026/1970. I read the abstract, the theorem and the definition of additive reconstruction.
- The constructions and proofs of 2026/255 beyond §1, §5.3 and the theorem statements.
- 2025/966 beyond the introduction; 2025/1803, 2024/814, 2026/1569, 2026/485, 2026/1854, 2026/3065, 2025/1644 beyond abstracts.
- Small-field PCG papers in `~/paperbin` (2025/1223, 2026/196, 2022/712, 2026/2298) and Bombar et al. on quasi-abelian decoding. D3's feasibility rests on my memory that such generators exist.
- Micciancio–Peikert 2013/069 itself; I rely on 2020/666's statement of it. Steiner 2024/313 on the complexity of algebraic LWE attacks, which may refine the estimates in §4.4.
- Tulva beyond the abstract and the key-generation paragraph; its tables are quoted from L13.
- FIPS 203. The claims about seed expansion and about CBD are from memory and from pqtr-mpc-fix.
- ATLAS, SuperPack, TurboPack and the packed honest-majority line. That is the Carbon lane's and L14's ground.
- arXiv 2603.17453 beyond the abstract.
- I ran no lattice estimator and built nothing in Rust. All simulations are Python at toy sizes and test correctness, not security, except the exact enumeration S4.

## 8. Note for the lane writing `~/dev/pqtr/docs/mpc-design-alternatives.md`

Five points from this report that bear on alternatives to the square-root bit trick.

1. **PCG-sourced or OT-sourced bits cannot be threshold-shared at our threshold.** Every efficient generator outputs additive or pairwise correlations. Threshold versions exist only for t = O(1) or n − t = O(1) (eprint 2026/255 Thms 23, 25), and the symmetric-key route needs C(n − 1, f) keys per party (criterion in eprint 2026/1355). So PCG-sourced bits imply an additive committee of f + 1 plus a conversion (§4.5 here). On paper that is 8.6–8.8 kB per validator per key, at the price of a small-field OLE generator with malicious security and seed generation that nobody has built at 34 to 667 parties.
2. **In additive form a bit costs two openings (x − a, then the product), in Shamir form one.** The square-root trick is already at one field element per bit for the nonlinear step. What it wastes is the 3 elements around it. So correlated-OT or daBit routes have to beat 0.67 elements per bit, not 4.
3. **Two changes to the existing trick need no new assumption and no packing** (§4.3): pairwise-PRF additive zero masks instead of the dealt degree-2f family, and squares sent by the 2f + 1 basis only. Model: 38 kB to 21 kB. The mask change also applies to any design that opens a product of two degree-f sharings to a collector.
4. **A trap** (§4.4, `scripts/stretch_attack.py`): CBD₂ and t̂ are linear in the sign bits. Any scheme that derives the 6,144 square-root inputs, or the bits themselves, as public linear combinations of at most 768 secret values is broken by the public key alone. With more than 768 the residue is binary-error LWE, which is not a standard assumption at the sample counts involved. This also applies to bulk-verified dealt pools if the pool is expanded linearly.
5. **Dealt bit pools.** A bit dealt by one validator is known to it. Combining dealers by XOR costs a multiplication per pair, which is worse than a square. Using bits from different dealers directly in one CBD sum leaves the adversary knowing about a third of the bits, so the key is CBD only to outsiders; its hardness is then "ML-KEM with known noise bits", a different statement from exact key generation [INFERRED].

---

## Files

- This report: `<scratch>`
- Scripts (Python, no dependencies) in `<scratch>`:
  - `ag_estimate.py`: algebraic attack cost for binary-error LWE;
  - `stretch_attack.py`: the linear-algebra attack of §4.4;
  - `sims.py`: S1 and S4 (D1), S2 (F3), S3 (C3);
  - `cost_model.py`: every byte figure in §0, §3.4 and §4.
- Their output: `<scratch>`
- Search results: `<scratch>`
- Added to `~/paperbin`: `2026-boyle-gilboa-ishai-scholl-dpf-fss-survey-2607.27696.pdf` and `.txt`.
- Added three lines to `<scratch>` (none is an eprint paper).
- Sources: eprint papers from `~/archive/IACR-eprint-mirror/YEAR/NUMBER.pdf`; others from `~/paperbin`; two arXiv papers by `curl`.
- Code read: `~/dev/pqtr/crates/pqtr-mpc/src/protocol.rs` lines 428–476; reports `~/dev/pqtr/docs/reports/pqtr-mpc-fix.md` and `pqtr-a-2.md` §4.
