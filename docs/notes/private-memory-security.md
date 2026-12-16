# A private memory read with observable rejection

16 December 2026 · [Cost and architecture](remote-capacity-audit.md) · [Exact finite controls](../../scripts/epoch27/pir_game.py)

**For a public, immutable table, one server and an honest client, there is a useful intermediate construction.** Authenticate the entire *linear encrypted response* before decoding. The client prepares the verification data from the pinned public model. This avoids a trusted second server, but setup and storage are substantial. The bound below is conditional on that setup, a leakage policy and a specific raw response format.

## What a Merkle path alone guarantees

A binding root, a canonical encoding including the release and position, and verification against the originally requested index can establish membership of an accepted plaintext. A malicious responder can still cause some private requests to fail. If checking status determines whether another message appears, how long the client waits, or whether it pays, these events can be observations of a private address. A mathematically perfect membership checker does not imply privacy with observable rejection. [Colombo et al., §2.3](https://www.usenix.org/system/files/usenixsecurity23-colombo.pdf#page=5) discuss this exact distinction. Fresh keys alone do not hide an observable decision about the current query.

If **all** status, timing and application feedback are private and the only outputs are fresh, indistinguishable queries on a fixed schedule, a weaker query-only privacy claim may suffice. That needs separate enforcement for every subsequent read, including after malformed responses. A reserve of dummy slots by itself does not constrain other observable effects.

## A reference theorem

[Guskind, Hamlin, Little, Roche and Varia, Theorem 2 and Algorithm 10, pp. 29–31](https://opencryptology.org/2026/1651.pdf#page=30) give a single-server, simulation-based VPIR realization up to abort. They assume semantically secure linear homomorphic encryption, a specified SIS hardness bound, global library and CRS functionalities, and a local NIZK functionality. Corruptions are static. The network can delay/drop traffic, with no modification or spoofing. Their modified VeriSimplePIR includes an extractable proof that the server knows a preimage of the public SIS commitment. Their session identity pins a database digest. The proof addresses composition of reads in that model. Adaptive **indices** differ from adaptive **corruption** of a party.

In particular, Algorithm 10 verifies a preprocessing proof, including consistency with the digest and a norm bound. During a read it uses a unique query ID, a fresh encrypted selector u and the raw response v. It checks Zu = Cv before decrypting v. Preprocessing itself decrypts other material under its own protocol. One cannot transfer this theorem to a Merkle root or an arbitrary implementation of compressed PIR. Use the exact theorem's protocol and hypotheses if that guarantee is needed.

## A simpler public-model experiment

This is a specialization of the [SimplePIR matrix layout](https://pdos.lcs.mit.edu/papers/simplepir%3Ausenixsec23.pdf#page=6) and [VeriSimplePIR verification equation](https://www.usenix.org/system/files/usenixsecurity24-de-castro.pdf#page=10). It deliberately moves preprocessing to the client. The client must know the public model, or stream and authenticate it once during preparation.

1. **Pin and prepare.** Pin the trusted public release, page layout, dimensions, ordered signed byte encoding, parameters and protocol version. Let D have b bytes per column and m columns in R = ℤ/(2³²). Use a public random matrix A of shape m × d from a specified independent setup. The client computes H = DA. Independently sample a private k × b matrix C of uniform bits and privately compute Z = CD. Authenticate the complete ordered table before using this state. Never accept a provider-supplied H or Z solely on a Merkle proof for a requested page. Never disclose C, Z or intermediate check values.
2. **Issue.** Bind authenticated messages to the public release, session and unique slot ID. For the private address i, draw fresh independent query secret s and centered error e under the chosen LWE distribution. Send u = As + e + Δ eᵢ with Δ = 2²⁴ and eᵢ the one-hot vector. Retain u, s, i and the slot identity locally. Dummy reads use the same distribution and shape.
3. **Return.** The server sends y = Du in canonical, full-width residue form. No response rounding, compression or key switching is part of this equation.
4. **Check and consume.** Accept at most one candidate reply per issued slot, binding the slot before any result-dependent processing. Check the envelope, exact dimensions and encoding, then Cy = Zu over R. On failure consume the slot and discard the query state, with no secret-dependent decryption step. On success recover the entire column by rounding y − Hs to the nearest multiple of Δ modulo 2³² and interpreting the byte residues. The local inference graph consumes only these verified pages.
5. **Schedule.** The simplest analysis fixes T slots per public envelope, the release, batch shape, deadlines and transport sizes. On stop or failure use dummy queries to finish the envelope. Do not retry a slot. The only status allowed in the game below is the single raw verification verdict. Evaluate comparisons without leaking partial results or index-dependent timing. Keep page contents, decryption anomalies, generated tokens and private follow-up choices local. A fixed charge per slot is easier to model than a receipt encoding how many candidates survived. A new epoch or database requires new pinned state. Withholding responses can always prevent service.

## Why the raw check matters

For a canonical wrong y, put E = y − Du ≠ 0. In one row of C, fixing all bits except one corresponding to a nonzero coordinate of E leaves two distinct sums, even if that coordinate is a zero divisor. Thus Pr[CE = 0] ≤ 2⁻ᵏ for fixed E independent of C. A field-sized bound per row would be false for this ring.

For repeated adaptive attempts, couple the execution to an ideal checker that tests y = Du directly. In the ideal execution, C is unused. Given the other coins and the server strategy, including any previous publicly visible ideal verdicts, its list of wrong replies is independent of C. A first difference requires one of those wrong replies to pass. A union bound gives T · 2⁻ᵏ over T attempted replies sharing the setup. We make no independence claim after an undetected wrong answer. Leakage of individual check outcomes, offline material, retries beyond the budget or data-dependent timings invalidates this coupling.

Even correct y gives y − Hs = De + Δ D[:,i]. Let ε_dec bound the probability any byte of one exact response rounds incorrectly. The wrong-page probability over T slots is at most T(2⁻ᵏ + ε_dec) plus failure of pinning and setup. The bound also pays for an incorrect accepted output that is never publicly acknowledged.

**Privacy claim.** Assume the T fresh queries with a shared public A have computational advantage at most ε_q *per world* versus uniform vectors under the specified adaptive query game. This is a multi-query LWE requirement. With exact-checker verdicts, acceptance is a public function of D, u and y. Compute correct accepted pages directly from D inside the hybrid, except with probability at most T ε_dec. Replacing queries by independent uniform vectors now leaves a simulator that needs only the public envelope, table and server actions. The two private address policies, even if chosen from earlier private outputs, produce identical server views in this final game. The distinguishing gap between the original two worlds is at most

    2 ε_q + 2T (2⁻ᵏ + ε_dec)

under ideal pinned setup. Add separate terms for setup deviations or pseudorandom expansion if those are part of the model. This is a restricted game argument. It neither establishes UC security of this variant nor covers compromised clients, closed weights, implementation side channels or the rest of inference. If token outputs, abort reasons or request counts are deliberately public, specify what is leaked and compare only policies with the same permitted observations.

## Costs that determine feasibility

Illustrative dimensions for the [512 MiB memory example](remote-capacity-audit.md). Group 16 adjacent 512-byte embeddings into an 8 KiB page, m = 65,536 pages, d = 2,048, k = 160. R elements occupy four bytes. The security of these example LWE parameters has **not** been estimated.

| Item | Cost |
|---|---:|
| Public table streamed for local setup | 512 MiB |
| H, Z, bit-packed C | 64 MiB, 40 MiB, 160 KiB |
| Dense setup products including binary coefficients | 1,185,410,973,696 |
| Upload and raw reply per page | 256 KiB and 32 KiB |
| Client check terms per page | 11,796,480 |
| Server scalar products in the scan per page | 536,870,912 |

Changing page width alone cannot meet the client target in this layout. For fixed N = bm stored payload bytes, uncompressed H and Z occupy 4(db+km) ≥ 8√(dkN) bytes by AM–GM. This is at least **101.19 MiB** even with fractional page sizes. The toy code checks every power-of-two page width, attaining 104 MiB at 8 KiB. This floor applies only to retaining the two dense 32-bit arrays under these dimensions. It is not a PIR lower bound. Compression, recomputation, amortization and different authentication are meaningful changes.

An explicitly materialized A adds 512 MiB. A seed trades storage for generation. The client still pays for As and Hs, framing, transport, dummy slots, private state and the local model. The illustrative 104 MiB of tables already exceeds a 10 MB target. Compressing or postprocessing y on the server changes the relation. SandwichPIR's smaller responses need an appropriate check of their own.

At most 2³² attempts give raw undetected-error probability ≤ 2⁻¹²⁸. Separately, **if** the errors are independent, mean-zero and bounded in [−16,16], and |Dᵢⱼ| ≤ 128, Hoeffding's inequality gives per byte at most 2 exp(−Δ²/(8·m·128²·16²)) = 2 exp(−128). A union bound over 8,192 bytes and 2³² slots gives less than 2⁻¹³⁸. This correctness calculation is independent of LWE hardness. Different error samplers require their own analysis.

Run `python3 -B scripts/epoch27/pir_game.py`. The exact toy control uses a four-element ring, two check rows and one-time additive pads in place of lattice encryption. Over 4,096 executions per private starting address it obtains identical view distributions for the tested two-slot adaptive policy. An abstract selective-failure status distinguishes the two worlds perfectly when exposed. One wrong raw reply escapes at most 4 of 16 checks and two attempts at most 7 of 16. The program tests finite identities and the cost formulas. It contains no production decryption, network protocol or mobile timing.
