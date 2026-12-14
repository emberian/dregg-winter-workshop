#import "_style.typ": *
#import "_diagrams.typ": *

= Verifiable inference and zero-overhead model availability <ch-dreggference>

A user who asks a remote machine to run a language model is trusting it with three separate things. They are trusting that the model they named is actually obtainable, so that anyone can check the answer later. They are trusting that the machine ran that model and nothing cheaper in its place. And, often, they are trusting the machine with the prompt itself. These are three different failures with three different costs, and a system that pays the price of the strongest guarantee on every request will never be used for ordinary chat.

This chapter treats the first two questions: availability of open weights, and integrity of the computation. Chapter 14 (@ch-confidential-tensors) takes up confidentiality in depth, although one confidential protocol, `StreamReinsPIRe`, appears here because its verification step is what makes the cheapest integrity tier sound. The chapter has three parts. It begins with a commitment to a model's weights that doubles as a polynomial commitment (`TensorZoda`). It then builds three proving tiers, or *gears*, each matched to a threat model. It ends with a sampler that the worker cannot bias. Every number quoted is a measurement from the repository or a kernel-checked bound; where a piece exists only as a design, the text says so.

== Model availability as a commitment

=== Three designs that do not work

Suppose a creator publishes a 27-billion-parameter ternary model and wants a public record that pins it. The first idea is to inscribe the weights into blockchain accounts or transaction data. At roughly 2 bits per weight, the `Ternary-Bonsai-2.5-27B` projections alone are several gigabytes. Account rent on that much state is prohibitive. Transaction data is cheaper, but validators prune it, so the record then depends on a handful of archival gateways. The censorship resistance that motivated the inscription disappears the moment those gateways decline to serve it.

The second idea is the one peer-to-peer distribution already uses: publish a SHA-256 Merkle root of the file and let a swarm seed it. Availability is now plausible, but the root is useless to a proof system. A zkML verifier needs to know the value of the weight polynomial $tilde(W)$ at a random point $(bold(r)_n, bold(r)_k)$. A SHA-256 root can only answer "is byte range $i$ equal to this?", so evaluating $tilde(W)$ at one point means opening every byte. The project therefore needs a *second* commitment, a polynomial commitment, and a proof that the two commit to the same data.

The third idea is to keep the two commitments and link them with an equality proof. That works, but every proof now pays for two openings, and the data-availability layer and the proving layer hold separate copies of the same tensor.

=== The tensor ZODA commitment

`TensorZoda` (`dsig-binfield/src/zoda.rs`, after ePrint 2025/034 and the follow-up *The Accidental Computer*, ePrint 2025/918) answers all three objections with one object. Treat the data as a matrix $tilde(X) in "GF"(2^64)^(n_r times n_c)$ with $n_r = 2^(k_r)$ and $n_c = 2^(k_c)$. Encode it twice with the additive Lin–Chung–Han Reed–Solomon code on the `BinPcs` coset domains (#link(<appB-rs-whir>)[Appendix B.2]): column-wise by a code $G$ of length $m_r = 2^(k_r + R_r)$, and row-wise by $G'$ of length $m_c = 2^(k_c + R_c)$. Three matrices result:
$ X_"enc" = G tilde(X) quad (m_r times n_c), quad quad Y_"enc" = tilde(X) G'^top quad (n_r times m_c), quad quad Z = G tilde(X) G'^top quad (m_r times m_c). $
Each is committed into a 48-byte addressed Merkle tree with its own tree identifier (`TREE_ZODA_X = 0xD0`, `0xD1`, `0xD2`). The commitment $(r t_x, r t_y, r t_z)$ is exactly `144 B` (`ZODA_COMMITMENT_BYTES`). It involves no pairings and no verifier challenge, so it can be frozen into a block header before any proof work begins.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let c = 0.44
    let ox = 0.6
    let oy = 0.4
    // 8x8 grid: rows 0..7 top to bottom, cols 0..7 left to right
    for i in range(8) {
      for j in range(8) {
        let col = if i < 4 and j < 4 { rgb("#d6e4f2") } else if i >= 4 and j < 4 { rgb("#dcefdc") } else if i < 4 and j >= 4 { rgb("#f8e6cf") } else { luma(232) }
        let x0 = ox + j * c
        let y0 = oy + (7 - i) * c
        rect((x0, y0), (x0 + c, y0 + c), fill: col, stroke: 0.3pt + luma(150))
      }
    }
    // sampled rows S = {2, 6}, sampled cols S' = {1, 5}
    for i in (2, 6) {
      let y0 = oy + (7 - i) * c
      rect((ox, y0), (ox + 8 * c, y0 + c), stroke: 1.1pt + rgb("#8a2424"))
    }
    for j in (1, 5) {
      let x0 = ox + j * c
      rect((x0, oy), (x0 + c, oy + 8 * c), stroke: (paint: rgb("#1f4e78"), thickness: 1.1pt, dash: "dashed"))
    }
    for i in (2, 6) {
      for j in (1, 5) {
        circle((ox + j * c + c / 2, oy + (7 - i) * c + c / 2), radius: 0.085, fill: black)
      }
    }
    // labels
    content((ox + 2 * c, oy + 8 * c + 0.28), text(size: 7.4pt, weight: "bold")[$tilde(X)$: $n_r times n_c$])
    content((ox + 6 * c, oy + 8 * c + 0.28), text(size: 7.4pt, weight: "bold")[row parity])
    content((ox - 0.35, oy + 6 * c), angle: 90deg, text(size: 7.2pt)[data rows])
    content((ox - 0.35, oy + 2 * c), angle: 90deg, text(size: 7.2pt)[col. parity])
    content((ox + 4 * c, oy - 0.3), text(size: 7.2pt, fill: luma(60))[$Z = G tilde(X) G'^top$, $m_r times m_c$ (rate $1 / 2$ shown)])
    content((ox + 8 * c + 0.45, oy + (7 - 2) * c + c / 2), text(size: 7pt, fill: rgb("#8a2424"))[$S$])
    content((ox + 8 * c + 0.45, oy + (7 - 6) * c + c / 2), text(size: 7pt, fill: rgb("#8a2424"))[$S$])
    // right-hand explanation panel
    let px = 5.2
    rect((px, 0.35), (15.4, 4.05), radius: 0.12, fill: rgb("#f5f8fc"), stroke: 0.6pt + rgb("#c5d5e6"))
    content((px + 5.1, 2.2), box(width: 9.8cm, {
      set par(justify: false, leading: 0.5em, spacing: 0.6em)
      set text(size: 8pt)
      [*Commitment* `(rt_x, rt_y, rt_z)` = `144 B`: left block rows ($X_"enc"$) under $r t_x$; top block columns ($Y_"enc"$) under $r t_y$; all of $Z$ under $r t_z$.\
       *Sampling.* Red rows $S$ are opened from $r t_x$ and re-encoded; dashed columns $S'$ are opened from $r t_y$; the dots are where the two must agree inside $r t_z$.\
       *Fusion.* With $g_r = "eq"(bold(r)_"col", dot)$ and $g'_(r') = "eq"(bold(r)_"row", dot)$ the prover sends $y_r = tilde(X) g_r$ and $w_(r') = tilde(X)^top g'_(r')$. The checks $X_("enc", S) g_r = (G y_r)_S$, $(Y_("enc", S'))^top g'_(r') = (G' w_(r'))_(S')$ and $g'^top_(r') y_r = w^top_(r') g_r$ leave the verifier holding $tilde(X)(bold(r)_"row", bold(r)_"col")$.]
    }))
  }),
  kind: image,
  supplement: [Figure],
  caption: [Tensor ZODA as a two-dimensional code. One set of sampled rows and columns serves both purposes: it detects withholding, and with equality-tensor check vectors it yields an authenticated multilinear evaluation of the committed matrix without a second commitment.],
) <fig-tensorzoda>

A light client samples $abs(S)$ rows and $abs(S')$ columns with replacement, checks Merkle membership, re-encodes each sampled row and checks it against $r t_z$, and checks that the sampled columns agree with $Z$ where they cross the sampled rows. If more than $q$ rows are corrupted or withheld, each row sample hits a bad row with probability at least $q / m_r$, so $abs(S)$ samples all miss with probability at most $(1 - q / m_r)^(abs(S))$.

The *Accidental Computer* observation is that this check already contains a polynomial opening. ZODA's randomness check multiplies the committed rows by a short random vector. If that vector is the equality tensor $g_r = "eq"(bold(r)_"col", dot)$, then $y_r = tilde(X) g_r$ is the partial evaluation of $tilde(X)$ in the column variables. Likewise $w_(r') = tilde(X)^top "eq"(bold(r)_"row", dot)$ is the partial evaluation in the row variables, and the bilinear identity
$ g'^top_(r') y_r = w^top_(r') g_r = tilde(X)(bold(r)_"row", bold(r)_"col") $
gives the full multilinear evaluation (#link(<appB-sumcheck>)[Appendix B.1]). So the data-availability check and the PCS opening are one computation, and there is no duplicate `BinPcs` commitment. `zoda_tensor_check_equals_mle_eval` proves the identity over any lawful integral domain, for any matrix shape.

#invariant-box(
  "The tensor check is a multilinear evaluation",
  [For every matrix $X : {0,1}^(k_r) times {0,1}^(k_c) -> R$ and points $r'$, $r$ of lengths $k_r$, $k_c$, the left side $g'^top_(r') y_r$ equals the right side $w^top_(r') g_r$, and both equal `mle (r ++ r') (flatMatrix kc X)`. Separately, `zoda_matrix_vector_exact` shows that if $norm(Y - G tilde(Y)) < q$ and $norm(Y g - G y_r) < q$ with $2q <= d$, then $tilde(Y) g = y_r$ holds exactly.],
  src: "dsig-v2/lean/Dsig/Crypto/TensorZoda.lean (zoda_tensor_check_equals_mle_eval, zoda_matrix_vector_exact, unique_decodability_ball)",
)

=== Security tiers and sample counts

A `TensorZodaPlan` fixes rates, a proximity radius, and one of three targets. `Das80` and `Das128` are for light-client withholding detection, with error at most $2^(-80)$ or $2^(-128)$ against a classical adversary. `Qrom128` sizes the samples so that the whole check clears a 128-bit round-by-round budget against a quantum adversary making $t = 2^64$ random-oracle queries. Only that tier is strong enough for recursive verification after the shards have been pruned. The radius defaults to the general-code bound $q = floor((d - 1) / 3)$ (`GeneralCodeThird`); the Reed–Solomon unique-decoding bound $floor((d - 1) / 2)$ is available as `ReedSolomonHalf`. Optional proof-of-work grinding can buy back samples: under `Qrom128` it is credited at half its bit count.

#example-box("Sample counts at rate 1/4")[
  Take $n = 256$ data rows encoded to $m = 1024$, so the column code has distance $d = 769$ and the general-code radius is $q = 256$ ($3q = 768 < 769$). A single row sample misses a set of 256 bad rows with probability $1 - 256 / 1024 = 3 / 4$. Then:
  - $(3 / 4)^(196) approx 2^(-81.3)$. Doing the same on the column side and adding the field term $(8 dot 257 + 8 dot 257 + 16) / 2^(320) approx 2^(-308)$ puts the total under $2^(-80)$. `zoda_das_80_rate4_bound` checks exactly this inequality with 196 row and 196 column samples.
  - With 312 samples per side the total is below $2^(-128)$ (`zoda_das_128_rate4_bound`).
  - With 644 per side the round-by-round error is below $2^(-265)$, which clears the $2^(-264.35)$ threshold that the `Qrom128` accounting needs at $t = 2^(64)$ (`zoda_qrom128_rbr_rate4_bound`).

  At rate $1 / 8$ ($m = 2048$, $d = 1793$, $q = 597$) each sample misses with probability $1451 / 2048$, and 164 samples clear $2^(-80)$ while 260 clear $2^(-128)$ (`zoda_das_rate8_bounds`). Lowering the rate cuts the sample count by about 16%, at the price of doubling the encoded size.
]

#counterexample-box(
  "A light-client sample is not an inductive proof",
  [It is tempting to let a recursive state-transition proof lean on the light clients' $2^(-80)$ sampling once the shards are gone. The file proves the obvious inequality $2^(-128) < 2^(-80)$ and draws the consequence: an `Das80` check cannot carry 128-bit soundness into a recursive verifier. Two further mechanized refuters make the code-theoretic limits concrete. Withholding three rows of a toy $[4, 2, 3]$ MDS code leaves one row, on which the distinct messages $[1, 0]$ and $[0, 1]$ agree, so the data cannot be decoded. And dropping the bilinear check lets a prover commit to $tilde(Y) != tilde(W)^top$ and feed the verifier two divergent values of the "same" evaluation.],
  src: "dsig-v2/lean/Dsig/Crypto/TensorZoda.lean",
)

=== Where TensorZoda sits today

Neither `dreggference` nor `hfhss` calls `TensorZoda` yet. The on-chain `ModelRecord` (`dreggference-wire/src/protocol.rs`) pins a model by SHA-256-style Merkle roots: `ptq1_merkle_root` over the weights or over a `ModelManifest` of up to 512 matrices, plus the court roots `w_mat_root` and `h_mat_root` used by `Dispute58`. The release identity for the proving tiers below is the 50-byte root of a `WhirModelCheckpoint`, which anyone holding the weights can recompute. A model registered by a ZODA commitment would let the swarm that seeds the weights and the verifier that checks a proof read the same 144 bytes. That step is still a design.

The incentive side has been worked out more fully. `AvailabilityAndIcGames.lean` proves that paying one `DTIK0001` PayWord tick per forwarded stripe, with the tick worth more than the forwarding cost, makes forwarding every remaining stripe the backward-induction value at each step: a relay that drops at stripe $s$ forfeits the $T - s$ ticks still to come (`perStripe_relay_payword_forwarding_ic`), while a relay paid up front drops at once. The same file proves that a $(k + r)$-shard reverse auction that pays every winner the lowest rejected ask makes truthful asks weakly dominant (`kPlusOne_uniform_shard_clearing_truthful_dominant`). Under pay-as-bid, by contrast, sellers shade.

== Matching proof cost to the threat model

Integrity is not one problem. A user chatting with an open model mostly wants to catch a worker that silently substitutes a smaller model; a contract settling money on a model's output wants a proof that anyone can check in milliseconds. These two users should not pay the same price. DreggOS's inference stack offers three gears:

#manual-table(
  (58pt, 112pt, 1fr, 92pt),
  [*Gear*], [*Who checks*], [*Mechanism*], [*Verifier cost (measured)*],
  [1], [The paying client, privately], [Verify-before-decrypt `StreamReinsPIRe` sketch with secret probes; deterministic replay; `Dispute58` court and bond slashing], [`0.063 ms` attestation check; sketch check per response],
  [2], [Any auditor holding the open weights], [$T$-token batched prefill sumcheck, weights evaluated by the auditor with the 81-entry LUT kernel], [`7.18 ms` (attn) / `15.55 ms` (mlp) at $T = 64$],
  [3], [Anyone, without the weights], [One `Standard128` WHIR opening of a joint `WhirModelCheckpoint` per block, optionally with ZK-WHIR committed activations], [`9.82 ms` / `9.77 ms` at $T = 64$],
)

== Gear 1: private probes, verify before decrypt

=== Why a public probe fails

Freivalds's check is the classic cheap test for a matrix product. To check $Y = X W$, pick a random vector $rho$ and test $Y rho = X (W rho)$. That is $O(n^2)$ work instead of $O(n^3)$, and a wrong $Y$ survives with probability at most $1 / q$ over a field of size $q$. The catch is in "pick a random vector". If the worker knows $rho$ before it answers, it can return any $Y' = Y + Delta$ with $Delta rho = 0$, and an $n$-dimensional space has an $(n - 1)$-dimensional kernel to hide in.

#example-box([Forging against a known probe over $FF_(17)$])[
  Let the true answer row be $y = (5, 2, 9)$ and the client's probe $rho = (1, 3, 4)$, so the client expects $y dot rho = 5 + 6 + 36 = 47 equiv 13 mod 17$. A worker who has seen $rho$ wants to shift coordinate 0 by $+1$. It solves $Delta dot rho = 0$ with $Delta = (1, delta_1, 0)$: $1 + 3 delta_1 equiv 0$, so $delta_1 = -6 equiv 11$. It returns $y' = (6, 13, 9)$, and $y' dot rho = 6 + 39 + 36 = 81 equiv 13 mod 17$. The check passes.

  Against a *secret* $rho$ the same forgery passes only if $rho_0 + 11 rho_1 equiv 0$, and for any value of $rho_0$ exactly one of the 17 values of $rho_1$ satisfies that. `direct_sound` in `StreamReinsPire.lean` states the general fact: if a response differs from the honest one at coordinate $i$ and the difference is cancellable, two probes that agree off coordinate $i$ and both pass must agree at $i$ as well, so exactly one value of $rho_i$ lets the forgery through.
]

Splitting the probe across several holders does not help in an open network: a single Sybil operator can register every share holder and the worker, add the shares back together, and forge in $ker(rho)$. The code records this as the reason the multi-provider path (`from_linear_shares`) is limited to pinned cohorts.

=== Verify-before-decrypt with StreamReinsPIRe

In `StreamReinsPIRe` (`dark-pouw/src/stream_reinspire.rs`) the client masks each activation row under an ephemeral ring-LWE key over the 58-bit Proth prime $Q_"STREAM" = 2^58 - 9 dot 2^28 + 1$ (that is, 288,230,373,735,792,641) and sends the masked rows $B_"in"$ together with a key-switching key. The worker holds only the public `PTQ1_0` weights. It returns $b^* = B_"in" W + H' "ksk"$, the Merkle root of $Y$, and a signed receipt (#link(<app-lattices-pq>)[Appendix C] covers the ring-LWE background). The client's private `DirectStreamSketch` holds probe images $(u, c) = (W rho, H^top rho)$ for secret $rho$. It accepts only if
$ rho dot b^* = u dot B_"in" + c dot "ksk", $
which is `direct_complete` for honest answers and `direct_sound` for dishonest ones.

The order of operations matters as much as the check. A client that decrypts first and then reacts to the plaintext, for instance by aborting, retrying or paying, hands the worker a decryption oracle; the reaction attack of ePrint 2026/3039 is built on this. The `Gate` abstraction in `StreamReinsPire.lean` makes the order a type-level fact. The verdict is a function of public values only (`verdict_secret_independent`), a rejection reads the secret zero times (`reject_reads_zero`), and a verifier that looks at the decrypted value does separate two secrets (`leaky_verdict_distinguishes`). `PreDecryptSketchBlocksReactionOracle` lifts this to an adaptive $T$-step autoregressive game. The malicious worker's advantage is bounded by passive IND-CPA advantage, plus an ideal forgery mass of at most $T / q^tau$ for $tau$ probes, plus the noise-overflow mass. In the client, a failed check retires the sketch at once and reveals no payment tick.

#rationale("Gear 1 is cheap for the verifier, not for the worker")[
  The client-side check is one inner product per probe. The worker's cost is that of computing on masked data, and it is large. In the one end-to-end GPU run recorded in the `dreggference` README (an integrated Radeon 890M, `Everyday80`, `Ternary-Bonsai-2-2B`), the confidential pass took `404.4 s` per token against `0.040 s` for the plaintext CPU reference, about 10,100 times slower, and almost all of it was the worker's per-session mask packing. Gear 1 is the right tier when the prompt must stay private and the client wants to stop paying the moment an answer is wrong. It is not a fast path, and nothing in the tree measures a near-native overhead for it.
]

=== Thin clients and the RAA sketch PIR

A browser has no room for the weights it would need to build $W rho$. The obvious fix is to ask a server for the probe images, but a server that knows which probe the client holds can tell the worker. `fetch_raa_sketch_via_single_server_pir` (`stream_reinspire/sketch_io.rs`) closes that leak with one server and no non-collusion assumption.

Anyone can derive a public Repeat-Accumulate-Accumulate code from a seed: repetition factor `r = 4`, two `TurboSHAKE256`-seeded permutations, and two prefix-sum accumulators over $FF_(Q_"STREAM")$. The registrar applies it to fresh probes, commits all $M = 4 dot "packed_rows" dot n_"cols"$ coded probe images under a 32-byte Merkle root `raa_sketch_root`, and serves them over single-server ring-LWE PIR. The client privately retrieves $t$ secret indices in a single-use session. It checks each record's Merkle path against `raa_sketch_root` and combines the records with secret nonzero weights $alpha_s$. Because the sketch is linear, $sum_s alpha_s dot "record"_s$ is itself a valid probe image, and the server learns neither which records were fetched nor the $alpha_s$.

What binds `raa_sketch_root` to the weights the chain committed is a `RaaSketchAttestation` (domain `DRGRAA02`, FIPS 204 context `"dreggference/raa-sketch-pir/mldsa44/v1"`). The model's on-chain registrar signs, with `ML-DSA-44`, the tuple of program, model, registrar address, matrix index, dimensions, the matrix's W root, the packed layer digest, and `raa_sketch_root`. The verifier requires the identity's operator to equal `ModelRecord.registrar` and requires `verified == 1`. It requires that the SHA-256 of the presented public key match `OperatorNodeIdentity.mldsa44_pk_hash` at the client's slot, honoring the rotation window used for bond slashing. It requires the W root to match `ModelRecord.w_mat_root`, directly or by a `ModelManifest` path. No step of the chain rests on a discrete-log key. A verification takes `0.063 ms` and signing `2.66 ms`; the public key and signature together are `3,732 B`.

#figure(
  sequence-ladder(
    (
      ("Thin client", "0 B weights", rgb("#eef4fa")),
      ("RAA PIR server", "untrusted", rgb("#fdf8f2")),
      ("Chain", "records, identities", rgb("#f3f7ee")),
      ("Worker", "public PTQ1_0", rgb("#fcf6f6")),
    ),
    (
      ("msg", 0, 2, "fetch model record + registrar identity", "W root, ML-DSA-44 key pin, slot"),
      ("msg", 1, 0, "attestation (DRGRAA02)", "ML-DSA-44 over sketch root"),
      ("note", 0, "pin, rotation window, sig: 0.063 ms"),
      ("msg", 0, 1, "PIR query: t secret indices", "single-use RLWE session"),
      ("msg", 1, 0, "probe records + paths", "checked vs sketch root"),
      ("note", 0, "probe = sum of alpha_s * record_s"),
      ("msg", 0, 3, "masked rows B_in + ksk", "StreamReinsPIRe query"),
      ("msg", 3, 0, "b*, y_root, signed receipt", "Y itself is not sent"),
      ("note", 0, "check rho . b* before any secret read"),
      ("msg", 0, 3, "pass: DTIK0001 tick", "fail: retire sketch, Dispute58 evidence"),
    ),
    col-spacing: 3.85,
    row-step: 0.86,
  ),
  kind: image,
  supplement: [Figure],
  caption: [Gear 1 for a weightless client. The probe is assembled from privately retrieved RAA-coded records whose root the registrar attests under a pinned `ML-DSA-44` key, so neither the PIR server nor the worker knows which linear functional will test the answer.],
) <fig-raa-pir>

=== Deterministic arithmetic and the court

A verdict is only portable if two honest machines agree on every bit. GPU matrix multiplications do not: a different tile order changes the rounding of a `bf16` accumulation. `ziv_canonical_bf16_matmul` (`dreggference-node/src/verifiable_math.rs`) defines $C = "RN"(sum_l A_(i l) B_(l j) + b_j)$ with a single rounding. A fast floating-point pass computes $hat(s)$ with Higham's order-independent bound $beta = gamma_k (sum abs(A_(i l)) abs(B_(l j)) + abs(b_j))$. When $hat(s)$ is farther than $beta$ from every `bf16` rounding midpoint, the fast result is the exact one, and the code comments report this path for more than 99.99% of entries on real tensors. The rest fall back to `ExactBf16Accum`, a stack-allocated 640-bit Kulisch accumulator spanning $2^(-266)$ to $2^(373)$. In Lean, `ziv_fast_matches_exact_rn` and `ziv_cross_hardware_bit_deterministic` prove that any two accumulators within their certified bounds round to the same `Option Int`, including the same `none` on overflow (`ZivCanonicalMatmul.lean`). The nonlinear glue uses the same discipline. `exp`, `ln`, `softplus` and `sin_cos` are fixed sequences of IEEE binary64 operations, with fdlibm Cody–Waite reductions and fixed Horner orders, so their bits are a function of their input bits on every target (#link(<appD-numerics>)[Appendix D]).

When a check fails, the client holds a worker-signed `StreamReceipt` that binds `(tab, worker, model_id, matrix_idx, seq, query_root, ksk_root, y_root, b_star_root, fee)`, together with its own signed query authorization. `Dispute58` adjudicates either Case B ($Y = B_"in" W mod Q_"STREAM"$) or Case A ($b^* - Y = chevron.l h_j, "ksk"_b chevron.r$) by a two-round coarse-then-fine bisection. It runs in four or five legacy Solana transactions of at most `1,213 B`, each round under `50,000 CU`. A conviction slashes the operator's `$DREGG` bond: `SLASH_FINDER_BPS = 1000` sends 10% to the tab's payer and 90% to the treasury. `twoSided_court_subgame_ic` (`AvailabilityAndIcGames.lean`) shows that the unique subgame-perfect path is honest work with no challenge. A Sybil self-challenge recovers no bounty and loses the slash; a bully challenger forfeits its escalating bond to the exonerated worker.

Payment rides the same channel. A `DRGTAB01` escrow pays per `108 B` `DTIK0001` tick, each tick a Keccak-256 PayWord preimage, with no per-tick signature. Settlement is permissionless: `CLAIM_PQ_TAB_TICKS` walks at most 4,096 hash steps per checkpoint with the `sol_keccak256` syscall. `$DREGG` escrows take a 0% protocol fee, paying the operator in full net of the model's creator royalty, with optional bond auto-compounding; SOL and SPL escrows split 85/15 between worker and treasury. `TabEscrow.lean` proves chain binding, conservation (`never_overpays`, `refund_conservation`) and the claim window, and reduces any forged tick to an explicit hash collision or preimage (`forged_preimage_yields_collision`).

== Gear 2: batched prefill over open weights

=== Why token-at-a-time proving wastes work

Proving one generated token at a time ($T = 1$) runs one matrix–vector sumcheck per projection, and each one walks the full weight matrix to evaluate $tilde(W)$ at the round's point. Autoregressive generation, though, is speculative-friendly: a fast float pass can draft $T$ tokens, and the drafted tokens can then be checked together as one prefill. Writing the projection for the whole block as
$ Y_(T times N) = X_(T times K) W^top, quad quad tilde(Y)(bold(r)_t, bold(r)_n) = sum_(k in {0,1}^(log K)) tilde(X)(bold(r)_t, k) dot tilde(W)(bold(r)_n, k), $
a single Thaler sumcheck over the inner dimension $k$ reduces *all* $T$ tokens to one claim about $tilde(X)$ at $(bold(r)_t, bold(r)_k)$ and one claim about $tilde(W)$ at $(bold(r)_n, bold(r)_k)$ (#link(<appB-sumcheck>)[Appendix B.1]). The weight pass is paid once per block instead of once per token, a $64 times$ to $256 times$ saving at the block sizes speculative decoding produces. Every drafted token must then match the model's own argmax or sample, and a mismatched token truncates the block at the first disagreement.

In `WeightAuth::OpenWeight` mode no polynomial commitment to the weights is opened at all. An auditor who holds the packed open weights evaluates $tilde(W)(bold(r)_n, bold(r)_k)$ itself with the same kernel the prover used (`verify_batched_prefill_four_russians_open_weight`).

=== The Four-Russians ternary kernel

`PTQ1_0` stores each weight as a trit in ${-1, 0, +1}$ with an `f16` scale per group of 128. `PackedFourRussiansTernary` groups four consecutive rows into one byte holding a base-3 index in `0..=80`, 2.0 bits per weight. For a fixed column, the contribution of a four-row strip to $tilde(W)(bold(r)_n, k)$ is $sum_(i=0)^3 t_i e_i$ where $e_i = "eq"(bold(r)_n, 4m + i)$ and $t_i in {-1, 0, 1}$. There are only $3^4 = 81$ such sums per strip. The kernel builds that 81-entry table in the extension field `B61Ext5` once per strip and then turns every column into a table lookup and an addition, with no multiplications by trits.

#pseudocode("Hoisted Four-Russians evaluation of W~(r_n, k) for all k")[
  for each strip m in 0 .. N/4:\
  #h(1.2em);e[0..4] = eq(r\_n, 4m .. 4m+3)              \/\/ 4 extension elements\
  #h(1.2em);LUT[idx] = sum\_i trit(idx, i) \* e[i]  for idx in 0..81   \/\/ built once\
  #h(1.2em);for each 512-column tile (L1-resident):\
  #h(2.4em);for k in tile: acc[k] += LUT[packed[m][k]]  \/\/ lazy u64 limbs\
  #h(1.2em);every 7 strips: fold acc[k] mod p61          \/\/ 7(p61 - 1) + p61 < 2^64\
  return acc                                          \/\/ = W~(r\_n, k) for every k
]

Three implementation choices keep this fast. The table is hoisted out of the column-tile loop, so no strip's table is ever rebuilt. Additions accumulate lazily in `u64` limbs and fold modulo $p_(61) = 2^(61) - 2^(54) + 1$ only every seven strips, because a residue below $p_(61)$ plus seven more stays below $8 p_(61) < 2^(64)$. And the inner loop is the same for AVX2, NEON and portable code. Scales are kept exact. Every finite `f16` is a dyadic rational, so `f16_to_exact_dyadic_i64` maps it to the integer $M = s dot 2^(24)$ with no rounding, $abs(M) <= 2047 dot 2^(29) < 2^(40)$.

#example-box("Exact dyadic scale and one packed byte")[
  The `f16` bit pattern `0x2E66` has sign 0, exponent field $01011_2 = 11$, and fraction $1001100110_2 = 614$. The integer rule gives $M = (1024 + 614) dot 2^(11 - 1) = 1638 dot 1024$, or 1,677,312, and $M dot 2^(-24) = 0.0999755859375$ is exactly the value the `f16` encodes. A strip whose four trits for column $k$ are $(+1, 0, -1, +1)$, read as base-3 digits $(2, 1, 0, 2)$ with $-1, 0, +1 |-> 0, 1, 2$, packs to index $2 + 1 dot 3 + 0 dot 9 + 2 dot 27 = 59$. The kernel reads $"LUT"[59] = e_0 - e_2 + e_3$, one addition per column per strip.
]

At $T = 64$ the open-weight prover takes `7.21 ms` on the `2048 × 2048` attention shape and `15.58 ms` on the `6144 × 2048` MLP shape. The verifier takes `7.18 ms` and `15.55 ms` respectively. Against the measured native GEMV cost of the same 64 tokens ($64 times 0.670 = 42.9$ ms for attention, $64 times 2.624 = 167.9$ ms for the MLP), proving adds 16.8% and 9.3%. The verifier is cheap only for someone who holds the weights. Gear 2 is an auditor's tier.

=== The self-adjoint Hadamard path

`Ternary-Bonsai-2.5-27B` rotates activations before each projection: $z = (1 / 32)(I times.o H_(1024))(s dot.o x)$, where $s$ is a sign vector and $H_(1024)$ is ten stages of Walsh–Hadamard butterflies $(a, b) |-> (a + b, a - b)$. A prover that commits every butterfly wire would pay for ten extra layers per projection. `prove_bonsai_public_optic` (`dsig-hypergraph/src/ternary_bonsai.rs`) relies instead on $H_(1024)^top = H_(1024)$. It pulls the output cotangent $"eq"(bold(r)_"out", dot)$ back through the `g128` scales ($N K / 128$ multiplications, $128 times$ fewer than $N K$), scatters it across the trits with bit-mask loops (additions and subtractions only), and then applies the same ten butterfly stages and $32^(-1) dot s$ to the cotangent. The proof ends in one WHIR opening on $x$, with zero butterfly multiplications, zero trit multiplications and zero committed butterfly wires. The same file has a committed-weight variant (`prove_bonsai_witness_trits`) that adds a degree-3 zerocheck $sum_e "eq"(tau, e) W(e)(W(e) - 1)(W(e) + 1) = 0$ forcing every committed weight to be a trit. `panzk-zkvm/src/zkml_oracle.rs` uses the public optic as a third-party caveat discharge, optionally chained into an `Optic + Shout` lookup step for the nonlinearity (#link(<appB-lookups>)[Appendix B.3]).

== Gear 3: weightless verification with a joint checkpoint

=== Why per-matrix openings dominate

The original per-matrix path commits each weight matrix under the lattice-based `Akita` PCS at `Standard128` and opens it once per $T = 1$ proof. The sumcheck in that proof takes a few milliseconds; the norm-bound opening takes the rest. Measured on the same shapes, a legacy proof costs `355 ms` to prove and `38.3 ms` to verify for attention, and `998 ms` and `69.6 ms` for the MLP. Gear 2's prover at $T = 1$ is `2.00 ms` and `6.80 ms`, so roughly 99% of the legacy proving time is the PCS. Since the weights are static and public, there is no reason to open each matrix separately, or once per token.

=== One table for every projection

`WhirModelCheckpoint` (`four_russians_sumcheck/whir.rs`) lays every projection of a release into *one* multilinear table over $FF_(p_(61))$. Each cell holds the effective dyadic weight $T[r, k] dot M[r, floor(k / 128)]$, so the separate degree-3 scale-product sumcheck disappears. `TableLayout::plan` places matrices largest first, each in a power-of-two slot aligned to its own size. Cell $(r, c)$ of slot $i$ sits at index $"offset"_i + r dot 2^("col_vars") + c$. A claim on matrix $i$ at $(bold(r)_n, bold(r)_k)$ is therefore a claim on the table at the point $[bold(r)_k, bold(r)_n, "bits"("offset"_i >> "vars"_i)]$, with the slot's high variables fixed to constants. The table is committed once with transparent `dsig-whir` at the `Standard128` shipped schedule (#link(<appB-rs-whir>)[Appendix B.2]). Anyone with the weights recomputes the same 50-byte root, and that root is the release identity.

#figure(
  bitfield-ruler(
    (
      (16, [mlp 6144 × 2048], [rows padded to $2^(13)$; slot $2^(24)$], rgb("#d6e4f2")),
      (4, [attn], [], rgb("#f8e6cf")),
      (12, [zero cells], [outside every slot], luma(235)),
    ),
    unit-name: "Mi cells",
  ),
  kind: image,
  supplement: [Figure],
  caption: [`TableLayout` of the benchmark checkpoint: both Bonsai-2B shapes in one $2^(25)$-cell table. The MLP slot sits at offset 0 and the attention slot at $2^(24)$, so an attention claim fixes table variables 22, 23 and 24 to $(0, 0, 1)$.],
) <fig-table-layout>

#example-box("Mapping a claim into the joint table")[
  The MLP matrix has $N = 6144$ rows, padded to $2^(13)$, and $K = 2048 = 2^(11)$ columns: 24 variables, offset 0. The attention matrix has $2^(11) times 2^(11)$, 22 variables, and is placed at offset $2^(24)$. Then $"offset" >> 22 = 4 = 100_2$, so table variables $22, 23, 24$ are fixed to $(0, 0, 1)$. An attention claim $tilde(W)_"attn" (bold(r)_n, bold(r)_k)$ becomes the table claim at $(bold(r)_k [0..11], bold(r)_n [0..11], 0, 0, 1)$. An MLP claim fixes only variable 24 to $0$. Both land in the same opening, so the block pays for one proximity proof however many projections it contains. The test suite checks the mapping against `eval_w_mle_point` for four matrices at non-power-of-two shapes, with and without scales.
]

#figure(
  diagram(
    spacing: (14pt, 16pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#f5f8fc"), inset: 5pt, corner-radius: 4pt, width: 92pt)[
      #set par(justify: false, leading: 0.42em)
      *Float draft*\
      #text(size: 7pt)[speculative decode drafts $T$ tokens; prefill rows $X_(T times K)$]
    ],
    node((1, 0), fill: rgb("#eef4fa"), inset: 5pt, corner-radius: 4pt, width: 104pt)[
      #set par(justify: false, leading: 0.42em)
      *Sumcheck per projection*\
      #text(size: 7pt)[$tilde(Y)(bold(r)_t, bold(r)_n) = sum_k tilde(X)(bold(r)_t, k) tilde(W)(bold(r)_n, k)$; 81-LUT kernel]
    ],
    node((2, 0), fill: rgb("#fdf8f2"), inset: 5pt, corner-radius: 4pt, width: 98pt)[
      #set par(justify: false, leading: 0.42em)
      *Weight claims*\
      #text(size: 7pt)[one $tilde(W)_i (bold(r)_n, bold(r)_k)$ per projection, placed in the joint table by its layout]
    ],
    node((3, 0), fill: rgb("#f3f7ee"), inset: 5pt, corner-radius: 4pt, width: 92pt)[
      #set par(justify: false, leading: 0.42em)
      *One WHIR opening*\
      #text(size: 7pt)[Standard128 schedule, about 526 KB, flat in $T$ and in matrix count]
    ],
    node((1, 1), fill: rgb("#fcf6f6"), inset: 5pt, corner-radius: 4pt, width: 104pt)[
      #set par(justify: false, leading: 0.42em)
      *Activation binding*\
      #text(size: 7pt)[_Opened_: hashed tables shipped; _WhirCommitted_: one ZK-WHIR commitment, opened at $(bold(r)_t, bold(r)_k)$ and $(bold(r)_t, bold(r)_n)$]
    ],
    node((3, 1), fill: rgb("#eaf0f6"), inset: 5pt, corner-radius: 4pt, width: 92pt)[
      #set par(justify: false, leading: 0.42em)
      *Verifier*\
      #text(size: 7pt)[no weights; 9.77 ms per $T = 64$ block, 0.15 ms per token]
    ],
    edge((0, 0), (1, 0), "->"),
    edge((1, 0), (2, 0), "->"),
    edge((2, 0), (3, 0), "->"),
    edge((1, 0), (1, 1), "->"),
    edge((1, 1), (3, 1), "->", label: text(size: 6.8pt)[2 evals / projection]),
    edge((3, 0), (3, 1), "->"),
  ),
  kind: image,
  supplement: [Figure],
  caption: [Gear 3 pipeline. Every projection of a prefill block contributes one weight claim, and all of them are discharged by a single transparent opening of the checkpoint, whose transcript is chained into the outer sumcheck transcript.],
) <fig-gear3-pipeline>

The weight opening's transcript is chained to the outer Four-Russians transcript and its result absorbed back, so the sampler below binds to it. Activations have two modes. In `Opened` mode they travel with the proof and are hashed under `ACTIVATION_COMMIT_DOMAIN`. In `WhirCommitted` mode every $X$ and $Y$ table of the block goes into one zero-knowledge WHIR commitment, absorbed before any challenge, and the verifier sees only two claimed evaluations per projection. The module documentation is frank about what that mode buys: the sumcheck round messages are not masked, so each projection still leaks $O(log K)$ field elements of linear information about $X W^top$. The proof is succinct and hides the tables behind a hiding commitment, but it is not zero knowledge.

#counterexample-box(
  "A forged scale under an honest root is caught by the opening alone",
  [The strongest tamper test in the suite gives the prover a forged group scale, then makes its transcript absorb the *honest* checkpoint digest. Every sumcheck round is internally consistent, so `RoundSumMismatch` never fires; the forgery surfaces only as `WeightOpeningMismatch` when the single WHIR opening is checked against the honest root. The same forgery is caught by the open-weight auditor. Separately, a forged output in batch slot 13 is rejected in all four mode combinations, and editing $y_(13)$ after the fact yields `InitialClaimMismatch`.],
  src: "hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir/tests.rs",
)

== Sampling that the worker cannot steer

A worker that proves every projection honestly can still pick which token to emit. Sampling at temperature is randomized, and if the worker supplies the randomness it can keep redrawing until the output suits it. `VrfInverseCdfProof` (`four_russians_sumcheck.rs`) removes that freedom in four steps.

First, the logits of the verified final projection are mapped to non-negative integer masses by the portable `exp` (`quantize_logits_to_vrf_probs`), so every verifier derives the same masses bit for bit. Second, the masses are committed in a Merkle-sum tree. Each internal node carries the sum of its children's masses along with their hashes, and the root binds `(prob_root, total_mass)`. Third, a single uniform draw
$ u_t = "TS256"("dww/vrf-inv-cdf/v2" || n_c || n_s || "transcript_root" || "prob_root" || "total_mass" || t || "ctr") mod "total_mass" $
is taken with rejection sampling on a 128-bit output, so $u_t$ is exactly uniform on $[0, "total_mass")$. The server's nonce $n_s$ is fixed in advance by a commitment that the verifier opens, so the worker cannot regrind it after seeing the distribution. Fourth, the proof opens the path to the chosen token. The masses of left siblings sum to $c_"lo"$, and with $c_"hi" = c_"lo" + p_"token"$ the verifier requires $c_"lo" <= u_t < c_"hi"$ and $p_"token" > 0$. When the vocabulary is not a power of two, a second *boundary* opening at leaf $V - 1$ shows that every right sibling on that path is a canonical zero-mass padding subtree, so the padding cannot hide mass that would shift the CDF.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let lx = (0.9, 2.65, 4.4, 6.15, 7.9, 9.65, 11.4, 13.15)
    let masses = ("3", "1", "4", "1", "5", "0", "0", "0")
    let lw = 0.72
    // leaves
    for (i, x) in lx.enumerate() {
      let is-pad = i >= 5
      let is-tok = i == 2
      let is-bnd = i == 4
      let fillc = if is-tok { rgb("#d6e4f2") } else if is-bnd { rgb("#f8e6cf") } else if is-pad { luma(240) } else { white }
      let st = if is-pad { (paint: luma(140), thickness: 0.6pt, dash: "dashed") } else if is-tok { 1.0pt + rgb("#1f4e78") } else if is-bnd { 1.0pt + rgb("#9c5a12") } else { 0.6pt + luma(70) }
      rect((x - lw, 0), (x + lw, 0.62), radius: 0.08, fill: fillc, stroke: st)
      content((x, 0.31), text(size: 7.2pt)[#if is-pad [pad 0] else [$p_#i = #masses.at(i)$]])
      content((x, -0.25), text(size: 6.6pt, fill: luma(80))[leaf #i])
    }
    // level 1
    let l1 = ((1.775, "4"), (5.275, "5"), (8.775, "5"), (12.275, "0"))
    for (j, (x, s)) in l1.enumerate() {
      let st = if j == 3 { (paint: luma(140), thickness: 0.6pt, dash: "dashed") } else { 0.6pt + luma(70) }
      rect((x - 0.62, 1.35), (x + 0.62, 1.9), radius: 0.08, fill: if j == 3 { luma(240) } else { white }, stroke: st)
      content((x, 1.62), text(size: 7.2pt)[$Sigma = #s$])
      line((lx.at(2 * j), 0.62), (x, 1.35), stroke: 0.5pt + luma(110))
      line((lx.at(2 * j + 1), 0.62), (x, 1.35), stroke: 0.5pt + luma(110))
    }
    // level 2
    let l2 = ((3.525, "9"), (10.525, "5"))
    for (j, (x, s)) in l2.enumerate() {
      rect((x - 0.62, 2.6), (x + 0.62, 3.15), radius: 0.08, fill: white, stroke: 0.6pt + luma(70))
      content((x, 2.87), text(size: 7.2pt)[$Sigma = #s$])
      line((l1.at(2 * j).at(0), 1.9), (x, 2.6), stroke: 0.5pt + luma(110))
      line((l1.at(2 * j + 1).at(0), 1.9), (x, 2.6), stroke: 0.5pt + luma(110))
    }
    // root
    rect((7.025 - 1.9, 3.85), (7.025 + 1.9, 4.45), radius: 0.1, fill: rgb("#eaf0f6"), stroke: 0.8pt + rgb("#1f4e78"))
    content((7.025, 4.15), text(size: 7.4pt, weight: "bold")[root: prob\_root, $Sigma = 14$])
    line((3.525, 3.15), (7.025, 3.85), stroke: 0.5pt + luma(110))
    line((10.525, 3.15), (7.025, 3.85), stroke: 0.5pt + luma(110))
    // annotations
    content((2.0, 3.6), box(width: 3.4cm, {
      set par(justify: false, leading: 0.4em)
      text(size: 6.8pt, fill: rgb("#1f4e78"))[token 2 path: left sibling $Sigma = 4 => c_"lo" = 4$, $c_"hi" = 8$; $u_t = 6$ lands inside]
    }))
    content((12.4, 3.65), box(width: 3.6cm, {
      set par(justify: false, leading: 0.4em)
      text(size: 6.8pt, fill: rgb("#9c5a12"))[boundary opening at leaf 4: right siblings leaf 5 and node $[6, 7]$ must be zero-mass canonical padding]
    }))
  }),
  kind: image,
  supplement: [Figure],
  caption: [Merkle-sum tree for a five-token vocabulary padded to eight leaves. The uniform draw $u_t$ picks the token whose cumulative interval contains it; the boundary opening proves that padding carries no mass.],
) <fig-vrf-tree>

#example-box("Checking one draw by hand")[
  Let the integer masses be $(3, 1, 4, 1, 5)$, so `total_mass` is 14, and pad to eight leaves (@fig-vrf-tree). The cumulative intervals are $[0, 3)$, $[3, 4)$, $[4, 8)$, $[8, 9)$ and $[9, 14)$. Suppose the hash gives $u_t = 6$. The prover claims token 2 and opens leaf 2 with mass 4. Its siblings are leaf 3 ($Sigma = 1$, on the right), node $[0, 1]$ ($Sigma = 4$, on the left) and node $[4, 7]$ ($Sigma = 5$, on the right). The verifier sums the left siblings to get $c_"lo" = 4$, sets $c_"hi" = 4 + 4 = 8$, and checks $4 <= 6 < 8$. Recomputing the root from the path must give mass 14 and `prob_root`. The boundary opening at leaf 4 checks that leaf 5 and node $[6, 7]$ are zero-mass canonical subtrees. Had the prover tried to insert mass 2 at padding leaf 6, the root mass would read 16 and the boundary check would refuse.
]

The test `vrf_inverse_cdf_boundary_tamper_after_batched_block_is_rejected` runs the sampler over a verified Gear 3 block transcript with vocabulary 1000. It rejects five tampered variants: an altered boundary leaf mass, an altered boundary sibling mass, an omitted boundary opening, a CDF interval moved past $u_t$, and a different block transcript.

== Measured three-gear table

The benchmark below was run with `--release` on a 12-core desktop CPU (P-cores only, AVX2). It uses Bonsai-2B shapes with synthetic `PTQ1_0` effective weights (random trits and `f16` group-128 scales), and both matrices share one $2^(25)$-cell checkpoint. Times are the best of five runs, in milliseconds. Machine load rose during the last rows, so those rows are slightly pessimistic. The one-time checkpoint commit took `4,836 ms`, against `254 ms` and `645 ms` for the two legacy per-matrix `Akita` commits.

#{
  set text(size: 7.6pt)
  manual-table(
    (34pt, 18pt, 42pt, 36pt, 38pt, 40pt, 46pt, 1fr, 54pt),
    [*Matrix*], [*$T$*], [*GEMV ms/tok*], [*G2 prove*], [*G2 verify*], [*G3 prove*], [*G3 verify (opened)*], [*G3 bytes (weight opening)*], [*G3 + ZK acts verify*],
    [attn], [1], [0.921], [2.00], [2.27], [10,888], [6.62], [561,869 (527,594)], [7.64],
    [attn], [16], [1.214], [4.15], [4.26], [11,326], [7.89], [1,053,339 (527,544)], [8.32],
    [attn], [64], [0.670], [7.21], [*7.18*], [11,261], [*11.82*], [2,624,653 (525,994)], [*9.82*],
    [mlp], [1], [3.719], [6.80], [5.45], [11,483], [7.04], [592,237 (525,194)], [7.82],
    [mlp], [16], [3.459], [10.76], [10.83], [11,411], [9.49], [1,576,577 (526,494)], [9.59],
    [mlp], [64], [2.624], [15.58], [*15.55*], [10,998], [*17.51*], [4,721,605 (525,794)], [*9.77*],
  )
}

Gear 2's proof sizes at $T = 64$ are `2,098,659 B` (attention) and `4,195,811 B` (MLP), dominated by the shipped activations. With ZK-WHIR committed activations, Gear 3 proofs are `732,458 B` and `792,880 B` per block, and the prover takes `11,636 ms` and `12,269 ms`. A joint block covering attention and MLP at $T = 64$ each, with two sumchecks and one weight opening, proves in `11,429 ms` and verifies in `22.95 ms` with opened activations, at `6,819,875 B`.

Three facts stand out. The weight opening holds at about `526 KB` across $T$ and across matrices in a block. That constant size is the amortization the design was after. With committed activations, a weightless verifier checks a 64-token block in under 10 ms, about `0.15 ms` per token against `38`–`70 ms` per token for legacy `Akita`: 250 to 450 times less verifier time per token, at about 0.8 MB per *block* instead of 0.4 to 1.0 MB per *token*. And with opened activations, hashing and evaluating 4 MB of activation tables becomes the bottleneck at large $T$ (the `17.51 ms` cell). The Gear 3 prover stays near 11 s per block whatever $T$ is, because it opens the whole $2^(25)$ table and clones a transparent prover state of more than 2 GB. Per token at $T = 64$ that is 172 ms against 355–998 ms legacy, so Gear 3 overtakes `Akita` per token only once $T gt.tilde 16$.

== What a verdict means, and what is not built

A stapled bundle (`DRGSTPL1/bonsai-4r-vrf/v2`) can come back with one of two verdicts, and the type system keeps them apart. `AuditableSpotCheckProjections` means that each projection's $y = W x$ was checked, but the first input, every activation between projections, and `logit_scale` were prover-chosen. In that case the sampled token is not bound to the prompt. Only `StapledReplayVerifier` in `bonsai_engine.rs` returns `VerifiedReplay`. It runs the model's portable forward pass itself (embedding, norms, attention, recurrent state, residual adds, re-quantization), requires each proved input to equal the activation it derived, and carries KV and recurrent state across steps. It needs the model's non-projection tensors and is therefore not a thin client. Proving the nonlinear glue for a weightless verifier is the open half of whole-pass integrity. `Optic + Shout` lookups are the intended tool, and they are not yet threaded through a full model.

Several items sometimes described alongside this stack have no implementation in the tree. There is no whole-model proving benchmark on `Qwen3.5-0.8B`. The `Qwen3.5-0.8B` measurements that do exist cover a layer-0 SwiGLU MLP under three-custodian threshold encryption and belong to Chapter 14. There is likewise no `MXFP4` cubic sumcheck, no top-$K$ mixture-of-experts router proof, and no looped-MoE weight folding. The looped-core study in `hfhss/notes/clen-looped-core.md` costs such architectures on the FHE datapath and observes that looping reduces resident weights without reducing work per token. The checkpoint itself has a ceiling. A full Bonsai-2B release is about $2^(31)$ cells and exceeds the largest shipped WHIR plan of $2^(30)$, so a release needs at least two tables or per-layer checkpoints. Activation commitments are also not yet chained from layer $l$ to layer $l + 1$.

#spec-card(
  "Tensor ZODA commitment and fused evaluation",
  tag: "TensorZodaPlan / commit_zoda / open_zoda_mle",
  purpose: [Commit a $2^(k_r) times 2^(k_c)$ matrix over $"GF"(2^(64))$ so that one sampling procedure both detects withholding and yields an authenticated multilinear evaluation over $"GF"(2^(320))$.],
  inputs: [Row and column variable counts (1 to 20 each), inverse rates (1 to 4), target `Das80` / `Das128` / `Qrom128`, radius mode, optional grinding bits (at most 32); evaluation point $(bold(r)_"row", bold(r)_"col")$.],
  outputs: [`ZodaCommitment` `(rt_x, rt_y, rt_z)` of `144 B`; sampled rows and columns with Merkle paths; partials $y_r$, $w_(r')$; the value $tilde(X)(bold(r)_"row", bold(r)_"col")$.],
  law: [Sample counts are the smallest that clear the target after a union bound over row, column and field error terms; the bilinear identity equals the MLE (`zoda_tensor_check_equals_mle_eval`).],
  refusals: [`MerkleX/Y/Z`, `IntersectionMismatch`, `ColumnCodeConsistency`, `RowCodeConsistency`, `BilinearConsistency`, `DuplicateIndex`, `IndexOutOfRange`, `Pow`.],
  proof: [dsig-v2/lean/Dsig/Crypto/TensorZoda.lean (unique decodability, DAS and QROM bounds at rates 1/4 and 1/8, accidental-computer identity, split-prefix folding)],
)

#spec-card(
  "Registrar-attested RAA sketch",
  tag: "RaaSketchAttestation / DRGRAA02",
  purpose: [Bind a single-server PIR database of RAA-coded probe images to the weights committed on chain, so a weightless client can assemble a secret verification sketch.],
  inputs: [`ModelRecord` (`registrar`, `w_mat_root`), registrar `OperatorNodeIdentity` (`mldsa44_pk_hash`, rotation window, `verified`), client slot, packed layer digest, `raa_sketch_root`, `ML-DSA-44` public key (`1312 B`) and signature (`2420 B`).],
  outputs: [An accepted root against which every PIR record's Merkle path is checked; a `SketchBank` MACed under the client's key.],
  law: [Operator equals registrar; pin matches at the slot; the W root is proven against `w_mat_root` directly or by manifest path; the signed message binds program, model, registrar, matrix, dimensions and both roots.],
  refusals: [Wrong program, model, layer, RAA root or W root; flipped signature byte; unpinned or swapped key; another registrar's signature or identity; `verified = 0`; a rotated-out key after its window.],
  proof: [hfhss/lean/Hfhss/StreamReinsPire.lean (direct relation soundness, secret-independent verdict, reaction-oracle reduction) · StreamReinsPireGame.lean (adaptive multi-query IND-CPA by two hops)],
)

#spec-card(
  "Batched prefill over a joint WHIR checkpoint",
  tag: "WhirModelCheckpoint / prove_batched_prefill_four_russians_whir",
  purpose: [Prove a block of projections $Y_p = X_p W_(i_p)^top$ with one inner-dimension sumcheck each and one weight opening for the whole block.],
  inputs: [Checkpoint (layout plus 50-byte root); projections `PrefillProjection { matrix_idx, t_tok, x, y }` with $T_p <= 2^(16)$; `WeightAuth` (`WhirCheckpoint` or `OpenWeight`); `ActivationBinding` (`Opened` or `WhirCommitted`).],
  outputs: [`BatchedPrefillProof` whose transcript the VRF sampler absorbs; verifier verdict in the selected mode.],
  law: [Every weight claim maps to one table point by `TableLayout`; a proof made for one mode is refused by the other mode's verifier; prover and verifier transcript digests agree.],
  refusals: [`RoundSumMismatch`, `InitialClaimMismatch`, `FinalEvaluationMismatch`, `WeightCommitmentMismatch`, `WeightOpeningMismatch`, activation-commitment mismatch; table larger than $2^(30)$ cells.],
  proof: [Tested, not mechanized: hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir/tests.rs (four modes, slot-13 forgery, forged scale under honest root, VRF boundary tampering)],
)
