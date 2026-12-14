#import "_style.typ": *
#import "_diagrams.typ": *

= Interchain Value Crawl and Network Privacy: Unbounded-Hop PQ-PTLCs and Onion SURBs

Moving private value across heterogeneous blockchains (Solana, Ethereum, Layerless Spine, and external rails) exposes two distinct metadata leaks. On-chain, classical hash-locked relays (HTLCs) publish the identical preimage hash across every intermediate chain, trivially linking sender and receiver. On the network layer, submitting even a zero-knowledge proof directly from a user's IP address exposes sender identity to relayers and network observers. DreggOS closes both leaks simultaneously through *constant-norm unbounded-hop `Ring71` PQ-PTLCs* and *3-hop post-quantum onion routing with `180 B` `AffineSurbEnvelope` blind replies*.

== Why Hashlocks Link and Naive Lattice Adaptors Break

Point Time-Locked Contracts (PTLCs) replace static hashlocks with per-hop randomized cryptographic locks so no observer watching multiple chains can correlate hop $k$ with hop $k + 1$. On elliptic curves, additive Schnorr blinding achieves this trivially, but elliptic curves collapse under quantum computers. Naive lattice PTLCs avoid fragile assumptions such as Evasive-LWE by working strictly over plain normal-form Module-SIS / Module-LWE in `Ring71`, yet break along three sharp mechanized counterexamples:

1. *Additive hop noise ($y_k = y_(k+1) + r_k$):* Adding a fresh short secret per hop causes witness norms to grow linearly in hop count $H$, breaching every finite verification bound $B_"max"$ at $H = floor(B_"max" slash B) + 1$ (`tooth_additive_ptlc_norm_blowup`).
2. *Two-valued sign flip ($y_k in {-2^(17), +2^(17)}^m$):* Flipping signs over a single fixed magnitude collapses directly into `{0, 1}` binary-LWE upon multiplying $Y + 2^(17) A bold(1)$ by $(2^(18))^(-1) mod p_(61)$ (`tooth_binary_sign_flip_scalar_inversion_collapse`).
3. *Fixed-magnitude sign flip:* Preserving per-coordinate magnitudes across hops lets any passive chain observer link transactions post-settlement because $|y_k[i]| = |y_(k+1)[i]|$ holds with probability `1` instead of $1 slash B$ (`tooth_sign_only_flip_leaks_magnitude_correlation`).

== Constant-Norm Unbounded-Hop `Ring71` PQ-PTLCs and `RLWE-IPFE`

DreggOS resolves all three hazards simultaneously in `PqPtlcUnboundedHops.lean` and `pq_ptlc.rs`. Across any route of unbounded length $H in NN$, each hop $k <= H$ carries:
- a re-randomized 256-bit sign key $s_k = s_(k+1) xor delta_k$ (telescoping secret correlation linearly along the route),
- *fresh* per-hop magnitudes $m_k(rho_k) in [1, 2^(17)]^(256)$ derived from the hop's onion seed $rho_k$, and
- *fresh* tail noise $u_k(rho_k) in [-2^(17), 2^(17)]^(70 m - 256)$ also derived from $rho_k$.

Because every hop redraws both magnitudes and tail coordinates independently inside $[-2^(17), +2^(17)]$, the witness infinity norm satisfies $norm(y_k)_infinity <= 2^(17)$ for *every* hop count $H in NN$ (`ptlc_unbounded_hop_norm_const`, BKZ $beta = 548..770$ at `Standard128`), and publishing $(y_k, y_(k+1))$ on-chain post-settlement achieves exact `0` total-variation distance from two unrelated transactions (`ptlc_post_settlement_prhl_zero_loss_256`).

Crucially, because intersection router $B_k$ knows $(delta_k, rho_k)$, $y_k$ is an exact *affine* function of the 256 sign bits $s_(k+1)$, and every coordinate decomposes linearly without any quadratic sign-magnitude gates (`ptlc_signed_bit_decomp_exact`):
$ y_(k+1)[i] = (2^(17) + 1) s_i + sum_(j=0)^(16) 2^j e_(i,j) - 2^(17). $
Before forwarding lock $k + 1$, router $B_k$ checks a compact `Phi71LnpLiteZk` affine hop-link proof (`|C_71^+| > 2^(136.7)` palindromic challenges, 3 trace-dual checks $< 2^(-182)$). During backward settlement (@fig-ptlc-multihop), observing $y_(k+1)$ on the downstream chain deterministically extracts $y_k$ with zero aborts—or else outputs an explicit short Module-SIS kernel vector (`ptlc_atomic_extract_or_msis`).

Complementarily, `Ring71` 0-round `RLWE-IPFE` (`shipped_ipfe_profiles_noise_valid`, `rlwe_ipfe_orthogonal_kernel_prhl_zero_loss`) and tightened-box PQ adaptor signatures (`tooth_untightened_adaptor_box_leaks_witness_sign`) support non-interactive functional release, while `detect_and_clear_conservation_cycles` nets arbitrary $K$-network liquidity cycles using exact integer rate-product feasibility with zero wrapped IOU minting.

#figure(
  sequence-ladder(
    (
      ("Sender Lair", "Chain A (Origin)", rgb("#eef4fa")),
      ("Router 1", "Chain A <-> B", rgb("#fdf8f2")),
      ("Router 2", "Chain B <-> C", rgb("#f6f2fa")),
      ("Receiver Lair", "Chain C (Target)", rgb("#f3f7ee")),
    ),
    (
      ("msg", 0, 1, "1. Lock y_1 on Chain A (T_1 = exp + 2g)", "norm(y_1) <= 2^17; Phi71LnpLiteZk hop-link"),
      ("msg", 1, 2, "2. Lock y_2 on Chain B (T_2 = exp + g)", "Fresh m_2(rho_2), u_2(rho_2); s_1 = s_2 ^ d_1"),
      ("msg", 2, 3, "3. Lock y_3 on Chain C (T_3 = exp)", "norm(y_3) <= 2^17 (0 norm growth across hops!)"),
      ("note", 3, "Receiver claims Chain C:\nreveals y_3 (now <= T_3)"),
      ("msg", 3, 2, "4. Extract s_3 -> compute y_2 on Chain B", "Affine 18b extraction (0 aborts or MSIS)"),
      ("msg", 2, 1, "5. Extract s_2 -> compute y_1 on Chain A", "0 TV distance between (y_1, y_2, y_3) transcripts"),
    ),
    col-spacing: 3.9,
    row-step: 0.94,
  ),
  caption: [Multi-hop interchain `Ring71` PQ-PTLC forward-locking and reverse-secret-extraction sweep across three chains. Fresh per-hop magnitudes and tail noise keep $norm(y_k)_infinity <= 2^(17)$ constant for unbounded hop counts while making on-chain settlement transcripts unlinkable.],
) <fig-ptlc-multihop>

== Transactional Persistence and Timeout Refund Preemption

Crash safety across asynchronous multi-chain hops requires both local persistence and strict global timeout separation:

1. *3-Phase transactional router state (`pq_ptlc.rs`):* Every router persists each hop transition through three durable phases (`Prepare -> LockCommitted -> Settled / Refunded`) so a process crash or network partition mid-forward never loses extraction secrets `(delta_k, rho_k)` or double-commits a lock.
2. *Global multi-chain conservation:* Across $C$ host chains plus the Layerless Spine (`InterchainConservation.lean`), `multichain_value_conserved` proves exact global supply invariance:
   $ "totalChainReserves" + "spineTreasury" + "totalWithdrawn" = "totalDeposited". $
3. *Two-phase interchain timeout refund preemption:* Target fills are admitted strictly while `now <= expiry` (requiring zero inspection of the origin chain), whereas origin refunds unlock strictly at `now >= expiry + gracePeriod`. This temporal gap makes simultaneous target fill and origin refund provably impossible across every reachable trace (`tooth_cannot_both_fill_target_and_refund_origin`).

#spec-card(
  "Unbounded-Hop Ring71 PQ-PTLC & Interchain Conservation",
  tag: "pq_ptlc / Ring71 (B_y = 2^17) / RLWE-IPFE",
  purpose: [Route unlinkable atomic post-quantum payments across arbitrarily many chains with $O(1)$ per-hop norm, crash-safe persistence, and strict refund-preemption conservation.],
  inputs: [Per-hop onion seed `rho_k`, sign shift `delta_k`, `Phi71LnpLiteZk` affine 18-bit hop-link proof, staggered expiry deadlines `(expiry, gracePeriod)`.],
  outputs: [Constant-norm witnesses $norm(y_k)_infinity <= 2^(17)$, deterministic reverse extraction `y_k`, and exact cross-chain reserve conservation.],
  law: [(1) `ptlc_unbounded_hop_norm_const`; (2) `ptlc_post_settlement_prhl_zero_loss_256` (`0` TV distance); (3) `ptlc_atomic_extract_or_msis`; (4) `multichain_value_conserved`.],
  refusals: [Additive/binary/fixed-magnitude witness formats, failed `Phi71LnpLiteZk` hop-link check, untightened adaptor boxes, target fill past `expiry`, or origin refund before `expiry + gracePeriod`.],
  proof: [Dsig/Crypto/{PqPtlcUnboundedHops,RlweIpfeAndPqAdaptor}.lean · Dreggference/InterchainConservation.lean],
)

#tooth-box(
  "Four Interchain PTLC Failure Modes Refuted",
  [1. `tooth_additive_ptlc_norm_blowup`: additive hop noise breaches every finite bound $B_"max"$ after $floor(B_"max"/B) + 1$ hops.\
  2. `tooth_binary_sign_flip_scalar_inversion_collapse`: two-valued sign flips reduce algebraically to `{0, 1}` binary-LWE.\
  3. `tooth_sign_only_flip_leaks_magnitude_correlation`: unchanged magnitudes link adjacent hops with probability `1` post-settlement.\
  4. `tooth_cannot_both_fill_target_and_refund_origin`: proves mutual exclusion between target fills (`now <= expiry`) and origin refunds (`now >= expiry + gracePeriod`).],
  src: "Dsig/Crypto/PqPtlcUnboundedHops.lean · Dreggference/InterchainConservation.lean",
)

== Post-Quantum Onion Routing and `180 B` Blind SURBs (`dregg-onion`)

To sever client IP addresses from submitted nullifiers, swaps, and claims, DreggOS routes user traffic through `dregg-onion` (`DRGHOR03`), a 3-hop (`R_1 -> R_2 -> R_3`) post-quantum HORNET onion data plane:

- *1-RTT hybrid forward-secret setup:* Clients establish forward-secret hop keys in 1 RTT using hybrid `ML-KEM-768 + Decaf448` (`1,144 B`/hop capsule) with epoch-rotated relay keys. Stateless mode requires `0 B` per-flow relay RAM; stateful mode uses compact `132 B` `CompactForwardPacket` headers (`tick_id[8] || cohort_id[4] || iv[12] || ahdr[108]`).
- *Active-tagging immunity:* Relays verify a `16 B` symmetric pre-screen cookie MAC before performing any `ML-KEM-768` decapsulation and authenticate every hop with `POLYVAL` tags, defeating DoS amplification and active-tagging attacks.
- *Blind relayer ingress (`/v1/onion/submit`):* Inside the end-to-end encrypted worker payload (magic `"DRGON1\x01\0"`, protected by a `64`-tick sliding replay window), clients dispatch one of four `OnionBlindRouteKind` intents—`JoinSplit` (`1`), `CoReceiptSwap` (`2`), `PqTlsnFiatCoReceipt` (`3`), or `WibeClaim` (`4`)—alongside a single-use anonymous reply ticket, exposing zero client IP or return address to the exit relayer.

=== The `180 B` 1-MAC `AffineSurbEnvelope`

Traditional Single-Use Reply Blocks (SURBs) carrying full per-hop asymmetric headers occupy `3,892 B`, bloating directory records and relayer ingress frames. `dregg-onion` replaces raw reply blocks with a triangular affine-compiled `POLYVAL` return ticket (`AffineSurbEnvelope`), cutting wire size by `21.6x` to exactly *`180 B`* in 1-MAC mode (or `276 B` in 2-MAC mode for full `>= 128`-bit multi-attempt integrity, @fig-affine-surb-180b).

Each `AffineSurbEnvelope` is single-use: sealing a uniform `2,048 B` reply cell (`len_u32_le || reply_bytes || zero_pad`) consumes the envelope under a 128-bit synthetic-IV (SIV) AEAD keyed by `reply_key` (so crash-replays can never trigger a two-time pad), evaluates the triangular affine `(h_i, v_i)` `POLYVAL` tags for hops `R_3 -> R_2 -> R_1`, and rejects any degenerate all-zero `h_key` at decode time.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let h = 1.15
    // Visually balanced spans for 180 B total (with widened tail slot for readable 4 B cohort_id)
    let segs = (
      (0.0, 4.0, "0", [`initial_labels[0..3]`], [`3 × 16 B` hop labels (`48 B`)], rgb("#eaf0f6")),
      (4.0, 10.9, "48", [`eval_keys[0..3]` (`h_i || v_i`)], [`3 × 32 B` affine `POLYVAL` (`96 B`)], rgb("#fdf8f2")),
      (10.9, 13.85, "144", [`reply_key`], [`SIV-AEAD` (`32 B`)], rgb("#f3f7ee")),
      (13.85, 15.8, "176", [`cohort`], [`u32` (`4 B`)], rgb("#f1f5f9")),
    )
    for s in segs {
      let x0 = s.at(0)
      let x1 = s.at(1)
      let tick = s.at(2)
      let lbl = s.at(3)
      let sub = s.at(4)
      let col = s.at(5)
      let w = x1 - x0
      rect((x0, 0), (x1, h), fill: col, stroke: 0.6pt + luma(60))
      line((x0, h), (x0, h + 0.1), stroke: 0.45pt + luma(90))
      content((x0, h + 0.24), text(font: "DejaVu Sans Mono", size: 7.2pt, fill: luma(70))[#tick])
      content((x0 + w / 2, h * 0.64), box(width: (w - 0.12) * 1cm, align(center, text(size: 7.6pt, weight: "bold")[#lbl])))
      content((x0 + w / 2, h * 0.25), box(width: (w - 0.10) * 1cm, align(center, text(size: 6.8pt, fill: luma(65))[#sub])))
    }
    line((15.8, h), (15.8, h + 0.1), stroke: 0.45pt + luma(90))
    content((15.8, h + 0.24), text(font: "DejaVu Sans Mono", size: 7.2pt, fill: luma(70))[180])
  }),
  caption: [Exact byte layout of the `180 B` 1-MAC `AffineSurbEnvelope` (`hornet.rs`; `cohort_id` tail widened slightly for legibility). Three `16 B` initial hop labels (`0..48`), three `32 B` triangular `(h_i, v_i)` `POLYVAL` evaluation keys (`48..144`), a `32 B` end-to-end SIV-AEAD `reply_key` (`144..176`), and a `4 B` little-endian `cohort_id` (`176..180`) shrink anonymous return tickets by `21.6x` relative to `3,892 B` raw SURBs.],
) <fig-affine-surb-180b>

#spec-card(
  "Post-Quantum Onion Ingress & 180 B AffineSurbEnvelope",
  tag: "DRGHOR03 / DRGON1\\x01\\0 / AffineSurbEnvelope (180 B | 276 B)",
  purpose: [Hide client IP addresses during gasless `JoinSplit`, `CoReceipt`, `pqtlsn` fiat settlement, and `DRGWIBE1` claims, and deliver anonymous fixed-width replies through compact single-use tickets.],
  inputs: [3-hop `CompactForwardPacket` (`132 B` hdr), hybrid `ML-KEM-768 + Decaf448` sealed worker frame, `OnionBlindRouteKind ∈ {1..4}`, and `180 B` (1-MAC) or `276 B` (2-MAC) `AffineSurbEnvelope`.],
  outputs: [Unlinked exit relayer dispatch and `2,048 B` uniform SIV-AEAD backward reply routed across `R_3 -> R_2 -> R_1`.],
  law: [(1) `0` IP-to-nullifier correlation at exit relayer; (2) single-use consumption + 128-bit SIV-AEAD prevents crash-replay two-time pads; (3) `64`-tick sliding replay window + `16 B` pre-screen cookie MAC prevents active tagging.],
  refusals: [All-zero `POLYVAL` `h_key` (`ActiveTaggingRejected`), mismatched `cohort_id`, truncated wire width, `reply_payload_len > 2,048 B`, invalid cookie MAC, or replayed worker packet digest.],
  proof: [onion/crates/dregg-onion/src/hornet.rs · dreggference-sdk/src/dreggfi_router.rs · dreggfi_onion_and_pqtlsn_fiat_e2e.rs],
)
