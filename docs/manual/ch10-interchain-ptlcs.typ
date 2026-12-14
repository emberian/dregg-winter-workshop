#import "_style.typ": *
#import "_diagrams.typ": *

= Interchain transfers and unbounded-hop lattice PTLCs <ch-interchain>

Alice holds a stable asset in a shielded `DRGPOOL5` note on Solana. Dave wants to be paid in a different asset inside a bilateral peer cohort that never touches Solana at all. Between them sit three exchange pools, each run by a router `Vat` that holds liquidity on two networks: one bridging Solana and the Layerless Spine, one bridging the Spine and a Cancun EVM vault, and one bridging the EVM vault and Dave's peer cohort. No single chain sees both ends of the payment, and no chain can read another chain's state.

We want three properties from such a transfer. *Atomicity*: either every hop settles or every hop refunds, so no router is left holding an inbound lock it cannot claim. *Conservation*: no network mints a wrapped IOU, and the sum of reserves across all chains plus the Spine treasury plus withdrawals always equals cumulative deposits. *Unlinkability*: an observer who reads all four ledgers after settlement cannot tell that the four hops belong to one payment. And because shielded notes are meant to last decades, all three must survive an adversary with a quantum computer.

This chapter builds the DreggOS answer one broken design at a time: optimistic bridges, hashlocks, elliptic-curve adaptor signatures, and three naive lattice constructions. What survives is a `Ring71` adaptor-signature PTLC whose per-hop secret telescopes through XOR while its norm stays fixed at $2^(17)$ for every path length, plus a two-phase refund protocol for chains whose clocks and states cannot see each other. The lattice background lives in #link(<app-lattices-pq>)[Appendix C], and the adaptor primitive is introduced in #link(<appC-adaptors-ptlc>)[Appendix C.5].

== Why bridges and hashlocks fall short

=== Optimistic bridges trust a watcher

The simplest cross-chain transfer locks funds on chain A and asks a relayer to post a message on chain B saying "Alice locked 100; mint 100 for Dave". An *optimistic* bridge accepts that message unless some watcher submits a fraud proof within a challenge window. The design has two weak points. First, safety rests on at least one honest, online, uncensored watcher during every window. Second, the acceptance logic itself is unverified code, and a single wrong default can make every message look proven.

That second failure is not hypothetical. In August 2022 the Nomad bridge (a descendant of the Optics design) shipped an upgrade that initialized the trusted root to `0x00..00`. Since an unproven message also maps to root zero, every message became "confirmed", and roughly 190 million dollars left the bridge as hundreds of copycats replayed the first exploit transaction with their own addresses.

DreggOS settles Spine tips only with an upfront validity proof and pessimistic per-domain books. The Lean state machine `stepInterchain` refuses `settleSpineTipVerified` whenever the tip root is zero, the statements root is zero, or the validity proof is absent, and it caps every external domain's outflow at that domain's own verified inflow. When a tip passes, it finalizes at the same timestamp with no challenge window at all (`upfront_verified_settlement_zero_window_and_domain_isolated`), leaving every other domain's balance untouched.

#example-box("Blast-radius containment with a shared treasury")[
  Domain 2 deposits `1000` units and domain 1 deposits `100` units into the shared Spine treasury, so `spineTreasury = 1100`. Domain 1's prover is then compromised and submits a perfectly valid-looking tip paying out `101`. A single global treasury check would accept, since $101 <= 1100$. The pessimistic book compares against `domainNetDeposited 1 = 100` instead, and the step returns `none`. The compromise of domain 1 can cost at most domain 1's own `100` units. The Lean development pins this exact trace as a closed theorem in `InterchainConservation.lean`.
]

=== Hashlocks link every hop

A *hash time-locked contract* (HTLC) removes the trusted relayer. Dave picks a secret $r$ and publishes $h = H(r)$. Alice locks funds on Solana payable to whoever reveals a preimage of $h$ before time $T_0$; each router locks funds on the next chain under the same $h$ with a shorter timeout $T_k < T_(k-1)$. When Dave claims on the last chain he reveals $r$, and each router replays $r$ one hop upstream.

Atomicity and conservation work. Privacy does not. The value $h$ appears verbatim in four contracts on four ledgers, and after settlement so does $r$. An analyst who indexes every hashlock on every chain joins the four hops with a single equality query, recovering sender, receiver, path, amounts and timing (@fig-ch10-three-designs, left panel).

=== Elliptic-curve adaptors fall to Shor

*Point* time-locked contracts fix the linkage on elliptic curves. Each hop is locked to a curve point $T_k = t_k G$ instead of a hash, through an *adaptor signature*: a pre-signature $tilde(sigma)_k$ that becomes a valid Schnorr signature only once the secret $t_k$ is added, and from which anyone holding both $tilde(sigma)_k$ and the final signature can subtract to recover $t_k$. The sender gives router $k$ a private offset $delta_k$ and sets $t_k = t_(k+1) + delta_k$, so $T_k = T_(k+1) + delta_k G$. Every hop now shows a different, uniformly distributed point, and the hops no longer share a public value.

The construction is elegant and it is dead against a quantum adversary. Shor's algorithm computes $t_k$ from $T_k$ in polynomial time; with all $T_k$ public on chain, the attacker recovers every secret, steals every lock in flight, and computes every offset $delta_k = t_k - t_(k+1)$, which re-links the path.

=== Naive lattice translations

The obvious post-quantum repair replaces $t G$ with a Module-SIS syndrome $Y = A y mod q$ for a short vector $y$ (#link(<appC-mlwe-msis>)[Appendix C.2]) and keeps the additive telescoping. Each version that we tried first breaks in a different place, and the Lean file `PqPtlcUnboundedHops.lean` carries a mechanized refuter for each.

*Additive noise grows with the path.* Setting $y_k = y_(k+1) + r_k$ with short $r_k$, $norm(r_k)_infinity <= B$, makes the first hop's witness a sum of $H$ short vectors. Its worst-case norm is $H B$, and lattice security and adaptor completeness both need a fixed ceiling $B_"max"$. For every ceiling and every $B >= 1$, the route of $H = floor(B_"max" slash B) + 1$ hops exceeds it. With $B = 2^(17)$ and a generous $B_"max" = 2^(20)$, the ninth hop already breaks. Any additive design therefore ships with a hard hop cap, and every hop spent near the cap weakens the lattice instance.

*Two-valued signs collapse to binary LWE.* To keep norms flat, one can encode each secret bit as $y[j] in {-2^(17), +2^(17)}$ and flip signs per hop. The norm is now constant, but the scheme is algebraically fragile: adding $2^(17) A bold(1)$ to $Y$ and multiplying by the public scalar $(2^(18))^(-1) mod p_(61) = "2,287,819,883,330,666,497"$ transforms the instance identically into $A b mod p_(61)$ with $b in {0, 1}^m$. Binary LWE at these dimensions is weak: the shipped test estimates primal-uSVP blocksize near `231` at module rank `23`, far below the `Standard128` floor.

*Sign flips alone leak magnitudes.* Drawing wide witnesses in $[-B, B]$ and flipping only signs per hop avoids the collapse, but magnitudes carry over: $|y_k [i]| = |y_(k+1) [i]|$ in every coordinate. After settlement both witnesses are public, and the distinguisher "do the absolute values match?" accepts with probability `1` on linked hops versus $1 slash B$ on independent ones.

A fourth family avoided all three problems by assuming *Evasive LWE*, a non-falsifiable assumption about auxiliary trapdoor samples. Between 2024 and 2026 several Evasive-LWE constructions were broken by concrete correlations between the auxiliary samples and the public matrices (#link(<appC-adaptors-ptlc>)[Appendix C.5]). DreggOS uses no assumption beyond plain Module-LWE and Module-SIS over `Ring71`.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let red = rgb("#8a2424")
    let blue = rgb("#1f4e78")
    let green = rgb("#2f6b3c")
    let chains = ("Solana", "Spine", "EVM", "Peer")

    // Panel A: HTLC
    content((2.35, 5.55), text(size: 8pt, weight: "bold")[HTLC: one hash everywhere])
    for (i, c) in chains.enumerate() {
      let y = 4.55 - i * 1.12
      rect((0.1, y - 0.38), (4.6, y + 0.38), radius: 0.08, fill: rgb("#fcf6f6"), stroke: 0.6pt + luma(90))
      content((0.85, y), text(size: 7.2pt, weight: "bold")[#c])
      content((3.05, y), text(font: "DejaVu Sans Mono", size: 6.9pt, fill: red)[h = 0x7c3e..a1])
    }
    line((4.75, 4.55), (4.75, 1.19), stroke: (paint: red, thickness: 0.9pt, dash: "dashed"))
    content((2.35, 0.45), box(width: 4.5cm, align(center, text(size: 6.9pt, fill: red)[equal $h$ (and later $r$) joins all four hops])))

    // Panel B: additive lattice PTLC
    let bx = 5.45
    content((bx + 2.3, 5.55), text(size: 8pt, weight: "bold")[Additive: $y_k = y_(k+1) + r_k$])
    line((bx, 0.95), (bx + 4.7, 0.95), stroke: 0.6pt + luma(60))
    line((bx, 0.95), (bx, 5.1), stroke: 0.6pt + luma(60))
    for h in range(1, 10) {
      let x0 = bx + 0.18 + (h - 1) * 0.5
      let top = 0.95 + h * 0.43
      let col = if h > 8 { rgb("#e8b4b4") } else { rgb("#f3dede") }
      rect((x0, 0.95), (x0 + 0.36, top), fill: col, stroke: 0.5pt + red)
      content((x0 + 0.18, 0.72), text(size: 6.4pt)[#h])
    }
    line((bx, 0.95 + 8 * 0.43), (bx + 4.7, 0.95 + 8 * 0.43), stroke: (paint: red, thickness: 0.8pt, dash: "dashed"))
    content((bx + 1.25, 0.95 + 8 * 0.43 + 0.22), text(size: 6.6pt, fill: red)[$B_"max" = 2^(20)$])
    content((bx + 2.35, 0.3), text(size: 6.8pt)[hop count $H$; bar $= H dot 2^(17)$])

    // Panel C: Ring71 telescoping
    let cx = 10.9
    content((cx + 2.4, 5.55), text(size: 8pt, weight: "bold")[`Ring71`: $s_k = s_(k+1) xor delta_k$])
    line((cx, 0.95), (cx + 4.8, 0.95), stroke: 0.6pt + luma(60))
    line((cx, 0.95), (cx, 5.1), stroke: 0.6pt + luma(60))
    for h in range(1, 10) {
      let x0 = cx + 0.18 + (h - 1) * 0.5
      rect((x0, 0.95), (x0 + 0.36, 0.95 + 0.43), fill: rgb("#e3f0e6"), stroke: 0.5pt + green)
      content((x0 + 0.18, 0.72), text(size: 6.4pt)[#if h == 9 [$H$] else [#h]])
    }
    line((cx, 0.95 + 0.43), (cx + 4.8, 0.95 + 0.43), stroke: (paint: green, thickness: 0.8pt, dash: "dashed"))
    content((cx + 2.4, 2.05), text(size: 6.8pt, fill: green)[$norm(y_k)_infinity <= 2^(17)$ for every $H$])
    content((cx + 2.4, 3.15), box(width: 4.5cm, align(center, text(size: 6.7pt)[fresh magnitudes $m_k (rho_k)$ and tail $u_k (rho_k)$ at every hop])))
    content((cx + 2.4, 0.3), text(size: 6.8pt)[norm independent of path length])
  }),
  kind: image,
  supplement: [Figure],
  caption: [Three designs for multi-hop locks. Left: an HTLC repeats one hash value on every chain, so a single equality query links the route. Middle: additive lattice telescoping accumulates one short vector per hop and crosses any fixed norm ceiling (here the ninth hop crosses $2^(20)$ at step size $2^(17)$). Right: DreggOS telescopes only the 256-bit sign key and redraws every magnitude per hop, so the witness norm is the same at hop 1 and hop $H$.],
) <fig-ch10-three-designs>

== The lattice adaptor signature underneath

Every PTLC hop rests on a two-party adaptor signature over $R_q = ZZ_(p_(61)) [X] slash Phi_(71)(X)$, the degree-70 prime-cyclotomic ring with $q = p_(61) = 2^(61) - 2^(54) + 1$ (#link(<appC-cyclotomics>)[Appendix C.1]). The public matrix is $A_"full" = [A_"left" | I_k] in R_q^(k times m)$ with $m = 2k + 4$. At `Standard128` the module rank is $k = 23$, so a witness is $m = 50$ ring elements, or $70 dot 50 = 3500$ integer coordinates; at `Everyday80` it is $k = 17$ and `2660` coordinates. The hard relation is $Y = A_"full" y$ with $norm(y)_infinity <= B_y = 2^(17)$.

The signer's key is a short $s$ with $norm(s)_infinity <= eta_"sk" = 2^(17)$ and $"pk" = A_"full" s$. To pre-sign message $mu$ against statement $Y$, the signer samples a mask $r in [-gamma_1, gamma_1]^(3500)$ with $gamma_1 = 2^(36)$, forms the shifted commitment $w = A_"full" r + Y$, derives the Fiat–Shamir challenge $c$ from $("pk", mu, w)$, and sets $tilde(z) = r + c s$. The pre-signature is kept only if $tilde(z)$ falls in a *tightened* box:
$ norm(tilde(z))_infinity <= gamma_"pre" = gamma_1 - beta - B_y, quad beta = 2 norm(c)_1 eta_"sk". $
Anyone can pre-verify by recomputing $A_"full" tilde(z) - c dot "pk" + Y$ and checking the challenge. The holder of $y$ *adapts* with $z = tilde(z) + y$, which always satisfies $norm(z)_infinity <= gamma_"sig" = gamma_1 - beta$ and therefore verifies as an ordinary signature with no reference to $Y$. Once $z$ is public, anyone holding $tilde(z)$ *extracts* $y = z - tilde(z)$.

#example-box("Standard128 adaptor radii")[
  A `Standard128` challenge has $norm(c)_1 = 30 + 2 dot 11 = 52$ (thirty $plus.minus 1$ and eleven $plus.minus 2$ coefficients). Then
  $ beta = 2 dot 52 dot 2^(17) = "13,631,488", quad gamma_"sig" = 2^(36) - beta = "68,705,845,248", $
  $ gamma_"pre" = gamma_"sig" - 2^(17) = "68,705,714,176". $
  Adding any witness coordinate in $[-"131,072", "131,072"]$ to a coordinate of $tilde(z)$ inside $plus.minus gamma_"pre"$ lands inside $plus.minus gamma_"sig"$, so adaptation never aborts. Extraction yields a difference of norm at most $gamma_"sig" + gamma_"pre"$, and Module-SIS at that radius makes it equal to the honest witness.
]

The tightened box is the subtle part. An earlier draft rejected onto $gamma_1 - beta$ without subtracting $B_y$. At the upper edge of that box, a positive witness coordinate pushes $z$ outside the verification bound and a non-positive one does not, so whether a seller's adaptation succeeds reveals the sign of $y$. The mechanized refuter in `RlweIpfeAndPqAdaptor.lean` exhibits a distinguisher with gap at least `1` for every box radius.

#invariant-box(
  "Adaptor completeness, extraction and witness uniqueness",
  [Four statements carry the primitive. `pq_adaptor_adapt_completeness`: a pre-signature passing `preverifyBool` and any witness with $A y equiv Y$ and $norm(y)_infinity <= B_y$, where $gamma_"pre" + B_y <= gamma_"sig"$, adapt with zero aborts. `pq_adaptor_extract_sound`: a verified adapted signature sharing the pre-signature's commitment yields $z - tilde(z)$ satisfying the relation. `pq_adaptor_sis_witness_uniqueness`: two distinct short solutions give a nonzero short Module-SIS kernel vector. `pq_adaptor_presig_witness_independent`: the accepted pre-signature distribution is identical for any two challenge-times-secret values (zero-loss pRHL coupling).],
  src: "Dsig/Crypto/RlweIpfeAndPqAdaptor.lean",
)

== Constant-norm telescoping across unbounded hops

The three failures above point at the same requirement: the per-hop secrets must be *linked* (so router $k$ can derive its secret from router $k+1$'s), yet the published witnesses must be *fresh* in every magnitude (so norms stay flat and no coordinate carries over). DreggOS separates the two. What telescopes is a 256-bit sign key; what is published is a vector whose magnitudes are redrawn at every hop.

For a path of $H$ hops, the sender samples Dave's final key $s_(H-1) in {0, 1}^(256)$ and, for each $k < H - 1$, a uniform XOR mask $delta_k$ and a fresh seed $rho_k$. Keys telescope backward,
$ s_k = s_(k+1) xor delta_k, $
and each hop's witness is an embedding $y_k = "Embed"(s_k; rho_k)$. The seed $rho_k$ expands through `TurboSHAKE256` into 256 magnitudes $m_k [i] in [1, 2^(17)]$ and $3500 - 256 = 3244$ tail coordinates $u_k [t] in [-2^(17), 2^(17)]$. Coordinate $i < 256$ of $y_k$ is $+m_k [i]$ if bit $i$ of $s_k$ is set and $-m_k [i]$ otherwise; every coordinate $t >= 256$ is $u_k [t]$. Router $B_k$ receives $(delta_k, rho_k)$ inside its onion layer, in a `PtlcOnionHopPayload` that redacts itself from debug output and zeroizes both fields on drop.

Each attack from the previous section now fails for a concrete reason. No noise accumulates, since $y_k$ is drawn afresh from a fixed box regardless of $k$: `ptlc_unbounded_hop_norm_const` proves $norm(y_k)_infinity <= 2^(17)$ for every $H in NN$ and every $k <= H$, that every sign coordinate is nonzero, and that the signs of $y_k [0..256]$ spell exactly $s_k$. Magnitudes range over $2^(17)$ values per coordinate, so there is no two-point structure to rescale into binary LWE; the shipped adaptor relation certifies BKZ blocksize between `548` and `770` at `Standard128`. And magnitudes are independent across hops, so the absolute-value distinguisher has nothing to compare.

#example-box("Byte-level telescoping on a four-hop route")[
  Follow the first key byte and the first witness coordinate. Bits are read least-significant first, so bit 0 of each byte governs coordinate 0.

  #manual-table(
    (46pt, 108pt, 46pt, 62pt, 1fr),
    [*Hop $k$*], [*Key byte $s_k [0]$*], [*Mask $delta_k [0]$*], [*Magnitude $m_k [0]$*], [*Coordinate $y_k [0]$*],
    [3 (Dave)], [`0xB4` = `1011 0100`], [none], [`90,211`], [bit 0 is `0`, so $-"90,211"$],
    [2], [`0xEE` = `1110 1110`], [`0x5A`], [`3,874`], [bit 0 is `0`, so $-"3,874"$],
    [1], [`0xE1` = `1110 0001`], [`0x0F`], [`17,406`], [bit 0 is `1`, so $+"17,406"$],
    [0 (Alice)], [`0xD2` = `1101 0010`], [`0x33`], [`121,005`], [bit 0 is `0`, so $-"121,005"$],
  )

  Check the chain: $"0xB4" xor "0x5A" = "0xEE"$, $"0xEE" xor "0x0F" = "0xE1"$, $"0xE1" xor "0x33" = "0xD2"$. The magnitudes `90,211`, `3,874`, `17,406`, `121,005` are unrelated draws from four different seeds, and all four lie below $2^(17) = "131,072"$. A reader of all four ledgers sees four 3500-coordinate vectors in the same box with no shared value and no shared magnitude.
]

Why is this *exactly* unlinkable after settlement, rather than merely hard to link? Fix the downstream key $s_(k+1)$. Because $delta_k$ is uniform and private, $s_k = s_(k+1) xor delta_k$ is uniform and independent of $s_(k+1)$: XOR with a fixed value is a bijection on 256-bit strings. Because $rho_k$ is fresh, the magnitudes and tail of $y_k$ are independent of those of $y_(k+1)$. The joint distribution of the published pair $(y_k, y_(k+1))$ is therefore *identical* to that of two unrelated payments. `ptlc_post_settlement_prhl_zero_loss_256` states this as a probabilistic relational Hoare triple with loss `0`, proved by exhibiting the bijection on the coin space; every distinguisher has advantage exactly zero.

=== Proving the hop link before forwarding

Router $B_k$ must not lock its own outbound funds until it is sure that the downstream secret will let it claim upstream. Concretely, it must check that the statement $Y_(k+1)$ it is about to lock against hides a short witness whose sign bits, XORed with $delta_k$ and embedded with $rho_k$, give a preimage of $Y_k$.

Because $B_k$ knows $(delta_k, rho_k)$, the magnitudes $m_k$ and the tail $u_k$ are public constants from its point of view, and $y_k$ becomes an *affine* function of the 256 unknown bits $s_(k+1)$: coordinate $i$ equals $2 tilde(m)_i s_(k+1,i) - tilde(m)_i$ where $tilde(m)_i = plus.minus m_k [i]$ depending on $delta_k [i]$ (`ptlc_affine_hop_link_eq`). The downstream witness itself also decomposes affinely into bits. A sign coordinate $y_(k+1)[i] in [-2^(17), -1] union [1, 2^(17)]$ is written with one sign bit and 17 offset bits,
$ y_(k+1)[i] = (2^(17) + 1) s_i + sum_(j=0)^(16) 2^j e_(i,j) - 2^(17), $
which is nonzero, bounded by $2^(17)$, and has sign $s_i$ for every choice of bits (`ptlc_signed_bit_decomp_exact`). A tail coordinate uses 19 bits, $sum_(j=0)^(17) 2^j b_(t,j) + b_(t,18) - 2^(17)$, which always lies in $[-2^(17), 2^(17)]$ (`ptlc_tail_bit_decomp_exact`). No quadratic sign-times-magnitude gate is needed anywhere.

At `Standard128` this gives $N = 256 dot 18 + 3244 dot 19 = "66,244"$ witness bits, packed into $ceil(66244 slash 70) = 947$ ring elements. The `PtlcHopLinkProof` proves knowledge of a bit vector $b in {0, 1}^N$ satisfying both linear relations, entirely over `Ring71` and with no hash evaluations inside the relation. It uses a Module-LWE-hiding Ajtai commitment; 256 masked ternary projection rows whose accept radius $T_"proj" = "995,904"$ keeps the Booleanity lift $N dot 2 T_"proj" dot (2 T_"proj" + 1)$ about 8.7 times below $p_(61)$; three trace-dual linear checks for soundness error $p_(61)^(-3) < 2^(-182)$; and a single palindromic challenge from a set of size $15^(35) - 1 > 2^(136.7)$. The transcript absorbs a hop context so a proof for one escrow cannot be replayed against another (@fig-ch10-hop-context).

#figure(
  bitfield-ruler(
    (
      (22, [Domain tag], [ASCII label], rgb("#eef4fa")),
      (32, [Escrow identifier], [session, hop and terms digest], rgb("#fdf8f2")),
      (11, [Scope, hop], [3 fields], rgb("#f3f7ee")),
      (8, [Expiry], [u64 LE], rgb("#fcf6f6")),
    ),
    unit-name: "B",
  ),
  kind: image,
  supplement: [Figure],
  caption: [The hop context absorbed by `TurboSHAKE256` (domain byte `0x1F`) into every hop-link transcript, shown for hop 2 of the worked route. The 22-byte tag is `DRG/PQ-PTLC/HOP-CTX/v1`; it is followed by the 32-byte `escrow_id`, a little-endian `u32` length and the network scope (here the 3 bytes `evm`), the `u32` `hop_idx`, and the `u64` `expiry_ts_sec`. The 32-byte digest of this preimage enters the Fiat–Shamir transcript under label `ptlc/hop-ctx`, binding each proof to one escrow, one network, one hop index and one deadline.],
) <fig-ch10-hop-context>

The payoff is an extraction theorem with no escape hatch. `ptlc_atomic_extract_or_msis` states that whenever the inbound and outbound pre-signatures verify, the downstream adapted signature verifies, and the hop link holds, then *either* extraction recovers exactly $y_(k+1)$ and $s_(k+1)$, so the rebuilt $y_k$ adapts the inbound pre-signature with zero aborts, *or* the difference between the extracted and the committed witness is a nonzero vector $v$ with $A v equiv 0$ and $norm(v)_infinity <= gamma_"sig" + gamma_"pre" + B_y$, which is a Module-SIS solution. The companion `ptlc_verified_hop_link_atomic_extract_or_msis` discharges all four algebraic premises directly from a verified production proof, so the theorem quantifies over what `verify_hop_link_with_context` actually checks.

== Forward locking and backward extraction across chains

With the primitive in hand, a route runs in two sweeps (@fig-ch10-ladder). The forward sweep locks one pre-signature per hop, outermost first, and each router verifies the hop-link proof before it pre-signs its own outbound lock. The backward sweep starts when Dave adapts the last pre-signature and publishes an ordinary signature on his network; each router reads the signature on its outbound chain, extracts, XORs, rebuilds, and adapts its inbound pre-signature one chain upstream.

#figure(
  sequence-ladder(
    (
      ("Alice", "Solana", rgb("#eef4fa")),
      ([Router $B_0$], "Solana / Spine", rgb("#fdf8f2")),
      ([Router $B_1$], "Spine / EVM", rgb("#f6f2fa")),
      ([Router $B_2$], "EVM / peer", rgb("#fdf8f2")),
      ("Dave", "peer cohort", rgb("#f3f7ee")),
    ),
    (
      ("msg", 0, 1, [lock $Y_0$ on Solana], [$T_0 = T + 4 Delta$]),
      ("msg", 1, 2, [lock $Y_1$ on Spine], [after hop-link check]),
      ("msg", 2, 3, [lock $Y_2$ on EVM], [after hop-link check]),
      ("msg", 3, 4, [lock $Y_3$ on peer], [$T_3 = T + Delta$]),
      ("note", 4, [adapt $z_3 = tilde(z)_3 + y_3$]),
      ("msg", 4, 3, [publish $z_3$], [claims $B_2$'s lock]),
      ("note", 3, [$s_2 = s_3 xor delta_2$; rebuild $y_2$]),
      ("msg", 3, 2, [publish $z_2$ on EVM], [claims $B_1$'s lock]),
      ("msg", 2, 1, [publish $z_1$ on Spine], [claims $B_0$'s lock]),
      ("msg", 1, 0, [publish $z_0$ on Solana], [claims Alice's lock]),
    ),
    col-spacing: 3.2,
    row-step: 0.9,
  ),
  kind: image,
  supplement: [Figure],
  caption: [Forward locking and backward extraction on the four-hop route. Each router verifies the hop-link proof before pre-signing its outbound lock; timeouts decrease by one $Delta$ per hop toward Dave. In the backward sweep each published signature reveals $y_(k+1)$ to router $B_k$, which rebuilds $y_k$ from $(delta_k, rho_k)$ and claims one chain upstream.],
) <fig-ch10-ladder>

=== Timelocks and griefing bonds

Timelocks must decrease toward the receiver, or a router could be forced to pay downstream after its upstream claim has expired. `PtlcEscrowTerms.check_monotonic_against_outbound` requires `inbound.timelock_expiry_slot >= outbound.timelock_expiry_slot + min_timelock_delta_slots`, and the router sets hop $k$'s expiry to $T + (H - k) Delta$. Slots on different networks tick at different rates, so a second check converts each expiry to UTC through a per-network `PtlcNetworkClockSpec` (genesis timestamp, conservative slot duration, clock-skew margin) and demands the inbound deadline exceed the outbound one by both skew margins plus a safety delta.

Timelocks alone leave a *free American option* on cross-asset hops: a sender can lock, watch the exchange rate for the whole timeout, and let the hop expire if the rate moves against them, tying up the router's liquidity at no cost. Every hop therefore carries symmetric bonds, each at least `min_grief_bond_bps` of the principal. On settlement both bonds return to their owners. On timeout the principal and fee go back upstream and the sender's griefing bond goes to the downstream liquidity provider. If a router accepts a verified hop link and inbound lock and then defaults, its liveness bond goes upstream. Each terminal payout checks with overflow-safe `u128` arithmetic that the two sides sum exactly to the collateral locked.

#example-box("A four-hop value crawl from Solana to a peer cohort")[
  Alice sells `1,000,000` base units of her source asset. `find_best_intersecting_pool_path` returns three pool steps, so the route has $3 + 1 = 4$ PTLC hops. Take base expiry $T = "10,000"$ normalized slots, $Delta = 600$, and a bond floor of `50` basis points, so each bond is $ceil("principal" dot 50 slash 10000)$.

  #manual-table(
    (28pt, 66pt, 70pt, 60pt, 44pt, 1fr),
    [*Hop*], [*Network*], [*Payer*], [*Principal*], [*Bonds*], [*Expiry slot*],
    [0], [`solana`], [Alice], [`1,000,000`], [`5,000`], [$"10,000" + 4 dot 600 = "12,400"$],
    [1], [`spine`], [$B_0$ (pool 0)], [`999,400`], [`4,997`], [$"11,800"$],
    [2], [`evm`], [$B_1$ (pool 1)], [`998,100`], [`4,991`], [$"11,200"$],
    [3], [`local-peer`], [$B_2$ (pool 2)], [`997,300`], [`4,987`], [$"10,600"$],
  )

  Each adjacent pair satisfies the monotonicity check with equality, for example $"12,400" >= "11,800" + 600$. Every witness has 3500 coordinates bounded by $2^(17)$, the same at hop 3 as at hop 0. When hop 0 settles, router $B_0$ receives Alice's `1,000,000` plus its own returned liveness bond `5,000`, and Alice recovers her griefing bond `5,000`. Had hop 3 timed out unclaimed, $B_2$ would recover `997,300` and Dave's side would collect $B_2$'s griefing bond `4,987` together with his own returned bond. Either way the two payout columns sum to $"997,300" + 2 dot "4,987" = "1,007,274"$, the collateral locked on that hop. Dave finally receives `997,300` units as power-of-two bucketed shielded notes in the peer cohort's pool.
]

=== Crash-safe three-phase settlement

A router that crashes after adapting hop 2 but before recording that it did would wake up with an inconsistent view: one escrow marked settled, the next still locked, and possibly no record of the extracted key. `execute_ptlc_path_backward` avoids partial states by never mutating escrow state until every hop has been computed and checked.

#pseudocode("Three-phase backward settlement")[
  \/\/ Phase 1: preflight, no mutation\
  for k in 0..H:\
  #h(1.2em);require hops[k].state == Locked\
  #h(1.2em);validate escrow terms; check monotone timelock vs. hop k+1\
  #h(1.2em);verify\_presignature(hops[k])\
  #h(1.2em);if k < H-1: require onion (delta\_k, rho\_k) and verify hop-link proof\
  \
  \/\/ Phase 2: stage every adaptation in a buffer\
  z\_last = adapt(presig[H-1], y\_final); require verify(z\_last)\
  s = recover\_key32(extract(presig[H-1], z\_last))\
  for k in (0..H-1).rev():\
  #h(1.2em);s\_k = s xor delta\_k\
  #h(1.2em);y\_k = embed(s\_k; expand(rho\_k))\
  #h(1.2em);require A\_full \* y\_k == Y\_k          \/\/ else Module-SIS violation\
  #h(1.2em);z\_k = adapt(presig[k], y\_k); require verify(z\_k)\
  #h(1.2em);require recover\_key32(extract(presig[k], z\_k)) == s\_k\
  #h(1.2em);stage (k, z\_k, s\_k, settle\_payouts(k)); require payouts conserve\
  #h(1.2em);s = s\_k\
  \
  \/\/ Phase 3: infallible commit\
  for each staged record: hops[k].state = Settled(z\_k, s\_k, payouts)
]

Any failure in Phase 1 or Phase 2 returns an error with every escrow still `Locked`, so a restart can rerun the whole procedure. The escrow lifecycle has four states, `Locked`, `Settled`, `TimedOutAndCompensated` and `CounterpartyDefaultSlashed`, and every transition out of `Locked` carries a conserving payout record.

== Timeouts across chains that cannot see each other

The PTLC protects routers inside one payment. A different hazard arises for cross-chain *intents*, where a maker escrows funds on an origin chain and any solver may fill on a target chain, later claiming the origin escrow through a fill record relayed and finalized via the Spine. The target chain cannot read the origin escrow's status, and the origin chain cannot see target fills until they are relayed.

The Lean model `InterchainConservation.lean` makes the sound rules explicit. A target fill is admitted only while the target clock reads at most `expiry`, with a unique `fillKey`; it inspects nothing on the origin chain. An origin settlement needs a finalized fill record with matching intent, target chain and fill key and `fillTimestamp <= expiry`. A maker refund is possible only once the origin clock exceeds `expiry + gracePeriod` and no fill for that intent is known.

Even those rules fail if the refund completes in one step. Take `expiry = 1000`, `gracePeriod = 600`. A solver fills on the target chain at target time `900`, well before expiry, but the Spine relay is slow. At origin time `1601 > 1600` the origin chain has seen no finalized fill, so a one-step refund pays the maker. When the fill record finally arrives the escrow is already empty, and the honest solver has delivered `buyDelivered` units for nothing. The Lean file proves this exact trace reachable.

The repair splits the refund into a request and a finalization, with a challenge window between them (@fig-ch10-refund-sm). Phase 1, `requestOriginRefund`, moves an open escrow to `refundRequested(deadline)` with `deadline = originClock + challengeWindow`, releasing nothing. Origin settlement accepts both `open` and `refundRequested`, so a fill relayed during the window preempts the refund and pays the solver. Phase 2, `finalizeOriginRefund`, completes only after the origin clock passes the deadline and only if the status is still `refundRequested` with no finalized fill. `async_2phase_refund_challenge_blocks_inflight_race` proves that, from any open escrow with a pre-expiry target fill, early finalization is refused at every clock up to the deadline, the relayed fill settles to the solver, and finalization is then refused at every later clock. The challenge window must exceed the worst-case relay latency, which is an operational parameter and the only timing assumption in the protocol.

#figure(
  diagram(
    spacing: (44pt, 30pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 106pt)[
      #set par(justify: false, leading: 0.42em)
      *`open`*\
      #text(size: 7.2pt)[origin escrow locked;\ maker funds held]
    ],
    node((1, 0), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *`refundRequested(dl)`*\
      #text(size: 7.2pt)[challenge window open;\ nothing released]
    ],
    node((2, 0), fill: rgb("#f6f2fa"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *`refundedToMaker`*\
      #text(size: 7.2pt)[terminal]
    ],
    node((0, 1), fill: rgb("#f5f8fc"), inset: 6pt, corner-radius: 4pt, width: 112pt, stroke: (paint: luma(90), thickness: 0.7pt, dash: "dashed"))[
      #set par(justify: false, leading: 0.42em)
      *Target-chain fill*\
      #text(size: 7.2pt)[admitted iff target clock\ $<=$ `expiry`; unique key]
    ],
    node((1, 1), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *`settledToSolver`*\
      #text(size: 7.2pt)[terminal; solver paid\ on origin chain]
    ],
    node((2, 1), fill: rgb("#fcf6f6"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *Refused (`none`)*\
      #text(size: 7.2pt)[early or late\ finalization]
    ],
    edge((0, 0), (1, 0), "->", label: text(size: 6.8pt)[request], label-side: left),
    edge((1, 0), (2, 0), "->", label: text(size: 6.8pt)[finalize], label-side: left),
    edge((0, 1), (1, 1), "->", stroke: (paint: rgb("#2f6b3c"), thickness: 0.8pt, dash: "dashed"), label: text(size: 6.8pt, fill: rgb("#2f6b3c"))[relay], label-side: right),
    edge((0, 0), (1, 1), "->", stroke: 0.8pt + rgb("#2f6b3c"), label: text(size: 6.8pt, fill: rgb("#2f6b3c"))[settle], label-pos: 0.35, label-side: right),
    edge((1, 0), (1, 1), "->", stroke: 0.8pt + rgb("#2f6b3c"), label: text(size: 6.8pt, fill: rgb("#2f6b3c"))[preempt], label-side: left),
    edge((1, 0), (2, 1), "->", stroke: 0.75pt + rgb("#8a2424"), label: text(size: 6.8pt, fill: rgb("#8a2424"))[early], label-pos: 0.6, label-side: left),
    edge((1, 1), (2, 1), "->", stroke: 0.75pt + rgb("#8a2424"), label: text(size: 6.8pt, fill: rgb("#8a2424"))[later], label-side: right),
  ),
  kind: image,
  supplement: [Figure],
  caption: [Two-phase origin refund for chains that cannot observe each other. A request is allowed once the origin clock exceeds `expiry + gracePeriod` with no finalized fill, and it opens a challenge window ending at deadline `dl` without releasing funds. A pre-expiry target fill relayed during the window preempts the request and pays the solver. Finalization requires the origin clock to pass `dl` with still no fill, and is refused before `dl` and at every clock after settlement.],
) <fig-ch10-refund-sm>

The synchronous model in the same file states the global accounting. `multichain_value_conserved` holds for any finite list of distinct chains, any asset, and any trace of deposits, private spends, flash fills, escrows, target fills, Spine settlements, outbox payouts, refunds and clock advances: each chain's note liability plus its open escrows equals its reserve, the Spine treasury covers its outbox liability, and
$ "totalChainReserves" + "spineTreasury" + "totalWithdrawn" = "totalDeposited". $
A second theorem shows that no reachable state contains both a refunded escrow and a fill for the same intent, and that once either exists the other operation returns `none`.

== Netting cycles before routing

Many intents need no route at all. If one maker sells asset $a$ on Solana for asset $b$ on the EVM vault, a second sells $b$ on the EVM vault for $c$ on the Spine, and a third sells $c$ on the Spine for $a$ on Solana, the three can clear against each other without touching any pool. `detect_and_clear_conservation_cycles` searches the intent graph for directed simple cycles of length $K >= 2$ and accepts one only when the product of minimum buy amounts does not exceed the product of sell amounts, compared exactly in big-integer arithmetic. It then computes the largest integer flows $f_j$ with $f_(j+1) dot "sell"_j >= f_j dot "minBuy"_j$ around the cycle and settles them over a closed $K$-hop PTLC ring, so the same atomicity and unlinkability hold. The coordinator runs this netting first, routes only residual amounts through crawls like the one above, refunds sub-bucket dust inside the source pool, and finally audits that every network's native balances are conserved with zero wrapped IOUs minted.

== Zero-round inner-product release

The same ring supports a companion primitive used when a payment releases a *function* of private data rather than a key. `RLWE-IPFE` is an Agrawal–Libert–Stehlé inner-product functional encryption over `Ring71`: a vector $x in [-B_x, B_x]^d$ is encrypted once, and the holder of a functional key for $w$ computes $chevron.l w, x chevron.r$ with no interaction by rounding a noisy inner product on a grid of step $Delta = floor(q slash (2 d B_x B_w + 2))$. `shipped_ipfe_profiles_noise_valid` checks every exact-recovery inequality for the shipped profiles: `Standard128` at module rank `43` with $d in {256, 1024}$ and $B_x = B_w = 128$, and `Everyday80` at rank `31` with $d = 256$ and $B_x = B_w = 256$, all with smudging bound `32768`. Issuing $d$ linearly independent keys would reconstruct $x$ outright by solving a linear system, so a `QuerySubspaceGuard` tracks exact rational row-echelon bases of issued queries and refuses any key whose span would reach the full rank or a protected direction.

#spec-card(
  "Unbounded-hop Ring71 PQ-PTLC",
  tag: "pq_ptlc / PqAdaptorParams(Standard128) / B_y = 2^17",
  purpose: [Route an atomic post-quantum payment across arbitrarily many networks, with per-hop witness norm independent of path length and settled transcripts distributed exactly like unrelated payments.],
  inputs: [Per-hop `PtlcHopDescriptor` (network label, payer key, payment message, `PtlcEscrowTerms`); onion payloads `PtlcOnionHopPayload { delta_k, rho_k }` (32 B each); `PtlcHopLinkCrs` derived from `PqAdaptorParams`.],
  outputs: [`PtlcPathSession` of `PtlcHopLock`s, then `PtlcPathSettlementReport` with per-hop adapted signatures, recovered 32-byte keys, conserving payouts, and maximum witness norm $<= 2^(17)$.],
  law: [(1) `ptlc_unbounded_hop_norm_const`; (2) `ptlc_signed_bit_decomp_exact`, `ptlc_tail_bit_decomp_exact`, `ptlc_affine_hop_link_eq`; (3) `ptlc_atomic_extract_or_msis` and its verified-proof corollary; (4) `ptlc_post_settlement_prhl_zero_loss_256` (loss `0`).],
  refusals: [Hop-link proof failure or context mismatch; witness above $2^(17)$; non-monotone slot or UTC timelocks; bonds below `min_grief_bond_bps`; any hop not `Locked` at settlement; rebuilt $y_k$ not matching $Y_k$; recovered key mismatch; non-conserving payout.],
  proof: [Dsig/Crypto/PqPtlcUnboundedHops.lean · Dsig/Crypto/RlweIpfeAndPqAdaptor.lean · dsig-dark-coord/src/pq\_ptlc.rs, pq\_adaptor\_sig.rs],
)

#spec-card(
  "Interchain conservation and two-phase refund",
  tag: "stepInterchain / AsyncCrossChainState",
  purpose: [Keep value conserved across $C$ chains plus the Layerless Spine and make target fills and origin refunds mutually exclusive, including when chains observe each other only through delayed relays.],
  inputs: [`CrossChainEscrow` (`expiry`, `gracePeriod`, `fillKey`), `TargetFillRecord`, `challengeWindow`, independent origin and target clocks, Spine tips with validity proofs.],
  outputs: [Escrow status in `open`, `refundRequested(dl)`, `settledToSolver`, or `refundedToMaker`; finalized tip roots; per-domain balance sheets.],
  law: [(1) `multichain_value_conserved`; (2) target fill and origin refund never coexist for one intent; (3) `async_2phase_refund_challenge_blocks_inflight_race`; (4) `pessimistic_domain_balance_sheet_conserved` and `upfront_verified_settlement_zero_window_and_domain_isolated`.],
  refusals: [Target fill after `expiry` or on the wrong chain; settlement claim with wrong key, chain, or late timestamp; refund request before `expiry + gracePeriod`; finalization before the deadline or after settlement; zero tip root, zero statements root, or missing proof; domain payout above its net deposit.],
  proof: [Dreggference/InterchainConservation.lean],
)

#counterexample-box(
  "Interchain designs that fail",
  [Additive lattice telescoping exceeds any finite norm ceiling $B_"max"$ after $floor(B_"max" slash B) + 1$ hops. Two-valued sign encodings become binary LWE after one public shift and one public scalar multiplication modulo $p_(61)$. Sign-only flips keep $|y_k [i]| = |y_(k+1)[i]|$, giving a distinguisher gap of $4 B (B - 1)$ on a coin space of size $4 B^2$. An untightened adaptor box leaks the sign of the witness at its boundary. A one-step origin refund at clock `1601` coexists with an in-flight target fill made at `900` against `expiry = 1000`, `gracePeriod = 600`. A zero tip root or a missing validity proof is refused before it can repeat the Nomad failure. Each is a closed Lean statement in the files below.],
  src: "Dsig/Crypto/PqPtlcUnboundedHops.lean · Dsig/Crypto/RlweIpfeAndPqAdaptor.lean · Dreggference/InterchainConservation.lean",
)
