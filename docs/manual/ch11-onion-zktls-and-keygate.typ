#import "_style.typ": *
#import "_diagrams.typ": *

// Byte ruler with explicit display weights, so that 4-byte fields stay legible next to
// 180-byte fields. Offsets printed above the boundaries are the real byte offsets.
// Each field: (bytes, display-weight, label, sublabel, fill). `bytes: none` marks a
// variable-length tail whose closing offset is given by `tail-end`.
#let ch11-ruler(fields, total-width-cm: 15.6, tail-end: none) = {
  let total-w = fields.fold(0, (acc, f) => acc + f.at(1))
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let x = 0.0
    let off = 0
    let h = 1.1
    content((0, h + 0.24), text(font: "DejaVu Sans Mono", size: 6.8pt, fill: luma(70))[0])
    line((0, h), (0, h + 0.1), stroke: 0.45pt + luma(90))
    for f in fields {
      let w = total-width-cm * (f.at(1) / total-w)
      rect((x, 0), (x + w, h), fill: f.at(4), stroke: 0.6pt + luma(60))
      content((x + w / 2, h * 0.64), box(width: (w - 0.08) * 1cm, align(center, text(size: 7.0pt, weight: "bold")[#f.at(2)])))
      let sub = if f.at(0) == none { f.at(3) } else [#f.at(3) #f.at(0) B]
      content((x + w / 2, h * 0.25), box(width: (w - 0.06) * 1cm, align(center, text(size: 6.2pt, fill: luma(65))[#sub])))
      x = x + w
      line((x, h), (x, h + 0.1), stroke: 0.45pt + luma(90))
      if f.at(0) != none {
        off = off + f.at(0)
        content((x, h + 0.24), text(font: "DejaVu Sans Mono", size: 6.8pt, fill: luma(70))[#off])
      } else if tail-end != none {
        content((x, h + 0.24), text(font: "DejaVu Sans Mono", size: 6.8pt, fill: luma(70))[#tail-end])
      }
    }
  })
}

= Post-quantum onion routing, blind reply blocks, and attested web channels <ch-onion-zktls>

A shielded payment can still name its sender. A relayer that accepts the proof directly sees a TCP peer, an arrival time and a nullifier in the same request. The input note stays hidden. The relayer can still associate the public spend with the connection.

This chapter follows three questions. Which network participant can join those observations? Which facts about a private API exchange can another program check? Who has custody of the credential or payment seed? The three implementations have different trust assumptions. A provider can still read a prompt sent through a relay.

== Why a perfect proof still leaks its sender

For direct submission the browser `Cipherclerk` opens HTTPS to a relayer and posts the proof. TLS hides the bytes from the coffee-shop router, but the relayer is one of the parties the user wants to hide from, and it holds the address, the timing, and the nullifier together.

A VPN or forwarding hop can stand between the browser and the relayer. The relayer now sees the proxy's address, but the proxy sees both the user and the destination, so the linking log has moved one machine over. A chain of proxies helps only if no single machine on the chain sees both ends and the packets themselves do not betray continuity. That is the onion-routing idea, and classical systems built on it run into three further problems.

Harvest now, decrypt later. A circuit set up with elliptic-curve Diffie–Hellman today is recorded by a passive adversary and decrypted when a large quantum computer exists. The setup messages carry the next-hop addresses, so the recording later reveals whole routes, years after the payments they carried. Anonymity that expires is a poor fit for financial history.

Active tagging. If an adversary controls the entry and the exit, it can flip one bit of a cell as it enters and watch for the corrupted cell at the exit. Unless every hop authenticates the whole packet before forwarding it, the bit flip is a perfect marker.

The return path. The relayer needs to send a receipt, error or settlement confirmation. If the request carries the client's address the reply can reach it, and so can anyone who reads the request. Mix networks answer this with single-use reply blocks (SURBs), pre-built return onions that the receiver uses without learning where they lead. In a post-quantum construction those blocks carry one lattice ciphertext per hop and run to kilobytes, which is too much to attach to every request.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let xs = (1.25, 4.55, 7.85, 11.15, 14.45)
    let names = ([*Client*], [*Relay* $R_1$], [*Relay* $R_2$], [*Relay* $R_3$], [*Relayer*])
    let subs = ([`Cipherclerk`], [entry], [middle, shuffles], [exit], [worker key])
    let fills = (rgb("#eef4fa"), rgb("#fdf8f2"), rgb("#fdf8f2"), rgb("#fdf8f2"), rgb("#f3f7ee"))
    for (i, x) in xs.enumerate() {
      rect((x - 1.2, 1.55), (x + 1.2, 3.05), radius: 0.12, fill: fills.at(i), stroke: 0.7pt + luma(60))
      content((x, 2.62), text(size: 8pt)[#names.at(i)])
      content((x, 2.0), text(size: 6.8pt, fill: luma(60))[#subs.at(i)])
    }
    let fwd = ([`132 B` hdr + cell], [slot 1 shifted off], [slot 2 shifted off], [`DRGON1` frame])
    let bwd = ([reply at client], [`108 B` hdr + cell], [re-masked], [`2,048 B` cell])
    for k in range(4) {
      let x0 = xs.at(k) + 1.2
      let x1 = xs.at(k + 1) - 1.2
      let xm = (xs.at(k) + xs.at(k + 1)) / 2
      line((x0 + 0.04, 2.72), (x1 - 0.04, 2.72), stroke: 0.9pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78"), scale: 0.7))
      line((x1 - 0.04, 1.88), (x0 + 0.04, 1.88), stroke: 0.9pt + rgb("#7a4b1e"), mark: (end: ">", fill: rgb("#7a4b1e"), scale: 0.7))
      content((xm, 3.42), box(width: 3.0cm, align(center, text(size: 6.6pt, fill: rgb("#1f4e78"))[#fwd.at(k)])))
      content((xm, 1.18), box(width: 3.0cm, align(center, text(size: 6.6pt, fill: rgb("#7a4b1e"))[#bwd.at(k)])))
    }
    content((7.85, 3.92), text(size: 7.4pt, weight: "bold", fill: rgb("#1f4e78"))[Forward: compact label-switched onion, `0` `ML-KEM` operations per packet])
    content((7.85, 0.72), text(size: 7.4pt, weight: "bold", fill: rgb("#7a4b1e"))[Return: affine `POLYVAL` reply compiled from a `180 B` `AffineSurbEnvelope`])
    let learns = (
      [knows the whole route, sends three hop keys at setup],
      [sees the client address and $R_2$, not the relayer],
      [sees $R_1$ and $R_3$, shuffles a cohort of `32`–`128` cells],
      [sees $R_2$ and the relayer, never the client],
      [sees route kind, body, ticket, no address, no route],
    )
    for (i, x) in xs.enumerate() {
      rect((x - 1.2, -0.95), (x + 1.2, 0.35), radius: 0.08, fill: luma(250), stroke: 0.45pt + luma(170))
      content((x, -0.3), box(width: 2.25cm, {
        set par(justify: false, leading: 0.4em)
        align(center, text(size: 6.3pt)[#learns.at(i)])
      }))
    }
  }),
  kind: image,
  supplement: [Figure],
  caption: [The three-hop `dregg-onion` path. Each relay knows only its two neighbours. Forward packets carry a `132 B` compact header. The relayer's answer travels back over a reply onion compiled from the single-use `180 B` ticket the client embedded in its request.],
) <fig-ch11-onion-path>

== Hybrid hop keys and the forward onion

`dregg-onion` (protocol tag `DRGHOR03`) answers the three problems with a three-hop circuit $R_1 -> R_2 -> R_3$ (@fig-ch11-onion-path), hybrid post-quantum key establishment at every hop, authenticated headers checked hop by hop, and a compiled reply path described in the next section.

=== Choosing relays and encapsulating to them

Before a client encapsulates anything to a relay, it needs to know the relay's key is genuine. A relay advertises itself with a `DRGRDSC1` descriptor holding its listen address, an inclusive validity interval, its hybrid KEM key, and two long-term verification keys. The descriptor is valid only if both a strict Ed448 signature (`114 B`) and a FIPS 204 `ML-DSA-44` signature (`2,420 B`, under a `1,312 B` key) verify over the same canonical body. A classical break alone cannot substitute a relay key, and neither can a lattice break alone.

The hop key is then established with one `SetupCapsule` per relay carrying a `1,088 B` FIPS 203 `ML-KEM-768` ciphertext and a `56 B` ephemeral `Decaf448` point, `1,144 B` in all (#link(<app-lattices-pq>)[Appendix C] covers the module-lattice side). The shared key mixes both component secrets through a key derivation that also absorbs the role byte, both secrets, the capsule bytes, the hash of the relay's `ML-KEM` encapsulation key, and the `Decaf448` public key.

Why must the capsule itself be in the derivation? Suppose a combiner hashes only the two secrets and the static keys. `ML-KEM` decapsulation, like most KEMs, can map two different ciphertexts to the same secret under some malformations, and a classical adversary who has broken the Diffie–Hellman half knows the other input. It submits the modified capsule to the decapsulation oracle, receives a key, and compares it with the challenge. In this model the two real keys always agree. The Lean model in `OnionHybridKemGame.lean` exhibits exactly this distinguisher with advantage one, and then proves two bounds for the framed combiner. The first theorem `hybrid_kem_ind_cca_of_mlkem` bounds the adversary's advantage by the `ML-KEM` IND-CCA advantage plus a random-oracle query term even when the adversary is handed the `Decaf448` secret outright, and `hybrid_kem_ind_cca_of_decaf448` gives the symmetric bound when `ML-KEM` fails completely. All probabilities in that file are integer counts over finite coin spaces, with no probability axioms.

=== Zero per-flow state at the relay

A relay that answers a setup returns, in a `212 B` sealed reply, two forwarding segments and a pre-screen cookie key. Each forwarding segment is a `48 B` plaintext of five fields (`k_dir[32]`, `cohort_id[4]`, `t_start[4]`, `t_end[4]`, and `next_hop_id[4]`), sealed under the relay's own rotating symmetric key $S V_i$ into a `76 B` `FSHeader` (`12 B` nonce, `48 B` ciphertext, `16 B` tag). In this mode the client carries the sealed segment in every packet, and the relay opens it with $S V_e$ or the previous epoch's $S V_(e-1)$. Those two keys are the relay's entire symmetric state, `64 B`. Rotating them also rotates the epoch onion keypairs and zeroizes secrets two epochs old, so a recording adversary who later compromises a relay cannot open setups from before the rotation.

In stateless mode, every forward packet re-seals each hop's segment under a fresh per-tick `ML-KEM-768` encapsulation. The wire form of one hop's segment, `FS_wire`, is `16 B` of pre-screen cookie MAC, the `1,088 B` ciphertext, the `76 B` sealed header, and a `16 B` tag for a total of `1,196 B`. With a `16 B` Poly1305 tag $tau_i$ and `4 B` of flags a slot is `1,216 B`, and the three-slot header `AHDR_fwd` is `3,648 B`, or `3,672 B` on the wire with the tick, cohort, and IV prefix. To limit expensive lattice decapsulations, a relay first checks a `16 B` symmetric MAC under an epoch-rotated key and only then runs `ML-KEM-768`, so a flood of garbage costs the relay one MAC per packet.

=== Tag-immune hops and replay filtering

Every hop authenticates before it transforms. A relay checks the Poly1305 tag over its slot, the flags, and the payload. The backward-precomputed padding a hop appends after shifting off its own slot is deterministic, so the client can precompute what each later hop will see and tag it. A one-bit flip anywhere in the header, flags, or payload is rejected at the next honest hop. The rejection comes before the hop records the packet's per-tick deduplication token, so a tampered copy cannot burn the slot of the genuine packet behind it.

Replays are filtered per tick. Each slot yields a 128-bit `slot_token_id` from a PRF of the hop key and the tick, and the relay keeps an exact `TickDedupSet`, an open-addressed table tagged with a generation counter, so rolling over to the next tick is one increment and needs neither allocation nor zeroing. IVs are chained between hops, $"iv"_(i+1) = "BLAKE3"_"keyed" (k_("fwd",i), "IV" || "iv"_i)$ truncated to `12 B`, so the IV that leaves a relay cannot be matched to the one that entered it.

=== Compact circuits for streams

A `3,672 B` header per cell is the right price for a one-shot submission and the wrong price for a stream. Once a circuit is set up, the relay can cache the opened segment in a bounded `PreauthTable` keyed by a lookup label that the client derives fresh for every hop, direction, and tick. The compact forward header (`CompactForwardPacket`, @fig-ch11-rulers a) is then `tick_id[8] || cohort_id[4] || iv[12] || ahdr[108]`, `132 B`, where each of the three `36 B` slots holds a `16 B` label, a `16 B` Poly1305 tag, and `4 B` of flags. No `ML-KEM` operation runs per packet. The label is unlinkable across ticks because it is a PRF output under a key the relay shares only with that client.

#rationale("Three hops and fixed cell classes")[
  One hop is a proxy. Two hops let the entry and exit, if they collude, match timing directly. Three hops allow an independently operated middle relay to mix traffic. In the batching design, `R_2` batches a cohort of `32`, `64`, or `128` cells, shuffles them with a Fisher–Yates permutation, and pads the batch with opaque cover frames built through the standard setup path. Cells come in fixed classes (`4 KiB`, `40 KiB`, `64 KiB`, `512 KiB`), so size alone cannot distinguish payloads within a class. Class choice, timing, repeated identifiers and small cohorts still matter. More hops would add latency without removing a relay that sees an endpoint.
]

== Single-use blind reply blocks

The relayer must answer without learning where the answer goes. The stateless `SurbEnvelope` uses a return onion of three `1,280 B` backward slots (each a re-sealed `FS_wire`, a header MAC, a sealed authenticator, and flags), an IV, a `32 B` end-to-end reply key, and an `8 B` reply length, `3,892 B` in all. Embedding nearly four kilobytes in every request frame is the blowup the compact path was built to avoid.

=== Compiling the return onion

The `AffineSurbEnvelope` replaces the per-hop lattice material with something the relayer can evaluate but not interpret. Consider what a relay does to a backward packet in compact mode. Hop $i$ reads its `16 B` label, finds its cached segment, and checks one `POLYVAL` tag per MAC lane using
$ T_i = "POLYVAL"_(h_i)("label"_i || "tail"_i || "payload") plus.o b_i, $
where $h_i$ and $b_i$ are derived from the hop's backward key, the tick, the cohort, and the reply width. If the tag holds, the relay shifts off its own slot, XORs the remaining two slots and the payload with a ChaCha20 keystream from the same backward key, and appends a derived dummy slot.

Every one of those transformations is XOR with a value the client can compute, and `POLYVAL` over equal-length inputs is XOR-linear. So the client can run the whole backward journey once, offline, with an all-zero payload and all-zero tags, record what each hop would see, and fold everything that does not depend on the real reply into one constant per hop given by
$ v_i = q_i plus.o b_i plus.o "POLYVAL"_(h_i)(C_i^0), $
where $C_i^0$ is hop $i$'s view in the zero simulation and $q_i$ is the keystream mask that lands on that hop's tag lane. The relayer receives only the pair $(h_i, v_i)$ per hop and computes
$ T_i = v_i plus.o P_(h_i)(E_i (X, T_(i+1), ..., T_2)), $
with $X$ the encrypted reply and $E_i$ placing the later tags where hop $i$ will find them. Because $T_1$ depends on $T_2$'s position and $T_0$ on both, the relayer compiles the tags in strict reverse travel order $2 -> 1 -> 0$. The initial labels are pre-masked with the downstream keystreams, so each one decrypts into the real lookup label exactly when it reaches its hop. The relayer never sees a relay keystream, a routing key, or an inner label.

#pseudocode("Relay handling of one affine reply hop (process_affine_backward_inner)")[
  fn backward\_hop(pkt, dedup):\
  #h(1.2em);(fs, transcript) = open\_compact\_label(pkt.slot[0].label, dir = 1, pkt.tick)\
  #h(1.2em);require pkt.cohort == fs.cohort and fs.t\_start <= pkt.tick < fs.t\_end\
  #h(1.2em);token = tick\_slot\_token(fs.k, dir = 1, pkt.tick)\
  #h(1.2em);if dedup.contains(token): reject DuplicateSlotInTick\
  #h(1.2em);(h[], b[], stream, dummy) = derive\_affine\_bwd\_hop(fs.k, transcript, pkt)\
  #h(1.2em);for j in 0 .. macs:\
  #h(2.4em);ok &= ct\_eq(POLYVAL(h[j], label, tail, payload) xor b[j], pkt.slot[0].tag[j])\
  #h(1.2em);if not ok: reject ActiveTaggingRejected   \/\/ before dedup, LRU or clock move\
  #h(1.2em);dedup.insert(token)\
  #h(1.2em);slots = slots[1..] ; ChaCha20(stream).xor(slots[0..2] ++ payload)\
  #h(1.2em);slots.append(dummy) ; forward to fs.next\_hop
]

=== Wire layout and single use

The 1-MAC envelope (@fig-ch11-rulers b) is three `16 B` initial labels, three `32 B` evaluation keys $(h_i, v_i)$, the `32 B` reply key, and the `4 B` cohort identifier for a total of `180 B`, `21.6` times smaller than the stateless envelope. The reply it produces carries a `108 B` header, a `12 B` `(tick_id, cohort_id)` prefix and three `32 B` slots of label and tag. The 2-MAC variant carries two independent keys and tags per hop, giving `276 B` of envelope and a `156 B` reply header. The source rates only the 2-MAC form at full 128-bit classical integrity against multi-attempt forgery bounds for degree-$d$ polynomials. The 1-MAC form gives up that margin to save `96 B` per request.

A reply ticket must never seal two replies, since two packets under the same evaluation keys would let the exit-side observer XOR them. Rust prevents accidental reuse because `try_seal_reply` takes the envelope by value, and a doctest marked `compile_fail` checks that a second call does not type-check. The end-to-end layer uses a synthetic-IV AEAD, so a relayer that crashes and replays its own sealing step produces identical bytes and not a two-time pad. Decoding refuses an all-zero `POLYVAL` key, the one key that would make a tag independent of the payload.

#example-box("Byte-level trace of a blind submission")[
  Alice's `Cipherclerk` holds an established compact circuit in cohort `7` and wants to submit a `JoinSplit` with a reply cell of the default width, `reply_payload_len = 2,048`. `build_affine_surb_envelope` returns the ticket and keeps the matching `AffineSurbState` locally. The ticket has four fields.

  bytes `0..48` carry three initial labels. Label 0 is hop $R_3$'s real lookup label, labels 1 and 2 are pre-masked with $R_3$'s and $R_2$'s tail keystreams.\
  bytes `48..144` carry $(h_0, v_0), (h_1, v_1), (h_2, v_2)$, `16 B` each half.\
  bytes `144..176` carry a fresh random `reply_key`.\
  bytes `176..180` carry `07 00 00 00`, the cohort in little-endian.

  `seal_onion_blind_submission` wraps it in the `DRGON1` inner frame (@fig-ch11-rulers c) with the `8 B` magic `"DRGON1\x01\0"`, route byte `01`, mode byte `01`, reply length `00 08 00 00`, the `180 B` ticket, and the `4 B` request length, so the frame is `198 B` plus the request body. The frame is sealed to the relayer's worker key as an anonymous hybrid box (`1,088 + 56 + 16 = 1,160 B` of overhead) and carried in a `132 B`-header compact forward packet.

  On the way back, the relayer's answer is padded to `2,048 - 16 = 2,032 B` of plaintext including a `4 B` length, the reply body, and zeros, so any body up to `2,028 B` produces the same wire size. The return packet is the `108 B` header plus the `2,048 B` cell, `2,156 B` at every hop whether the answer was a settlement receipt or a refusal.
]

#figure(
  {
    set par(justify: false)
    stack(
      spacing: 9pt,
      align(left, text(size: 7.6pt, weight: "bold")[(a) `CompactForwardPacket` header, `132 B`]),
      ch11-ruler((
        (8, 1.1, [`tick_id`], [], rgb("#eef4fa")),
        (4, 0.95, [`cohort`], [], rgb("#eef4fa")),
        (12, 1.2, [`iv`], [], rgb("#eef4fa")),
        (36, 2.2, [slot $R_1$], [label 16, tag 16, flags 4:], rgb("#fdf8f2")),
        (36, 2.2, [slot $R_2$], [label 16, tag 16, flags 4:], rgb("#fdf8f2")),
        (36, 2.2, [slot $R_3$], [label 16, tag 16, flags 4:], rgb("#fdf8f2")),
      )),
      align(left, text(size: 7.6pt, weight: "bold")[(b) `AffineSurbEnvelope`, 1-MAC mode, `180 B`]),
      ch11-ruler((
        (48, 2.6, [initial labels], [3 × 16:], rgb("#f3f7ee")),
        (32, 1.55, [$(h_0, v_0)$], [hop $R_3$:], rgb("#fbf5ec")),
        (32, 1.55, [$(h_1, v_1)$], [hop $R_2$:], rgb("#fbf5ec")),
        (32, 1.55, [$(h_2, v_2)$], [hop $R_1$:], rgb("#fbf5ec")),
        (32, 1.55, [`reply_key`], [SIV-AEAD:], rgb("#eaf0f6")),
        (4, 0.9, [`cohort`], [LE:], rgb("#eaf0f6")),
      )),
      align(left, text(size: 7.6pt, weight: "bold")[(c) `DRGON1` inner frame, sealed to the relayer's worker key]),
      ch11-ruler((
        (8, 1.4, [magic], [], rgb("#f5f5f5")),
        (1, 0.85, [route], [], rgb("#fcf6f6")),
        (1, 0.85, [mode], [], rgb("#fcf6f6")),
        (4, 1.1, [reply len], [], rgb("#f5f5f5")),
        (180, 3.3, [`AffineSurbEnvelope`], [single-use ticket:], rgb("#f3f7ee")),
        (4, 1.1, [req len], [], rgb("#f5f5f5")),
        (none, 2.2, [request body], [route-specific], rgb("#eef4fa")),
      ), tail-end: [198 + n]),
    )
  },
  kind: image,
  supplement: [Figure],
  caption: [Three wire layouts on the blind submission path, with real byte offsets above each boundary (field widths are not to scale). The `180 B` ticket replaces a `3,892 B` stateless return onion. The relay keystreams and routing keys it would otherwise carry are folded into the constants $v_i$.],
) <fig-ch11-rulers>

#counterexample-box("Unpadded replies reveal the outcome", [
  Suppose the relayer sealed its answer at its natural length. It might return a short refusal for a `JoinSplit` whose Merkle root is stale and a longer receipt for one that settled. Every relay forwards the reply, and $R_1$ also knows which client address the circuit belongs to, so $R_1$ learns whether that client's payment succeeded without breaking any cipher. The padding function closes this by giving every reply on a circuit the same plaintext width, a length prefix followed by the body and zeros, and by refusing any cell wider than `2,048 B`. The matching unpadding function refuses non-zero trailing bytes, so the padding cannot carry a side channel of its own.
], src: "dreggference-sdk/src/dreggfi_router.rs")

== The blind relayer ingress

The relayer side of the path is `OnionBlindRelayerIngress` in the DreggFi router. The first byte after the magic selects `JoinSplit` (1), `CoReceiptSwap` (2), `PqTlsnFiatCoReceipt` (3) or `WibeClaim` (4). The worker opens the sealed body before dispatch. The SDK callback receives only the route and body. A process that hosts several hops or also accepts the initial HTTP connection has more information than the callback.

`decode_onion_blind_frame` validates everything that sizes an allocation before any handler runs. It checks the magic, the route byte, and the mode byte (only `180 B` and `276 B` tickets are accepted). It requires the reply length to lie between `20` and `2,048` bytes and the request length to match the decrypted payload exactly. Finally it checks that the ticket's cohort identifier equals the forward packet's, so a ticket lifted from one cohort cannot steer a reply into another. Replays are caught across ticks by a sliding ring. The gateway records a `TurboSHAKE` digest of `("DRG/ONION-WS-DEDUP/v1", tick, cohort, sealed bytes)` for every worker-sealed payload, keeps `ONION_REPLAY_WINDOW_TICKS = 64` ticks of history, caps each tick at `4,096` digests, and rejects anything older than the window outright. A full round trip, `process_blind_3hop`, unwraps three hops, calls the handler, pads, seals into the ticket, and routes the reply back through $R_3 -> R_2 -> R_1$.

In `dreggfi-devnetd` an answer that exceeds the available reply body produces a `deferred_receipt` with a pickup token. The claimant in #link(<ch-naming>)[Chapter 9] must retrieve the full object separately. The bounded response cache lives in memory. Save the returned material before a restart and protect the pickup route separately.

== Paying relays without naming the client

Relays carry traffic for strangers, and the obvious way to pay them breaks the anonymity they provide. If one account funds all three hops, each relay learns an identifier the others also see, and three colluding relays, or one relay and a chain analyst, can join the hops by that identifier.

`relay_pay` (`DRGRPAY1`) gives the client one independent `DTIK0001` PayWord chain per relay, each funded from its own anonymous escrow, so the three relays of a circuit see three unrelated `(tab_id, allowance_id, chain_id, pay_root)` tuples. `CircuitHopPayer::new` refuses to build a circuit payer in which any identifier repeats across hops. The pay session handle is `BLAKE3_keyed(k_h, "DRGHOR03/RELAY_PAY_SESSION/v1")` under the circuit's forward key for hop $h$. Only that relay and the client can compute it, and it never travels with a forwarded cell.

Metering is a credit window. One tick pays for `cells_per_tick` cells of one class. The relay forwards while `forwarded - paid <= max_unpaid_cells` and refuses the next cell otherwise, including before the session is opened, since an unopened session has paid for nothing. A tick is a `108 B` frame checked with one Keccak-256 permutation per chain step and carried to its relay in a `140 B` envelope (the `32 B` session handle plus the frame). That envelope must itself reach a middle or exit relay through a circuit, never directly from the client's address. At any moment the relay holds a `108 B` `DVCH0001` voucher for the highest tick it has verified. Collection depends on the funding agreement and claim window in #link(<ch-qsag>)[Chapter 12].

#example-box("Credit window for an exit relay")[
  Take terms of `cells_per_tick = 16` and `max_unpaid_cells = 48` for `4 KiB` cells (the numbers are chosen for the example, `RelayPayTerms::new` only requires `cells_per_tick > 0` and `max_unpaid_cells >= cells_per_tick`). After the client releases tick `3`, `paid = 48`. The relay forwards cells `1` through `96`. Cell `97` would leave `49` unpaid and is refused with `UnpaidLagExceeded`. When tick `4` arrives the relay hashes it once to reach tick `3`'s preimage, sets `paid = 64`, and resumes. A client that walks away mid-stream has cost the relay at most `48` cells, and the relay settles with its single voucher for tick `4`.
]

The same unlinkability goal shapes the admission credentials. `DRGSTMP2` bandwidth stamps are relay-bound, unlinkable tokens backed by a Lean-emitted circuit (depth-16 `TurboSHAKE256` Merkle membership plus a deterministic nullifier) and tier-distinct `ML-DSA-44` batch-root signatures, with an exact 400-bit nullifier table at the relay. A verified stamp is an Authmesh grant from the tier's mint, scoped to one relay's bandwidth in one epoch, permitting its tier, with a slice of ticks; the relay decides it with the same compiled kernel decisions as every other Authmesh consumer. A relay can admit a circuit for an epoch, or a single packet, without learning who bought the stamp.

#block(breakable: false, spec-card(
  "dregg-onion three-hop transport and blind relayer ingress",
  tag: "DRGHOR03 / DRGON1 / DRGRPAY1",
  purpose: [Carry a client's submission to a relayer and the relayer's reply back without any single relay or the relayer seeing both the client's address and the request, under harvest-now-decrypt-later and active tagging adversaries.],
  inputs: [Conjunctively signed `DRGRDSC1` descriptors for three relays, per-hop `1,144 B` hybrid `SetupCapsule`s, per-tick compact forward packets (`132 B` header), a `180 B` or `276 B` `AffineSurbEnvelope`, per-hop `DTIK0001` ticks in `140 B` envelopes.],
  outputs: [A `DRGON1` frame delivered to the relayer with route kind and body only, a `108 B`-header constant-width reply delivered to the client, one `DVCH0001` voucher per relay.],
  law: [Each relay holds `64 B` of symmetric state and `0 B` per flow in stateless mode. Tags are checked before transformation or deduplication. Each ticket seals one reply of the agreed width. Hop payments use independent identifiers.],
  refusals: [Failed pre-screen cookie, Poly1305 or `POLYVAL` tag, duplicate slot token in a tick, tick outside `[t_start, t_end)`, cohort mismatch, all-zero `POLYVAL` key, reply length above `2,048 B`, worker-sealed digest replayed within `64` ticks, unpaid lag beyond `max_unpaid_cells`.],
  proof: [DragonsBreath/OnionHybridKemGame.lean (framed combiner IND-CCA under either component, `DRGBLND1` data/cover link game) · onion/crates/dregg-onion/src/{hornet,relay\_pay}.rs],
))

#counterexample-box("Unframed combiners and nonce-free hellos", [
  Two shortcuts in the hybrid key derivation are each refuted by an explicit distinguisher in the Lean model. A combiner that hashes the component secrets and static keys but not the capsule bytes gives the same key for two different capsules that decapsulate to the same secret, so an adversary who has broken one component replays a modified capsule to its decapsulation oracle and wins the real-or-random game on every coin. A session derivation that omits the client nonce makes the session key independent of the hello, so a recorded hello replayed with a different nonce yields the original session key. Both are closed by binding `capsule_kem || ephem_dh` and `client_nonce` into the derivation.
], src: "DragonsBreath/OnionHybridKemGame.lean")

== What an attested web exchange establishes <sec-attested-web>

A game agent asks an API for a move. Alice wants to keep her credential and the current position private from the verifier. She also wants a public rule to check which model she asked for and how many tokens the service reported. Bob cares about two further facts. Did the position actually come from this turn, and did the model really compute the move?

=== Why the record needs a witness

A service that fetches the page for Alice must be trusted with both the credential and the answer. If Alice fetches it alone, she can prove that a TLS record opens under a session key. Her client also knows the server traffic key and can construct records with valid tags. To establish provenance, another participant must bind the server traffic before Alice can construct it.

The native `pqtlsn` protocol makes the TLS client a joint computation. The PanZK bridge verifies a quorum attestation and two record proofs against a particular deferred transcript. Their witnesses differ. Follow the native receipt first.

=== Native PQTLSN and the request path

For a shared TLS 1.3 handshake, the seats jointly derive secrets, check the server flight and commit to records. The verifier needs independent seat keys, a minimum threshold, the expected host, time interval, group policy, context and certificate roots. A post-quantum key exchange can still use a classical WebPKI certificate signature. `Receipt::verify_chain` checks the carried chain under the verifier's chosen roots.

A relayed receipt binds a response commitment in the signed statement. A deferred native receipt needs the application's own previously fixed commitment through `verify_committed`. Require `response_bound` and check message completeness separately. Check `peek_resistant` if reading a result before committing would let the prover choose which outcomes count.

First inspect who sealed the request, then who held the server connection. A joint request keeps the selected private spans inside the computation. For a long public tail, `RequestSplit::KeyUpdate` encrypts the private head under the first client traffic secret and derives
$ "CATS"_1 = "HKDF-Expand-Label"("CATS"_0, "traffic upd", "", H_l). $
The seats seal the remaining bytes under the new key. With `ProverTail` the prover seals the private tail alone and the signed head fixes its length. A verifier relying on specific hidden body bytes needs evidence beyond that length.

#figure(
  sequence-ladder(
    (
      ("Prover", "holds credential", rgb("#eef4fa")),
      ("Seats (t, N)", "joint TLS client", rgb("#fdf8f2")),
      ("HTTPS server", "unmodified", rgb("#f3f7ee")),
      ("Verifier", "chain or peer", rgb("#f6f2fa")),
    ),
    (
      ("msg", 1, 2, "ClientHello, group 0x11EC", "joint ML-KEM + X25519 share"),
      ("msg", 2, 1, "ServerHello + certificates", "ct || u(Y)"),
      ("note", 1, "shared decapsulation\ncheck server flight"),
      ("msg", 0, 1, "joint sealing", "private head under CATS_0"),
      ("msg", 1, 2, "head + KeyUpdate", "credential never opened"),
      ("msg", 1, 2, "public tail, CATS_1", "sealed by the seats"),
      ("msg", 2, 1, "encrypted response", "commit server records"),
      ("note", 1, "t seats sign\nbound response"),
      ("msg", 1, 0, "receipt and release", "server traffic secret"),
      ("msg", 0, 3, "native receipt", "check binding and split"),
    ),
    col-spacing: 4.2,
    row-step: 0.9,
  ),
  kind: image,
  supplement: [Figure],
  caption: [Native PQTLSN with a public tail and a named seat on the server connection. The server traffic secret can be disclosed to open a bound response. The handshake secret stays shared.],
) <fig-ch11-keyupdate>

A prover-held connection attests a prefix of the request records. Exact delivery depends on the named seat that held and logged the connection. With a `KeyUpdate` split, that seat also has the tail key. The signed split and binding let a consumer decide whether to accept that trust.

=== Two proofs for a private exchange

The separate `panzk-zktls` bridge takes one application record in each direction at sequence zero, using TLS 1.3 ChaCha20-Poly1305 and HTTP/1.1. Its verifier authenticates the committee and transcript, checks the pinned server name and timestamp bounds, and applies a group and engine policy. The group policy admits the configured subset of `MLKEM768`, `MLKEM1024` and `X25519MLKEM768`. The local Messages fixture uses `MLKEM1024`.

The prover knows a handshake secret. Each record proof binds the relevant key schedule, direction, nonce, ciphertext and tag to the endorsed handshake and a common transcript digest. The verifier checks the framing that locates the body, including the method and target on the request side. Hidden header values must be printable. The response claim selects a value by structural JSON path. The verifier sees the public template and the lengths of redactions.

A native v5 receipt keeps the handshake secret shared. The bridge's wire decoders alone cannot supply its proof witness. An adapter would have to verify the native receipt, open the response against the endorsed application-secret commitment and record roots, and bind the client plaintext to the committed request under the chosen split. Keep the handshake secret inside the native protocol.

=== Checking a repeated private value <sec-request-template>

Consider the renderer $p_0 || x || p_1 || x || p_2 || y || p_3$. The $p_i$ are public strings and $x,y$ have fixed widths. Check the literal bytes, the character classes of the first occurrences of $x$ and $y$, and equality wherever a value recurs. Reading the first occurrences back gives inputs that reproduce the exact body. The proof can perform these checks on the plaintext it already authenticates.

`PqTlsnRequestPolicy::JsonTemplate` requires a pinned POST target and an exact UTF-8 template of the declared body length. Each NUL stands for one private byte. Give every maximal run a slot ID in reading order. The parser checks the entire JSON structure, refuses duplicate keys and permits holes only inside string values, outside escapes. The first occurrence must contain printable ASCII excluding quotation mark and backslash. Each later occurrence of that ID must have the same width and match bit for bit, even across ChaCha blocks. Use different IDs for independent values. A separate body disclosure is excluded.

#example-box([One game identifier in two places])[
  In the Messages fixture the mock server receives `POST /v1/messages`. Public literals specify model `test-1`, the user role and `max_tokens` of 16. The hidden ranges have lengths `4, 4, 8` and IDs `[0, 0, 1]`. The system text and user content contain the same game ID. The last eight private bytes contain the user's instruction.

  The four copied bytes add 32 bit equalities to the client proof. The equality pairs enter the proof statement. The server proof exposes `usage.output_tokens` equal to 3 while the answer text stays hidden. One Everyday80 run used `219,160 B` for the request proof and `223,008 B` for the response proof, excluding wire records, attestation and framing.

  Change the expected model, the equality pattern to `[0, 1, 2]`, the policy to disclosure, the target or the response path. Verification of that same receipt fails. The fixture uses local keys and a synthetic exchange.
]

The verifier takes its policy from authenticated state. The Bushel oracle commits to the template in its terms. A suspended tool call stores the template in its pending form using tool tag 5. Evidence supplies the records and exchange proof. In a separate Standard128 quote test a `588 B` form and `481,381 B` of evidence survive serialization, and a checked resumption updates state with zero debit. The host must still authenticate the owner and consume the current pending call.

=== Where did the private words come from?

A consistently repeated game ID could belong to another turn. A response reporting three tokens leaves the actual model execution, legality of the move and authority to play it open.

If both computations share a proof, bind the prior turn's four ID bytes and eight text bytes to their first occurrences with 96 bit equalities. Across independent proofs, the producer can certify a salted commitment to those bytes and the public instance and turn. The consumer must open that very commitment inside the record proof. Choose a fresh salt and retain the opening until the consumer has proved its part. The public export links the two receipts.

The standalone experiment `docs/notes/request-origin.rs` uses the `MSG4+8v1` word schema and a 48-byte export. The ID padded to one word, the text, instance and turn occupy four words. The extra wiring costs 969 trace words, 955 word rows and 1,024 bit checks before padding. A synthetic producer and plaintext gave one match and eight refusals. This exercises the proposed constraints. A certified producer, integrated TLS proof and delivery check remain separate work. Even a correct opening permits reuse of an older identical exchange unless a fresh challenge also reaches the authenticated request.

=== Making the quote mandatory <sec-delegated-quote>

In the Bushel quote test, the pinned request is `POST /v1/quote` for mint `SOL`. The side is a three-byte private string. The response path `quote.price_e6` must yield the bytes `187420000`. Those terms place no arithmetic constraint relating that price to a settlement of 350. The host needs an additional approval for the exact action.

+ Register the signed oracle terms. Call `require_delegated_oracle` with the independently expected digest, payer and exact object. Registration supplies a verifier. The requirement makes the condition mandatory across clear links, local slots and folded grants. Multiple conditions accumulate. The owner's own calls follow a separate rule.
+ Compute `SignedCall::action_digest` over caller, root, target, sequence and operation. This excludes evidence so the notary can sign a token binding the action, subject, scope, expiry and nonce together with the transcript commitment.
+ Include that evidence in the call message before the holder signs and proves it. The host checks the transcript and action binding, then consumes the approval on acceptance. It keys spent approvals by `(verifier, nonce)` across that verifier's caveats.

In the fixture, missing evidence, an unbound token and a fresh holder proof for 351 with the authorization for 350 all fail. The original 350 succeeds once. #link(<sec-folded-restart>)[Chapter 12] follows the receipt through a restart. The Lean result in `DelegatedOracle.lean` begins with a verified authorization context. It proves attenuation and consumption properties under that premise.

#spec-card(
  "pqtlsn receipt and Bushel oracle",
  tag: "pqtlsn-receipt/6",
  purpose: [Check an agreed request and response predicate, read from a pqtlsn notary's own receipt, as a condition of one delegated operation.],
  inputs: [Pinned seat keys (the SHA3-256 of each ML-DSA-87 key, seat by seat), allowed groups and engine, host and time bounds, method and target, body policy, response path and expected bytes, and the signed discharge.],
  outputs: [A verified receipt and the caveat's terms read from it. The host decides whether the operation is authorized and records consumption.],
  law: [The seats' signed statement commits to both record lists and to both traffic secrets. A disclosed secret opens records only after it matches its commitment. A required approval binds one action.],
  refusals: [Other seat keys, fewer signatures than the signed threshold, an inadmissible group, a changed record, wrong target, wrong response value, expired or spent approval.],
  proof: [panzk-zktls/src/pqtlsn\_receipt.rs (pqtlsn's `pqtlsn-wire` types) · panzk-zkvm/src/{zktls\_oracle,bushel\_host}.rs],
)

The response is read today from the disclosed server secret. The witnessed-call proof (`PanZk.WitnessedCall`) replaces that disclosure with a proof about the hidden plaintext. The word-spine exchange proof that the Messages fixture above measured belonged to a workshop copy of the notary protocol, which is deleted; its sizes describe that prover and no current path.

#counterexample-box("Checking a payment claim", [
  A maker's `PqtlsnFiatPaymentSpec` fixes a request, a status, a reference, a recipient IBAN hash, a currency and minimum cents. The SDK's `verify_fiat_payment_receipt` verifies the receipt under the pinned seats and reads those fields from the response the receipt opens. The daemon's fiat handler takes the same receipt bytes and reads the payment facts from them, where it once compared values its caller submitted. Its proceeds appear in the local Spine mirror. Check the recipient's actual spend path before calling the payment collected.
], src: "dreggference-sdk/src/{dreggfi_router,pqtlsn_https}.rs · dreggference-node/src/bin/dreggfi-devnetd.rs")

== Operator identity and evidence after rotation

Relays, notary seats, workers and brokers need identities against which misbehaviour can be proved. A rotation that discards every old key immediately can leave a verifier unable to check earlier evidence. The overlap period below gives an observer time to present it.

The on-chain `OperatorNodeIdentity` account (discriminator `DRGNDID1`, `428 B`) pins both signature families and remembers the key set it replaced. Its `operator_id` is derived from the Ed448 key and a post-quantum root, and it stores the `SHA-256` of the operator's `ML-DSA-44` receipt key, since bond-direct receipt slashing requires an `ML-DSA-44` signature under that key.

#manual-table(
  (150pt, 62pt, 1fr),
  [*Field*], [*Size*], [*Role*],
  [`operator`], [`32 B`], [Solana key that owns the operator bond.],
  [`operator_id`], [`32 B`], [`OperatorId::derive(ed448_pk, pq_root)`, what fraud statements name.],
  [`ed448_pk`, `x448_pk`], [`57 + 56 B`], [Classical signing and key-agreement keys.],
  [`pq_root`, `mldsa44_pk_hash`], [`32 + 32 B`], [Post-quantum root and hash of the `ML-DSA-44` receipt key.],
  [`verified`, `bump`], [`1 + 1 B`], [Proof of possession checked, account bump seed.],
  [`prev_*` (four fields)], [`153 B`], [The key set the last rotation replaced.],
  [`rotated_at_slot`, `prev_valid_until_slot`], [`8 + 8 B`], [Evidence under the previous keys convicts while `slot < prev_valid_until_slot`.],
  [`generation`], [`8 B`], [Completed rotations. The nonce each rotation message binds.],
)

Registration requires a proof of possession. Under the context `DRGNDID1`, the new Ed448 key signs the domain string `"DRGNDID1/POP"` followed by the `operator`, `pq_root`, `x448_pk`, and `mldsa44_pk_hash` fields. Rotation signs `"DRGNDID1/ROT"` together with the program, the operator, the current `generation`, the previous and new Ed448 keys, and the new post-quantum material, so a rotation message cannot be replayed at a later generation. `slashable_keys_at(slot, ...)` matches evidence first against the current key set and then against the replaced one while its window is open, which closes the rotate-to-escape route without letting old keys convict forever. Off chain, the same identity appears as a `DRGNODE1` `NodeDescriptor` (`309 B` signed body, `423 B` on the wire) whose role mask has bit `1 << 5` set for onion relays.

== Non-possession brokering with keygate

An agent may need access to model providers, a trading vault or an inference tab. The usual practice is an environment variable, and it fails in the obvious way. A prompt injection that reaches the agent's shell can print the key, and a key once printed is out. Even an agent that never reveals the key can be steered to assemble an arbitrary transaction and get it signed, which drains a vault just as well. The problem is the confused deputy of #link(<appA-confused-deputy>)[Appendix A.1], with an LLM in the deputy's chair.

`keygate` takes the credentials out of the agent's process and gives it capabilities instead (#link(<app-cap-systems>)[Appendix A]). The broker runs under its own uid, with its state directory private to that uid. Secrets are sealed at rest with ChaCha20-Poly1305 under a `0600` master key and held in zeroizing buffers with redacted debug output. Callers present a `MacaroonV1` token whose caveats restrict seat, namespace, rows, methods, path prefixes, models, request size, cumulative spend in micro-dollars, and expiry. Peer uid comes from the kernel (`SO_PEERCRED`), and a uid-bound token is refused on the HTTP gateway, which has no peer credentials to check.

#figure(
  diagram(
    spacing: (30pt, 22pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#fcf6f6"), inset: 6pt, corner-radius: 4pt, width: 104pt, name: <ch11-agent>)[
      #set par(justify: false, leading: 0.42em)
      #text(size: 8.4pt, weight: "bold")[Agent (uid A)]\
      #text(size: 7.0pt)[holds an attenuated macaroon, no key, no seed, may be prompt-injected]
    ],
    node((1, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 108pt, name: <ch11-adm>)[
      #set par(justify: false, leading: 0.42em)
      #text(size: 8.4pt, weight: "bold")[Admission]\
      #text(size: 7.0pt)[kernel peer uid, macaroon chain and caveats, deadline]
    ],
    node((2, 0), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 108pt, name: <ch11-gram>)[
      #set par(justify: false, leading: 0.42em)
      #text(size: 8.4pt, weight: "bold")[Closed grammar]\
      #text(size: 7.0pt)[`DcborTreeAut`: integer arrays only, tag, arity, bounds]
    ],
    node((2, 1), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 108pt, name: <ch11-pol>)[
      #set par(justify: false, leading: 0.42em)
      #text(size: 8.4pt, weight: "bold")[Owner-signed policy]\
      #text(size: 7.0pt)[spend, velocity, drawdown, $A x' <= b$, tab tick and fee caps]
    ],
    node((1, 1), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 108pt, name: <ch11-aud>)[
      #set par(justify: false, leading: 0.42em)
      #text(size: 8.4pt, weight: "bold")[Audit before effect]\
      #text(size: 7.0pt)[`fdatasync`, then a `268 B` receipt chained to the last]
    ],
    node((1, 2), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 108pt, name: <ch11-eff>)[
      #set par(justify: false, leading: 0.42em)
      #text(size: 8.4pt, weight: "bold")[Effect]\
      #text(size: 7.0pt)[HTTPS with injected secret, vault signature, PayWord tick]
    ],
    node((0, 1), fill: luma(246), inset: 6pt, corner-radius: 4pt, width: 104pt, name: <ch11-echo>)[
      #set par(justify: false, leading: 0.42em)
      #text(size: 8.4pt, weight: "bold")[`EchoGuard`]\
      #text(size: 7.0pt)[any 16-byte run of a guarded secret cuts the reply]
    ],
    node(enclose: (<ch11-adm>, <ch11-gram>, <ch11-pol>, <ch11-aud>, <ch11-eff>), inset: 7pt, corner-radius: 6pt, stroke: (paint: rgb("#2b547e"), thickness: 0.8pt, dash: "dashed"), fill: none),
    edge(<ch11-agent>, <ch11-adm>, "->", label-pos: 0.3, label: text(size: 6.8pt)[socket]),
    edge(<ch11-adm>, <ch11-gram>, "->", label: text(size: 6.8pt)[action]),
    edge(<ch11-gram>, <ch11-pol>, "->", label: text(size: 6.8pt)[typed]),
    edge(<ch11-pol>, <ch11-aud>, "->", label: text(size: 6.8pt)[admit]),
    edge(<ch11-aud>, <ch11-eff>, "->", label: text(size: 6.8pt)[then act]),
    edge(<ch11-eff>, <ch11-echo>, "->", stroke: 0.75pt + rgb("#7a4b1e"), label-pos: 0.72, label-side: right, label: text(size: 6.8pt, fill: rgb("#7a4b1e"))[reply]),
    edge(<ch11-echo>, <ch11-agent>, "->", stroke: 0.75pt + rgb("#7a4b1e"), label: text(size: 6.8pt, fill: rgb("#7a4b1e"))[scanned]),
  ),
  kind: image,
  supplement: [Figure],
  caption: [The `keygate` non-possession boundary around the broker process. The agent submits typed actions over a Unix socket. The broker holds the signing keys and PayWord seeds. Every effect is audited and receipted before it happens, and replies are scanned for reflected credentials on the way back.],
) <fig-ch11-keygate>

=== A grammar with no room for instructions

For signing, the agent never submits a transaction. It submits a canonical dCBOR action that `DcborTreeAut`, a deterministic bottom-up tree automaton, accepts or rejects before any policy logic runs. The automaton has two states, an unsigned integer and a validated action root. A text string or byte string anywhere in the tree is rejected as free text. Negative integers and maps are rejected as unexpected. An array whose children are not all integers is rejected. The root must be an array whose first element is a known tag, either `0` (`SwapPinned`) or `1` (`Rebalance`) with exactly eight further fields, a pool index at most `15`, asset indices at most `7`, and slippage at most `10,000` basis points, or `2` (`EmergencyPause`) with a deadline and a nonce. The whole payload is at most `128 B`. There is no field in which a prompt injection could place an account address, a program identifier, or a memo.

An accepted action then meets the owner-signed policy covering pinned pool allowlists, integer slippage floors, a drawdown floor ratcheted from a monotone high-water mark, per-action notional caps, sliding-window velocity caps, epoch spend caps, and linear position limits $A x' <= b$ checked on the post-trade balance vector in exact `i128` arithmetic.

#example-box("A scoped model call and a vault swap")[
  An operator mints a root token for seat `research` and attenuates it offline for one agent run with `Rows = [anthropic-main]`, `Methods = [POST]`, `MaxSpendMicroUsd = 2,000,000`, and an expiry one hour out. The row is priced at `3` micro-dollars per input token, so cache writes default to `6`, and `15` per output token. The agent sends a `12,000 B` body with `max_tokens = 1,024`. The broker reserves `(12,000 + 4,096) × 6 + 1,024 × 15 = 96,576 + 15,360 = 111,936` micro-dollars against the token's cumulative scope, appends and syncs a `Begin` record with its receipt, injects the key, and settles to the reported usage when the reply completes. Had the upstream echoed the key in an error page, the first complete 16-byte window of it would have cut the reply before any byte of that window reached the agent.

  The same agent asks the vault to swap `5,000,000` units of asset `1` for at least `4,900,000` of asset `2` over pinned pool `3`, with `50` bps slippage, deadline slot `312,000,000`, and nonce `17`. In dCBOR the action is `[0, 3, 1, 2, 5000000, 4900000, 50, 312000000, 17]`. Its encoding has one array header byte, five one-byte integers, three five-byte integers, and the two-byte `50`, `23 B` in all. Appending a memo string makes the tree contain a text node, and `DcborTreeAut` rejects it with `FreeTextOrBytesForbidden` before the policy engine sees the action.
]

=== Receipts and tab ticks

Every audit record ends in a `KGRCPT01` receipt comprising a `154 B` body (magic, version, kind, the broker's `OperatorId`, a digest of the subject, a digest of the record, a sequence number, the time in milliseconds, and the hash of the previous receipt) plus a `114 B` Ed448 signature under the context `keygate/broker-receipt/ed448/v1`, `268 B` in all. `Begin` records are admission receipts, the broker's signed statement that it admitted an effect before performing it. The signing key derives from the master key and is published as a `dregg-id` `NodeDescriptor`. On open the broker checks every digest and link and the newest signature, and it refuses to start on a log whose chain is broken.

For inference tabs the broker holds the `DRGTAB01` PayWord seed, which is derived inside the broker per tab and settlement domain and never written or exported, and releases only the next tick. A released `DTIK0001` frame uses `108 B` for the magic, the `32 B` tab and allowance identifiers, the tick as a little-endian `u32`, and the preimage $H^("max_ticks" - "tick")("pay_seed")$ under a Keccak-256 chain bound to the escrow's `chain_id`. A release is admitted only if the caller's uid is the policy's `agent_uid`, the tick advances by `1..=4096`, `delta_fee = delta_ticks × unit_price` stays within the per-prompt cap, the cumulative fee stays within the deposit cap, and the sliding-window fee cap holds. The broker then syncs the audit record, appends to the durable `QSAGBLT1` latch and replaces the ledger atomically before releasing the preimage. If any write fails, nothing is released.

#spec-card(
  "keygate non-possession broker",
  tag: "MacaroonV1 / DcborTreeAut / KGRCPT01 / DTIK0001",
  purpose: [Let agents and workers use API keys, signing keys, and PayWord chains through attenuable capabilities without ever holding the secrets, with every effect receipted before it happens.],
  inputs: [A macaroon presented over a Unix socket (peer uid from the kernel) or loopback gateway, a provider or service request, a canonical dCBOR vault action of at most `128 B`, a seven-field tab tick request of at most `65 B`.],
  outputs: [An upstream HTTPS exchange with the secret injected and the reply scanned, an Ed25519 vault signature, a `108 B` `DTIK0001` tick and `DVCH0001` voucher, a `268 B` receipt per audit record.],
  law: [Caveats only narrow authority. A ticket belongs to the token that opened it. The broker chains admission receipts under its Ed448 identity before acting and retains the PayWord seeds.],
  refusals: [A `kgm_` token in a forwarded header, query, or body, text, bytes, maps, negative integers, unknown tags, or out-of-range fields in an action, a tick step outside `1..=4096` or any fee cap exceeded, a policy whose owner is not pinned in configuration, an uncertain ticket retried.],
  proof: [keygate/SPEC.md · keygate/crates/keygate-solana-policy/src/schema.rs · keygate/crates/keygate-core/src/receipt.rs],
)

#counterexample-box("What the echo guard misses", [
  The response guard withholds any reply containing 16 consecutive bytes of a guarded secret, in its raw form or in percent-encoded or JSON-escaped variants, across chunk boundaries. It does not catch base64 or hex encodings, case changes, compression, or an echo shorter than 16 bytes, a limitation to consider when choosing which providers the agent may reach.
], src: "keygate/SPEC.md")

A broker's `Begin` receipt records admission. A relay's stamp pays for access. The API proof can authenticate the reported answer. A separate consumer must check the computation and decide whether to release a tick. In the public channel policy `settled_freivalds_ok` is a caller-supplied flag. Give the release capability to the component that verifies the answer. #link(<ch-purchase>)[Chapter 21] follows a purchase through collection.
