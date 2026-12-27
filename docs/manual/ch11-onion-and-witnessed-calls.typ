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

= Onion routing, attested web exchanges and witnessed calls <ch-onion-zktls>

A shielded payment can still name its sender. A relayer that accepts the proof directly sees a TCP peer, an arrival time and a nullifier in the same request. The input note stays hidden. The relayer can still associate the public spend with the connection.

This chapter follows three questions. Which network participant can join those observations? Which facts about a private API exchange can another program check? What can somebody show of a credential that was issued to them for something else? The answers have different trust assumptions. A provider can still read a prompt sent through a relay.

== Why a perfect proof still leaks its sender

Consider a browser that posts a proof directly to a relayer over HTTPS. TLS hides the bytes from the coffee-shop router, but the relayer is one of the parties the user wants to hide from, and it holds the address, the timing, and the nullifier together.

A VPN or forwarding hop can stand between the browser and the relayer. The relayer now sees the proxy's address, but the proxy sees both the user and the destination, so the linking log has moved one machine over. A chain of proxies helps only if no single machine on the chain sees both ends and the packets themselves do not betray continuity. That is the onion-routing idea, and classical systems built on it run into three further problems.

Harvest now, decrypt later. A circuit set up with elliptic-curve Diffie–Hellman today is recorded by a passive adversary and decrypted when a large quantum computer exists. The setup messages carry the next-hop addresses, so the recording later reveals whole routes, years after the payments they carried. Anonymity that expires is a poor fit for financial history.

Active tagging. If an adversary controls the entry and the exit, it can flip one bit of a cell as it enters and watch for the corrupted cell at the exit. Unless every hop authenticates the whole packet before forwarding it, the bit flip is a perfect marker.

The return path. The relayer needs to send a receipt, error or settlement confirmation. If the request carries the client's address the reply can reach it, and so can anyone who reads the request. Mix networks answer this with single-use reply blocks (SURBs), pre-built return onions that the receiver uses without learning where they lead. In a post-quantum construction those blocks carry one lattice ciphertext per hop and run to kilobytes, which is too much to attach to every request.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let xs = (1.25, 4.55, 7.85, 11.15, 14.45)
    let names = ([*Client*], [*Relay* $R_1$], [*Relay* $R_2$], [*Relay* $R_3$], [*Relayer*])
    let subs = ([SDK], [entry], [middle, can mix], [exit], [worker key])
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
    content((7.85, 3.92), text(size: 7.4pt, weight: "bold", fill: rgb("#1f4e78"))[Forward: compact label-switched onion, `0` relay `ML-KEM` operations per compact cell])
    content((7.85, 0.72), text(size: 7.4pt, weight: "bold", fill: rgb("#7a4b1e"))[Return: affine `POLYVAL` reply compiled from a `180 B` `AffineSurbEnvelope`])
    let learns = (
      [knows the route, agrees three keys at setup],
      [sees the client address and $R_2$, not the relayer],
      [sees $R_1$ and $R_3$, can mix a cohort],
      [sees $R_2$ and the relayer, never the client],
      [sees exit, route kind, body and ticket],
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

`dregg-onion` (protocol tag `DRGHOR03`) answers the three problems with a three-hop circuit $R_1 -> R_2 -> R_3$ (@fig-ch11-onion-path), hybrid post-quantum key establishment at every hop, authenticated headers checked hop by hop, and a compiled reply path described in the next section. The SDK can run all three hops in one process. The library also has a TCP conveyor. A wallet using `solana-squared onion-gateway` takes a different path, a stream through two relays. The first sees the wallet's address, the second the destination. Neither alone reads the request. The node reads it without seeing the wallet's address. Two cooperating relays can join the ends.

=== Choosing relays and encapsulating to them

Before a client encapsulates anything to a relay, it needs to know the relay's key is genuine. A relay advertises itself with a `DRGRDSC1` descriptor holding its listen address, an inclusive validity interval, its hybrid KEM key, and two long-term verification keys. The descriptor is valid only if both a strict Ed448 signature (`114 B`) and a FIPS 204 `ML-DSA-44` signature (`2,420 B`, under a `1,312 B` key) verify over the same canonical body. A client must also know which signing keys to trust. Checking two signatures under keys supplied in the descriptor establishes possession of those keys.

The hop key is then established with one `SetupCapsule` per relay carrying a `1,088 B` FIPS 203 `ML-KEM-768` ciphertext and a `56 B` ephemeral `Decaf448` point, `1,144 B` in all (#link(<app-lattices-pq>)[Appendix C] covers the module-lattice side). `derive_pq_setup_key` hashes a domain tag, the relay's little-endian identifier, both component secrets, the capsule bytes, the hash of the relay's `ML-KEM` encapsulation key and its `Decaf448` public key.

Why bind the capsule itself? In the model of `OnionHybridKemGame.lean`, hold the secrets and the static keys fixed and vary the capsule. A function that ignores the capsule gives the same result. This is a statement about the inputs of the combiner. The model supplies those secrets. It makes no claim that two concrete `ML-KEM` ciphertexts have that property. The framed combiner's two theorems use finite counts. `hybrid_kem_ind_cca_of_mlkem` bounds the difference of the real and random counts by a component advantage and a random-oracle query term with the `Decaf448` secret public. `hybrid_kem_ind_cca_of_decaf448` exchanges the roles. Each bound is conditional on its component and oracle model.

=== What the relay keeps

A relay that answers a setup returns, in a `212 B` sealed reply, two forwarding segments and a pre-screen cookie key. Each forwarding segment is a `48 B` plaintext of five fields (`k_dir[32]`, `cohort_id[4]`, `t_start[4]`, `t_end[4]`, and `next_hop_id[4]`), sealed under the relay's own rotating symmetric key $S V_i$ into a `76 B` forwarding segment (`12 B` nonce, `48 B` ciphertext, `16 B` tag). In a full forward packet the client carries the sealed segment, and the relay opens it with $S V_e$ or the previous epoch's $S V_(e-1)$. The two segment keys occupy `64 B`. `rotate_sv` also rotates the onion keypairs, retaining the previous generation. For both packet formats setup puts a row in a bounded `PreauthTable` for the circuit, with its cookie, sealed segments and setup transcript hash.

In the full format each forward packet re-seals each hop's segment under a fresh per-tick `ML-KEM-768` encapsulation. The wire form of one hop's segment, `FS_wire`, is an `8 B` lookup id and an `8 B` cookie MAC, the `1,088 B` ciphertext, the `76 B` sealed header, and a `16 B` tag for a total of `1,196 B`. With a `16 B` Poly1305 tag $tau_i$ and `4 B` of flags a slot is `1,216 B`, and the three-slot header `AHDR_fwd` is `3,648 B`, or `3,672 B` on the wire with the tick, cohort, and IV prefix. To limit expensive lattice decapsulations, the relay checks the tick, looks up the circuit, verifies the MAC under its cookie and charges its decapsulation budget before running `ML-KEM-768`.

=== Tag-immune hops and replay filtering

Every hop authenticates before it transforms. The forward hop checks the ChaCha20-Poly1305 tag on the remaining slots and payload with associated data including the flags. The backward-precomputed padding a hop appends after shifting off its own slot is deterministic, so the client can precompute what each later hop will see and tag it. An honest relay rejects a packet whose authentication fails. The rejection comes before the hop records the packet's per-tick deduplication token, so a tampered copy cannot burn the slot of the genuine packet behind it.

Replays are filtered per tick. Each slot yields a 128-bit `slot_token_id` from a PRF of the hop key, direction and tick, and the relay keeps an exact `TickDedupSet`, an open-addressed table tagged with a generation counter, so advancing a tick ordinarily costs one increment. The table is cleared when the counter wraps. IVs are chained between hops, $"iv"_(i+1) = "BLAKE3"_"keyed" (k_("fwd",i), "IV" || "iv"_i)$ truncated to `12 B`, so successive links do not carry a common IV.

=== Compact circuits for streams

A `3,672 B` header per cell is the right price for a one-shot submission and the wrong price for a stream. Once a circuit is set up, the relay can find its cached sealed segment in `PreauthTable` by a lookup label that the client derives fresh for every hop, direction, and tick. The compact forward header (`CompactForwardPacket`, @fig-ch11-rulers a) is then `tick_id[8] || cohort_id[4] || iv[12] || ahdr[108]`, `132 B`, where each of the three `36 B` slots holds a `16 B` label, a `16 B` Poly1305 tag, and `4 B` of flags. The relay opens the segment without a per-packet `ML-KEM` operation. The label changes with each tick. The relay itself can associate successive labels with one cached circuit.

#rationale("Three hops and fixed cell classes")[
  One hop is a proxy. Two hops let the entry and exit, if they collude, match timing directly. Three hops allow an independently operated middle relay to mix traffic. In the batching design, `R_2` batches a cohort of `32`, `64`, or `128` cells, shuffles them with a Fisher–Yates permutation, and pads the batch with opaque cover frames built through the standard setup path. Cells come in fixed classes (`4 KiB`, `42 KiB` despite the name `Stream40KiB`, `64 KiB`, `512 KiB`), so size alone cannot distinguish payloads within a class. Class choice, timing, repeated identifiers and small cohorts still matter. More hops would add latency without removing a relay that sees an endpoint.
]

== Single-use blind reply blocks

The relayer must answer without learning where the answer goes. The full `SurbEnvelope` uses a return onion of three `1,280 B` backward slots (each a re-sealed `FS_wire`, a header MAC, a sealed authenticator, and flags), an IV, a `32 B` end-to-end reply key, and an `8 B` reply length, `3,892 B` in all. Embedding nearly four kilobytes in every request frame is the blowup the compact path was built to avoid.

=== Compiling the return onion

The `AffineSurbEnvelope` replaces the per-hop lattice material with something the relayer can evaluate but not interpret. Consider what a relay does to a backward packet in compact mode. Hop $i$ reads its `16 B` label, finds its cached segment, and checks one `POLYVAL` tag per MAC lane using
$ T_i = "POLYVAL"_(h_i)("prefix"_i || "tail"_i || "payload") plus.o b_i, $
where the 64-byte prefix binds the domain, tick, cohort, direction, mode, widths and label. The hop derives $h_i$ and $b_i$ from its backward key, setup transcript, mode, tick, cohort and payload length. If the tag holds, the relay shifts off its own slot, XORs the remaining two slots and the payload with a ChaCha20 keystream from the same backward key, and appends a derived dummy slot.

Every one of those transformations is XOR with a value the client can compute, and `POLYVAL` over equal-length inputs is XOR-linear. So the client can run the whole backward journey once, offline, with an all-zero payload and all-zero tags, record what each hop would see, and fold everything that does not depend on the real reply into one constant per hop given by
$ v_i = q_i plus.o b_i plus.o "POLYVAL"_(h_i)(C_i^0), $
where $C_i^0$ is hop $i$'s view in the zero simulation and $q_i$ is the keystream mask that lands on that hop's tag lane. For each MAC lane the relayer receives a pair $(h_i, v_i)$ and computes
$ T_i = v_i plus.o P_(h_i)(E_i (X, T_(i+1), ..., T_2)), $
with $X$ the encrypted reply and $E_i$ placing the later tags where hop $i$ will find them. Because $T_1$ depends on $T_2$'s position and $T_0$ on both, the relayer compiles the tags in strict reverse travel order $2 -> 1 -> 0$. The initial labels are pre-masked with the downstream keystreams, so each one decrypts into the real lookup label exactly when it reaches its hop. The relayer never sees a relay keystream, a routing key, or an inner label.

#pseudocode("Relay handling of one affine reply hop (process_affine_backward_inner)")[
  fn backward\_hop(pkt, dedup):\
  #h(1.2em);(fs, circuit, transcript) = open\_compact\_label(pkt.slot[0].label, dir = 1, pkt.tick)\
  #h(1.2em);require pkt.cohort == fs.cohort and fs.t\_start <= pkt.tick < fs.t\_end\
  #h(1.2em);token = derive\_tick\_slot\_token(fs.k, dir = 1, pkt.tick)\
  #h(1.2em);if dedup.contains(token): reject DuplicateSlotInTick\
  #h(1.2em);(h[], b[], stream, dummy) = derive\_affine\_bwd\_hop(fs.k, transcript, pkt)\
  #h(1.2em);prefix = affine\_c\_prefix(pkt.tick, pkt.cohort, mode, len(payload), pkt.slot[0].label)\
  #h(1.2em);ok = true\
  #h(1.2em);for j in 0 .. macs:\
  #h(2.4em);ok &= ct\_eq(POLYVAL(h[j], prefix, tail, payload) xor b[j], pkt.slot[0].tag[j])\
  #h(1.2em);if not ok: reject ActiveTaggingRejected   \/\/ before insertion or recording use\
  #h(1.2em);dedup.insert(token)\
  #h(1.2em);record\_compact\_use(circuit, pkt.tick)\
  #h(1.2em);slots = slots[1..] ; ChaCha20(stream).xor(slots[0..2] ++ payload)\
  #h(1.2em);slots.append(dummy) ; forward to fs.next\_hop
]

=== Wire layout and single use

The 1-MAC envelope (@fig-ch11-rulers b) is three `16 B` initial labels, three `32 B` evaluation keys $(h_i, v_i)$, the `32 B` reply key, and the `4 B` cohort identifier for a total of `180 B`, `21.6` times smaller than the full envelope. The reply it produces carries a `108 B` header, a `12 B` `(tick_id, cohort_id)` prefix and three `32 B` slots of label and tag. The 2-MAC variant carries two independent keys and tags per hop, giving `276 B` of envelope and a `156 B` reply header. The source rates only the 2-MAC form at full 128-bit classical integrity against multi-attempt forgery bounds for degree-$d$ polynomials. The 1-MAC form gives up that margin to save `96 B` per request.

Use each reply ticket once. Two uses would repeat the per-hop evaluation keys and labels. Rust prevents accidental reuse because `try_seal_reply` takes the envelope by value, and a doctest marked `compile_fail` checks that a second call does not type-check. The end-to-end layer uses a synthetic-IV AEAD, so repeating the same sealing step with identical inputs reproduces the same bytes. A saved copy of a ticket can still be decoded twice. Decoding refuses an all-zero `POLYVAL` key, the one key that would make a tag independent of the payload.

#example-box("Byte-level trace of a blind submission")[
  Alice's SDK client holds an established compact circuit in cohort `7` and wants to submit a `JoinSplit` with a reply cell of the default width, `reply_payload_len = 2,048`. `build_affine_surb_envelope` returns the ticket and keeps the matching `AffineSurbState` locally. The ticket has four fields.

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
  caption: [Three wire layouts on the blind submission path, with real byte offsets above each boundary (field widths are not to scale). The `180 B` ticket replaces a `3,892 B` return onion. The constants $v_i$ account for each relay's transformations on a zero reply.],
) <fig-ch11-rulers>

#counterexample-box("Unpadded replies reveal the outcome", [
  Suppose the relayer sealed its answer at its natural length. It might return a short refusal for a `JoinSplit` whose Merkle root is stale and a longer receipt for one that settled. Every relay forwards the reply, and $R_1$ also knows which client address the circuit belongs to, so $R_1$ learns whether that client's payment succeeded without breaking any cipher. The padding function closes this by giving each reply the width requested in its frame, a length prefix followed by the body and zeros, and by refusing any cell wider than `2,048 B`. The matching unpadding function refuses non-zero trailing bytes, so the padding cannot carry a side channel of its own.
], src: "dreggference-sdk/src/dreggfi_router.rs")

== The blind relayer ingress

The relayer side of the path is `OnionBlindRelayerIngress` in the DreggFi router. The first byte after the magic selects `JoinSplit` (1), `CoReceiptSwap` (2) or `PqtlsnFiatCoReceipt` (3). The worker opens the sealed body before dispatch. The SDK callback receives only the route and body. A process that hosts several hops or also accepts the initial HTTP connection has more information than the callback.

`decode_onion_blind_frame` validates everything that sizes an allocation before any handler runs. It checks the magic, the route byte, and the mode byte (only `180 B` and `276 B` tickets are accepted). It requires the reply length to lie between `20` and `2,048` bytes and the request length to match the decrypted payload exactly. Finally it checks that the ticket's cohort identifier equals the forward packet's, so a ticket lifted from one cohort cannot steer a reply into another. A sliding window remembers a replay even after other ticks intervene. The gateway records a `TurboSHAKE` digest of `("DRG/ONION-WS-DEDUP/v1", tick, cohort, sealed bytes)` for every worker-sealed payload, keeps the highest tick and up to `64` earlier ticks (`ONION_REPLAY_WINDOW_TICKS`), caps each tick at `4,096` digests, and rejects anything older than the window outright. A full round trip, `process_blind_3hop`, unwraps three hops, calls the handler, pads, seals into the ticket, and routes the reply back through $R_3 -> R_2 -> R_1$.

== Paying relays without naming the client

Relays carry traffic for strangers, and the obvious way to pay them breaks the anonymity they provide. If one account funds all three hops, each relay learns an identifier the others also see, and three colluding relays, or one relay and a chain analyst, can join the hops by that identifier.

`relay_pay` (`DRGRPAY1`) gives the client one independent `DTIK0001` PayWord chain per relay, each meant to be funded from its own anonymous escrow, so the three relays of a circuit see three unrelated `(tab_id, allowance_id, chain_id, pay_root)` tuples. `CircuitHopPayer::new` refuses to build a circuit payer in which any identifier repeats across hops. The pay session handle is `BLAKE3_keyed(k_h, "DRGHOR03/RELAY_PAY_SESSION/v1")` under the circuit's forward key for hop $h$. It stays off forwarded cells. The operator must check the escrow and its terms before opening a paid session.

Metering is a credit window. One tick pays for `cells_per_tick` cells of one class. The relay forwards while `forwarded - paid <= max_unpaid_cells` and refuses the next cell otherwise, including before the session is opened, since an unopened session has paid for nothing. A tick is a `108 B` frame checked with one Keccak-256 permutation per chain step and carried to its relay in a `140 B` envelope (the `32 B` session handle plus the frame). That envelope must itself reach a middle or exit relay through a circuit, never directly from the client's address. After verifying a tick the relay holds a `108 B` `DVCH0001` voucher for the highest tick it has verified. Collection depends on the funding agreement and claim window in #link(<ch-custody>)[Chapter 12].

#example-box("Credit window for an exit relay")[
  Take terms of `cells_per_tick = 16` and `max_unpaid_cells = 48` for `4 KiB` cells (the numbers are chosen for the example, `RelayPayTerms::new` only requires `cells_per_tick > 0` and `max_unpaid_cells >= cells_per_tick`). After the client releases tick `3`, `paid = 48`. The relay forwards cells `1` through `96`. Cell `97` would leave `49` unpaid and is refused with `UnpaidLagExceeded`. When tick `4` arrives the relay hashes it once to reach tick `3`'s preimage, sets `paid = 64`, and resumes. A client that walks away mid-stream has cost the relay at most `48` cells, and the relay settles with its single voucher for tick `4`.
]

The same unlinkability goal shapes the admission credentials. `DRGSTMP2` bandwidth stamps are relay-bound bearer tokens backed by a Lean-emitted circuit (depth-16 `TurboSHAKE256` Merkle membership plus a deterministic nullifier) and tier-distinct `ML-DSA-44` batch-root signatures, with an exact 400-bit nullifier table at the relay. A verified stamp is an Authmesh grant from the tier's mint, scoped to one relay's bandwidth in one epoch, permitting its tier, with a slice of ticks; the relay decides it with the same compiled kernel decisions as every other Authmesh consumer. A relay can admit a circuit for an epoch, or a single packet, without learning from the stamp who bought it. The mint can tell, if it keeps what it signed: the root is shown, and the mint signs its tree as it stands for each buyer who asks, so two buyers share a root when both ask for membership at the same tree state. Issuance does not wait for a batch to close.

#block(breakable: false, spec-card(
  "dregg-onion three-hop transport and blind relayer ingress",
  tag: "DRGHOR03 / DRGON1 / DRGRPAY1",
  purpose: [Carry a client's submission to a relayer and the relayer's reply back without any single relay or the relayer seeing both the client's address and the request, under harvest-now-decrypt-later and active tagging adversaries.],
  inputs: [Conjunctively signed `DRGRDSC1` descriptors for three relays, per-hop `1,144 B` hybrid `SetupCapsule`s, per-tick compact forward packets (`132 B` header), a `180 B` or `276 B` `AffineSurbEnvelope`, per-hop `DTIK0001` ticks in `140 B` envelopes.],
  outputs: [A `DRGON1` frame delivered to the relayer with route kind and body only, a fixed-width reply with a `108 B` or `156 B` header, one `DVCH0001` voucher per relay.],
  law: [Each relay keeps two `32 B` segment keys and per-circuit pre-screen state. Tags are checked before transformation or marking the token spent. Each ticket seals one reply of the agreed width. Hop payments use independent identifiers.],
  refusals: [Failed pre-screen cookie, Poly1305 or `POLYVAL` tag, duplicate slot token in a tick, tick outside `[t_start, t_end)`, cohort mismatch, all-zero `POLYVAL` key, reply length above `2,048 B`, duplicate digest at a retained tick, unpaid lag beyond `max_unpaid_cells`.],
  proof: [DragonsBreath/OnionHybridKemGame.lean (framed combiner IND-CCA under either component, `DRGBLND1` data/cover link game) · onion/crates/dregg-onion/src/{hornet,relay\_pay}.rs · dreggference-sdk/src/dreggfi\_router.rs],
))

#counterexample-box("Unframed combiners and nonce-free hellos", [
  Two equalities in the Lean model explain the framing. For distinct capsules with the other inputs held fixed, the unframed combiner has equal outputs. Its Boolean example counts two matches in the real case and one in the random case. If a session derivation ignores the nonce, changing that nonce with the same secret and time leaves the key unchanged. The packet setup binds the capsule. The separate `DRGBLND1` stream binds each hello's nonce and clock in `session_secret`.
], src: "DragonsBreath/OnionHybridKemGame.lean")

== What an attested web exchange establishes <sec-attested-web>

A game agent asks an API for a move. Alice wants to keep her credential and the current position private from the verifier. She also wants a public rule to check which model she asked for and how many tokens the service reported. Bob cares about two further facts. Did the position actually come from this turn, and did the model really compute the move?

=== Why the record needs a witness

A service that fetches the page for Alice must be trusted with both the credential and the answer. If Alice fetches it alone, she can prove that a TLS record opens under a session key. Her client also knows the server traffic key and can construct records with valid tags. To establish provenance, another participant must bind the server traffic before Alice can construct it.

The native `pqtlsn` protocol makes the TLS client a joint computation. The workshop checks a native receipt directly. A separate session verifier checks a quorum attestation and two record proofs against a deferred transcript. Their witnesses differ. Follow the native receipt first.

=== Native PQTLSN and the request path

For a shared TLS 1.3 handshake, the seats jointly derive secrets, check the server flight and commit to records. The verifier needs independent seat keys, a minimum threshold, the expected host, time interval, group policy, context and certificate roots. A post-quantum key exchange can still use a classical WebPKI certificate signature. `ReceiptExt::verify_chain` checks the carried chain under the verifier's chosen roots.

A relayed receipt binds a response commitment in the signed statement. A deferred native receipt needs the application's own previously fixed commitment through `verify_committed`, along with its response check and whether the response crossed its limit. Require `response_bound` and check message completeness separately. Check `peek_resistant` if reading a result before committing would let the prover choose which outcomes count.

First inspect who sealed the request, then who held the server connection. The request modes here come from `pqtlsn-mpc/src/keyupdate.rs` in the external `pqtlsn` repository at `296709103a`, the revision pinned in `Cargo.lock`. A joint request keeps the selected private spans inside the computation. For a long public tail, `RequestSplit::KeyUpdate` encrypts the private head under the first client traffic secret and derives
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

The separate `panzk_zktls::session::verify_session_exchange` takes one application record in each direction at sequence zero, using TLS 1.3 ChaCha20-Poly1305 and HTTP/1.1. Its verifier authenticates the committee and transcript, and checks the pinned server name and timestamp bounds. An older bridge, `pqtlsn_bridge.rs` at revision `dd41568750`, also checked an engine policy and allowed subsets of `MLKEM768`, `MLKEM1024` and `X25519MLKEM768`. Its Messages fixture used `MLKEM1024`.

The prover knows a handshake secret. Each record proof binds the relevant key schedule, direction, nonce, ciphertext and tag to the endorsed handshake and a common transcript digest. The verifier checks the framing that locates the body, including the method and target on the request side. Hidden header values must be printable. The response claim selects a value by structural JSON path. The verifier sees the public template and the lengths of redactions.

The native `pqtlsn-receipt/6` path keeps the handshake secret shared. `pqtlsn_receipt::verify_receipt` here takes a shared handshake and a relayed release with signed record commitments. It checks the signed threshold. A verifier requiring a higher minimum must check it separately. For a witnessed call, `witness` takes the records and both disclosed application secrets from that verified receipt.

=== Where did the private words come from?

A consistently repeated game ID could belong to another turn. A response reporting three tokens leaves the actual model execution, legality of the move and authority to play it open.

If both computations share a proof, bind the prior turn's four ID bytes and eight text bytes to their first occurrences with 96 bit equalities. Across independent proofs, the producer can certify a salted commitment to those bytes and the public instance and turn. The consumer must open that very commitment inside the record proof. Choose a fresh salt and retain the opening until the consumer has proved its part. The public export links the two receipts.

The standalone experiment `docs/notes/request-origin.rs` for the old bridge uses the `MSG4+8v1` word schema and a 48-byte export. The ID padded to one word, the text, instance and turn occupy four words. The extra wiring costs 969 trace words, 955 word rows and 1,024 bit checks before padding. A synthetic producer and plaintext gave one match and eight refusals. This exercises the proposed constraints. A certified producer, integrated TLS proof and delivery check remain separate work. Even a correct opening permits reuse of an older identical exchange unless a fresh challenge also reaches the authenticated request.

=== Making the quote mandatory <sec-delegated-quote>

In the Bushel quote test, the pinned request is `POST /v1/quote` for mint `SOL`. The side occupies a three-byte private slot. Verifying that body template here requires the disclosed client secret, so the receipt checker can read the side. The response path `quote.price_e6` must yield the bytes `187420000`. Those terms place no arithmetic constraint relating that price to a settlement of 350. The host needs an additional approval for the exact action.

+ Register the signed oracle terms. Call `require_delegated_oracle` with the independently expected digest, payer and exact object. Registration supplies a verifier. The requirement makes the condition mandatory across clear links, local slots and folded grants. Multiple conditions accumulate. The owner's own calls follow a separate rule.
+ Compute `SignedCall::action_digest` over caller, root, target, sequence and operation. This excludes evidence so the notary can sign a token binding the action, subject, scope, expiry and nonce together with the transcript commitment.
+ Include that evidence in the call message before the holder signs and proves it. The host checks the transcript and action binding, then consumes the approval on acceptance. It keys spent approvals by `(verifier, nonce)` across that verifier's caveats.

In the fixture, missing evidence, an unbound token and a fresh holder proof for 351 with the authorization for 350 all fail. The original 350 succeeds once. #link(<sec-folded-restart>)[Chapter 12] follows the receipt through a restart. The Lean result in `DelegatedOracle.lean` begins with a verified authorization context. It proves attenuation and consumption properties under that premise.

#spec-card(
  "pqtlsn receipt and Bushel oracle",
  tag: "pqtlsn-receipt/6",
  purpose: [Check an agreed request and response predicate, read from a pqtlsn notary's own receipt, as a condition of one delegated operation.],
  inputs: [Pinned seat keys (the SHA3-256 of each ML-DSA-87 key, seat by seat), certificate roots, allowed groups and engine policy, host and time bounds, method and target, body policy, response path and expected bytes, and the signed discharge.],
  outputs: [A verified receipt and the caveat's terms read from it. The host decides whether the operation is authorized and records consumption.],
  law: [The seats' signed statement commits to both record lists and to both traffic secrets. A disclosed secret opens records only after it matches its commitment. A required approval binds one action.],
  refusals: [Other seat keys, fewer signatures than the signed threshold, an inadmissible group, a changed record, wrong target, wrong response value, expired or spent approval.],
  proof: [panzk-zktls/src/pqtlsn\_receipt.rs (pqtlsn's `pqtlsn-wire` types) · panzk-zkvm/src/{zktls\_oracle,bushel\_host}.rs],
)

For the native receipt caveat, payment and domain checks here, the verifier opens the whole response under the disclosed server secret. The witnessed-call proof (#link(<sec-witnessed-call>)[below]) is about a plaintext that stays hidden. These receipt checks do not accept that proof. A separate test makes and checks one on recorded sessions.

#counterexample-box("Checking a payment claim", [
  A maker's `PqtlsnFiatPaymentSpec` fixes a server and public request prefix, a status, a reference, a recipient IBAN hash, a currency and minimum cents. The SDK's `verify_fiat_payment_receipt` verifies the receipt under the pinned seats and reads those fields from the response the receipt opens. In `dreggfi_onion_and_pqtlsn_fiat_e2e.rs` an SDK handler checks a fixture receipt and matches its signed fact to the discharge before local settlement. The old Devnet daemon is gone. This test alone establishes no collection from a live escrow.
], src: "dreggference-sdk/src/dreggfi_router.rs · panzk-zktls/src/pqtlsn_https.rs · dreggference-sdk/tests/dreggfi_onion_and_pqtlsn_fiat_e2e.rs")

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

Registration requires a proof of possession. Under the context `DRGNDID1`, the new Ed448 key signs the domain string `"DRGNDID1/POP"` followed by the `operator`, `pq_root`, `x448_pk`, and `mldsa44_pk_hash` fields. Rotation signs `"DRGNDID1/ROT"` together with the program, the operator, the current `generation`, the previous and new Ed448 keys, the new post-quantum root, X448 key and receipt-key hash, so a rotation message cannot be replayed at a later generation. `slashable_keys_at(slot, ...)` matches evidence first against the current key set and then against the replaced one while its window is open, which closes the rotate-to-escape route without letting old keys convict forever. Off chain, the same identity appears as a `DRGNODE1` `NodeDescriptor` (`309 B` signed body, `423 B` on the wire) whose role mask has bit `1 << 5` set for onion relays.

== Proving a call without opening it <sec-witnessed-call>

A receipt whose reader opens the response has shown the reader the response. An agent that buys an answer from a model may owe the public a proof that the call was made, under which rules and for how much, and owe the user silence about what was said.

`PanZk.WitnessedCall` proves both directions of a notarized session in one book of the SemVM. The statement is what a verifier has: the notary's signed statement, the server's name, the records' commitments, the layout of the request, and the values that are to be shown. `call_holds` starts from the book semantics, a well-formed check, the right entry, empty carry, success and the expected settled root. It gives a witness or a hash exception among the inputs used, either a collision or a sponge output of four zero words. Seat signatures are checked separately. The witness establishes the following facts.

+ The request's plaintext, under the session's key, is the template with its holes filled. The literal bytes are public. A hole is shown, committed, or hidden, and the credential's is always hidden.
+ The filling cannot break out. The body is rendered from the template with strings escaped, and parses back to the same tree with the same members.
+ The server stream ends in `close_notify` and carries one HTTP/1.1 response with status 200, framed by chunks or by its length. It is a stream of events or one JSON document.
+ The shown values stand at the paths that the template names.

#example-box("A prompt that tries to add a member")[
  The chat template in `WitnessedCall/Example.lean` has the model and `max_tokens` as literals, with holes for the system prompt and user message. The system prompt contains quotation marks, a control byte and text that looks like an extra `tools` member. Rendered with escapes it is one string. Lean checks that the filled body parses with the same six top-level members and that the system prompt reads back exactly.
]

What does it cost? `witnessed_run` proves four recorded calls together, with up to 4 KiB each way per call under `SHORT_TOOL_TURN`. On 24 December 2026 the integrator on a busy machine recorded 71 seconds to prove that run, 13 seconds with the sizes shown and 336 seconds under the larger `AGENT_TURN` limits (revision `27141c6655`). Hiding the sizes means filling the tables to public bounds.

=== A tool call as a record

An agent makes calls under capabilities. A `Capability` is one call shape of one server: the template, the holes that it fixes itself, the slots that the caller fills, how the response is read and what a call costs. Authority over it is an Authmesh grant, scoped to the whole host or to that shape alone.

`callClause` returns nothing for an admitted call and otherwise the first failed clause. The desk also checks the presentation, discharges and meter. A refusal records its clause without releasing a credential. The journal cell orders the records by sequence number and publishes their digests and clause words. A witness error after admission leaves no such record and refunds the price. In a sealed journal each witnessed record has a witness (`sealed_witnessed`). Given a 32-byte run id, fewer than $2^(64)$ witnessed calls and opened contexts, equal statements at two places imply the same place or a chain hash collision (`sealed_once`).

What stands between the agent and the credential is the host that fills the hole. It must keep the credential to itself. No proof here says that it does.

== Showing a credential that was not made for this <sec-standard-vc>

A state issues driving licences to phones, signed as ISO 18013-5 says. A bank issues an SD-JWT. Neither has heard of zero-knowledge proofs, and neither will change its signature. A venue wants to know that a visitor is over 18 and has not been here today.

The visitor could show the licence. That shows the name, and the issuer's signature, which is the same everywhere. `StandardVc` proves instead that a licence exists with these properties.

Lean emits a circuit for each format from a common definition. What differs between issuers is a *template*, given as public words: which bytes of the signed text are literal, and where the holes are. The circuit checks that the text agrees with it at every literal byte. It checks that the digest of each opened claim is written in the signed text, that the numbers and dates it reads lie in the ranges asked for, and it reads the holder's key (`core_sound`). Two ECDSA verifications stay outside, in a circuit made for the curve: the issuer's on the text's digest and the holder's on the venue's challenge. Rust links the shared bits by a MAC. `presentation_sound` assumes the P-256 group law, injective packing, both signature circuits and matching links.

#manual-table(
  (96pt, 1fr, 1fr),
  [*Output*], [*Made of*], [*Used for*],
  [Scope tag], [The schema, a blinding factor and the venue's non-zero scope.], [One act a credential a scope. A book takes each tag once (`Book.act_twice_refused`).],
  [Port], [`DRGLINK/BUS/v1` over the attribute leaf, holder and terms, salted.], [Another proof can say "the owner of this note is who showed that credential".],
)

Where does the blinding factor come from? If the holder chose it, each choice would give another tag, and one licence would enter a hundred times. It comes from a hash of 32 bytes at the salt position in the first opened claim and the holder's public key. The comparison fixes the forms, the signed document and that first claim.

#counterexample-box(
  "One person, ten tags",
  [An issuer hands out ten copies of one licence, with ten salts and ten keys, so that a visitor can show a fresh one each time. Each copy has its own tag. The proof is right about each: this credential has not been here today. It never said "this person". A venue that needs that must have it from the issuer.],
  src: "panzk-zkvm/src/standard_vc.rs",
)

For these ES256 credentials the issuer's signature still relies on P-256, whatever the security of the proof. #link(<sec-credentials>)[Chapter 12] has credentials made of hash trees and lattice signatures. The circuit checks bytes. For well-formed, readable templates, `json_meaning` and `item_meaning` show how the JSON document or CBOR item reads back with the values in its holes. With disjoint cells and two credentials satisfying the same request, `lengths_hidden` gives identical public words outside the pseudonym and port. The cell widths are public.
