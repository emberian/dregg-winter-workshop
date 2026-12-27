#import "_style.typ": *
#import "_diagrams.typ": *

// Inline code inside vector figures uses a small mono face instead of the body-size raw box.
#let fig-raw(body) = {
  show raw.where(block: false): it => text(font: "DejaVu Sans Mono", size: 6.1pt, it.text)
  body
}

= Real-time worlds and telemetry <ch-worlds>

Consider two workloads with no natural stopping point. A multiplayer world may tick a thousand times a second for as long as anyone is playing. A power meter on a datacenter feeder reports every interval of every epoch for years.

From time to time someone outside that loop needs to rely on it. Did a player earn the bounty? Did a meter stay inside its envelope? We will follow each answer from the computation that produces it to the party that can act on it.

== Kilohertz worlds with causal Silent-VOLE

A fixed-step simulation reads inputs, solves for contact impulses, updates positions and publishes state. The workshop's arcade game Flappy DREGGon runs at `60 Hz` in WebAssembly. For a rigid-body or haptic loop, consider targets from `240 Hz` to `4 kHz`. At `1 kHz` the whole budget for a frame is one millisecond.

=== Three designs that fail

The first design trusts each client to report its own position. That is how teleport and wall-clip cheats are born: the client simply reports a position it never reached. The second design makes the server authoritative. If all it publishes is a verdict, the sponsor of an on-chain bounty has to trust the operator's account of who cleared the dungeon. The third design is the one a proof-system engineer reaches for: prove every frame with a succinct argument.

Give a frame at `1 kHz` to a prover that takes `34.9 ms` per proof, the time the December 14 atlas reports for a `Qrom128` Flappy DREGGon *run attestation*. Nearly 35 frame periods would pass before the first proof arrived. This is a comparison of budgets. The attestation and a physics step check different relations, and the figure is historical.

The workshop separates the two jobs (@fig-vole-stream). In the streaming session the parties use correlated randomness to check ticks. They can export a non-interactive checkpoint committing to a summary of the session. Flappy uses its own receipt, which includes the session root. What can a spectator learn from a commitment to a game they never saw? The bounty example shows why the answer depends on the checks the spectator performs.

=== Preparing correlations offline

The live check uses vector oblivious linear evaluation, introduced in #link(<appB-qrom-vole>)[Appendix B.4]. Every private witness bit $x$ carries an information-theoretic MAC over the extension field $E = "GF"(2^320)$:
$ M_x = K_x + Delta dot x, $
where the prover holds $(x, M_x)$, the verifier holds the key $K_x$, and $Delta$ is one 320-bit verifier secret for the session. Addition in $E$ is XOR. For a linear gate the prover adds MACs and the verifier adds keys without communicating. Each multiplication $z = x y$ contributes two coefficients to the prover's opening. The verifier checks an aggregate of the gates at $Delta$, folded with powers of a challenge (`[YSWW21]`).

The parties need a correlation $(x, M_x, K_x)$ for each private bit. Supplying them one by one over the network can cost more bandwidth than the moves of a small game. Silent-VOLE (`[BCG+19]`) aims to expand short seeds locally. In `streaming_vole.rs` one setup routine prepares *both* parties' base material. It uses punctured `Half-Tree` GGM trees (`[GYW+23]`). Each internal node derives its left child with one tagged `TurboSHAKE128` call and sets the right child to $"parent" xor "left"$, saving a second call. A sparse dual-LPN expansion mixes base correlations and tree outputs. For sequential ticks a double-buffered ring holds the results. A background thread refills it on native targets. WebAssembly refills on demand. With scratch space and packets sized in advance, the arithmetic can reuse its buffers without looking ahead or building Merkle trees.

The ring serves four kinds of correlation under the same $Delta$. Scalar bit-VOLEs authenticate 64-bit word logic and shifts. `Rmfe96_320` packed VOLEs pack 96 independent boolean lanes into one 40-byte element of $E$ through a reverse multiplication-friendly embedding $phi: "GF"(2)^96 -> E$, so one QuickSilver check proves 96 parallel ANDs at once. Kernel remainders $r$ with $psi(r) = 0$ absorb the cross terms that the embedding introduces. Finally, fresh one-time pads $(u^*, v^*)$ with $q^* = v^* + u^* Delta$ hide the aggregate that each tick reveals.

#pseudocode("One immediate word tick in sequence (schematic)")[
  \/\/ prover, at sequence number seq\
  (x, M), (u\*, v\*) := take correlations for this tick\
  d := w xor x  #h(1.2em);\/\/ w = this tick's witness bits\
  gamma := H(session, root, seq, state, circuit, public IO, d)\
  acc := (0, 0)\
  for each gate check in Horner order:\
  #h(1.2em);acc := gamma · acc + coefficient pair for this check\
  (A0, A1) := acc + (v\*, u\*)  #h(1.2em);\/\/ fresh pad\
  send seq, state digest, d, opening commitment and (A1, A0)\
\
  \/\/ verifier, on packet arrival\
  stage bitmap.consume(seq) and correlations, check order\
  shift keys to the real wires using d and Delta\
  recompute gamma and fold the same checks over K into B\
  if A0 + A1 · Delta == B + q\*: commit staged state, else reject
]

#invariant-box(
  [Causal tick soundness over $"GF"(2^320)$],
  [Fix $M$ gates and the pad before the challenge. If the gates hold, honest openings pass for every $(gamma, Delta)$. If any gate fails, fix any reply function of $gamma$ alone. For each $gamma$ that leaves a nonzero batched error, at most two values of $Delta$ accept. With uniform $Delta$ that is at most $2^(-319)$. Across all pairs $(gamma, Delta)$ at most $(M + 1) dot 2^320$ accept. For aggregates satisfying the same verifier equation at fixed $Delta$ and $q^*$, a uniform mask gives exactly the simulator's distribution (zero error in the relational Hoare logic of Appendix B).],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean (causal_vole_quicksilver_tick_sound, causal_vole_tick_mask_hiding, committed_transcript_fixes_gates_before_gamma)",
)

The counting theorem starts with fixed gates. Its transcript lemma takes the gates as a function of an already fixed payload. The hiding theorem assumes uniform masking. Neither establishes the distribution of a running session's challenges and correlations. Chapter 16 records the gap for LPN expansion. The same Lean file illustrates why a pad must be fresh.

#counterexample-box(
  "Reusing a pad exposes the difference of two aggregates",
  [Suppose a buggy prover masks ticks $t_1$ and $t_2$ with the same pad $u^*$. The verifier receives $tilde(a)_1 = A_1^((t_1)) + u^*$ and $tilde(a)_2 = A_1^((t_2)) + u^*$. Adding them cancels the pad and yields $A_1^((t_1)) + A_1^((t_2))$, the exact XOR difference of two private aggregates, and the file proves that this difference is nonzero whenever the two aggregates differ. Each tick in this scheme takes its own pad.],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean",
)

#figure(
  fig-raw(cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let blue = rgb("#1f4e78")
    let green = rgb("#2f6b3c")
    let brown = rgb("#7a4b1e")

    // ---- Offline gear: Half-Tree GGM seed tree ----
    rect((0, 4.55), (5.6, 7.55), radius: 0.12, fill: rgb("#f5f8fc"), stroke: 0.7pt + blue)
    content((2.8, 7.25), text(size: 8pt, weight: "bold", fill: rgb("#163857"))[Offline gear: `Half-Tree` GGM])
    let node-at(p, lbl, f) = {
      circle(p, radius: 0.2, fill: f, stroke: 0.6pt + luma(60))
      content(p, text(size: 6.2pt)[#lbl])
    }
    line((2.8, 6.55), (1.6, 5.9), stroke: 0.6pt + luma(80))
    line((2.8, 6.55), (4.0, 5.9), stroke: 0.6pt + luma(80))
    for (px, cx) in ((1.6, 1.0), (1.6, 2.2), (4.0, 3.4), (4.0, 4.6)) {
      line((px, 5.9), (cx, 5.25), stroke: 0.6pt + luma(80))
    }
    node-at((2.8, 6.65), [$s$], rgb("#dbe7f3"))
    node-at((1.6, 5.9), [$L$], white)
    node-at((4.0, 5.9), [$R$], white)
    for cx in (1.0, 2.2, 3.4, 4.6) { node-at((cx, 5.2), [], rgb("#eef4fa")) }
    content((2.8, 4.8), box(width: 5.2cm, align(center, text(size: 6.5pt)[
      $L = "TS128"("iv", "tag", s)$, $R = s xor L$
    ])))

    // ---- Ring buffer ----
    rect((6.3, 4.55), (10.3, 7.55), radius: 0.12, fill: rgb("#f3faf4"), stroke: 0.7pt + green)
    content((8.3, 7.25), text(size: 7.6pt, weight: "bold", fill: rgb("#1e4d28"))[Double-buffered VOLE ring])
    for i in range(6) {
      let x0 = 6.6 + i * 0.58
      rect((x0, 6.15), (x0 + 0.5, 6.7), fill: if i < 3 { rgb("#d6ecd9") } else { white }, stroke: 0.5pt + green)
    }
    content((8.3, 5.65), box(width: 3.6cm, align(center, {
      set par(justify: false, leading: 0.42em)
      text(size: 6.5pt)[sequential mode · dual-LPN expansion\ $M_x = K_x + Delta x$]
    })))
    content((8.3, 4.85), text(size: 6.5pt, fill: luma(60))[bit · `Rmfe96_320` · kernel · pads])
    line((5.6, 6.05), (6.3, 6.05), stroke: 0.9pt + blue, mark: (end: ">", fill: blue))

    // ---- Checkpoint target (top right) ----
    rect((11.0, 4.55), (15.6, 7.55), radius: 0.12, fill: rgb("#fdf8f2"), stroke: 0.7pt + brown)
    content((13.3, 7.25), text(size: 8pt, weight: "bold", fill: rgb("#5c3612"))[Session checkpoint])
    content((13.3, 5.75), box(width: 4.3cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 6.7pt)
      [1. `freezeCheckpoint` requires\
       #h(1em)`pending = []` in the model.\
       2. `MicroVoleith` seals a summary.\
       3. A live verifier compares its state.]
    }))

    // ---- Tick timeline ----
    content((0.3, 4.2), anchor: "west", text(size: 7.4pt, weight: "bold")[Hot gear: one masked tick per frame])
    line((0.2, 2.6), (15.4, 2.6), stroke: 0.6pt + luma(120), mark: (end: ">", fill: luma(120)))
    content((15.0, 2.85), text(size: 6.5pt, fill: luma(80))[time])
    for i in range(12) {
      let x0 = 0.5 + i * 1.22
      let f = if i < 8 { rgb("#eaf0f6") } else { rgb("#fff8e6") }
      rect((x0, 2.8), (x0 + 0.95, 3.45), radius: 0.06, fill: f, stroke: 0.55pt + blue)
      content((x0 + 0.475, 3.12), text(size: 6.4pt)[$t_(#(i + 1))$])
    }
    // ring feeds ticks
    line((8.3, 4.55), (8.3, 3.5), stroke: (paint: green, thickness: 0.8pt, dash: "dashed"), mark: (end: ">", fill: green))
    content((8.45, 3.85), anchor: "west", text(size: 6.3pt, fill: green)[1 set per tick])

    // windows (braces drawn as brackets)
    let bracket(x0, x1, lbl, col) = {
      line((x0, 2.45), (x0, 2.2), (x1, 2.2), (x1, 2.45), stroke: 0.7pt + col)
      content(((x0 + x1) / 2, 1.9), text(size: 6.5pt, fill: col)[#lbl])
    }
    bracket(0.5, 5.33, [window $W_1$ ($K = 4$): verified], green)
    bracket(5.38, 10.21, [window $W_2$ ($K = 4$): verified], green)
    bracket(10.26, 15.0, [window $W_3$: `pending` (not yet opened)], rgb("#9c7a1c"))

    // checkpoint arrow from end of W2 to cold gear
    line((10.21, 3.5), (14.0, 4.5), stroke: 0.9pt + brown, mark: (end: ">", fill: brown))
    content((12.6, 3.75), text(size: 6.3pt, fill: brown)[seal the boundary])

    // modes
    rect((0.2, 0.55), (15.4, 1.45), radius: 0.08, fill: luma(248), stroke: 0.5pt + luma(170))
    content((7.8, 1.0), box(width: 14.8cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 6.8pt)
      [*Immediate* checks a tick on arrival. *Pipelined* combines up to $K$ ticks in one opening. A dispute uses individual openings. `SlidingReactionBitmap512` keeps 64 bytes of bits and an 8-byte cursor.]
    }))
  })),
  kind: image,
  supplement: [Figure],
  caption: [A sequential session. Each tick consumes a set of correlations. Here two windows of four have passed. The checkpoint could be taken at that boundary, before buffering the third window. Flappy's run attestation is a separate circuit.],
) <fig-vole-stream>

=== At-most-once delivery without a growing set

Game traffic rides on datagrams that arrive late, out of order, or twice. A verifier that processes a tick twice can be tricked into crediting one jump twice, so it needs at-most-once consumption. The obvious structure is a set of every sequence number seen so far, which grows without bound over a long session. Insisting on sequence order instead can stall the session when a packet arrives early.

`SlidingReactionBitmap512` keeps a 64-byte ring indexed by `seq mod 512` and an eight-byte exclusive cursor `windowEnd`. A packet at or above the cursor advances it, clearing skipped slots. Inside the last 512 positions the bitmap admits a packet exactly when its bit is clear. Older packets expire. The work is bounded for this fixed window. The December 14 atlas reports `0.938 ns` per operation. The Rust benchmark consumes ten million consecutive numbers. Reordered delivery requires `OutOfOrderWindow512` in the session. The default is `StrictSequential`.

#example-box("Four datagrams and a boundary case")[
  Start with `windowEnd = 1000`, so sequence numbers 488 through 999 are inside the window.
  Datagram 1003 arrives first. It lies above the cursor with gap $1003 - 1000 = 3$, so the bitmap clears the slots for 1000, 1001 and 1002 (their old bits belonged to sequence numbers 488, 489 and 490, which are now outside the window), sets slot $1003 mod 512 = 491$, and moves `windowEnd` to 1004.
  Datagram 1001 arrives late. It is below the cursor and $1004 - 1001 = 3 <= 512$, so the verifier inspects slot 489, finds it clear, and accepts.
  A duplicate of 1001 arrives. Slot 489 is now set, so it is refused.
  Datagram 400 arrives from a stalled path. $1004 - 400 = 604 > 512$, so it is refused as expired without touching the ring.
  A forged datagram with sequence number $2^64 - 1$ is refused before the ring is touched, because the cursor `seq + 1` would overflow a `u64`. Lean's `consumeU64` checks the same boundary.
]

#invariant-box(
  "At-most-once consumption across arbitrary arrival orders",
  [Starting from the empty bitmap, the accepted list has no duplicates for any arrival order. An unseen number inside the live window is still accepted. The invariant ties each live bit to membership in the accepted history. A variant that forgets to clear skipped slots wrongly *refuses* the fresh number 513 after seeing 1 and 514.],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean (sliding_bitmap_at_most_once_sound, sliding_bitmap_out_of_order_live, sliding_bitmap_consume_step_sound)",
)

=== Pipelined windows and checkpoint gating

`VerifyMode::Immediate` checks each tick as it lands. The source gives `5–20 µs` as a target. For a longer round trip, `VerifyMode::Pipelined` lets the prover run ahead by up to $K$ ticks and folds them into one opening. What does a bad window tell us about its ticks? And can a checkpoint taken mid-window freeze ticks that were never verified?

Fix the window and let the reply depend only on the window challenge. If the error at $t^*$ is nonzero, at most $(K + 1) dot 2^320$ challenge pairs accept the batched opening. A fixed individual opening of $t^*$ passes for at most two values of $Delta$. For a complete set of dispute openings the Rust verifier reports the first mismatch in buffer order, falling back to the first tick if none differs. The theorem bounds acceptance at a specified tick. It gives no guarantee that the scan finds the earliest bad computation. In the Lean state machine, `verifyWindow` takes the opening verdict as an input. Only a positive verdict on a nonempty window advances the verified log, and `freezeCheckpoint` refuses while any tick is pending.

#invariant-box(
  "Checkpoints contain only verified ticks",
  [For any sequence of buffer events and verification verdicts, `pending.length <= windowK` holds. The buffered log is the pending list followed by the verified log, newest first. Every checkpoint that `freezeCheckpoint` emits has `pending = []` with tick count and log equal to the verified ones.],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean (pipeline_state_machine_checkpoint_verified_only, pipeline_step_preserves_inv, causal_vole_pipelined_window_localize)",
)

=== Contact physics as integer complementarity

What exactly does a tick prove? The contact certificate below checks momentum and separation at the end of a discrete step. Two bodies could still cross between samples. Reproducible arithmetic also matters. As #link(<appD-numerics>)[Appendix D.4] shows, changing the order of floating-point additions can change their result. The Lean model states the contact conditions in fixed-point integers as a Karush–Kuhn–Tucker certificate.

For every contact $i$, write $d'_i$ for the post-impulse *slack*, the relative normal velocity plus the supplied bias. With normal impulse $lambda_i$, the certificate requires
$ d'_i >= 0, quad lambda_i >= 0, quad d'_i dot lambda_i = 0. $
A contact can push but cannot pull. With positive slack its normal impulse vanishes. With positive impulse the slack vanishes, so relative normal velocity equals the negative of the bias. The gap between the surfaces is a separate question. The certificate adds a Coulomb friction cone ($mu lambda_i >= abs(lambda_i^t)$), Euler integration $p' = p + v'$, per-body momentum balance $m (v' - v) = M_0 dot J + m g$, and for every pair a separating plane $n$ with $norm(n)^2 <= S^2$ and $S (r_i + r_j) <= n dot (p'_j - p'_i)$ at positive scale $S$.

#example-box("A head-on encounter and three rejected impulses")[
  In the integer model take one dimension, $M_0 = 1$, zero gravity, zero contact bias and tangential impulse, unit time step and plane scale $S = 1$. Body $A$ has mass 1, radius 1000, position 10000 and velocity $+300$. Body $B$ has mass 1, radius 1000, position 12100 and velocity $-300$. Without a contact impulse the next positions would be 10300 and 11800, a centre distance of 1500 against a required 2000: penetration.

  Take one contact with normal $+1$ from $A$ to $B$ and impulse $lambda = 300$, applied as $+lambda$ to $B$ and $-lambda$ to $A$. Then $v'_A = 300 - 300 = 0$ and $v'_B = -300 + 300 = 0$. Both the slack $d' = v'_B - v'_A$ and $lambda d'$ vanish. The total momentum change $1 dot (0 - 300) + 1 dot (0 + 300)$ is zero. The positions remain 10000 and 12100. The plane $n = 1$ gives $2000 <= 2100$. The certificate passes with 100 units of space still between the bodies.

  A prover who submits $lambda = 0$ (ignoring the contact) gets $d' = -300 - 300 = -600 < 0$: refused. A prover who submits $lambda = 700$ (a phantom bounce that injects energy) gets $v'_A = -400$, $v'_B = 400$, $d' = 800$, and complementarity fails because $700 dot 800 = 560000 != 0$: refused. A prover who submits $lambda = -100$ (glue) fails non-negativity at once.
]

#invariant-box(
  "Valid KKT certificates conserve momentum and prevent penetration",
  [Let `KktCertValid` hold in dimension $D$ with $N$ bodies and $C$ contacts. Internal impulses cancel, so total momentum change equals $M_0$ times the wall impulse plus the gravity term. At each contact both impulses vanish or the biased normal slack is zero. For every pair $i < j$, $(r_i + r_j)^2 <= norm(p'_j - p'_i)^2$ follows from the separating plane by the integer Cauchy–Schwarz inequality proved in the same file.],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean (kkt_contact_certificate_conserves_momentum_and_nonpenetration, cauchy_schwarz_int)",
)

The Rust circuit uses fixed-width two's-complement arithmetic. Positions and walls use 20 bits and momentum uses 23. A separating normal has 6-bit components and a 13-bit squared norm. The coarse separating dot product uses 18 bits (`W_DOT`). Lean proves the Euler and wall checks and the momentum equality under explicit range hypotheses. Its separation lemma assumes a *19-bit* dot-product check. That leaves the correspondence with the 18-bit circuit open.

#counterexample-box(
  "Translation by 2^22 and the 10-bit normal square",
  [In 19 bits $18000 + 2^22$ equals $18000$, and in 22 bits $4 dot 2^22$ equals zero, even though the translated coordinate exceeds the arena bound of 131072. The Euler lemma assumes both coordinates lie in the arena. The wider word alone would still lose the translation. For a separating normal $(-32, 0)$ the square 1024 wraps to zero in 10 unsigned bits, so the slack $256 - 0$ passes. In 13 signed bits $256 - 1024 = -768$ sets the sign bit and the check rejects.],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean (kkt_bitvec_euler_wall_refines_int, kkt_bitvec_momentum_refines_int, kkt_bitvec_sep_normal_13bit_refines_int)",
)

`kkt_physics` steps 16 disks with restitution and Coulomb friction, checking 120 body pairs and 64 wall bounds each tick. The December 14 atlas lists `3,562.6 Hz` (`280.7 µs` per tick) for the earlier engine. The revision that widened the arithmetic (`864a292e2e`) reports `2,957.9 Hz`. The native benchmark times 4,000 steps including the solve, selected plain checks, proving and verification.

=== One Lean source for the bounty circuit

Flappy DREGGon runs at `60 Hz`. The browser hosts the player, the keeper and the live verifier together. The tick circuit in `causal_vole.rs` checks the flap selector, acceleration, velocity clamp and score update with 24-bit arithmetic against the supplied tick context. For an outside observer, the interesting question is what survives export. The Lean builder in `FlappyRunSlabEmit.lean` defines the run attestation and its encoding, `flappyRunSlbcBytes`. Before sealing, the game checks the tick count, digest and session roots and refuses a pending tick. The WebAssembly prover loads `flappy_run_v1.slbc`, which `scripts/emit-all dregg/flappy-run` writes from that encoding. A daemon that took runs and a sponsor that paid for them were part of this until 2026-12-22, when both were removed. The account of both below refers to `dreggfi-devnetd.rs` and `flappy_payout.rs` at revision `236aa1b64`.

The public statement has 35 full-width 64-bit words (@fig-flappy-pub). Three single-block `TurboSHAKE256` calls use domain byte `0x1F` and seven-byte ASCII prefixes. The first hashes the prover secret and dungeon root, $7 + 8 dot 8 = 71$ bytes. The next adds the input tape commitment and the causal VOLE root to those two fields. The last binds the resulting digest to the bounty tag, the winner's `owner_root` (Chapter 8), and four words for score, ticks, packed crystal and portal counts, and amount. Each of these last two preimages occupies $7 + 16 dot 8 = 135$ bytes.

#figure(
  bitfield-ruler(
    (
      (4, [dungeon], [root], rgb("#eaf0f6")),
      (4, [tape], [commit], rgb("#eaf0f6")),
      (4, [causal], [VOLE], rgb("#e3f3e6")),
      (4, [app tag], [bounty], rgb("#fdf2e4")),
      (4, [winner], [owner], rgb("#fdf2e4")),
      (4, [prover pk], [key], rgb("#f3eef9")),
      (4, [attest], [digest], rgb("#f3eef9")),
      (7, [score, ticks, flags], [scalars], rgb("#f7f7f7")),
    ),
    unit-name: "w",
  ),
  kind: image,
  supplement: [Figure],
  caption: [Public statement of `flappy_run_v1.slbc`, in 64-bit words. The seven scalars are `finalScore`, `ticks`, `crystalsPortals`, `bountyAmount`, `clearedFlag`, `bountyEnabled` and `bountyClaimable`. Ticks and amounts occupy full words. The two 32-bit counts share one word.],
) <fig-flappy-pub>

The circuit requires two binary flags, `bountyClaimable = clearedFlag AND bountyEnabled`, a nonzero amount for an enabled bounty and a nonzero tick count for a clear. The daemon checked the proof against a registered challenge and recorded a local acknowledgement and nullifier. It held no funds. In a control a valid seal over synthetic facts passed that check. The sponsor rejected the supplied replay.

#example-box("What the winner can spend")[
  This was the separate local sponsor, `flappy_payout.rs` at revision `236aa1b64`. It funds a quote for a built-in dungeon. The quote fixes the prover, proof profile, bounty terms and the wallet to pay. The headless exporter discloses `flapsHex`, one bit per tick, which the ordinary browser export omits. The sponsor replays up to 1,600 ticks, checks the input commitment, clear, score, ticks, crystals and portals, and verifies the `FDRP0002` proof.

  In the sponsored test the challenge names 250,000,000 micro-DRG. The sponsor pays a separate reward of 2,500,000 test lamports in LiteSVM. The recipient spends it onward with its own key. The advertised shielded note remains unfunded. One escrow pays once within that bank, even if another proof could satisfy the quote. Each run of the local payout command creates a fresh bank.
]

#spec-card(
  "Causal physics session, checkpoint, and bounty receipt",
  tag: "StreamingVoleSession / flappy_run_v1.slbc / FDRP0002",
  purpose: [Check live ticks. Seal a session boundary or, in Flappy, bind a run summary for a reader who may also replay the moves.],
  inputs: [Streaming uses correlations under $Delta in "GF"(2^320)$, masked wires and QuickSilver openings. Flappy's 35 public words comprise the seven digests and seven scalars in @fig-flappy-pub.],
  outputs: [Live tick verdicts and a `MicroVoleith` checkpoint or a separate `FDRP0002` run attestation. The removed sponsor also required a funded quote and a public tape.],
  law: [The pipeline model excludes pending ticks. For fixed gates, a noncancelling challenge and a reply independent of $Delta$, at most two field secrets accept a false opening. KKT checks discrete contact physics. Flappy binds commitments and policy flags.],
  refusals: [The bitmap refuses duplicate or expired sequences and `u64::MAX`. The pipeline refuses a checkpoint with pending ticks. The seal excludes zero-tick clears and zero-amount enabled bounties. Fresh pads are a precondition.],
  proof: [Dsig/Crypto/StreamingVoleAndKkt.lean · Dreggference/FlappyRunSlabEmit.lean (flappyRunCircuit_sound, flappyRunCircuit_shape). At revision `236aa1b64`: devnet/flappy_payout.rs (`check_replay`, `FundedGame::settle`)],
)

== Anti-kleptographic post-quantum telemetry

The second workload comes from a different world. Proposals for verifying agreements about AI compute ask datacenter operators to report how much power their accelerators drew and how heavily their interconnects were used, interval by interval, so that a treaty partner can check the totals against an agreed envelope. The `aikwua` project builds the proof side of such a meter. Its requirements pull in two directions: the verifier must be convinced that the readings stayed within the envelope, and the readings themselves, which reveal training schedules and cluster topology, must stay private.

=== Why signing the readings is not enough

Suppose a tamper-resistant meter signs each batch with ECDSA. This gives no post-quantum guarantee. Publishing the signed readings also reveals the workload. Young and Yung (`[YY96]`) described a third concern, kleptography. A subverted device may produce valid signatures while disclosing private information. In the meter example the concern is the signer's freedom to choose the nonce $k$. The telemetry proof does not quantify that channel.

Deterministic signing in the style of RFC 6979 gives the signer a rule for computing $k$. An ordinary signature check does not establish that the meter followed the rule.

The meter's tag has five inputs. They are the enrolled secret key, a host nonce commitment, the private batch commitment, the epoch and the meter identity. The proof checks that the tag equals their hash. With all five fixed there is no remaining choice of tag. The host boundary diode derives its challenge from a separate seed, meter identity and epoch. The tag is a keyed hash. Whoever knows the meter's secret can compute it.

This fixes the tag. Each epoch the meter also publishes its next state commitment under a salt it supplies. The state-chain specification permits other salts if the commitment changes with them. The circuit leaves that choice to the meter.

#invariant-box(
  "One attestation for fixed inputs",
  [For fixed key, host nonce commitment, batch commitment, epoch and meter identity, any two valid co-committed attestations are equal. In `StateChainSpec`, replacing the next salt and recomputing the public next-state commitment preserves validity.],
  src: "Aikwua/AntiKleptoPq.lean (attestation_tag_unique) · Aikwua/StateChain.lean (next_salt_is_free)",
)

=== A hiding cumulative state chain

Each epoch the Rust builder accepts 1 to 128 private samples of power and interconnect utilization. It pads the batch with zeros to 128 and packs four samples per little-endian word. The meter commits its state $S_e$ (identity, epoch, cumulative energy, cumulative count of high-link intervals, enrolled key leaf and blinding salt) with one block of `TurboSHAKE256`. The hiding proof checks $S_(e-1) -> S_e$. Here `tr` and `t_1` in the leaf stand for four-word digests.

```text
enrolled_pk_leaf   = H("AKW3KEY", meter_id, tr[0..4], Com(A)[0..4], t_1[0..4], sk[0..3])
batch_commit       = h_4 where h_0 = (meter_id, epoch, 0, 0)
                     and h_{k+1} = H("AKW3BAT", h_k, samples[32k..32k+32])
attestation_commit = H("AKW3ATT", sk[0..3], host_nonce_commit[0..4], batch_commit[0..4],
                       epoch, meter_id)
next_state_commit  = H("AKW3STA", meter_id, epoch, next_energy, next_high,
                       enrolled_pk_leaf[0..4], next_salt[0..4])
epoch_nullifier    = H("AKW3NUL", meter_id, epoch, sk[0..3], prev_salt[0..4])
```

The circuit checks all 128 sample slots against the envelope. Its unary counter of consecutive high readings starts at zero in each batch. The circuit advances the epoch by one and recomputes the cumulative totals under the public caps. It derives the epoch nullifier using the previous salt. To reject a replay the consumer must remember the accepted head and enforce non-reuse. Lean's `publicOf` and Rust's `StateChainPublic::words` give 28 public words. Four are meter identity, epoch and the two caps. Six groups of four bind the enrolled key, host nonce, previous state, next state, nullifier and attestation.

#example-box("The envelope automaton on two sample runs")[
  The demonstration envelope requires every power reading to be at most 200 and forbids five consecutive intervals with interconnect utilization above 64. With power inside the cap, feed the automaton the link readings `70, 80, 90, 65, 30`: the high-run counter climbs to 4 and resets on `30`, so the run is accepted. Feed it `70, 80, 90, 65, 66`: the fifth consecutive reading above 64 drives the automaton into its rejecting sink, and no satisfying witness exists. A single power reading of `201` is rejected the same way. The Rust test checks witnesses of the emitted state-chain circuit against Rust's `within` on 2,000 generated batches. It also tests four versus five high intervals and power 200 versus 201.

  Cumulative accounting is additive across epochs. If epochs 1, 2 and 3 carry batch energies of 12,800, 13,050 and 12,410, the state after epoch 3 commits to total energy 38,260, and the circuit for epoch 3 refuses if that number exceeds `maxTotalEnergy`. The samples stay out of the public words.
]

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let blue = rgb("#1f4e78")
    let green = rgb("#2f6b3c")
    let brown = rgb("#7a4b1e")
    let purple = rgb("#5b3f86")
    // state boxes
    for (i, lbl) in ((0, [$S_0$ genesis]), (1, [$S_1$]), (2, [$S_2$]), (3, [$S_3$])) {
      let x = 0.3 + i * 4.3
      rect((x, 0.4), (x + 2.0, 1.4), radius: 0.1, fill: rgb("#eaf0f6"), stroke: 0.75pt + blue)
      content((x + 1.0, 1.05), text(size: 7.8pt, weight: "bold")[#lbl])
      content((x + 1.0, 0.68), text(size: 6.2pt, fill: luma(70))[commit only])
    }
    for i in range(3) {
      let x0 = 2.3 + i * 4.3
      let x1 = x0 + 2.3
      line((x0, 0.9), (x1, 0.9), stroke: 1pt + green, mark: (end: ">", fill: green))
      content(((x0 + x1) / 2, 0.62), text(size: 6.3pt, fill: green)[$pi_(#(i + 1))$, $"nf"_(#(i + 1))$])
      // private batch
      let cx = (x0 + x1) / 2
      rect((cx - 1.05, 2.15), (cx + 1.05, 3.0), radius: 0.08, fill: rgb("#fdf8f2"), stroke: 0.6pt + brown)
      content((cx, 2.72), text(size: 6.6pt, weight: "bold", fill: rgb("#5c3612"))[batch #(i + 1)])
      content((cx, 2.4), text(size: 6.0pt)[128 samples, private])
      line((cx, 2.15), (cx, 1.0), stroke: (paint: brown, thickness: 0.6pt, dash: "dashed"), mark: (end: ">", fill: brown))
      // host nonce
      rect((cx - 1.05, 3.45), (cx + 1.05, 4.2), radius: 0.08, fill: rgb("#f3eef9"), stroke: 0.6pt + purple)
      content((cx, 3.82), text(size: 6.3pt, fill: purple)[host nonce #(i + 1)])
      line((cx, 3.45), (cx, 3.02), stroke: 0.6pt + purple, mark: (end: ">", fill: purple))
    }
    content((7.6, 4.65), box(width: 15cm, align(center, text(size: 7pt)[
      Each transition proves: envelope automaton accepts, epoch $+1$, totals add up under caps, attestation $= H(s k, "nonce", "batch", e, "id")$
    ])))
  }),
  kind: image,
  supplement: [Figure],
  caption: [The `aikwua` state chain. Each transition uses a private batch and a committed host nonce. The tag is unique for those fixed inputs and the enrolled key, meter and epoch.],
) <fig-aikwua-chain>

=== What a verifier of post-quantum signatures would save

How much of a signature check might be shared across epochs? In the Lean cost model an ML-DSA-65 public key (`K = 6`, `L = 5`) occupies 1,952 bytes. The model budgets five `SHAKE128` permutations for each of 30 matrix entries, 15 for hashing the key into `tr` and 10 for the message-dependent part. Removing the 165 static permutations leaves 10 of 175, a factor of 17.5. The decided identity checks the arithmetic of that budget.

The meter's leaf holds digests for `tr`, the matrix expansion and `t_1` alongside the meter secret. The tests derive the key bytes from a seed. No epoch makes or checks an ML-DSA signature.

#invariant-box(
  "State-chain soundness with explicit extraction",
  [For every public input and trace satisfying Lean's `stateChainCircuit`, the transition read off the trace satisfies `StateChainSpec`. This entails 128 samples inside the envelope, epoch step by exactly one, exact cumulative updates under the caps, and exact `TurboSHAKE256` digests for both states, the nullifier, the enrolled key leaf, the four-block batch chain and the co-committed attestation. Two satisfying traces whose commitments meet share their intermediate state, or their two hash inputs collide. For transitions linked by equality of the extracted states, induction from genesis gives the cumulative totals and epoch count.],
  src: "Aikwua/StateChainSlab.lean (stateChain_sound, stateChain_links) · Aikwua/StateChain.lean (stateChain_multi_epoch_sound) · Aikwua/AntiKleptoPq.lean (staticPk_keccak_reduction)",
)

`Everyday80` and `Standard128` target 80 and 128 bits respectively for the opening, at $2^40$ and $2^64$ quantum queries. The `aikwua` README records `prove_batch` on 128 samples and 16 threads on a shared server. Over 21 runs the median prove and verify times were `53 ms` and `5.2 ms` for about 76 kB, and `54 ms` and `7.9 ms` for about 136 kB. Both reported 41 MB peak memory. The transcript absorbs a digest of the Lean-emitted circuit (189,537 bytes in that report).

Where did the samples come from? The proof starts with the supplied batch. A meter fed invented low readings can still compute an accurate total for that batch. A physical installation needs a trusted path from the sensor, independent control of the host nonce and a policy for missing intervals. Tag uniqueness also leaves the choice of inputs and other outputs outside its scope.

The Lean theorems here cover the circuit, multi-epoch accounting and tag uniqueness. That an accepted proof has a satisfying trace, and that it hides the trace, are statements about the slab prover and verifier.
