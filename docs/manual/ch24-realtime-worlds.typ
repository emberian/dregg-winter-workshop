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

A fixed-step simulation reads inputs, integrates positions, resolves contacts and publishes state. The workshop's arcade game Flappy DREGGon runs at `60 Hz` in WebAssembly. Rigid-body and haptic loops may run at `240 Hz` to `4 kHz`. At `1 kHz` the whole budget for a frame is one millisecond.

=== Three designs that fail

The first design trusts each client to report its own position. That is how teleport and wall-clip cheats are born: the client simply reports a position it never reached. The second design makes the server authoritative. That moves the trust to whoever runs the server, and it still leaves nothing a third party can check when a player claims an on-chain bounty for clearing a dungeon. The third design is the one a proof-system engineer reaches for: prove every frame with a succinct argument.

To test the third design, give one frame at `1 kHz` to a prover that takes `34.9 ms` per proof, the time recorded for one `Qrom128` Flappy DREGGon *run attestation*. The first proof would arrive thirty-five frames late. This comparison illustrates a latency budget. A run attestation and a proof of one physics step check different relations.

DreggOS uses two gears (@fig-vole-stream). During play the parties check each tick with correlated randomness prepared before the match. At a checkpoint they can export a non-interactive receipt committing to the verified prefix. What can a spectator learn from a commitment to a game they never saw? The bounty example shows why the answer depends on the checks the spectator performs.

=== Preparing correlations offline

The hot gear uses vector oblivious linear evaluation, introduced in #link(<appB-qrom-vole>)[Appendix B.4]. Every private witness bit $x$ carries an information-theoretic MAC over the extension field $E = "GF"(2^320)$:
$ M_x = K_x + Delta dot x, $
where the prover holds $(x, M_x)$, the verifier holds the key $K_x$, and $Delta$ is one long-lived 320-bit verifier secret. Addition in $E$ is XOR, so linear gates cost nothing: the prover adds MACs, the verifier adds keys, and nobody communicates. A multiplication gate $z = x y$ costs one degree-1 check in $Delta$, and all gates in a tick fold into a single check by a random linear combination (`[YSWW21]`).

The correlations $(x, M_x, K_x)$ must exist before the tick that consumes them, and generating them is the expensive part. A naive dealer would ship one fresh correlation per wire over the network, which costs more bandwidth than the game itself. Silent-VOLE (`[BCG+19]`) replaces the dealer with local expansion: both sides start from short seeds and expand them into millions of correlations. The expansion in `streaming_vole.rs` uses a punctured `Half-Tree` GGM tree (`[GYW+23]`) whose internal nodes are computed with `TurboSHAKE128`. In an ordinary GGM tree each node spends two PRF calls to derive its two children. The `Half-Tree` construction derives the left child with one call and sets the right child to $"parent" xor "left"$, which halves the hashing while keeping the correlation-robustness the security proof needs. Sparse vectors from the punctured trees then pass through a sparse dual-LPN local expansion, and the result fills a double-buffered ring that a background thread replenishes while the game runs. The hot path allocates nothing, looks ahead at nothing, and builds no Merkle trees.

The ring serves four kinds of correlation under the same $Delta$. Scalar bit-VOLEs authenticate 64-bit word logic and shifts. `Rmfe96_320` packed VOLEs pack 96 independent boolean lanes into one 40-byte element of $E$ through a reverse multiplication-friendly embedding $phi: "GF"(2)^96 -> E$, so one QuickSilver check proves 96 parallel ANDs at once. Kernel remainders $r$ with $psi(r) = 0$ absorb the cross terms that the embedding introduces. Finally, fresh one-time pads $(u^*, v^*)$ with $q^* = v^* + u^* Delta$ hide the aggregate that each tick reveals.

#pseudocode("One causal tick of the streaming VOLE session")[
  \/\/ prover, at frame seq (budget 0.25–1.5 ms)\
  (x[1..n], M[1..n]) := ring.take(n)  #h(1.2em);\/\/ pre-expanded correlations\
  send masked wires d[i] := w[i] xor x[i]  #h(1.2em);\/\/ w = this tick's witness bits\
  gamma := H(session, seq, d[1..n])  #h(1.2em);\/\/ commit before challenge\
  acc := 0\
  for each AND gate g of the tick, in Horner order:\
  #h(1.2em);acc := gamma · acc + err\_g(M)  #h(1.2em);\/\/ degree-2 QuickSilver term\
  (A0, A1) := aggregate(acc) + (v\*, u\*)  #h(1.2em);\/\/ one-time pad from the ring\
  send (seq, A0, A1)\
\
  \/\/ verifier, on packet arrival\
  if not bitmap.consume(seq): drop  #h(1.2em);\/\/ at-most-once, see below\
  K[i] := K[i] xor d[i] · Delta  #h(1.2em);\/\/ shift keys to the real wires\
  B := fold the same gates over K with gamma\
  accept iff A0 + A1 · Delta == B + q\*  #h(1.2em);\/\/ 2^-319 per opening
]

#invariant-box(
  [Causal tick soundness over $"GF"(2^320)$],
  [For any tick of $M$ degree-2 gates folded by Horner's rule and masked by a fresh pad, an honest prover is accepted for every $(gamma, Delta)$. If any gate fails ($a_j b_j != c_j$), then for every challenge $gamma$ that does not cancel the batched error, at most two secrets $Delta in E$ accept, an error of $2 / 2^320 = 2^(-319)$ per opening; summed over all $2^320 times 2^320$ pairs $(gamma, Delta)$, at most $(M + 1) dot 2^320$ pairs accept. A separate theorem shows that the masked aggregate is distributed identically to a witness-independent simulator (zero total-variation distance in the relational Hoare logic of Appendix B).],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean (causal_vole_quicksilver_tick_sound, causal_vole_tick_mask_hiding, committed_transcript_fixes_gates_before_gamma)",
)

The hiding theorem assumes what it says: fresh uniform masks. It does not model the computational distribution produced by LPN expansion, and Chapter 16 records that gap explicitly. The pad must also never be reused, and the same Lean file shows why with a two-line computation.

#counterexample-box(
  "Reusing one pad across two ticks leaks the witness difference",
  [Suppose a buggy prover masks ticks $t_1$ and $t_2$ with the same pad $u^*$. The verifier receives $tilde(a)_1 = A_1^((t_1)) + u^*$ and $tilde(a)_2 = A_1^((t_2)) + u^*$. Adding them cancels the pad and yields $A_1^((t_1)) + A_1^((t_2))$, the exact XOR difference of two private aggregates, and the file proves that this difference is nonzero whenever the two aggregates differ. One correlation per tick is the price of hiding.],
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
      $L = "TS128"(s)$, $R = s xor L$ (one hash per node)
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
      text(size: 6.5pt)[dual-LPN expansion off the hot path; $M_x = K_x + Delta x$]
    })))
    content((8.3, 4.85), text(size: 6.5pt, fill: luma(60))[bit · `Rmfe96_320` · kernel · pads])
    line((5.6, 6.05), (6.3, 6.05), stroke: 0.9pt + blue, mark: (end: ">", fill: blue))

    // ---- Checkpoint target (top right) ----
    rect((11.0, 4.55), (15.6, 7.55), radius: 0.12, fill: rgb("#fdf8f2"), stroke: 0.7pt + brown)
    content((13.3, 7.25), text(size: 8pt, weight: "bold", fill: rgb("#5c3612"))[Cold gear: public receipt])
    content((13.3, 5.75), box(width: 4.3cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 6.7pt)
      [1. `freezeCheckpoint` (only if `pending = []`)\
       2. `MicroVoleith` `Qrom128` proof\
       3. `flappy_run_v1.slbc` binds 35 public words\
       4. Sponsor checks quote and replay]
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
    content((12.6, 3.75), text(size: 6.3pt, fill: brown)[fold verified prefix])

    // modes
    rect((0.2, 0.55), (15.4, 1.45), radius: 0.08, fill: luma(248), stroke: 0.5pt + luma(170))
    content((7.8, 1.0), box(width: 14.8cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 6.8pt)
      [*Immediate* (LAN): each tick checked in `5–20 µs` with no lookahead. *Pipelined* (WAN): $K$ ticks share one rolling opening; on mismatch the per-tick openings pinpoint the earliest faulty tick. Replay filtering: `SlidingReactionBitmap512` (`64 B`, `0.938 ns` per packet).]
    }))
  })),
  kind: image,
  supplement: [Figure],
  caption: [The two gears of a real-time session. Offline, a `Half-Tree` GGM tree expands short seeds into VOLE correlations held in a ring. Online, each frame consumes one correlation set and is checked on arrival. Verified windows fold into a cold checkpoint that becomes a public, non-interactive receipt. The checkpoint model excludes pending ticks.],
) <fig-vole-stream>

=== At-most-once delivery without a growing set

Game traffic rides on datagrams that arrive late, out of order, or twice. A verifier that processes a tick twice can be tricked into crediting one jump twice, so it needs at-most-once consumption. The obvious structure is a set of every sequence number seen so far, which grows without bound over a long session. The next obvious structure, insisting that packets arrive in order, drops every reordered datagram and turns a reorder into a stall.

`SlidingReactionBitmap512` keeps 64 bytes of state: a 512-bit ring indexed by `seq mod 512` and an exclusive high-water cursor `windowEnd`. A packet above the cursor advances it, clearing every slot it skips. A packet inside the last 512 positions is accepted if and only if its bit is still clear. A packet older than that is rejected as expired. Each step is $O(1)$ and costs `0.938 ns` in the measured Rust implementation.

#example-box("Four datagrams through the 512-slot bitmap")[
  Start with `windowEnd = 1000`, so sequence numbers 488 through 999 are inside the window.
  Datagram 1003 arrives first. It lies above the cursor with gap $1003 - 1000 = 3$, so the bitmap clears the slots for 1000, 1001 and 1002 (their old bits belonged to sequence numbers 488, 489 and 490, which are now outside the window), sets slot $1003 mod 512 = 491$, and moves `windowEnd` to 1004.
  Datagram 1001 arrives late. It is below the cursor and $1004 - 1001 = 3 <= 512$, so the verifier inspects slot 489, finds it clear, and accepts.
  A duplicate of 1001 arrives. Slot 489 is now set, so it is refused.
  Datagram 400 arrives from a stalled path. $1004 - 400 = 604 > 512$, so it is refused as expired without touching the ring.
  A forged datagram with sequence number $2^64 - 1$ is refused before the ring is touched, because the cursor `seq + 1` would overflow a `u64`; the Lean model matches that boundary exactly.
]

#invariant-box(
  "At-most-once consumption across arbitrary arrival orders",
  [For any stream of arriving sequence numbers, the list of accepted numbers has no duplicates, and every number inside the live window that has not yet been seen is still accepted. The proof carries an invariant tying each ring bit to membership in the history of accepted numbers, and a companion refuter shows that a variant which forgets to clear skipped slots accepts a stale bit as a replay.],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean (sliding_bitmap_at_most_once_sound, sliding_bitmap_out_of_order_live, sliding_bitmap_consume_step_sound)",
)

=== Pipelined windows and checkpoint gating

On a LAN, `VerifyMode::Immediate` checks each tick in `5–20 µs` as it lands. Over a WAN the round trip dwarfs the check, so `VerifyMode::Pipelined` lets the prover run ahead by up to $K$ ticks and folds them into one rolling opening. Two things can go wrong. A cheat inside the window could hide among honest ticks; and a checkpoint taken mid-window could freeze ticks that were never verified.

The first risk is handled by localization: if any tick $t^*$ in the window has a nonzero error, the batched opening accepts for at most $(K + 1) dot 2^320$ challenge pairs, and the per-tick opening of $t^*$ accepts for at most two values of $Delta$, so a deterministic scan of the pinned per-tick openings identifies the earliest faulty tick. The second risk is handled by a state machine that separates verified state from buffered state. Buffering a tick is refused once `pending.length` reaches `windowK`; verifying a window copies buffered state into verified state only if the opening checks and the window is nonempty; and `freezeCheckpoint` refuses whenever `pending` is nonempty.

#invariant-box(
  "Checkpoints contain only verified ticks",
  [Across any sequence of buffer and verify events, including rejected tampered windows, `pending.length <= windowK` holds, buffered state equals verified state plus the pending window, and every checkpoint that `freezeCheckpoint` emits has `pending = []` with tick count and log equal to the verified ones.],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean (pipeline_state_machine_checkpoint_verified_only, pipeline_step_preserves_inv, causal_vole_pipelined_window_localize)",
)

=== Contact physics as integer complementarity

What exactly does a tick prove? The contact certificate below checks momentum and separation at the end of a discrete step. Two bodies could still cross between samples. Reproducible arithmetic also matters. As #link(<appD-numerics>)[Appendix D.4] shows, changing the order of floating-point additions can change their result. DreggOS writes rigid-body contact in fixed-point integers and states it as a Karush–Kuhn–Tucker certificate.

For every contact $i$ with post-impulse separating velocity $d'_i$ (relative normal velocity plus a bias term) and normal impulse $lambda_i$, the certificate requires
$ d'_i >= 0, quad lambda_i >= 0, quad d'_i dot lambda_i = 0. $
The first condition says bodies stop approaching. The second says contacts push and never glue surfaces together. The third, complementarity, says that an impulse is applied only where bodies touch: either the contact is inactive and carries no impulse, or it is active and the bodies leave it at zero relative speed. The certificate adds a Coulomb friction cone ($mu lambda_i >= abs(lambda_i^t)$ in integer form), Euler integration $p' = p + v'$, per-body momentum balance $m (v' - v) = M_0 dot J + m g$, and for every pair of bodies a separating plane $n$ with $norm(n)^2 <= S^2$ and $S (r_i + r_j) <= n dot (p'_j - p'_i)$.

#example-box("A head-on collision, and two cheats the certificate rejects")[
  Work in one dimension with $M_0 = 1$, no gravity, unit time step and plane scale $S = 1$. Body $A$ has mass 1, radius 1000, position 10000 and velocity $+300$. Body $B$ has mass 1, radius 1000, position 12100 and velocity $-300$. Without a contact impulse the next positions would be 10300 and 11800, a centre distance of 1500 against a required 2000: penetration.

  The prover submits one contact with normal $+1$ (from $A$ to $B$) and impulse $lambda = 300$, applied $+lambda$ to $B$ and $-lambda$ to $A$. Then $v'_A = 300 - 300 = 0$ and $v'_B = -300 + 300 = 0$. The checks: $lambda = 300 >= 0$; separating velocity $d' = v'_B - v'_A = 0 >= 0$; complementarity $300 dot 0 = 0$; total momentum change $1 dot (0 - 300) + 1 dot (0 + 300) = 0$, matching zero wall impulse; positions $p'_A = 10000$, $p'_B = 12100$; separating plane $n = 1$ gives $1 dot (1000 + 1000) = 2000 <= 12100 - 10000 = 2100$. Accepted.

  A prover who submits $lambda = 0$ (ignoring the contact) gets $d' = -300 - 300 = -600 < 0$: refused. A prover who submits $lambda = 700$ (a phantom bounce that injects energy) gets $v'_A = -400$, $v'_B = 400$, $d' = 800$, and complementarity fails because $700 dot 800 = 560000 != 0$: refused. A prover who submits $lambda = -100$ (glue) fails non-negativity at once.
]

#invariant-box(
  "Valid KKT certificates conserve momentum and prevent penetration",
  [For every certificate satisfying `KktCertValid` in any dimension $D$ with $N$ bodies and $C$ contacts: (1) internal body-body impulses cancel, so total momentum change equals $M_0$ times the wall impulse plus the gravity term; (2) every contact is either inactive with zero normal and tangential impulse or active with zero separating velocity; (3) for every pair $i < j$, $(r_i + r_j)^2 <= norm(p'_j - p'_i)^2$, derived from the separating plane through an integer Cauchy–Schwarz inequality proved in the same file.],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean (kkt_contact_certificate_conserves_momentum_and_nonpenetration, cauchy_schwarz_int)",
)

The Rust circuit does not compute over unbounded integers. It computes over fixed-width two's-complement bitvectors, because that is what fits the VOLE word channels. Positions and wall checks use 20 bits, momentum uses 23, contact normals use 6 bits with a 13-bit squared norm, and separating dot products use 19 bits. Every narrowing is a place where modular wraparound can make a false inequality look true, so the Lean file proves that passing each bitvector check under the validated header ranges implies the exact integer statement, and it records the two wraparound cheats that forced the current widths.

#counterexample-box(
  "Translation by 2^22 and the 10-bit normal square",
  [Without range validation of the public header, a prover could shift every body by $2^22$. In 19-bit wall arithmetic $18000 + 2^22$ and $18000$ are the same bitvector, and in 22-bit momentum arithmetic $4 dot 2^22$ wraps to zero, so every check passes, yet $18000 + 2^22 > 131072$ puts the body far outside the arena. Validated ranges plus 20-bit positions close it. The second cheat used a contact normal of $(-32, 0)$: squared in 10 unsigned bits, $1024$ wraps to $0$, the norm bound $256 - 0 >= 0$ passes, and the inflated normal hides a deep overlap. Widening the squared norm to 13 signed bits makes $256 - 1024 = -768$ set the sign bit, and the check rejects.],
  src: "Dsig/Crypto/StreamingVoleAndKkt.lean (kkt_bitvec_euler_wall_refines_int, kkt_bitvec_momentum_refines_int, kkt_bitvec_sep_normal_13bit_refines_int)",
)

The engine that produces these certificates, `kkt_physics`, steps a 16-body scene of rigid disks with restitution and Coulomb friction, checking all 120 body pairs and 64 wall bounds each tick. Recorded CPU runs measure `2,957.9 Hz` in an earlier build and `3,562.6 Hz` (`280.7 µs` per tick) in the latest one, comfortably inside a kilohertz budget.

=== One Lean source for the bounty circuit

Flappy DREGGon runs at `60 Hz`. The browser hosts the player, the keeper and the live verifier together. The tick circuit in `causal_vole.rs` checks the flap selector, acceleration, velocity clamp and score update with 24-bit arithmetic against the supplied tick context. For an outside observer, the interesting question is what survives export. The Lean builder in `FlappyRunSlabEmit.lean` defines the run attestation and its encoding, `flappyRunSlbcBytes`. The WebAssembly prover loads `flappy_run_v1.slbc`, which `scripts/emit-all dregg/flappy-run` writes from that encoding. A daemon that took runs and a sponsor that paid for them were part of this until 2026-12-22, when both were removed. They can be read at revision `236aa1b64` (`dreggfi-devnetd.rs`, `flappy_payout.rs`), and the two paragraphs below that speak of them describe that revision.

The public statement has 35 full-width 64-bit words (@fig-flappy-pub). Three single-block `TurboSHAKE256` calls use domain byte `0x1F` and seven-byte ASCII prefixes. The first hashes the prover secret and dungeon root, $7 + 8 dot 8 = 71$ bytes. The next adds the input tape commitment and the causal VOLE root to those two fields. The last binds the resulting digest to the bounty tag, the winner's `owner_root` (Chapter 8), and four words for score, ticks, crystals and portals, and amount. Each of these last two preimages occupies $7 + 16 dot 8 = 135$ bytes.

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
  caption: [Public statement of `flappy_run_v1.slbc`, in 64-bit words. The seven scalars are `finalScore`, `ticks`, `crystalsPortals`, `bountyAmount`, `clearedFlag`, `bountyEnabled` and `bountyClaimable`. No field is truncated: ticks and amounts occupy full words.],
) <fig-flappy-pub>

The circuit requires two binary flags, `bountyClaimable = clearedFlag AND bountyEnabled`, a nonzero amount for an enabled bounty and a nonzero tick count for a clear. The daemon checked the proof against a registered challenge and recorded a local acknowledgement and nullifier. It held no funds. In a useful control, a valid seal over synthetic run facts passes that check. Replaying the moves fails.

#example-box("What the winner can spend")[
  This was the separate local sponsor, `flappy_payout.rs` at revision `236aa1b64`. It funds a quote for a built-in dungeon. The quote fixes the prover, proof profile, bounty terms and the wallet to pay. The headless exporter discloses `flapsHex`, one bit per tick, which the ordinary browser export omits. The sponsor replays up to 1,600 ticks, checks the input commitment, clear, score, ticks, crystals and portals, and verifies the `FDRP0002` proof.

  In the sponsored test the challenge names 250,000,000 micro-DRG. The sponsor pays a separate reward of 2,500,000 test lamports in LiteSVM. The recipient spends it onward with its own key. The advertised shielded note remains unfunded. One escrow pays once within that bank, even if another proof could satisfy the quote. Each run of the local payout command creates a fresh bank.
]

#spec-card(
  "Causal physics session, checkpoint, and bounty receipt",
  tag: "StreamingVoleSession / flappy_run_v1.slbc / FDRP0002",
  purpose: [Check live ticks and bind a run summary. Whoever pays for a run replays the disclosed inputs first.],
  inputs: [Pre-expanded VOLE ring under verifier secret $Delta in "GF"(2^320)$; per-tick masked wires and QuickSilver aggregate; on checkpoint, `dungeonRoot`, `inputTapeCommit`, `causalVoleRoot`, `bountyAppTag`, `winnerOwnerRoot` (32 B each) and seven scalars.],
  outputs: [Live tick verdicts and a portable `MicroVoleith` run attestation. The removed sponsor also required a funded quote and a public tape.],
  law: [The pipeline model excludes pending ticks. With a noncancelling challenge at most two field secrets accept a false opening. KKT checks discrete contact physics. The Flappy circuit checks the commitments and policy flags.],
  refusals: [The bitmap refuses duplicate or expired sequences and `u64::MAX`. The pipeline refuses a checkpoint with pending ticks. The seal excludes zero-tick clears and zero-amount enabled bounties. Fresh pads are a precondition.],
  proof: [Dsig/Crypto/StreamingVoleAndKkt.lean · Dreggference/FlappyRunSlabEmit.lean (flappyRunCircuit_sound, flappyRunCircuit_shape). At revision `236aa1b64`: devnet/flappy_payout.rs (`check_replay`, `FundedGame::settle`)],
)

== Anti-kleptographic post-quantum telemetry

The second workload comes from a different world. Proposals for verifying agreements about AI compute ask datacenter operators to report how much power their accelerators drew and how heavily their interconnects were used, interval by interval, so that a treaty partner can check the totals against an agreed envelope. The `aikwua` project builds the proof side of such a meter. Its requirements pull in two directions: the verifier must be convinced that the readings stayed within the envelope, and the readings themselves, which reveal training schedules and cluster topology, must stay private.

=== Why signing the readings is not enough

The naive design installs a tamper-resistant meter that signs each batch of readings with ECDSA. It fails three ways. It is not post-quantum. Publishing signed readings leaks the workload. The third failure is the subtle one, and it gives the section its name. A randomized signature scheme lets the signer choose a fresh nonce $k$ for every signature, and any party who controls the meter firmware can choose $k$ to encode information instead of drawing it at random. Young and Yung called this kleptography (`[YY96]`): a subverted device whose outputs verify perfectly while leaking secrets through a channel that only the attacker can read. For a treaty meter the threat is concrete. A meter built by one party could leak the other party's private telemetry, 256 bits per batch, inside signatures that every auditor accepts.

Deterministic signing in the style of RFC 6979 looks like a fix, but determinism that only the signer can check is a promise rather than a property. An outside verifier cannot recompute $k$ without the secret key, so a subverted meter can still choose freely and nobody can tell.

The meter commits to an attestation computed from exactly five inputs. They are the enrolled secret key, a fresh nonce commitment from a host-side boundary diode, the commitment to the private batch, the epoch and the meter identity. The proof checks that the tag equals their hash. With all five fixed there is no remaining choice of tag. Fresh unpredictable host randomness also prevents the meter from tabulating future tags in advance. The tag is a keyed hash and no signature: whoever knows the meter's secret can make it.

This closes the tag and leaves another way out. Each epoch the meter also publishes the commitment to its next state, under a blinding salt that it chooses itself. A meter that means to leak can try salts until the commitment spells what it wants to say. Closing that takes a salt that the host has a part in, which the construction does not have.

#invariant-box(
  "One attestation for fixed inputs",
  [For fixed key, host nonce commitment, batch commitment, epoch and meter identity, any two valid co-committed attestations are equal. A contrasting theorem exhibits a randomized signing relation that accepts two distinct signatures on the same message, the one bit of choice from which a Young–Yung channel is built.],
  src: "Aikwua/AntiKleptoPq.lean (subliminal_channel_capacity_zero, randomized_signing_admits_subliminal_choice)",
)

=== A hiding cumulative state chain

Each epoch the meter collects 128 private samples, each a power reading and an interconnect-utilization reading. The verifier never sees them. Instead, the meter's state $S_e$ (meter identity, epoch, cumulative energy, cumulative count of high-interconnect intervals, enrolled key leaf, and a fresh blinding salt) is committed with one block of `TurboSHAKE256`, and each epoch proves the transition $S_(e-1) -> S_e$ in hiding mode:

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

The circuit checks each of the 128 samples against the envelope, keeping the current run of high readings in unary, advances the epoch by one and recomputes the cumulative totals under the public caps. It derives the epoch nullifier using the previous salt. To reject a replay the consumer must remember the accepted head and enforce non-reuse. Lean's `publicOf` and Rust's `StateChainPublic::words` give 28 public words. Four are meter identity, epoch and the two caps. Six groups of four bind the enrolled key, host nonce, previous state, next state, nullifier and attestation.

#example-box("The envelope automaton on two sample runs")[
  The demonstration envelope requires every power reading to be at most 200 and forbids five consecutive intervals with interconnect utilization above 64. Feed the automaton the link readings `70, 80, 90, 65, 30`: the high-run counter climbs to 4 and resets on `30`, so the run is accepted. Feed it `70, 80, 90, 65, 66`: the fifth consecutive reading above 64 drives the automaton into its rejecting sink, and no satisfying witness exists. A single power reading of `201` is rejected the same way. The Rust test suite cross-checks the emitted transition table against the Lean predicate on 20,000 random batches and on exactly these boundary cases (4 against 5 high intervals, power 200 against 201).

  Cumulative accounting is additive across epochs. If epochs 1, 2 and 3 carry batch energies of 12,800, 13,050 and 12,410, the state after epoch 3 commits to total energy 38,260, and the circuit for epoch 3 refuses if that number exceeds `maxTotalEnergy`, even though no individual batch is ever revealed.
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

A post-quantum signature key is large, and recomputing what depends only on the key every epoch wastes most of the circuit. An ML-DSA-65 public key (`K = 6`, `L = 5`) is 1,952 bytes. Expanding its matrix $A$ costs 150 `SHAKE128` permutations, and hashing the key into `tr` costs 15 more; only 10 permutations per signature depend on the message. A leaf that already has `tr`, a commitment to $A$, and $t_1$ would leave a verifier 10 permutations of 175, a factor of 17.5. The counts are a decided Lean identity.

The meter's leaf has room for these words, beside the secret that identifies it. The verifier they are for is not built: no epoch makes or checks an ML-DSA signature, and the crate's tests fill the words from a seed.

#invariant-box(
  "State-chain soundness with explicit extraction",
  [For all public words and any trace the emitted circuit accepts, the transition read off the trace satisfies every clause of `StateChainSpec`: 128 samples inside the envelope, epoch step by exactly one, exact cumulative updates under the caps, and exact `TurboSHAKE256` digests for both states, the nullifier, the enrolled key leaf, the four-block batch chain and the co-committed attestation. Two accepted transitions whose commitments meet share their state, or their two hash inputs collide. A multi-epoch theorem inducts from the genesis state over arbitrary chains.],
  src: "Aikwua/StateChainSlab.lean (stateChain_sound, stateChain_links) · Aikwua/StateChain.lean (stateChain_multi_epoch_sound) · Aikwua/AntiKleptoPq.lean (staticPk_keccak_reduction)",
)

Two tiers exist. `Everyday80` (80-bit QROM security at $2^40$ queries) produces proofs of about 76 kB in 53 ms with 5.2 ms verification; `Standard128` (128-bit QROM security at $2^64$) produces about 136 kB in 54 ms with 7.9 ms verification, both at 41 MB peak memory on a shared 16-thread server. The circuit is emitted by Lean (`189,537 B`), and a proof's transcript absorbs its digest.

Where did the samples come from? The proof starts with the supplied batch. A meter fed invented low readings can still compute an accurate total for that batch. A physical installation needs a trusted path from the sensor, independent control of the host nonce and a policy for missing intervals. Tag uniqueness also leaves the choice of inputs and other outputs outside its scope.

The Lean theorems here cover the circuit, multi-epoch accounting and tag uniqueness. That an accepted proof has a satisfying trace, and that it hides the trace, are statements about the slab prover and verifier.
