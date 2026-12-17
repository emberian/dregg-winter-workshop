#import "_style.typ": *
#import "_diagrams.typ": *

// Inline code inside vector figures uses a small mono face instead of the body-size raw box.
#let fig-raw(body) = {
  show raw.where(block: false): it => text(font: "DejaVu Sans Mono", size: 6.1pt, it.text)
  body
}

= Real-time worlds, anti-kleptographic telemetry, and the Public Operatorless Agent <ch-poa>

Consider three workloads with no natural stopping point. A multiplayer world may tick a thousand times a second for as long as anyone is playing. A power meter on a datacenter feeder reports every interval of every epoch for years. An agent wakes, reads its mail, thinks, and acts, epoch after epoch.

From time to time someone outside that loop needs to rely on it. Did a player earn the bounty? Did a meter stay inside its envelope? Who may finish a payment when the person who authorized it has gone offline? We will follow each answer from the computation that produces it to the party that can act on it.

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

Flappy DREGGon runs at `60 Hz`. The browser hosts the player, the keeper and the live verifier together. The tick circuit in `causal_vole.rs` checks the flap selector, acceleration, velocity clamp and score update with 24-bit arithmetic against the supplied tick context. For an outside observer, the interesting question is what survives export. The Lean builder in `FlappyRunSlabEmit.lean` defines the run attestation and its encoding, `flappyRunSlbcBytes`. The WebAssembly prover and the devnet daemon both load the checked-in `flappy_run_v1.slbc`. Comparing that file with the Lean encoding remains a separate step (Chapter 16).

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

The circuit requires two binary flags, `bountyClaimable = clearedFlag AND bountyEnabled`, a nonzero amount for an enabled bounty and a nonzero tick count for a clear. The daemon checks the proof against a registered challenge and records a local acknowledgement and nullifier. It holds no funds. In a useful control, a valid seal over synthetic run facts passes that check. Replaying the moves fails.

#example-box("What the winner can spend")[
  The separate local sponsor in `flappy_payout.rs` funds a quote for a built-in dungeon. The quote fixes the prover, proof profile, bounty terms and the wallet to pay. The headless exporter discloses `flapsHex`, one bit per tick, which the ordinary browser export omits. The sponsor replays up to 1,600 ticks, checks the input commitment, clear, score, ticks, crystals and portals, and verifies the `FDRP0002` proof.

  In the sponsored test the challenge names 250,000,000 micro-DRG. The sponsor pays a separate reward of 2,500,000 test lamports in LiteSVM. The recipient spends it onward with its own key. The advertised shielded note remains unfunded. One escrow pays once within that bank, even if another proof could satisfy the quote. Each run of the local payout command creates a fresh bank.
]

#spec-card(
  "Causal physics session, checkpoint, and bounty receipt",
  tag: "StreamingVoleSession / flappy_run_v1.slbc / FDRP0002",
  purpose: [Check live ticks and bind a run summary. A local sponsor independently replays the disclosed inputs before paying.],
  inputs: [Pre-expanded VOLE ring under verifier secret $Delta in "GF"(2^320)$; per-tick masked wires and QuickSilver aggregate; on checkpoint, `dungeonRoot`, `inputTapeCommit`, `causalVoleRoot`, `bountyAppTag`, `winnerOwnerRoot` (32 B each) and seven scalars.],
  outputs: [Live tick verdicts and a portable `MicroVoleith` run attestation. The sponsor also requires a funded quote and a public tape.],
  law: [The pipeline model excludes pending ticks. With a noncancelling challenge at most two field secrets accept a false opening. KKT checks discrete contact physics. The Flappy circuit checks the commitments and policy flags.],
  refusals: [The bitmap refuses duplicate or expired sequences and `u64::MAX`. The pipeline refuses a checkpoint with pending ticks. The seal excludes zero-tick clears and zero-amount enabled bounties. Fresh pads are a precondition.],
  proof: [Dsig/Crypto/StreamingVoleAndKkt.lean · Dreggference/FlappyRunSlabEmit.lean (flappyRunCircuit_sound, flappyRunCircuit_shape) · devnet/flappy_payout.rs (`check_replay`, `FundedGame::settle`)],
)

== Anti-kleptographic post-quantum telemetry

The second workload comes from a different world. Proposals for verifying agreements about AI compute ask datacenter operators to report how much power their accelerators drew and how heavily their interconnects were used, interval by interval, so that a treaty partner can check the totals against an agreed envelope. The `aikwua` project builds the proof side of such a meter. Its requirements pull in two directions: the verifier must be convinced that the readings stayed within the envelope, and the readings themselves, which reveal training schedules and cluster topology, must stay private.

=== Why signing the readings is not enough

The naive design installs a tamper-resistant meter that signs each batch of readings with ECDSA. It fails three ways. It is not post-quantum. Publishing signed readings leaks the workload. The third failure is the subtle one, and it gives the section its name. A randomized signature scheme lets the signer choose a fresh nonce $k$ for every signature, and any party who controls the meter firmware can choose $k$ to encode information instead of drawing it at random. Young and Yung called this kleptography (`[YY96]`): a subverted device whose outputs verify perfectly while leaking secrets through a channel that only the attacker can read. For a treaty meter the threat is concrete. A meter built by one party could leak the other party's private telemetry, 256 bits per batch, inside signatures that every auditor accepts.

Deterministic signing in the style of RFC 6979 looks like a fix, but determinism that only the signer can check is a promise rather than a property. An outside verifier cannot recompute $k$ without the secret key, so a subverted meter can still choose freely and nobody can tell.

The meter commits to an attestation computed from exactly five inputs. They are the enrolled secret key, a fresh nonce commitment from a host-side boundary diode, the commitment to the private batch, the epoch and the meter identity. The proof checks that the tag equals their hash. With all five fixed there is no remaining choice of tag. Fresh unpredictable host randomness also prevents the meter from tabulating future tags in advance.

#invariant-box(
  "Zero subliminal capacity of the co-committed attestation",
  [For fixed key, host nonce commitment, batch commitment, epoch and meter identity, any two valid co-committed attestations are equal. A contrasting theorem exhibits a randomized signing relation that accepts two distinct signatures on the same message, the one bit of choice from which a Young–Yung channel is built.],
  src: "Aikwua/AntiKleptoPq.lean (subliminal_channel_capacity_zero, randomized_signing_admits_subliminal_choice)",
)

=== A hiding cumulative state chain

Each epoch the meter collects 128 private samples, each a power reading and an interconnect-utilization reading. The verifier never sees them. Instead, the meter's state $S_e$ (meter identity, epoch, cumulative energy, cumulative count of high-interconnect intervals, enrolled key leaf, and a fresh blinding salt) is committed with width-16 `Poseidon2` (`[GKS23]`), and each epoch proves the transition $S_(e-1) -> S_e$ in hiding mode:

```text
enrolled_pk_leaf   = Poseidon2(DOM_ENROLL, meter_id, tr[0..2], Com(A)[0..2], t_1[0..2], sk[0..2])
batch_commit       = Poseidon2Sponge_8(DOM_BATCH, meter_id, epoch, pack32(power_0 || link_0 || ...))
attestation_commit = Poseidon2(DOM_ATTEST, sk[0..2], host_nonce_commit[0..4], batch_commit[0..4],
                               epoch + 2^24 * meter_id)
next_state_commit  = Poseidon2(DOM_STATE, meter_id, epoch, next_energy, next_high,
                               enrolled_pk_leaf[0..4], next_salt[0..2])
epoch_nullifier    = Poseidon2(DOM_NULL, meter_id, epoch, sk[0..2], prev_salt[0..2])
```

The descriptor checks the 128 samples against an 11-state envelope automaton, advances the epoch by one and recomputes the cumulative totals under the public caps. It derives the epoch nullifier using the previous salt. To reject a replay the consumer must remember the accepted head and enforce non-reuse. The Lean list `epochPublicColumns` and Rust's `to_public_inputs` give 28 active public values. Four are meter identity, epoch and the two caps. Six groups of four bind the enrolled key, host nonce, previous state, next state, nullifier and attestation.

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

=== Paying for post-quantum keys once

A post-quantum signature key is large, and recomputing what depends only on the key every epoch wastes most of the circuit. An ML-DSA-65 public key (`K = 6`, `L = 5`) is 1,952 bytes. Expanding its matrix $A$ costs 150 `SHAKE128` permutations, and hashing the key into `tr` costs 15 more; only 10 permutations per signature depend on the message. `aikwua` enrolls the static leaf (`tr`, a commitment to $A$, and $t_1$) once per meter and lets every epoch refer to the leaf, cutting dynamic Keccak work from 175 permutations to 10, a factor of 17.5. The exact counts are a decided Lean identity.

#invariant-box(
  "State-chain soundness with explicit extraction",
  [For every public assignment and witness satisfying the emitted six-table descriptor, the explicitly extracted transition satisfies every clause of `StateChainSpec`: 128 samples inside the envelope, epoch step by exactly one, exact cumulative updates under the caps, and exact `Poseidon2` commitments for both states, the nullifier, the enrolled key leaf, the eight-block batch sponge and the co-committed attestation. A multi-epoch theorem inducts from the genesis state over arbitrary chains.],
  src: "Aikwua/StateChainSound.lean (stateChainDescriptor_sound) · Aikwua/StateChain.lean (stateChain_multi_epoch_sound) · Aikwua/AntiKleptoPq.lean (staticPk_keccak_reduction)",
)

Two deployed tiers exist. `Everyday80` (at least 80-bit QROM security at $2^40$ queries) produces `230,303 B` proofs in `876 ms` with `19.9 ms` verification; `Standard128` (at least 128-bit QROM security at $2^64$) produces `331,631 B` proofs in `843 ms` with `12.5 ms` verification, both at `84.6 MB` peak memory on a 32-core host. The descriptor is emitted by Lean as canonical dCBOR (`119,082 B`) and checked byte for byte against the copy the Rust prover loads.

Where did the samples come from? The proof starts with the supplied batch. A meter fed invented low readings can still compute an accurate total for that batch. A physical installation needs a trusted path from the sensor, independent control of the host nonce and a policy for missing intervals. Tag uniqueness also leaves the choice of inputs and other outputs outside its scope.

The Lean theorems cover the descriptor, multi-epoch accounting and tag uniqueness. A composed honest-verifier zero-knowledge theorem for the hiding prover and a byte-level refinement from the Rust verifier to descriptor satisfaction remain open. Checking an external ML-DSA-65 signature on the enrolled leaf inside the circuit is a separate composition.

== The Public Operatorless Agent

In the late eighteenth century, the *Public Universal Friend* walked through New England as a preacher who had renounced a birth name, legal gender, and private proprietorship, answering to no human master while speaking and acting openly in the commons.

A *Public Operatorless Agent* (`CommonsMind`) takes that stance as a design goal. Its charter specifies how to select the next input, how much to spend and when it may change its own rules. Any *keeper* should be able to propose a step for a bounded fee. No single operator should have an administrative key that permits rewriting the charter or withdrawing the treasury.

#rationale("What can a keeper choose?")[
  A keeper who sees the next thought before selecting the mail can search for an inbox that produces a convenient answer. A sender who pays nothing can exhaust an agent that pays for every message. Even a perfectly verified computation leaves both choices open. The protocol must fix the order of decisions and identify who pays.
]

We will distinguish the rules in the Lean and Veil models from the checks a participant can exercise in the Protocol Workbench. A private agent faces a related problem when its owner disconnects. There the owner's authority must survive the handoff in exactly the form the owner granted.

=== Spatial survival floor and two gas pools

An external caller sending `postMail` in the Lean model attaches `gasPaid >= minMailGas`. An external-mail step draws from `mailGasEscrow` only. The agent's `vaultFree` funds self-scheduled wakeups under an epoch cap and a survival reserve. @fig-poa-spatial shows the proposed spatial separation. If an exit already succeeds on the floor subtree and the extension is disjoint, the proof in Chapter 3 lets the exit run with the extension blinded.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    rect((3.5, 4.75), (12.1, 5.55), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 0.8pt + rgb("#1f4e78"))
    content((7.8, 5.15), text(size: 8.5pt, weight: "bold")[Public Operatorless Agent `PrefixRadixUmem` root])

    line((6.3, 4.75), (3.55, 3.85), stroke: 0.9pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
    rect((0.3, 0.25), (6.8, 3.85), radius: 0.14, fill: rgb("#f3faf4"), stroke: 0.9pt + rgb("#2f6b3c"))
    content((3.55, 3.48), text(size: 8.5pt, weight: "bold", fill: rgb("#1e4d28"))[Genesis survival subtree $S_"floor"$])
    line((0.6, 3.18), (6.5, 3.18), stroke: 0.4pt + rgb("#a3c9ab"))
    content((3.55, 2.12), box(width: 5.9cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.5pt)
      [• *Immutable `floorReserve`:* untouchable by any turn\
       • *`vaultFree` treasury:* pays only for `SelfScheduledWakeup`s (`<= maxEpochSpend`), keeping `vaultFree >= floorReserve`]
    }))
    content((3.55, 0.68), box(width: 5.9cm, fill: rgb("#e3f3e6"), inset: 3.5pt, align(center, text(size: 7.2pt, weight: "bold", fill: rgb("#1e4d28"))[
      A valid floor exit can ignore the disjoint extension
    ])))

    content((7.8, 2.25), text(size: 16pt, weight: "bold", fill: rgb("#1f4e78"))[$*$])
    content((7.8, 1.70), text(size: 7.2pt, fill: luma(80))[disjoint prefixes])

    line((9.3, 4.75), (12.05, 3.85), stroke: 0.9pt + rgb("#7a4b1e"), mark: (end: ">", fill: rgb("#7a4b1e")))
    rect((8.8, 0.25), (15.3, 3.85), radius: 0.14, fill: rgb("#fdf8f2"), stroke: 0.9pt + rgb("#7a4b1e"))
    content((12.05, 3.48), text(size: 8.5pt, weight: "bold", fill: rgb("#5c3612"))[Extension and inbox subtree $S_"ext"$])
    line((9.1, 3.18), (15.0, 3.18), stroke: 0.4pt + rgb("#dcc0a3"))
    content((12.05, 2.12), box(width: 5.9cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.5pt)
      [• *`mailGasEscrow`:* external `postMail` attaches `gasPaid >= minMailGas` upfront\
       • *`cortex` and I/O journal:* episodic memory, `Soonvar`s, and notarized `pqtlsn` exchanges]
    }))
    content((12.05, 0.68), box(width: 5.9cm, fill: rgb("#f7eadb"), inset: 3.5pt, align(center, text(size: 7.2pt, weight: "bold", fill: rgb("#5c3612"))[
      Spamming 1,000,000 messages drains 0 units from `vaultFree`
    ])))
  }),
  kind: image,
  supplement: [Figure],
  caption: [Proposed separation of floor and extension. The lab exercises a smaller layout with the cortex on the floor page, a blind extension and separate host accounting for gas and the `UserVault`.],
) <fig-poa-spatial>

#example-box("Spam, wakeups, and the floor in the protocol lab")[
  Start at `reset` on `POST /v1/lab/poa/step`. Use `post_mail` with `amount = 25`, then `spam_1000_mails` with no amount. The lab immediately attempts each turn. The first 25 consume one unit each from the shared escrow, the next 975 fail, and the vault still holds 1,000. This demonstrates treasury isolation. Separate accounting would be needed to reserve a particular sender's gas for that sender's message.

  Reset again and run `self_scheduled_wakeup`. Five wakeups at 10 each exhaust the epoch cap of 50. After `roll_epoch`, repeat the action. One wakeup brings the treasury to 940 and the next would cross the floor. These are the two exercises in `protocol_lab/poa.rs`.
]

#invariant-box(
  "Floor reserve, mail pump, and refusal invariance",
  [For every parameter set with `floorReserve <= initialTreasury` and every finite action list, the reachable state satisfies `floorReserve <= vaultFree`, the processed-mail mask is contained in the inbox mask, and an `.immutable` constitution still equals its genesis identifier. `postMail` never changes `vaultFree` or the settled total; any external-mail cognition step that proposes a positive spend is refused; and every refused step leaves cortex and treasury bit for bit unchanged. Projecting onto $S_"floor"$ keeps the floor exit runnable via `blindSibling` on $S_"ext"$.],
  src: "PanZk/Bushel/CommonsMindModel.lean (cmInv_reachable, mail_pump_never_drains_treasury, cmNext_refused_invariant, floor_reserve_spatial_exit_preserved)",
)

=== Two anti-grinding cognition substrates

A keeper who can see the agent's next thought before committing to it can discard thoughts it dislikes and try again. The models consider two ways to limit that choice (@fig-poa-sequence).

In the Lean *open-weights* model, `sealInboxFrontier` freezes the inbox mask before `revealBeacon` supplies $B_e$. The model derives its seed from the constitution, epoch, cortex, sealed mask and beacon. Its next cortex is a deterministic function of these inputs. The uniqueness theorem leaves room for different permitted spending amounts and wakeup choices.

The Rust `DreggWorkerScanSlash` path uses a different encoding. In `commons_mind.rs`, `open_weights_seed` hashes the pre-step tree root, sealed inbox root and beacon under a fixed domain. The host supplies the seal slot and a later verified beacon independently of the bundle. The step opens its prompt as tokens (constitution, cortex and sealed mail, each against the digest the spec, the floor page and the sealed inbox hold) and carries one worker-signed replay receipt per generated token. Both draw nonces of every step are functions of the seed, so no party chooses the sampling. The envelope requires the post-state's floor page to commit to the old cortex with those tokens appended. A host that holds the weights recomputes every step and compares each receipt whole. A host without them checks that the bonded worker signed this thought for this episode and cannot tell whether the weights give it; a receipt that fails recomputation is signed evidence against the bond, and bringing it to the bond court is not built. The cap, floor, mail-gas and acceptance rules the envelope applies are functions compiled from `CommonsMindDecide.lean`. The lab generates its beacon locally and runs a four-layer synthetic model whose output means nothing; the registered Bonsai 2B takes the same path in an ignored test.

For a *frontier API* the keeper has its own credentials. A deterministic request would let the keeper preview a reply in a private session before taking a lease. The protocol therefore requires positive temperature, a bonded lease and the deferred-decryption notary of #link(<ch-onion-zktls>)[Chapter 11]. Under the committee and network assumptions there, honest seats sign the first exchange before releasing their shares. A keeper controlling fewer than the threshold of seats must commit to the exchange before reading the response. The model charges the bond for abandonment. The Rust envelope checks the lease fields, HTTP request shape and threshold attestation, then calls a host verifier. The lab host declines frontier leases and zkML receipts.

#invariant-box(
  "Unique next thought, forfeited abandonment",
  [Once `sealInboxFrontier` and `revealBeacon` have fixed the sealed mask and beacon, any two accepted open-weights steps from that same state yield equal `cortexHash`, equal processed mask, equal seed and equal prompt hash. Abandoning a notary lease always sets the holder's forfeited-bond bit, returns the phase to idle, and leaves `vaultFree` and `cortexHash` unchanged.],
  src: "PanZk/Bushel/CommonsMindModel.lean (openWeights_unique_next_thought, frontier_abandon_always_forfeits_bond)",
)

#figure(
  sequence-ladder(
    (
      ("Public caller", "External sender", rgb("#eef4fa")),
      ("Untrusted keeper", "Permissionless stepper", rgb("#fdf8f2")),
      ("Host / beacon", "Sealed inbox", rgb("#f3f7ee")),
      ("Worker", "Open weights", rgb("#f6f2fa")),
    ),
    (
      ("msg", 0, 2, "1. Post mail with gas", "Credit mail escrow"),
      ("msg", 1, 2, "2. Request inbox seal", "Fix frontier before reveal"),
      ("note", 2, "Later beacon fixes the seed"),
      ("msg", 1, 3, "3. Submit prompt and seed", "Use the sealed inbox"),
      ("msg", 3, 1, "4. Return signed receipt", "Bind the worker and query"),
      ("msg", 1, 2, "5. Propose keeper step", "Host checks evidence and gas"),
    ),
    col-spacing: 3.9,
    row-step: 0.96,
  ),
  kind: image,
  supplement: [Figure],
  caption: [Order of decisions on the open-weights path. The frontier API path uses a leased, notarized exchange in place of this worker interaction.],
) <fig-poa-sequence>

=== When the endpoint goes silent

Suppose the provider disappears. `fallbackAfterDormancy` in `CommonsMindModel.lean` lets a caller switch to open weights after `dormancyEras`, preserving treasury and cortex. That policy makes an outage useful to anyone who wants the switch. Veil explores a different rule, also used by Rust's `observe_silent_era`. Silence causes hibernation. Keeper steps and new treasury wakeups stop and the substrate stays fixed.

There are two ways to reach `Migrated` in the Rust state machine. While active, the agent can reaffirm a successor across $K$ distinct episodes. The policy example uses $K = 2$. The host supplies a vote for the last applied episode at most once. Dissent drops the proposal. Alternatively, a claimant can post a bonded deprecation claim. Through the last era of the challenge window, another principal can refute the claim with a verified canary exchange returning `200 OK`. The resulting record names that principal as the recipient of the forfeited bond. An unrefuted claim can finalize strictly after that window.

A migration decision still leaves the successor needing its working state, authenticated votes, account access and outstanding calls. Setting a lifecycle flag transfers none of them. We will return to that distinction for a privately owned machine.

=== Constitution modes

The constitution pins the agent's instructions and policies. In the Lean model `cmInv_reachable` preserves the genesis identifier under `.immutable`. Under `.selfTimelocked(d)`, `proposeSelfUpgrade` records the proposed identifier and an activation epoch $d$ epochs ahead. The model treats proposal as an action. A deployment must authenticate its origin in the agent's cognition. The finite check for $d = 1$ sees no upgrade in epoch 0 and exhibits one in epoch 1.

=== External I/O and fault localization

A transcript can answer “what did this server send?” The threshold signatures on `PZKTLS/THSESSION/v1` bind the committee, server name, handshake and record digests. To replay a private episode a participant also needs the applicable state, the actual response or its proved projection, and evidence that the agent selected the request.

Consider two valid requests with different private text. The same `canonical_prompt_digest` can identify the class, instance, episode, constitution, cortex and inbox in both. It contains no rendering of that text. To establish origin, the authorized turn must commit to the exact encoded bytes and the record proof must open that commitment at the right positions. The wiring example in `docs/notes/request-origin.rs` tests a four-byte game ID and eight bytes of text against a synthetic producer output. A certified producer and, for freshness, a unique challenge in the request remain separate obligations. The same distinction applies to the ports in #link(<ch-recursion>)[Chapter 18].

Real APIs fail, and how the agent reacts to failure is an attack surface. A naive agent treats every non-`200` response alike. If it blames the keeper, a provider outage slashes honest keepers. If it drops the batch, a single poisoned message, crafted to make the provider reject the prompt, silently censors every honest message sealed alongside it. And if any keeper's report of a rejection is believed, a Sybil keeper can send a malformed header, receive a `400` it caused itself, and censor whatever it likes.

The policy treats `401`, `403` and `429` as credential faults, forfeiting the lease fee. A `5xx` releases the lease without penalty. Both leave the batch pending. A `400`, `413` or `422` under the pinned header template counts toward a prompt-rejection quorum. The Rust `report_frontier_fault` takes an already classified fault. The caller must authenticate the exchange and its request template before reporting it. Once `poison_quorum_m` distinct keepers report rejection, a multi-message batch halves and a singleton goes into quarantine.

#pseudocode("Poison quorum and batch binary split")[
  seal\_batch(lo, hi)  #h(1.2em);\/\/ must cover every queued message\
  loop:\
  #h(1.2em);k := acquire\_lease()  #h(1.2em);\/\/ a keeper that already saw 400 may not lease again\
  #h(1.2em);match http\_call(k, batch):\
  #h(2.4em);200: mark lo..hi executed; done\
  #h(2.4em);401, 403, 429: forfeit k's lease fee; release lease\
  #h(2.4em);5xx: release lease (no penalty)\
  #h(2.4em);400, 413, 422: add k to obs400; release lease\
  #h(1.2em);if |obs400| >= m:\
  #h(2.4em);if lo < hi: hi := (lo + hi) / 2; obs400 := {}  #h(1.2em);\/\/ retry left half\
  #h(2.4em);else: mark lo refused-poison; done\
  \/\/ afterwards: seal the remaining queued messages as the next batch
]

#example-box("Localizing one poison message in a batch of eight")[
  Seal mail 0 through 7 with message 5 as the sole poison and quorum $m = 2$. The first rejection quorum halves the batch to $[0,3]$, which succeeds. Restart at 4. Two splits isolate and execute message 4. Restart at 5. Two more splits isolate 5, and one last quorum quarantines it. Messages 6 and 7 now execute. Count six rejected batches and three successful batches in @fig-poa-split. The provider answers $6 dot 2 + 3 = 15$ calls.
]

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // rows: (lo, hi, outcome, action, executed-set-after, poison-refused?)
    let rows = (
      (0, 7, "400 ×2", "split", (), false),
      (0, 3, "200", "execute 0–3", (0, 1, 2, 3), false),
      (4, 7, "400 ×2", "split", (0, 1, 2, 3), false),
      (4, 5, "400 ×2", "split", (0, 1, 2, 3), false),
      (4, 4, "200", "execute 4", (0, 1, 2, 3, 4), false),
      (5, 7, "400 ×2", "split", (0, 1, 2, 3, 4), false),
      (5, 6, "400 ×2", "split", (0, 1, 2, 3, 4), false),
      (5, 5, "400 ×2", "quarantine 5", (0, 1, 2, 3, 4), true),
      (6, 7, "200", "execute 6–7", (0, 1, 2, 3, 4, 6, 7), true),
    )
    let cw = 0.78
    let rh = 0.5
    let x0 = 1.6
    // header
    for c in range(8) {
      content((x0 + c * cw + cw / 2, 0.35), text(size: 6.8pt, weight: "bold")[#c])
    }
    content((0.75, 0.35), text(size: 6.6pt, weight: "bold")[batch])
    content((x0 + 8 * cw + 1.0, 0.35), text(size: 6.6pt, weight: "bold")[reply])
    content((x0 + 8 * cw + 3.1, 0.35), text(size: 6.6pt, weight: "bold")[action])
    for (r, row) in rows.enumerate() {
      let (lo, hi, reply, act, done, poisoned) = row
      let y = -r * rh
      content((0.75, y - rh / 2), text(size: 6.4pt)[$[#lo, #hi]$])
      for c in range(8) {
        let in-batch = c >= lo and c <= hi
        let f = if done.contains(c) and not in-batch { rgb("#d6ecd9") }
          else if poisoned and c == 5 and not in-batch { rgb("#f3c9c9") }
          else if in-batch { rgb("#dbe7f3") }
          else { white }
        let s = if in-batch { 0.9pt + rgb("#1f4e78") } else { 0.4pt + luma(170) }
        rect((x0 + c * cw + 0.03, y - rh + 0.04), (x0 + (c + 1) * cw - 0.03, y - 0.04), fill: f, stroke: s)
        if c == 5 { content((x0 + c * cw + cw / 2, y - rh / 2), text(size: 6pt, fill: rgb("#8a2424"))[p]) }
      }
      let col = if reply == "200" { rgb("#2f6b3c") } else { rgb("#8a2424") }
      content((x0 + 8 * cw + 1.0, y - rh / 2), text(size: 6.5pt, fill: col)[#reply])
      content((x0 + 8 * cw + 3.1, y - rh / 2), text(size: 6.5pt)[#act])
    }
    // legend
    let ly = -9 * rh - 0.45
    let leg(x, f, s, lbl) = {
      rect((x, ly - 0.15), (x + 0.4, ly + 0.15), fill: f, stroke: s)
      content((x + 0.5, ly), anchor: "west", text(size: 6.5pt)[#lbl])
    }
    leg(0.4, rgb("#dbe7f3"), 0.9pt + rgb("#1f4e78"), [sealed batch])
    leg(3.2, rgb("#d6ecd9"), 0.4pt + luma(170), [executed])
    leg(5.7, rgb("#f3c9c9"), 0.4pt + luma(170), [refused as poison])
    leg(9.0, white, 0.4pt + luma(170), [queued])
  }),
  kind: image,
  supplement: [Figure],
  caption: [Each row is a batch. In this run two distinct keepers report each rejected batch. The model assumes a stable poison classification and enough progress to resolve each quorum.],
) <fig-poa-split>

=== Three checks on the protocol models

A protocol of this many moving parts invites a specific failure of formal methods: a proof that is correct about a model that is wrong. The agent is therefore checked three times, from angles chosen so that each covers a blind spot of the others.

The first angle is universal induction in Lean 4. `CommonsMindModel.lean` defines the transition function `cmStep` over all parameter sets and proves the theorems quoted above for every finite trace. These proofs are as strong as their statements and no stronger: if the model omitted a check, the theorems would still be true of the model.

The second angle is a breadth-first search in the same file. Compile-time `#guard` checks explore more than 200 states apiece for a frontier-with-fallback model and an open-weights model with a one-epoch timelock. They check the invariant and whether idle work can start despite a keeper crash. Two further searches find floor violations in variants that omit the spending checks or charge the treasury for incoming mail. A separate `#tooth` computes two different next cortex values for inbox masks 1 and 3 under the same beacon.

The third angle is an independent specification in Veil 2.0 (`[PGK+25]`). Five sub-protocols use finite model checks, expected mutation failures, bounded symbolic traces and SMT-based inductive checks of safety. The temporal result for mail uses a finite instance with two keepers and three messages. The coupled model has its own finite check and bounded traces. These results concern the stated transition systems. They leave the correspondence with a host's cryptographic checks to be established.

#manual-table(
  (104pt, 1fr, 1fr),
  [*Veil sub-protocol*], [*Safety properties (selection)*], [*Mutations and traces that must behave*],
  [`CognitionAntiReroll`], [`no_forged_200_accepted`, `no_precommit_peek`, `no_frontier_grinding`, `sats0_only_after_quorum_commit`], [Single compromised enclave forges `200 OK`; temperature-0 shadow preview; early key release without deferred decryption; hardened system has no forgery or peek in 6 steps (`unsat trace`).],
  [`HttpFaultBinarySplit`], [`no_honest_mail_censored`, `no_poison_mail_executed`, `cred_fault_forfeits_fee_and_5xx_zero_penalty`], [Without binary split, or with an unpinned header, honest mail is censored (`sat trace`); LTL `#temporal_check` that poison is isolated and honest mail eventually executes.],
  [`MailGasTreasury`], [`mail_pump_zero_treasury_drain`, `treasury_conserved`, `floor_reserve_intact`, `epoch_spend_capped`], [Turning off `mail_pays_own_gas` drains the treasury (`sat trace`); hardened accounting shows zero drain in 6 steps (`unsat trace`).],
  [`SuccessorDeprecation`], [`no_silent_auto_downgrade`, `single_injection_cannot_hijack`, `dissent_vetoes_pending_successor`, `live_endpoint_never_falsely_deprecated`], [With $K = 1$ a prompt injection hijacks succession; dead endpoint hibernates then migrates by beacon; false claim against a live endpoint is slashed by a canary.],
  [`SpineRespondOrSlash`], [`no_payout_from_unfinalized_tip`, `no_payout_from_fraudulent_tip`, `finalized_tips_always_valid`, `anti_sybil_self_slash_loss`], [Three fault classes over `Sheetpan` spine tips; a fraudulent object-lane tip is slashed and rejected; a bogus challenge against a valid tip is defended and the challenger slashed.],
)

The coupled model in `veil/CommonsMind.lean` joins all of them in one state space with every defense enabled and one enclave compromised, and its exhaustive check passes. Flipping the single toggle `single_enclave_mode` from a multi-vendor split key to one enclave produces, as an asserted expected failure, a violation of `no_forged_200_accepted` in the coupled protocol as well as in isolation.

#counterexample-box(
  "A single compromised enclave forges a server reply",
  [With the TLS client inside one enclave (`single_enclave_mode = true`) and that enclave compromised, the adversary's `adv_forge_200` action is enabled in the first step from the initial state, and the agent accepts a fabricated `200 OK`. With a multi-vendor split key (one of two vendors compromised) and a deferred-decryption committee (one of three notaries corrupt, threshold two), the same action is never enabled, and the inductive check of `no_forged_200_accepted` succeeds.],
  src: "veil/CommonsMind.lean · veil/CommonsMind/CognitionAntiReroll.lean",
)

What did running three methods buy? The universal proofs establish properties for every parameter set, which no finite check can. The mutation checks establish that the model is sensitive to the defenses it claims to need, which no universal proof can. The Veil specification, written separately and with a richer adversary, found a genuine policy question, automatic fallback on silence, on which the first model had taken the weaker position. None of the three replaces the others.

#spec-card(
  "Public Operatorless Agent episode and constitutional discipline",
  tag: "CommonsMind / ConstitutionMode",
  purpose: [Specify how an untrusted keeper can propose one episode under fixed treasury and cognition rules.],
  inputs: [Current root, epoch, episode number, inbox seal, gas or pending wakeup, vault and host-checked cognition evidence.],
  outputs: [An accepted Rust step advances the root and episode counter and updates local accounting. A payout requires a separate consumer.],
  law: [Given initial coverage, the Lean model preserves the reserve. External mail cannot spend treasury funds. Accepted open-weights steps from the same revealed state agree on the next cortex, mask, seed and prompt.],
  refusals: [Rust rejects stale episodes, a mismatched inbox, an early worker beacon and excess spending. Silence alone cannot trigger migration in Rust or Veil.],
  proof: [PanZk/Bushel/CommonsMindModel.lean · veil/CommonsMind.lean and the five models above · Rust exercises in `commons_mind.rs` and `protocol_lab/poa.rs`],
)

== A private agent with work in flight <ch-poa-private>

Alice closes her laptop while a tool call is outstanding. She would like the result written to one cell and her service provider paid for completed work. She would also like to come back tomorrow and change providers herself. Giving the next operator her account key would solve the first problem at the expense of the second. What can she hand over instead?

=== Which call does this answer?

A Bushel host retains a *pending form* identifying the suspended call, its expected evidence, its destination and the bounds on any further action. The checker in `agent_continuation.rs` distinguishes evidence by the promise the caller asked for. A `ModelReceipt` checks a worker's signature against a pinned key, channel, model, sequence and query. It establishes what that worker attested. A `Kernel` reply requires a proof for the registered computation on the specified arguments under the pending form's digest. A host can park a verified answer before the method that will receive it is installed.

#counterexample-box(
  "Two right answers to different calls",
  [Two suspended calls ask for the same Catena computation on the same 18 input words. They reserve different versions of selector 2. The two proofs give identical statement and output digests. Even a port computed from those public fields under the requested context agrees. Verification of the sibling proof under the requested form fails. The host needs the original transcript binding before it can treat the answer as belonging to this call.],
  src: "panzk-zkvm/examples/powercall_evidence.rs",
)

When Alice and the class controller both sign a reservation, they bind the form and the complete method entry. A proposed replacement table must contain each live reserved selector exactly once with the agreed circuit and flags. An ordinary suspension carries no such promise. Two incompatible reservations can make an upgrade wait for delivery or expiry. The reservation guarantees method coverage. The effect remains the write and optional action specified by the form.

#example-box("A correct reply that costs too much")[
  The `live_agent_restarts` test uses a fixture floor and real membrane proofs. One process suspends two calls and parks a proved answer. A second restores the checkpoint, installs the handler and delivers that answer, spending 120 of a 500-unit grant. A third process now sees 380 available. A proposed 450-unit debit fails with the checkpoint unchanged. A 90-unit debit succeeds and leaves total spending at 210. On a separate copy, dropping the grant before restart also blocks delivery.
]

The `agent_call_status` query reports remaining headroom at the time of the read. Delivery still checks the live handler, owner authorization, expiry, unconsumed form, current cell and any grant and membrane needed for the action. The host rechecks parked evidence on restore and delivery. The one-shot result in `LiveUpgrade.lean` follows one history through a faithful restart. Copying a checkpoint can give two hosts that each see the same unconsumed form.

=== Who finishes the order?

The personal machine exercise puts two obligations in one Lair. A service is running when the owner admits a SOL order. The order finishes first. The parent `Book` in `lair/obligations.rs` records an owner-authorized commitment and designated finisher for each child. A finisher can attach one terminal commitment. The parent reserves room for completion at admission, allowing up to 1,024 children. The consumer of each child still checks its own evidence.

#manual-table(
  (96pt, 1fr, 1fr),
  [*Role*], [*What the holder can do*], [*What remains elsewhere*],
  [Order successor], [Sign a challenge for the draft already selected under the owner's mandate.], [The controller holds the executor key. The origin bank has already paid the solver or refunded the maker.],
  [Service watcher], [Observe earnings and request a collection attempt under a live grant.], [The worker keeps the private voucher. Settlement requires a payment proof and an unspent input.],
  [Returning owner], [Reopen a private copy and check both outcomes against independently authenticated heads.], [A note opening at insertion still needs a current path and a non-consumption check before spending.],
)

At the order boundary, `FinishGate` checks the mandate signed before funding, the exact object and grant lineage, a trusted clock and grant head, and the holder's signature over the selected draft. The grant has zero spending budget. The successor can recover an interrupted outbound signature through the controller. It cannot select another payee or place an order. The Lair's local callback moves zero value. In the private LiteSVM exercise the winning solver spends its 5,000,000 test lamports onward with its own key.

On the separate service ledger, three PayWord ticks earn six units out of ten. A spent input alone leaves the outcome unknown. In the paid run the reader checks the collection proof, consumed input and two unspent outputs, six to the worker and four back to the buyer. In the refund run the SOL order has ended and the service is still open. A parent marked “finished” for the whole machine would lose precisely this information.

=== Which history can an operator continue?

A crash can leave the controller with a confirmed callback, the worker with a large proof and the buyer with no voucher issued yet. In the paid inference restart exercise the buyer rechecks the saved response and issues one voucher. A second crash comes after worker acceptance, before acknowledgement. The buyer and worker compare the exact frame on restart. Redelivery advances zero ticks. Losing the only copy of the outstanding proof could strand the callback even with an authentic controller digest. #link(<ch-purchase>)[Chapter 21] follows the purchase through the participants' records.

Changing operators adds another decision. Two otherwise eligible transfers may start from the same paid prefix. Controllers sharing a trusted publication directory can use `publish_successor` to reserve one winner per kernel and predecessor. Preserve the private intent before publication. After an interruption, read the winner and reconcile any effects already performed. The public digest chooses between competing transfers. The successor still needs the matching records, a live grant and its own credentials.

This ordering holds among writers sharing one protected directory. Independent copies can diverge. The personal exercise uses local test identities and separate bank and service heads, with no atomic transaction across them. The return reader aborts if the heads change during inspection. #link(<ch-operations>)[Chapter 22] takes up the operational question of which records and independent pins have to survive.
