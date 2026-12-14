#import "_style.typ": *
#import "_diagrams.typ": *

// Inline code inside vector figures uses a small mono face instead of the body-size raw box.
#let fig-raw(body) = {
  show raw.where(block: false): it => text(font: "DejaVu Sans Mono", size: 6.1pt, it.text)
  body
}

= Real-time worlds, anti-kleptographic telemetry, and the Public Operatorless Agent <ch-poa>

Chapters 11 through 14 dealt with computations that finish: an inference request returns, a tensor is decrypted, an onion packet is delivered, a signature aggregate is verified. This chapter is about three workloads that never finish. A multiplayer world ticks a thousand times a second for as long as anyone is playing. A power meter on a datacenter feeder reports every interval of every epoch for years. A public agent wakes, reads its mail, thinks, and acts, epoch after epoch, with nobody holding the key that would stop it.

All three share a constraint that changes the engineering. None of them can afford to stop and produce a succinct proof for every event, and none of them can afford to let the party running the loop decide what the loop did. The sections below build, for each workload, the naive design an engineer reaches for first, show the concrete cheat that breaks it, and then assemble the DreggOS construction piece by piece from the gaps.

== Kilohertz worlds with causal Silent-VOLE

Consider a sandbox physics world, a distributed `gmod`-style server, or the arcade game Flappy DREGGon that ships with the workshop as a `427 KiB` WebAssembly bundle. Each runs a fixed-step simulation loop: read inputs, integrate positions, resolve contacts, publish state. Arcade loops tick at `60 Hz`; rigid-body and haptic loops tick at `240 Hz` to `4 kHz`. At `1 kHz` the whole budget for a frame is one millisecond.

=== Three designs that fail

The first design trusts each client to report its own position. That is how teleport and wall-clip cheats are born: the client simply reports a position it never reached. The second design makes the server authoritative. That moves the trust to whoever runs the server, and it still leaves nothing a third party can check when a player claims an on-chain bounty for clearing a dungeon. The third design is the one a proof-system engineer reaches for: prove every frame with a succinct argument.

The third design fails on latency alone. A Merkle-committed Fiat–Shamir proof needs the whole block of witness before it can compute the root that seeds its challenges, so it cannot even start until the frame is over. The fastest non-interactive run proof in the workshop, a `Qrom128` `MicroVoleith` proof over a full Flappy DREGGon run, takes `34.9 ms`. At `1 kHz` that proof would arrive thirty-five frames late, and the next thirty-four proofs would queue behind it.

DreggOS therefore runs real-time simulation in two gears. During live play, the prover and verifier authenticate every tick causally, as the packet arrives, using correlated randomness that was prepared before the match. When something must become public (a match ends, a dungeon room changes hands, a player claims a bounty), the session folds everything verified so far into one non-interactive post-quantum receipt and settles it through `Anchorcall`. @fig-vole-stream shows both gears.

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
       4. `Anchorcall` settles the bounty]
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
  caption: [The two gears of a real-time session. Offline, a `Half-Tree` GGM tree expands short seeds into VOLE correlations held in a ring. Online, each frame consumes one correlation set and is checked on arrival. Verified windows fold into a cold checkpoint that becomes a public, non-interactive receipt; ticks still in the pending window can never enter a checkpoint.],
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

What exactly does a tick prove? For a physics world, it proves that the frame obeyed the laws of motion and that bodies did not pass through each other. Floating-point engines cannot serve here: as #link(<appD-numerics>)[Appendix D.4] shows, IEEE-754 addition is not associative, so two machines replaying the same inputs can disagree in the last bit and a replay proof becomes a coin toss. DreggOS writes rigid-body contact in fixed-point integers and states it as a Karush–Kuhn–Tucker certificate, which the verifier checks with comparisons and multiplications only.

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

When a run ends, someone must decide whether it earned a bounty. The legacy design was a 303-row circuit written by hand in Rust, and every drift between that circuit and the game rules was a potential exploit. The workshop's single-source rule, which the code calls Law \#1, says relations are authored in Lean and the Rust side only consumes artifacts. `FlappyRunSlabEmit.lean` is the authoritative `SlabDsl` description of the run circuit and defines the encoded bytes of `flappy_run_v1.slbc` (`flappyRunSlbcBytes`); the WebAssembly prover and the `FDRP0002` settlement envelope in the devnet daemon both load the checked-in artifact. One link is still manual: no build target yet regenerates the checked-in file from those bytes or compares the two, a gap Chapter 16 lists among the outer boundaries.

The circuit's public statement is 35 full-width 64-bit words, laid out in @fig-flappy-pub. Three single-block `TurboSHAKE256` commitments (domain byte `0x1F`) tie it together. Each preimage is a 7-byte ASCII prefix plus sixteen 64-bit words, $7 + 16 dot 8 = 135$ bytes, exactly one sponge block. The first binds the prover's key to the dungeon; the second binds the prover secret, dungeon root, input tape and the verified causal VOLE root from the hot gear; the third binds that digest to the bounty tag, the shielded winner's `owner_root` (Chapter 8), and the score, tick, crystal, portal and amount words.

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

Inside the circuit, policy guards close the degenerate claims that the hand-written version admitted: both flags are bits, `bountyClaimable` equals `clearedFlag AND bountyEnabled`, an enabled bounty has a nonzero amount, and a cleared run has a nonzero tick count. A single-use run nullifier, derived from the same commitments, prevents the same input tape from claiming twice.

#spec-card(
  "Causal physics session, checkpoint, and bounty receipt",
  tag: "StreamingVoleSession / flappy_run_v1.slbc / FDRP0002",
  purpose: [Authenticate a kilohertz deterministic simulation tick by tick, then fold the verified prefix into one public post-quantum receipt that can pay a shielded bounty.],
  inputs: [Pre-expanded VOLE ring under verifier secret $Delta in "GF"(2^320)$; per-tick masked wires and QuickSilver aggregate; on checkpoint, `dungeonRoot`, `inputTapeCommit`, `causalVoleRoot`, `bountyAppTag`, `winnerOwnerRoot` (32 B each) and seven scalars.],
  outputs: [Per-tick accept or `FaultyTick(seq)`; cold `MicroVoleith` proof (`Fast128`, `Compact128` or `Qrom128`); `SLBC` statement with `attestationDigest`; settlement through `Anchorcall`.],
  law: [At-most-once tick consumption; $2^(-319)$ forgery bound per opening; checkpoints only of verified ticks; KKT momentum conservation, complementarity and non-penetration over exact integers; full-width public words.],
  refusals: [Replayed, expired or `u64::MAX` sequence numbers; reused pads; out-of-range headers; penetrating pairs without a separating plane; negative impulses; checkpoint with nonempty `pending`; zero-tick cleared runs; zero-amount enabled bounties.],
  proof: [Dsig/Crypto/StreamingVoleAndKkt.lean · Dreggference/FlappyRunSlabEmit.lean (flappyRunCircuit_sound, flappyRunCircuit_shape). Measured: 60 Hz game, 40 µs VOLE per frame, 34.9 ms Qrom128 run proof.],
)

== Anti-kleptographic post-quantum telemetry

The second workload comes from a different world. Proposals for verifying agreements about AI compute ask datacenter operators to report how much power their accelerators drew and how heavily their interconnects were used, interval by interval, so that a treaty partner can check the totals against an agreed envelope. The `aikwua` project builds the proof side of such a meter. Its requirements pull in two directions: the verifier must be convinced that the readings stayed within the envelope, and the readings themselves, which reveal training schedules and cluster topology, must stay private.

=== Why signing the readings is not enough

The naive design installs a tamper-resistant meter that signs each batch of readings with ECDSA. It fails three ways. It is not post-quantum. Publishing signed readings leaks the workload. The third failure is the subtle one, and it gives the section its name. A randomized signature scheme lets the signer choose a fresh nonce $k$ for every signature, and any party who controls the meter firmware can choose $k$ to encode information instead of drawing it at random. Young and Yung called this kleptography (`[YY96]`): a subverted device whose outputs verify perfectly while leaking secrets through a channel that only the attacker can read. For a treaty meter the threat is concrete. A meter built by one party could leak the other party's private telemetry, 256 bits per batch, inside signatures that every auditor accepts.

Deterministic signing in the style of RFC 6979 looks like a fix, but determinism that only the signer can check is a promise rather than a property. An outside verifier cannot recompute $k$ without the secret key, so a subverted meter can still choose freely and nobody can tell.

DreggOS makes the determinism provable. The meter's attestation is a hash of exactly five inputs: the meter's enrolled secret key, a fresh nonce commitment from a host-side boundary diode, the commitment to the private batch, the epoch, and the meter identity. The zero-knowledge proof of each epoch shows that the published attestation equals that hash. Once those inputs are fixed, there is exactly one valid tag, so the meter has nothing left to choose and the channel has zero capacity. The host nonce matters too: because the diode contributes fresh randomness the meter cannot predict, the meter cannot precompute a table of tags for future epochs, and because the meter contributes its key, the host cannot forge attestations alone. Neither side can act unilaterally.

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

The transition enforces four things. All 128 samples lie inside the envelope, compiled to an 11-state automaton and checked by a lookup argument. The epoch advances by exactly one, and the epoch nullifier, bound to the previous salt, blocks rollback to an earlier state. Cumulative energy and high-link counts increase by exactly the batch totals and stay under the public caps. And every commitment, including the co-committed attestation, is recomputed in the circuit. The verifier sees 24 public scalars and nothing else.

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
  caption: [The `aikwua` hiding state chain. Only state commitments, nullifiers and caps are public. Each epoch's private batch and the host diode's fresh nonce enter a proof $pi_e$ whose attestation is a deterministic function of its inputs, so a subverted meter has no free bits in which to hide data.],
) <fig-aikwua-chain>

=== Paying for post-quantum keys once

A post-quantum signature key is large, and recomputing what depends only on the key every epoch wastes most of the circuit. An ML-DSA-65 public key (`K = 6`, `L = 5`) is 1,952 bytes. Expanding its matrix $A$ costs 150 `SHAKE128` permutations, and hashing the key into `tr` costs 15 more; only 10 permutations per signature depend on the message. `aikwua` enrolls the static leaf (`tr`, a commitment to $A$, and $t_1$) once per meter and lets every epoch refer to the leaf, cutting dynamic Keccak work from 175 permutations to 10, a factor of 17.5. The exact counts are a decided Lean identity.

#invariant-box(
  "State-chain soundness with explicit extraction",
  [For every public assignment and witness satisfying the emitted six-table descriptor, the explicitly extracted transition satisfies every clause of `StateChainSpec`: 128 samples inside the envelope, epoch step by exactly one, exact cumulative updates under the caps, and exact `Poseidon2` commitments for both states, the nullifier, the enrolled key leaf, the eight-block batch sponge and the co-committed attestation. A multi-epoch theorem inducts from the genesis state over arbitrary chains.],
  src: "Aikwua/StateChainSound.lean (stateChainDescriptor_sound) · Aikwua/StateChain.lean (stateChain_multi_epoch_sound) · Aikwua/AntiKleptoPq.lean (staticPk_keccak_reduction)",
)

Two deployed tiers exist. `Everyday80` (at least 80-bit QROM security at $2^40$ queries) produces `230,303 B` proofs in `876 ms` with `19.9 ms` verification; `Standard128` (at least 128-bit QROM security at $2^64$) produces `331,631 B` proofs in `843 ms` with `12.5 ms` verification, both at `84.6 MB` peak memory on a 32-core host. The descriptor is emitted by Lean as canonical dCBOR (`119,082 B`) and checked byte for byte against the copy the Rust prover loads.

The scope is stated plainly in the repository and repeated in Chapter 16. The Lean theorems prove soundness of the descriptor, multi-epoch accounting and tag uniqueness. A composed honest-verifier zero-knowledge theorem for the hiding prover, and a byte-level refinement from the Rust verifier to the descriptor's satisfaction predicate, remain open in the upstream proof system. Verifying an external ML-DSA-65 signature over the enrolled leaf inside the circuit is a separate composition.

== The Public Operatorless Agent

In the late eighteenth century, the *Public Universal Friend* walked through New England as a preacher who had renounced a birth name, legal gender, and private proprietorship, answering to no human master while speaking and acting openly in the commons.

A *Public Operatorless Agent* (`CommonsMind`) is the software realization of that stance. Once instantiated, nobody holds an admin key, spending key, or kill switch for the agent: neither its author, nor the server running inference, nor the relayer submitting transactions. Any untrusted *keeper* can step the agent's cognition forward and earn a bounded fee, yet no keeper can forge its thoughts, bias its randomness, spam its treasury to zero, or rewrite its constitution outside the rules pinned at genesis.

#rationale("Why most autonomous agents fail the operatorless test")[
  Systems advertised as autonomous on-chain agents are usually puppets with extra steps. A developer holds an enclave root key, an upgrade multisig, or an API billing account whose revocation silences or steers the agent. Making a Public Operatorless Agent genuine means defeating, without reintroducing a guardian, five attacks: keepers who reroll thoughts or grind the inbox; senders who pump the treasury dry with mail; a single compromised enclave that forges server replies; an API provider that deprecates the model the agent depends on; and poisoned mail that gets honest mail censored alongside it.
]

The naive designs fail in instructive order. An agent whose author holds a key is an agent with an operator. An agent inside a trusted enclave has an operator too: the enclave vendor's root key. An agent that anyone can step, with no further rules, belongs to whichever keeper is most willing to rerun it until it says what the keeper wants. An agent whose treasury pays for every message it receives can be drained by anyone with a script. Each subsection below closes one of these gaps, and the final subsection explains how three independent verification methods check that the closures hold.

=== Spatial survival floor and two gas pools

The agent's `PrefixRadixUmem` state (Chapter 2) and `DRGPOOL5` treasury (Chapter 8) are split across two disjoint subtrees, $S_"floor" * S_"ext"$, paired with two separate gas pools (@fig-poa-spatial). An external caller sending `postMail` must attach `gasPaid >= minMailGas` into `mailGasEscrow` on $S_"ext"$, and processing external mail draws keeper gas from that escrow only. The agent's `vaultFree` treasury on $S_"floor"$ pays only for `SelfScheduledWakeup`s that the agent's own previous thought scheduled, capped at `maxEpochSpend` per epoch, and no turn may take `vaultFree` below `floorReserve`. Because the floor lives on its own prefix, the layout-free floor exit of Chapter 3 can reclaim it under any future upgrade of $S_"ext"$.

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
      Reclaimable via layout-free `.zolean` floor exit under any upgrade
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
  caption: [Spatial separation $S_"floor" * S_"ext"$ in a Public Operatorless Agent. External mail pays from sender-escrowed gas on $S_"ext"$; the agent's own `vaultFree` treasury funds only self-scheduled wakeups and can never dip below `floorReserve`.],
) <fig-poa-spatial>

#example-box("Spam, wakeups, and the floor in the protocol lab")[
  The `#lab` Protocol Workbench instantiates an agent with a genesis treasury of 1,000, `floorReserve = 940`, `maxEpochSpend = 50`, `minMailGas = 1`, and a default wakeup spend of 10. Pressing its `spam_1000_mails` button posts a thousand messages, each escrowing its own gas: `mailGasEscrow` grows by 1,000 and `vaultFree` stays at exactly 1,000. Self-scheduled wakeups now spend from the treasury. Five wakeups in one epoch spend 50 and the sixth is refused by the epoch cap. After the epoch rolls, one more wakeup brings `vaultFree` to 940, and every further treasury spend is refused because it would cross the floor. The lab's attack switches (`floor_breach`, `epoch_overspend`, `mail_pump`, `reroll_beacon`) submit exactly the mutated actions that the model checker below refutes.
]

#invariant-box(
  "Floor reserve, mail pump, and refusal invariance",
  [For every parameter set with `floorReserve <= initialTreasury` and every finite action list, the reachable state satisfies `floorReserve <= vaultFree`, the processed-mail mask is contained in the inbox mask, and an `.immutable` constitution still equals its genesis identifier. `postMail` never changes `vaultFree` or the settled total; any external-mail cognition step that proposes a positive spend is refused; and every refused step leaves cortex and treasury bit for bit unchanged. Projecting onto $S_"floor"$ keeps the floor exit runnable via `blindSibling` on $S_"ext"$.],
  src: "PanZk/Bushel/CommonsMindModel.lean (cmInv_reachable, mail_pump_never_drains_treasury, cmNext_refused_invariant, floor_reserve_spatial_exit_preserved)",
)

=== Two anti-grinding cognition substrates

A keeper who can see the agent's next thought before committing to it can discard thoughts it dislikes and try again. The agent supports two cognition substrates, and each closes that window differently (@fig-poa-sequence).

Under the *open-weights substrate* (`openWeights`), the model is public and any keeper can run it. Stepping takes two phases. First, `sealInboxFrontier` commits exactly which pending messages this episode will read, before the public randomness beacon for the epoch is known. Second, once the beacon reveals $B_e$, the sampling seed
$ "seed" = H("constitution", "epoch", "cortex", "sealedInbox", B_e) $
is fully determined. A keeper who sealed the inbox cannot reorder it after seeing $B_e$, and a keeper who sees $B_e$ cannot change the inbox that was sealed. Two keepers who both submit valid cognition receipts necessarily produce the same next cortex.

Under the *frontier API substrate* (`frontierZkTls`), the model sits behind a commercial API that the keeper calls with its own credentials. Determinism is not available here, because the keeper could run a deterministic request on a private key first, see the answer, and decide whether to submit. So the canonical request pins a positive sampling temperature ($T > 0$), the keeper takes a bonded lease (`leaseBond`) for the current `episodeSeq`, and the TLS session runs through the threshold notary of #link(<ch-onion-zktls>)[Chapter 11]. In that protocol the committee runs the handshake on shares; the server's application traffic key exists nowhere until $t$ notaries have signed a transcript fixing the request and response record digests, so the keeper cannot read the completion before it is committed. Abandoning a lease forfeits the bond, and the phase returns to idle so a crashed keeper cannot wedge the agent.

#invariant-box(
  "Unique next thought, forfeited abandonment",
  [Once `sealInboxFrontier` and `revealBeacon` have fixed the sealed mask and beacon, any two accepted open-weights steps by any two keepers yield equal `cortexHash`, equal processed mask, equal seed and equal prompt hash. Abandoning a notary lease always sets the holder's forfeited-bond bit, returns the phase to idle, and leaves `vaultFree` and `cortexHash` unchanged.],
  src: "PanZk/Bushel/CommonsMindModel.lean (openWeights_unique_next_thought, frontier_abandon_always_forfeits_bond)",
)

#figure(
  sequence-ladder(
    (
      ("Public caller", "External sender", rgb("#eef4fa")),
      ("Untrusted keeper", "Permissionless stepper", rgb("#fdf8f2")),
      ("Anchor / beacon", "Spine · Solana · EVM", rgb("#f3f7ee")),
      ("pqtlsn / verifier", "Notary & sem_vm", rgb("#f6f2fa")),
    ),
    (
      ("msg", 0, 2, "1. postMail(msg, gasPaid >= minMailGas)", "Credits mailGasEscrow on S_ext (0 vaultFree touch)"),
      ("msg", 1, 2, "2. sealInboxFrontier(episodeSeq)", "Freezes exact inbox prefix before beacon reveal"),
      ("note", 2, "Beacon B_e fixes the seed"),
      ("msg", 1, 3, "3. Run cognition + tool calls", "zkML receipt or threshold-notarized TLS exchange"),
      ("msg", 3, 1, "4. Return 48 B DRGLINK/BUS/v1 receipt", "Welded with .zolean floor proof if spending"),
      ("msg", 1, 2, "5. Commit next cortex + wakeup", "Keeper paid from mailGasEscrow; floorReserve kept"),
    ),
    col-spacing: 3.9,
    row-step: 0.96,
  ),
  kind: image,
  supplement: [Figure],
  caption: [Two-phase anti-grinding episode for a Public Operatorless Agent. Sealing the inbox frontier before the beacon ticks prevents keepers from cherry-picking stimuli or rerolling completions.],
) <fig-poa-sequence>

=== When the endpoint goes silent

A frontier model can disappear: the provider deprecates it, revokes the account, or goes out of business. The two models of the agent in the workshop take different positions on what should happen next, and the difference is worth recording because it was found by building both.

The Lean model, `CommonsMindModel.lean`, includes `fallbackAfterDormancy`: after `dormancyEras` silent epochs, any caller can switch the agent back to its pinned open-weights checkpoint with treasury and cortex intact, so that corporate shutdown never ends the mind. The Veil model, written later and with an adversary that can also cause silence, rejects automatic downgrade. An attacker who can make the endpoint look dead for a few epochs, by denial of service or by bribing keepers to stop calling it, could otherwise force the agent onto a weaker substrate at a moment of the attacker's choosing. In the Veil model, silence moves the agent into hibernation with its treasury frozen and its substrate unchanged. Migration requires one of two positive acts. Either the agent itself proposes a successor and reaffirms the proposal across $K = 2$ separate episodes, with any single dissenting episode cancelling the proposal (so a one-episode prompt injection cannot hijack succession), or a claimant posts a bonded deprecation claim that the endpoint is permanently dead, and any unleased canary probe that receives a `200 OK` during the challenge window refutes it, slashes the claimant, and pays the refuter.

Both models are kept. The first proves that a dormancy path preserves the floor and cortex; the second proves that no silence-driven path reaches a substrate weaker than the one the agent chose. A deployment pins one policy in its constitution.

=== Constitution modes

The constitution is the agent's pinned charter: its prompt preamble, spending policy and substrate choice. `ConstitutionMode` fixes at genesis how it may change. Under `.immutable` it never changes: `cmInv_reachable` carries `constitutionId = genesisConstitutionId` as a clause of the reachable-state invariant, and a concrete refuter in the same file checks that `proposeSelfUpgrade` from the initial state is refused with `constitutionImmutable`. Under `.selfTimelocked(d)`, only an upgrade proposed by the agent's own authenticated cognition is admissible, and it cannot activate until $d$ full epochs have passed. The timelock is verified by the exhaustive model check over `.selfTimelocked 1`, which confirms that upgrades occur only at epoch 1 or later and never at epoch 0. (Earlier drafts of this manual cited universal theorems for both modes by name; those names appear only in the module's header comment, and the guarantees are carried by the invariant clause, the refuter and the model check just described.)

=== External I/O and fault localization

Inside `sem_vm`, a `Cell` never opens a raw socket. Each external read or tool call becomes an entry in an append-only I/O journal on $S_"ext"$, recording the server name, the request digest and the notarized response record digest. The threshold notary signs the domain-separated transcript `"PZKTLS/THSESSION/v1"`, which binds the committee, the server name, the handshake hash and both record digests, and the journal entry is welded into the episode transition across 48-byte `DRGLINK/BUS/v1` ports (Chapter 6). Anyone can replay the episode against the journal and obtain the same cortex.

Real APIs fail, and how the agent reacts to failure is an attack surface. A naive agent treats every non-`200` response alike. If it blames the keeper, a provider outage slashes honest keepers. If it drops the batch, a single poisoned message, crafted to make the provider reject the prompt, silently censors every honest message sealed alongside it. And if any keeper's report of a rejection is believed, a Sybil keeper can send a malformed header, receive a `400` it caused itself, and censor whatever it likes.

The agent therefore splits HTTP faults three ways. A `401`, `403` or `429` is a keeper credential fault: the batch is not consumed, the lease is released, and the keeper forfeits its lease fee. A `5xx` is a provider fault: the batch is not consumed, the lease is released, and nobody is penalized. A `400`, `413` or `422` is a prompt rejection, and only rejections under the pinned `Authorization: Bearer` header template count, so a keeper cannot manufacture one with a malformed request. Once `poison_quorum_m` distinct keepers have observed a rejection of the same batch, a batch with more than one message is halved, and the halving repeats until the poison message stands alone and is quarantined.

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
  Mail 0 through 7 is sealed as one batch; message 5 is poison and the quorum is $m = 2$. The batch $[0, 7]$ draws two independent `400`s and halves to $[0, 3]$, which returns `200`, so messages 0–3 execute. The remainder $[4, 7]$ is sealed, draws a quorum of `400`s, halves to $[4, 5]$, draws another quorum, halves to $[4, 4]$, and executes message 4. The remainder $[5, 7]$ halves to $[5, 6]$ and then to $[5, 5]$; with $"lo" = "hi"$, the next quorum quarantines message 5. Finally $[6, 7]$ returns `200`. Every honest message executed, the poison message was the only one refused, and the provider saw nine sealed batches rather than one call per message. @fig-poa-split traces the same run.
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
  caption: [Binary-split localization of a poison message (slot `p`). Each row is one sealed batch; a quorum of two independent `400` replies halves the batch, a `200` executes it, and a singleton that still draws a quorum is quarantined. Honest co-batched messages always execute.],
) <fig-poa-split>

=== Dual-method verification

A protocol of this many moving parts invites a specific failure of formal methods: a proof that is correct about a model that is wrong. The agent is therefore checked three times, from angles chosen so that each covers a blind spot of the others.

The first angle is universal induction in Lean 4. `CommonsMindModel.lean` defines the transition function `cmStep` over all parameter sets and proves the theorems quoted above for every finite trace. These proofs are as strong as their statements and no stronger: if the model omitted a check, the theorems would still be true of the model.

The second angle closes that gap from inside the same file. A breadth-first model checker, run at compile time by `#guard`, exhaustively explores the reachable states of small instances (two keepers, two epochs, a spend cap of 3) under both a frontier-with-fallback configuration and an open-weights `.selfTimelocked 1` configuration, more than 200 states each, checking the invariant, crash-resilient liveness (a surviving keeper can always progress when there is mail and gas) and the timelock. Three further `#guard`s run the same checker on deliberately broken transition functions: one omits the spend cap, one pays external mail gas out of `vaultFree`, and one lets a keeper pick the inbox mask after the beacon. Each mutation must be caught. A checker that cannot tell a broken protocol from a sound one fails the build.

The third angle is an independent specification in Veil 2.0 (`[PGK+25]`), a framework for transition systems embedded in Lean that discharges invariants through SMT solvers. It lives in its own project under `veil/` because Veil requires `lean-smt`, `Loom`, `Lentil` and other packages and pins Lean `v4.35.0`, while the primary trees use no external dependencies and build on `v4.37.0-rc2`. The Veil specification decomposes the agent into five sub-protocols plus one coupled model. Each sub-protocol carries four kinds of check: an exhaustive `#model_check` over small finite instances; mutation counterexamples asserted with `#guard_msgs`, which fail the build unless the checker prints the expected violation (eighteen across the five sub-protocols, and one more in the coupled model); symbolic `sat trace` and `unsat trace` queries, which show that intended behaviors are reachable (guarding against vacuous invariants) and that attacks are unreachable within a step bound; and `#check_invariants`, which proves the safety properties inductively for unbounded state.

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
  purpose: [Advance an admin-keyless public agent across external mail or self-scheduled wakeups with a guaranteed survival reserve, anti-grinding uniqueness, and replayable external I/O.],
  inputs: [Sealed inbox frontier or `ClockWheel` wakeup ticket; beacon output $B_e$ or bonded `frontierZkTls` notary receipt; I/O journal entries across `DRGLINK/BUS/v1` ports; optional `.zolean` treasury-spend floor certificate.],
  outputs: [Updated `cortex` commitment on $S_"ext"$; outbound capabilities, messages and `SelfScheduledWakeup`s; keeper fee from `mailGasEscrow` or capped treasury spend.],
  law: [(1) `vaultFree >= floorReserve` in every reachable state; (2) external mail draws only from `mailGasEscrow`; (3) `.immutable` never changes the constitution and `.selfTimelocked(d)` admits only self-proposed upgrades after $d$ epochs; (4) after seal and beacon the next thought is unique; (5) only poison mail is ever refused.],
  refusals: [Post-beacon inbox selection; temperature-0 frontier requests; abandoned leases (bond forfeited); mail-funded treasury draws; uncertified treasury outflows; unpinned-header `400`s; silence-driven downgrade (Veil policy).],
  proof: [PanZk/Bushel/CommonsMindModel.lean (cmInv_reachable, openWeights_unique_next_thought, mail_pump_never_drains_treasury, frontier_abandon_always_forfeits_bond, dormancy_fallback_saves_mind, compile-time BFS and 3 mutation `#guard`s) · veil/CommonsMind.lean and its five sub-protocol files (`#model_check`, `#check_invariants`, `sat`/`unsat trace`, 19 `#guard_msgs` mutations)],
)
