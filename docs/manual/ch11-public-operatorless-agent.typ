#import "_style.typ": *
#import "_diagrams.typ": *

= Real-time worlds, verifiable inference, and the Public Operatorless Agent <ch-poa>

The preceding chapters established how DreggOS confines private state inside `Lair`s, links capabilities through `Soonvar<T>`, and settles scarce nullifiers on minimal `NecessityState` anchors. This chapter specifies three high-frequency workloads layered atop those primitives: kHz-rate physical simulations proved via causal Silent-VOLE and fixed-point KKT contact certificates, verifiable and confidential machine-learning inference, and the *Public Operatorless Agent*—an autonomous, keyless entity acting openly in public with no human administrator or kill switch.

== Causal Silent-VOLE and fixed-point KKT physics

Non-interactive SNARKs batch thousands of constraints into multi-hundred-millisecond proofs. Interactive multi-party worlds—60 Hz arcade physics or 240 Hz–1 kHz rigid-body tick loops—cannot pause half a second per frame, yet trusting a client to self-report positions invites teleportation and wall-clipping cheats.

DreggOS splits real-time simulation into two temporal gears. During live play (`0.25–1.5 ms` budget per frame), peers consume pre-expanded oblivious randomness derived offline from compact `Half-Tree` GGM seeds (`TurboSHAKE128` + `GF(2^320)` QuickSilver tags; #link(<appB-qrom-vole>)[Appendix B.4]), authenticating causal state transitions via pure XOR and carryless field additions at kilohertz rates without running a polynomial commitment on every tick. When a match concludes, a dungeon room transitions, or a player claims an on-chain bounty, a single-source Lean 4 slab circuit folds the transcript commitment, deterministic input tape, and boundary invariants into one succinct post-quantum receipt settled via `Anchorcall`.

=== Bitvector KKT contact certificates

Floating-point physics engines diverge across CPU architectures (#link(<appD-numerics>)[Appendix D.4]), breaking deterministic replay proofs. DreggOS expresses rigid-body and tile collisions in fixed-point integer arithmetic using Karush–Kuhn–Tucker (KKT) complementarity conditions: after impulse application, signed separation distance must satisfy non-penetration ($d'_i >= 0$), normal contact impulses must be repulsive ($lambda_i >= 0$, never gluing surfaces together), and either separation or impulse must vanish ($d'_i dot lambda_i = 0$)—checked directly as integer inequalities without square roots or floating-point division.

#spec-card(
  "Causal physics checkpoint and bounty receipt",
  tag: "FDRP0002 / flappy_run_v1.slbc",
  purpose: [Certify an entire 60 Hz deterministic physics run (input tape, obstacle collisions, portal transitions, and final score) from a single-source Lean 4 circuit for instant bounty payout.],
  inputs: [Pinned `dungeon_root` (`32 B`), player `tape_commit` (`32 B`), `causal_root` (`32 B`), `bounty_app_tag` (`32 B`), and shielded recipient `winner_root` / `note_cm`.],
  outputs: [Verified `(final_score, ticks, crystals, portals)` bound to a single-use run nullifier preventing replay of the same input tape.],
  law: [Every tick obeys fixed-point gravity, impulse bounds, and signed distance checks without 64-bit modular wraparound; `16`-body KKT scenes step at `2,957.9 Hz` on CPU.],
  refusals: [Any penetrated obstacle AABB, non-canonical bitvector sign extension, replayed tape nullifier, or mismatched `TurboSHAKE256` trace commitment traps in-circuit.],
  proof: [PanZk/Physics/FlappyRunSlabEmit.lean · Dsig/Crypto/StreamingVoleAndKkt.lean (kkt_contact_certificate_conserves_momentum_and_nonpenetration)],
)

== Verifiable and confidential machine learning

Proving neural network inference inside a general-purpose RISC-V zkVM incurs slowdowns exceeding $100,000 times$ because floating-point matrix multiplications are emulated instruction by instruction. Conversely, many "confidential AI" proposals assume a WAN council of $(t, N)$ multi-party compute servers—an operational footprint rarely deployed in practice. DreggOS separates *verifiable inference* (proving an open or committed model ran honestly) from *confidential inference* (hiding prompts, LoRA adapters, or retrieved memory from the server), choosing purpose-built algebraic protocols for each case.

=== Mechanisms for fast verifiable inference

Five algebraic optimizations remove the bottleneck on verifiable transformer inference:

First, *speculate-in-float, prove-in-batched-prefill*: during autoregressive generation, the server decodes $T = 64..256$ tokens at native `1x` float speed (`llama.cpp` / GPU). Proving does not step token by token: checking a $T$-token greedy or VRF-sampled rollout is mathematically equivalent to one parallel prefill pass $Y_(T times N) = X_(T times K) W^top$ paired with a positive-gap dominance check on the logits. Because sumcheck (#link(<appB-sumcheck>)[Appendix B.1]) reduces $Y(bold(r)_t, bold(r)_n)$ to one single evaluation $W(bold(r)_n, bold(r)_k)$ across all $T$ tokens, weight-opening cost amortizes by $64 times$ to $256 times$ per token.

Second, *zero-multiplication quantized sumchecks*: weights are proved directly in their native compressed formats without dequantizing to `BF16`. For ternary `PTQ1_0` (`{-1, 0, +1}` with `f16` group-128 scales), the Method of Four Russians packs 4 rows into one base-3 byte (`3^4 = 81` precomputed `Ext5` combinations per strip), streaming packed bytes with zero multiplications per weight. For 4-bit `MXFP4` (`E2M1` nibbles + `E8M0` block-32 scales), delayed 7-bucket Horner accumulation fuses `(activation, nibble, scale)` inside a cubic `EinSumcheck` with zero weight multiplications and mandatory `-0.0` (`0b1000 -> 0`) canonicalization.

Third, *shared proximity checkpoints and open-weight optics*: static model weights do not mutate during inference. For thin weightless verifiers (`~38 ms` verify), all layer tensors pack into one precommitted Reed–Solomon / WHIR table (#link(<appB-rs-whir>)[Appendix B.2]) opened once per batch. When an auditor already holds the public GGUF (`prove_bonsai_public_optic`), self-adjoint Walsh–Hadamard pullback ($H_1024^top = H_1024$) checks $q^top W$ with zero weight PCS openings, zero trit multiplications, and zero committed butterfly wires.

Fourth, *architecture-aware sparse and looped collapses*: for `512`-expert MoE and sparse attention (`QSA`), injective threshold Top-$K$ slack checks (`D1b` LogUp-GKR; #link(<appB-lookups>)[Appendix B.3]) prove routing in $O(N)$ without sorting networks so sumcheck touches only the `~2–4%` active experts. For depth-looped transformers ($R = 3$ recurrent passes sharing weights), random linear folding collapses $R$ weight openings into one ($3 times$ speedup).

Fifth, *Lookup-GKR nonlinearities and VRF sampling*: `SiLU`, `RMSNorm`, `Softmax`, and Gated-DeltaNet recurrences prove via 16-bit fractional lookup trees without bit decomposition, ending in non-manipulable `TurboSHAKE256` VRF inverse-CDF token sampling.

=== Zero-council confidential inference

When prompts or adapters must remain private, DreggOS avoids WAN MPC councils in favor of three single-operator or local regimes:

#manual-table(
  (125pt, 105pt, 1fr),
  [*Confidential regime*], [*Measured overhead*], [*Cryptographic mechanism and trust boundary*],
  [*1-server private LoRA* (`C_127^(7)` Matrix-FHE)],
  [`~3–8x` vs clear CPU (`< 100x` vs GPU)],
  [Base model runs in clear on the server while the user's private rank-32 INT8 LoRA adapter evaluates under 1-server cyclotomic ring Matrix-FHE (`ct x ct` 18-slot packing). Zero council, zero enclave trust.],
  [*Attested hardware enclave* (`tee-verify-core`)],
  [`~1.05x` native GPU/CPU],
  [Single attested enclave with deterministic `Ziv` 640-bit Kulisch exact dot-product commitments (#link(<appD-numerics>)[Appendix D.4]) and `pqtlsn` TLS channel binding.],
  [*Malicious 3-custodian DORAM* (`MaliciousTreeRam`)],
  [`16.8x` traffic cut via 2-plane `RNS`],
  [Reserved for dark private corpus retrieval and fully dark multi-custodian layers: Stage-1 VeriFSS pre-open barrier + WOTS+ `>= 2`-party non-hearsay conviction slashing.],
)

== The Public Operatorless Agent

In the late eighteenth century, the *Public Universal Friend* walked through New England as a preacher who renounced birth name, legal gender, and private proprietorship—answering to no human master while speaking and acting openly in the commons.

In DreggOS, a *Public Operatorless Agent* (`CommonsMind`) is the software realization of that stance. Once instantiated, *nobody holds an admin key, spending key, or kill switch for the agent*—neither its author, nor the server running inference, nor the relayer submitting transactions. Any untrusted *keeper* can step the agent's cognition forward and earn a bounded keeper fee, yet no keeper can forge its thoughts, bias its randomness, spam its treasury to zero, or rewrite its constitution outside the rules pinned at genesis.

#rationale("Why 'autonomous agents' usually fail the operatorless test")[
  Most systems advertised as autonomous on-chain agents are puppets in disguise: a developer holds an enclave root key, an upgrade multisig, or an API billing account whose revocation silently silences or steers the agent. Making a *Public Operatorless Agent* genuine requires solving four attacks without re-introducing a human guardian: keeper rerolling and inbox frontier grinding, mail-pump treasury bankruptcy, corporate API endpoint extinction, and external tool-call integrity.
]

=== Spatial survival-floor isolation and dual-pool gas

To make mail-pump bankruptcy impossible, the agent's `PrefixRadixUmem` state and `DRGPOOL5` treasury are split across two disjoint subtrees (`S_floor * S_ext`), paired with two separate gas accounting pools (@fig-poa-spatial). External callers sending `postMail` must attach `gasPaid >= minMailGas` upfront into `mailGasEscrow` on `S_ext`, so flooding a million messages drains zero units from the agent's own treasury. The agent's `vaultFree` treasury on `S_floor` pays solely for `SelfScheduledWakeup`s capped at `<= maxEpochSpend`, while keeping `vaultFree >= floorReserve` untouchable by any turn and permanently reclaimable under layout-free `.zolean` floor exit (Chapter 3).

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Root node
    rect((3.5, 4.75), (12.1, 5.55), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 0.8pt + rgb("#1f4e78"))
    content((7.8, 5.15), text(size: 8.5pt, weight: "bold")[Public Operatorless Agent `PrefixRadixUmem` Root])

    // Left branch: S_floor
    line((6.3, 4.75), (3.55, 3.85), stroke: 0.9pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
    rect((0.3, 0.25), (6.8, 3.85), radius: 0.14, fill: rgb("#f3faf4"), stroke: 0.9pt + rgb("#2f6b3c"))
    content((3.55, 3.48), text(size: 8.5pt, weight: "bold", fill: rgb("#1e4d28"))[Genesis Survival Subtree `S_floor`])
    line((0.6, 3.18), (6.5, 3.18), stroke: 0.4pt + rgb("#a3c9ab"))
    content((3.55, 2.12), box(width: 5.9cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.5pt)
      [• *Immutable `floorReserve`:* untouchable by any turn\
       • *`vaultFree` Treasury:* pays *only* for `SelfScheduledWakeup`s (`<= maxEpochSpend`), keeping `vaultFree >= floorReserve`]
    }))
    content((3.55, 0.68), box(width: 5.9cm, fill: rgb("#e3f3e6"), inset: 3.5pt, align(center, text(size: 7.2pt, weight: "bold", fill: rgb("#1e4d28"))[
      Reclaimable via layout-free `.zolean` floor exit under any upgrade
    ])))

    // Spatial separating conjunction symbol
    content((7.8, 2.25), text(size: 16pt, weight: "bold", fill: rgb("#1f4e78"))[$*$])
    content((7.8, 1.70), text(size: 7.2pt, fill: luma(80))[disjoint prefixes])

    // Right branch: S_ext
    line((9.3, 4.75), (12.05, 3.85), stroke: 0.9pt + rgb("#7a4b1e"), mark: (end: ">", fill: rgb("#7a4b1e")))
    rect((8.8, 0.25), (15.3, 3.85), radius: 0.14, fill: rgb("#fdf8f2"), stroke: 0.9pt + rgb("#7a4b1e"))
    content((12.05, 3.48), text(size: 8.5pt, weight: "bold", fill: rgb("#5c3612"))[Extension & Inbox Subtree `S_ext`])
    line((9.1, 3.18), (15.0, 3.18), stroke: 0.4pt + rgb("#dcc0a3"))
    content((12.05, 2.12), box(width: 5.9cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.5pt)
      [• *`mailGasEscrow`:* external `postMail` attaches `gasPaid >= minMailGas` upfront\
       • *`cortex` & `IoJournal`:* episodic memory, `Soonvar`s, and attested `pqtlsn` TLS slices]
    }))
    content((12.05, 0.68), box(width: 5.9cm, fill: rgb("#f7eadb"), inset: 3.5pt, align(center, text(size: 7.2pt, weight: "bold", fill: rgb("#5c3612"))[
      Spamming 1,000,000 messages drains 0 units from `vaultFree`
    ])))
  }),
  caption: [Spatial separation `S_floor * S_ext` in a Public Operatorless Agent. External mail pays from sender-escrowed gas on `S_ext`; the agent's own `vaultFree` treasury only funds self-scheduled wakeups and can never dip below `floorReserve`.],
) <fig-poa-spatial>

=== Anti-grinding cognition substrates and attested IoJournal

A Public Operatorless Agent supports two interchangeable cognition substrates governed by an anti-grinding episode state machine (@fig-poa-sequence).

Under the *open-weights substrate* (`openWeights`), any keeper can step the agent in two phases. First, `sealInboxFrontier` commits the batch of pending inbound messages before the public randomness beacon ticks. Second, once the beacon reveals `B_e`, the sampling seed
$ "seed" = H("constitution", "epoch", "cortex", "sealedInbox", B_e) $
uniquely fixes the VRF-sampled thought (`openWeights_unique_next_thought`), so a keeper cannot reorder mail or reroll completions after seeing `B_e`.

Under the *frontier API substrate* (`frontierZkTls`), a keeper acquires a bonded ticket (`leaseBond`) for `episodeSeq`. The canonical request pins a positive sampling temperature ($T > 0$, preventing the keeper from previewing a deterministic $T = 0$ completion on a private API key before taking the lease), and a $(t, N)$ threshold `pqtlsn` notary withholds the session attestation until $t$ seats verify `(episodeSeq, reqDigest, respDigest)`. Abandoning an unfavorable completion slashes `leaseBond`. If the remote API goes dark for `dormancyEras` consecutive epochs, `fallbackAfterDormancy` automatically switches the agent back to its pinned `openWeights` checkpoint so corporate shutdown never extinguishes the mind.

Inside `sem_vm`, a `Cell` never opens raw OS sockets. External HTTPS reads and tool calls are recorded as append-only `(server_dns, req_digest, rx_slice)` entries inside an attested `pqtlsn` `IoJournal` on `PrefixRadixUmem`, welded into the episode transition across `48 B` `DRGLINK/BUS/v1` ports.

#figure(
  sequence-ladder(
    (
      ("Public Caller", "External Sender", rgb("#eef4fa")),
      ("Untrusted Keeper", "Permissionless Stepper", rgb("#fdf8f2")),
      ("Anchor / Beacon", "Spine · Solana · EVM", rgb("#f3f7ee")),
      ("pqtlsn / Verifier", "1-RTT TLS & sem_vm", rgb("#f6f2fa")),
    ),
    (
      ("msg", 0, 2, "1. postMail(msg, gasPaid >= minMailGas)", "Credits mailGasEscrow on S_ext (0 vaultFree touch)"),
      ("msg", 1, 2, "2. sealInboxFrontier(episodeSeq)", "Freezes exact inbox prefix before beacon reveal"),
      ("note", 2, "Beacon reveals B_e -> fixes unique VRF seed"),
      ("msg", 1, 3, "3. Run cognition + tool calls (IoJournal)", "Proves quantized zkML or 1-RTT X25519MLKEM768 pqtlsn"),
      ("msg", 3, 1, "4. Return 48 B DRGLINK/BUS/v1 receipt", "Welded with .zolean SafetyFloor proof if spending"),
      ("msg", 1, 2, "5. Commit next cortex + ClockWheel wakeup", "Reimburses keeper from mailGasEscrow; preserves floorReserve"),
    ),
    col-spacing: 3.9,
    row-step: 0.96,
  ),
  caption: [Two-phase anti-grinding episode execution for a Public Operatorless Agent. Sealing the inbox frontier before the beacon ticks prevents keepers from cherry-picking stimuli or rerolling completions.],
) <fig-poa-sequence>

#spec-card(
  "Public Operatorless Agent episode and constitutional discipline",
  tag: "CommonsMind / ConstitutionMode",
  purpose: [Advance an autonomous, admin-keyless public agent across external mail or self-scheduled `ClockWheel` wakeups with guaranteed survival reserve and anti-grinding uniqueness.],
  inputs: [Sealed inbox frontier or `ClockWheel` wakeup ticket, beacon output `B_e` (or bonded `frontierZkTls` notary receipt), `IoJournal` `DRGLINK/BUS/v1` ports, and optional `.zolean` treasury-spend floor certificate.],
  outputs: [Updated `cortex` commitment on `S_ext`, outbound capabilities / messages / `SelfScheduledWakeup`s, and keeper gas payout.],
  law: [(1) `vaultFree >= floorReserve` holds in every reachable state; (2) external mail draws exclusively from `mailGasEscrow`; (3) `ConstitutionMode.immutable` forbids all constitutional edits, while `.selfTimelocked(d)` admits only self-authored upgrades after `d` full epochs.],
  refusals: [Unsealed post-beacon inbox selection, temperature-0 previewable frontier leases, abandoned keeper tickets (slashed), mail-pump draws on `vaultFree`, or uncertified treasury outflows.],
  proof: [PanZk/Bushel/CommonsMindModel.lean (openWeights_unique_next_thought, immutable_constitution_never_changes, timelocked_upgrade_respects_delay, plus exhaustive BFS + 3 mutation-testing `#guard`s)],
)

#counterexample-box(
  "Three mutation-tested failure modes caught at compile time",
  [Alongside universal Lean 4 theorems over arbitrary trace lengths, `CommonsMindModel.lean` runs an exhaustive compile-time breadth-first model checker (`#guard`) together with three deliberate protocol mutations: (1) removing `maxEpochSpend` lets a self-wakeup loop drain free treasury above the floor in one epoch; (2) charging external mail against `vaultFree` lets unprivileged callers pump the treasury down to `floorReserve`; and (3) allowing a keeper to choose the inbox slice *after* `revealBeacon` breaks `openWeights_unique_next_thought` and lets the keeper steer decisions. All three mutations are caught and refuted automatically during `lake build`.],
  src: "PanZk/Bushel/CommonsMindModel.lean",
)
