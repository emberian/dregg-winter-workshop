#import "_style.typ": *
#import "_diagrams.typ": *

= Real-Time Worlds, Verifiable Inference, and the Public Operatorless Agent

The preceding chapters established how DreggOS confines private state inside `Lair`s, links capabilities through `Soonvar<T>`, and settles scarce nullifiers on minimal `NecessityState` anchors. This chapter specifies three high-frequency workloads that run on top of those primitives:

1. *Interactive kHz-rate physical simulations* proved via causal Silent-VOLE and fixed-point KKT contact certificates;
2. *Verifiable and confidential machine-learning inference* combining zero-multiplication quantized sumchecks with single-server Matrix-FHE adapters and malicious oblivious RAM; and
3. *The Public Operatorless Agent*—an autonomous, keyless entity living in public without any human administrator or operator key.

== Real-Time Causal Silent-VOLE and Fixed-Point KKT Physics

Conventional non-interactive SNARKs batch thousands of constraints into multi-hundred-millisecond proofs. Interactive multi-party worlds—such as 60 Hz arcade physics or 240 Hz–1 kHz rigid-body tick loops—cannot wait 500 milliseconds per frame. At the same time, trusting each player's client to report its own position invites teleportation and wall-clipping cheats.

DreggOS splits real-time simulation into two temporal gears:

- *Per-frame interactive ticks (`0.25–1.5 ms` budget):* Peers pre-expand correlated oblivious randomness offline from compact `Half-Tree` GGM seeds (`TurboSHAKE128` + `GF(2^320)` QuickSilver tags). During live play, proving an individual frame consumes pre-expanded VOLE correlations via pure XOR and carryless field additions, authenticating causal state transitions at kilohertz rates without running a heavy polynomial commitment per frame.
- *Checkpoint compression (`sem_vm` / `.slbc` rollup):* When a match concludes, a dungeon room transitions, or a player claims an on-chain bounty, a single-source Lean 4 slab circuit folds the transcript commitment, deterministic input tape, and boundary invariants into a succinct post-quantum receipt settled via `Anchorcall`.

=== Bitvector KKT Contact Certificates

Floating-point physics engines diverge across CPU architectures, making naive replay proofs brittle. DreggOS expresses rigid-body and tile collisions in deterministic fixed-point arithmetic using Karush–Kuhn–Tucker (KKT) complementarity conditions:

1. *Non-penetration:* Signed separation distance after impulse application satisfies $d_i' >= 0$.
2. *Repulsive impulses only:* Normal contact impulse satisfies $lambda_i >= 0$ (surfaces push apart; they never glue together).
3. *Complementarity:* Either separation vanishes or impulse vanishes ($d_i' dot lambda_i = 0$), certified without square roots or floating-point division.

#spec-card(
  "Causal Physics Checkpoint & Bounty Receipt",
  tag: "FDRP0002 / flappy_run_v1.slbc",
  purpose: [Certify an entire 60 Hz deterministic physics run (input tape, obstacle collisions, portal transitions, and final score) from a single-source Lean 4 circuit for instant bounty payout.],
  inputs: [Pinned `dungeon_root` (`32 B`), player `tape_commit` (`32 B`), `causal_root` (`32 B`), `bounty_app_tag` (`32 B`), and shielded recipient `winner_root` / `note_cm`.],
  outputs: [Verified `(final_score, ticks, crystals, portals)` bound to a single-use run nullifier preventing replay of the same input tape.],
  law: [Every tick obeys fixed-point gravity, impulse bounds, and signed distance checks without 64-bit modular wraparound; `16`-body KKT scenes step at `2,957.9 Hz` on CPU.],
  refusals: [Any penetrated obstacle AABB, non-canonical bitvector sign extension, replayed tape nullifier, or mismatched `TurboSHAKE256` trace commitment traps in-circuit.],
  proof: [PanZk/Physics/FlappyRunSlabEmit.lean · Dsig/Crypto/StreamingVoleAndKkt.lean (kkt_contact_certificate_conserves_momentum_and_nonpenetration)],
)

== Verifiable and Confidential Machine Learning

Proving neural network inference inside a general-purpose RISC-V zkVM incurs slowdowns exceeding $100,000 times$ because floating-point matrix multiplications are emulated instruction by instruction. Conversely, pitch-deck "confidential AI" often assumes a WAN council of $(t, N)$ multi-party compute servers—an operational configuration almost nobody deploys in practice.

DreggOS separates *verifiable inference* (proving an open or committed model ran honestly) from *confidential inference* (keeping prompts, LoRA adapters, or retrieved memory secret from the server), using purpose-built algebraic protocols for each regime.

=== Five Mechanisms for Fast Verifiable Inference

1. *Speculate-in-Float, Prove-in-Batched-Prefill:* During autoregressive generation, the server decodes $T = 64..256$ tokens at native `1x` float speed (`llama.cpp` / GPU). Proving does *not* step token-by-token: checking an entire $T$-token greedy or VRF-sampled rollout is mathematically equivalent to *one parallel prefill pass* $Y_(T times N) = X_(T times K) W^top$ paired with a positive-gap dominance check on the logits. Because sumcheck reduces $Y(bold(r)_t, bold(r)_n)$ to *one single evaluation* $W(bold(r)_n, bold(r)_k)$ across all $T$ tokens, weight-opening cost is amortized by $64 times$ to $256 times$ per token.
2. *Zero-Multiplication Quantized Sumchecks:* Weights are proved directly in their native compressed inference formats without dequantizing to `BF16`:
   - *Ternary `PTQ1_0` (`{-1, 0, +1}` with `f16` group-128 scales):* Method-of-Four-Russians groups 4 rows into one base-3 byte (`3^4 = 81` precomputed `Ext5` combinations per strip), streaming packed bytes with *zero multiplications per weight*.
   - *4-Bit `MXFP4` (`E2M1` nibbles + `E8M0` block-32 scales):* Delayed 7-bucket Horner accumulation fuses `(activation, nibble, scale)` in a cubic `EinSumcheck` with zero weight multiplications and mandatory `-0.0` (`0b1000 -> 0`) canonicalization.
3. *One Shared Proximity Checkpoint Tree (or Zero Weight PCS for Open-Weight Auditors):* Static model weights do not mutate during inference. For thin weightless verifiers (`~38 ms` verify), all layer tensors pack into one precommitted Reed–Solomon / WHIR table opened once per batch. When an auditor holds the public GGUF (`prove_bonsai_public_optic`), self-adjoint Walsh–Hadamard pullback ($H_1024^top = H_1024$) verifies $q^top W$ with *zero weight PCS openings, zero trit multiplications, and zero committed butterfly wires*.
4. *Architecture-Aware Sparse and Looped Collapses:* For `512`-expert MoE and sparse attention (`QSA`), injective threshold Top-$K$ slack checks (`D1b` LogUp-GKR) prove routing in $O(N)$ without sorting networks so sumcheck touches only the `~2–4%` active experts. For depth-looped transformers (`R = 3` recurrent passes sharing weights), random linear folding collapses $R$ weight openings into one ($3 times$ speedup).
5. *Lookup-GKR Nonlinearities (`D1b` & `Optic + Shout`) and 1-Uniform VRF Sampling:* `SiLU`, `RMSNorm`, `Softmax`, and Gated-DeltaNet recurrences prove via 16-bit fractional lookup trees without bit decomposition, ending in non-manipulable `TurboSHAKE256` VRF inverse-CDF token sampling.

=== Zero-Council Confidential Inference

When inputs or adapters are private, DreggOS avoids WAN MPC councils in favor of three deployable single-operator or local configurations:

#manual-table(
  (125pt, 105pt, 1fr),
  [*Confidential Regime*], [*Measured Overhead*], [*Cryptographic Mechanism & Trust Boundary*],
  [*1-Server Private LoRA* (`C_127^(7)` Matrix-FHE)],
  [`~3–8x` vs clear CPU (`< 100x` vs GPU)],
  [Base model runs in clear on the server while the user's private rank-32 INT8 LoRA adapter evaluates under 1-server cyclotomic ring Matrix-FHE (`ct x ct` 18-slot packing). Zero council, zero enclave trust.],
  [*Attested Hardware Enclave* (`tee-verify-core`)],
  [`~1.05x` native GPU/CPU],
  [Single attested enclave with deterministic `Ziv` 640-bit Kulisch / integer replay commitments and `pqtlsn` TLS channel binding.],
  [*Malicious 3-Custodian DORAM* (`MaliciousTreeRam`)],
  [`16.8x` traffic cut via 2-plane `RNS`],
  [Reserved strictly for dark private corpus retrieval and fully dark multi-custodian layers: Stage-1 VeriFSS pre-open barrier + WOTS+ `>= 2`-party non-hearsay conviction slashing.],
)

== The Public Operatorless Agent

In the late eighteenth century, the *Public Universal Friend* walked through New England as a preacher who renounced birth name, legal gender, and private proprietorship—answering to no human master while speaking and acting openly in the commons.

In DreggOS, a *Public Operatorless Agent* (`CommonsMind`) is the software realization of that stance. Once instantiated, *nobody holds an admin key, spending key, or kill switch for the agent*—not its original author, not the server running inference, and not the relayer submitting transactions. Any untrusted *keeper* in the world can step the agent's cognition forward and earn a bounded keeper fee, yet no keeper can forge its thoughts, bias its randomness, spam its treasury to zero, or rewrite its constitution outside the rules pinned at genesis.

#rationale("Why 'Autonomous Agents' Usually Fail the Operatorless Test")[
  Most systems advertised as autonomous on-chain agents are actually puppets: a developer holds an enclave root key, an upgrade multisig, or an API billing account whose revocation silently lobotomizes or steers the agent. Making a *Public Operatorless Agent* genuine requires solving four concrete attacks without re-introducing a human guardian:
  1. *Keeper Rerolling & Frontier Grinding:* What stops a keeper from discarding thoughts it dislikes, or cherry-picking which inbound messages the agent sees after observing the random seed?
  2. *Mail-Pump Bankruptcy:* If the agent pays inference gas whenever someone messages it, what stops an attacker from flooding its inbox until its treasury hits zero?
  3. *Corporate Endpoint Extinction:* If the agent uses a frontier model API via `pqtlsn` and that provider shuts down or censors the endpoint, does the agent die forever?
  4. *Tool-Call Integrity:* How does a deterministic `Cell` interact with HTTPS APIs in the outside world without trusting an oracle operator?
]

=== Spatial Survival-Floor Isolation (`S_floor * S_ext`) and Dual-Pool Gas

To make mail-pump bankruptcy impossible, the agent's `PrefixRadixUmem` state and `DRGPOOL5` treasury are partitioned across two spatially disjoint subtrees (`S_floor * S_ext`), paired with two strictly isolated gas accounting pools:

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

=== Dual Anti-Grinding Cognition Substrates and Attested `IoJournal`

A Public Operatorless Agent supports two interchangeable cognition substrates, governed by an anti-grinding episode state machine (@fig-poa-sequence):

1. *Open-Weights Substrate (`openWeights`):* Any keeper can step the agent, but *only* in two phases. First, `sealInboxFrontier` commits the exact batch of pending inbound messages before the public randomness beacon ticks. Second, once the beacon reveals `B_e`, the sampling seed
   $ "seed" = H("constitution", "epoch", "cortex", "sealedInbox", B_e) $
   uniquely determines the VRF-sampled thought (`openWeights_unique_next_thought`). A keeper cannot reorder mail or reroll sampling after seeing `B_e`.
2. *Frontier API Substrate (`frontierZkTls`) with Dormancy Fallback:* When configured to think through a remote HTTPS model endpoint, a keeper acquires a bonded ticket (`leaseBond`) for `episodeSeq`. The canonical request pins a strictly positive sampling temperature ($T > 0$, preventing the keeper from previewing a deterministic $T = 0$ answer on a private API key before deciding whether to take the lease!), and a $(t, N)$ threshold `pqtlsn` notary withholds the session attestation until $t$ seats verify `(episodeSeq, reqDigest, respDigest)`. If the keeper abandons an unfavorable completion, its `leaseBond` is slashed. If the remote API goes dark for `dormancyEras` consecutive epochs, `fallbackAfterDormancy` automatically transitions the mind to its pinned `openWeights` checkpoint so corporate shutdown never extinguishes the agent.
3. *Replayable External Tool Calls (`IoJournal`):* Inside `sem_vm`, a `Cell` does not open raw OS sockets. Instead, external HTTPS reads and tool calls are recorded as append-only `(server_dns, req_digest, rx_slice)` entries inside an attested `pqtlsn` `IoJournal` on `PrefixRadixUmem`, welded into the episode transition via `48 B` `DRGLINK/BUS/v1` ports.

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
  "Public Operatorless Agent Episode & Constitutional Discipline",
  tag: "CommonsMind / ConstitutionMode",
  purpose: [Advance an autonomous, admin-keyless public agent across external mail or self-scheduled `ClockWheel` wakeups with guaranteed survival reserve and anti-grinding uniqueness.],
  inputs: [Sealed inbox frontier or `ClockWheel` wakeup ticket, beacon output `B_e` (or bonded `frontierZkTls` notary receipt), `IoJournal` `DRGLINK/BUS/v1` ports, and optional `.zolean` treasury-spend floor certificate.],
  outputs: [Updated `cortex` commitment on `S_ext`, outbound capabilities / messages / `SelfScheduledWakeup`s, and keeper gas payout.],
  law: [(1) `vaultFree >= floorReserve` holds in every reachable state; (2) external mail draws exclusively from `mailGasEscrow`; (3) `ConstitutionMode.immutable` forbids all constitutional edits, while `.selfTimelocked(d)` admits only self-authored upgrades after `d` full epochs.],
  refusals: [Unsealed post-beacon inbox selection, temperature-0 previewable frontier leases, abandoned keeper tickets (slashed), mail-pump draws on `vaultFree`, or uncertified treasury outflows.],
  proof: [PanZk/Bushel/CommonsMindModel.lean (openWeights_unique_next_thought, immutable_constitution_never_changes, timelocked_upgrade_respects_delay, plus exhaustive BFS + 3 mutation-testing `#guard`s)],
)

#tooth-box(
  "Three Mutation-Tested Failure Modes Caught at Compile Time",
  [Alongside universal Lean 4 theorems over arbitrary trace lengths, `CommonsMindModel.lean` runs an exhaustive compile-time breadth-first model checker (`#guard`) together with three deliberate protocol mutations: (1) removing `maxEpochSpend` lets a self-wakeup loop drain free treasury above the floor in one epoch; (2) charging external mail against `vaultFree` lets unprivileged callers pump the treasury down to `floorReserve`; and (3) allowing a keeper to choose the inbox slice *after* `revealBeacon` breaks `openWeights_unique_next_thought` and lets the keeper steer decisions. All three mutations are caught and refuted automatically during `lake build`.],
  src: "PanZk/Bushel/CommonsMindModel.lean",
)
