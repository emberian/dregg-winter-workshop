#import "_style.typ": *
#import "_diagrams.typ": *

= Overview <ch-overview>

== Validity and ordering

Whenever one machine asks another to accept a state transition—moving a bearer asset, invoking a remote capability, or publishing the outcome of a computation—two independent questions arise. First is *validity*: did the computation obey the rules of its program and the authority of the capabilities it consumed? Second is *ordering*: if two mutually distrusting strangers might try to consume the same scarce capability in incompatible ways, which transition wins?

Most distributed ledger designs start from a tempting shortcut: put every program, every byte of user memory, and every message on one globally replicated state machine. That shortcut answers both questions at once, because every validator re-executes every step in one global sequence. The cost of collapsing them, however, is severe. A bilateral payment between peers, a local state update over gigabytes of private records, or a pure mathematical derivation must still pay global gas fees, wait for consensus finality, and disclose its inputs or metadata to the world, even when no stranger double-spend hazard exists.

If we instead try the opposite extreme—classical distributed object systems such as E and Agoric CapTP (#link(<appA-captp>)[Appendix A.3])—local execution is fast and private, and ordinary message passing touches no global ledger. Yet that model breaks down as soon as two machines do not trust one another's host runtime. Hardware page tables and capability spaces stop at the chassis wall: a malicious remote host can silently alter its bytecode, ignore a read-only marker, or fork its memory and tell two conflicting stories to two peers.

DreggOS separates validity from ordering and closes the cross-host trust gap with cryptography. Validity is a mathematical property of a transition and its private witness: with a succinct post-quantum zero-knowledge proof (#link(<app-iops-proximity>)[Appendix B]), any recipient can check validity locally in milliseconds without re-running the computation, reading the sender's private memory, or contacting a global network. Ordering is needed only at the boundary where a linear, non-copyable capability crosses a *stranger trust cut* where equivocation is possible. Monotonic deductions (proving a Lean 4 theorem, notarizing an HTTPS response, or attesting an inference pass), commutative lattice updates (such as interval narrowing in an `LVar`), and turns inside a known peer cohort require zero global consensus.

#rationale("Extending a capability microkernel across the network")[
  On a single processor, a capability kernel such as seL4 or KeyKOS (#link(<appA-confused-deputy>)[Appendix A.1]) enforces isolation without placing application policy inside the kernel. The kernel provides unforgeable capability slots, guarded memory pages, and message endpoints; filesystems, network stacks, and user servers live in confined userland domains.

  DreggOS applies that same discipline across mutually distrusting machines. Within a single trust domain, objects run at native speed. Across a trust cut, every message carries a `sem_vm` proof certifying that the sender's private execution locus ran its pinned class code, respected every capability caveat, and left untouched memory frames intact. An external ordering anchor is consulted only when burning a scarce nullifier that strangers could otherwise double-spend.
]

#figure(
  diagram(
    spacing: (8pt, 16pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#eef4fa"), inset: 7pt, corner-radius: 4pt, width: 128pt)[
      #set par(justify: false, leading: 0.42em)
      *Alice's `Lair #42`* _(Private Locus)_\
      #text(size: 7.9pt)[
        • `PrefixRadixUmem` (`50 B` frames)\
        • `Cell (7, 1)` & `SoonTable`\
        • `BeltLatch` sequence chain
      ]
    ],
    node((2, 0), fill: rgb("#eef4fa"), inset: 7pt, corner-radius: 4pt, width: 128pt)[
      #set par(justify: false, leading: 0.42em)
      *Bob's `Lair #99`* _(Peer / Cohort)_\
      #text(size: 7.9pt)[
        • Browser `Cipherclerk` / daemon\
        • Local `sem_vm` verify (`3–25 ms`)\
        • Standing `ReactiveTrigger`s
      ]
    ],
    edge((0, 0), (2, 0), "<->", label: text(size: 8pt)[
      *Tier 0/1 P2P CapTP + `sem_vm` Proof*\
      _(`0` chain touches for `@confluent` & peer turns)_
    ]),
    node((1, 1), fill: rgb("#f3f7ee"), inset: 8pt, corner-radius: 4pt, width: 224pt)[
      *`sem_vm` + `48 B` `DRGLINK/BUS/v1` Cospan Bus*\
      #text(size: 8.2pt)[
        Folds `Bushel` turns, `.zolean` floor certificates, `pqtlsn` web facts,\
        `MicroVoleith` PoI, and `Soonvar<T>` cuts into one hiding receipt
      ]
    ],
    edge((0, 0), (1, 1), "->"),
    edge((2, 0), (1, 1), "->"),
    node((1, 2), fill: rgb("#fbf5ec"), inset: 8pt, corner-radius: 4pt, width: 280pt)[
      *Tier 2 External Ordering Anchor* _(Hired Only on Stranger Linear Cuts)_\
      #text(size: 8.2pt)[
        `NecessityState` (`StatelessGapAccumulator` + `ClockWheel`)\
        Settled on Layerless Spine · Solana `SBPFv3` · Cancun EVM (`Jaune`)
      ]
    ],
    edge((1, 1), (1, 2), "->", bend: -14deg, label-side: right, label: text(size: 7.8pt)[
      *`Anchorcall`* _(downcall: roots, nullifiers, commits)_
    ]),
    edge((1, 2), (1, 1), "->", bend: -14deg, label-side: right, label: text(size: 7.8pt)[
      *`Powercall`* _(upcall: `consumePort` / `sendAsync -> Soonvar`)_
    ]),
  ),
  caption: [Separation of private execution (`Lair`s and `sem_vm`) from global ordering (`NecessityState` anchors). Peers exchange proof-carrying capability messages directly; an ordering anchor is invoked only to prevent stranger double-spends.],
) <fig-overview-arch>

== Core kernel abstractions

Every protocol in DreggOS is composed from six kernel abstractions. Separating their responsibilities prevents two common architectural mistakes in decentralized systems: treating a public blockchain as if it had private RAM ("chain-as-vat"), and tying an application's asset identity to one frozen circuit hash or one inescapable chain.

#manual-table(
  (88pt, 1fr, 130pt),
  [*Abstraction*], [*Role in DreggOS*], [*What it is not*],
  [*1. `Lair`*],
  [Private execution and confinement home (a browser `Cipherclerk` vault, a local workstation daemon, an attested hardware enclave, or a bonded virtual cohort) holding private radix memory, capability export tables, and an outbound `BeltLatch` anti-equivocation chain.],
  [*Not* a blockchain. Chains hold zero private state.],
  [*2. `Cell`*],
  [A mobile, membrane-bounded durable object instance (`CellId = (BushelId, InstanceId)`) living inside a `Lair` over `PrefixRadixUmem`. Each `Cell` carries its own independent `OrderingDomain` and can migrate across anchors in two phases without freezing sibling `Cell`s.],
  [*Not* a raw memory slice, and *not* pinned forever to one chain.],
  [*3. `Bushel` & `MetaBushel`*],
  [An anchor-free protocol class defining state transitions, asset conservation laws (`AssetId == BushelId`), optional transfer hooks, and an immutable `.zolean` safety-and-liveness floor (`FloorTheory`). Every `Bushel` is itself an instance of `MetaBushel`.],
  [*Not* a single immutable circuit VK that forks asset IDs on upgrade.],
  [*4. `Soonvar<T>`*],
  [A single-assignment, cryptographically constrained dataflow variable unifying asynchronous CapTP promises with pending proof holes. Supports calling methods *on* an unresolved target (`call_on_soon`), monotonic `@confluent` interval narrowing (`LVar`), deadline cascades, and standing multi-fire reactive streams.],
  [*Not* a blocking RPC that freezes the caller's `Lair`.],
  [*5. `NecessityState` Anchor*],
  [Minimal public finality and non-equivocation substrate maintaining only what strangers need to prevent double-spends: an eternal sorted-gap nullifier tree (`lo < nf < hi`), a mortal hierarchical `ClockWheel`, and append-only state and commitment roots.],
  [*Not* a general-purpose VM executing user application logic.],
  [*6. `Anchorcall` & `Powercall`*],
  [The narrow bidirectional syscall membrane between `Lair`s and external chains: `Anchorcall`s are 4-verb downcalls (`Lair -> Anchor`, plus chained `RotateStmt` root transitions); `Powercall`s are synchronous or offer-safe asynchronous upcalls (`Host Contract -> DreggOS`).],
  [*Not* ad-hoc per-application bridge contracts.],
)

== Following one turn end to end

To keep the formal definitions concrete across Chapters 2 through 6, we will follow a single running scenario: Alice operates a browser `Cipherclerk` vault, *`Lair #42`*, hosting a project treasury instance *`Cell (7, 1)`* (an instance of *`Bushel #7`*, which issues `AssetId = 7`) alongside a sibling grant pool *`Cell (7, 2)`*. Inside `Cell (7, 1)`'s prefix-radix memory, bit prefix `[0, 0]` holds an immutable read-only fee schedule, prefix `[0, 1]` holds the active balance ledger, and prefix `[1]` holds `4 GiB` of historical audit memos collapsed during ordinary turns into a single 50-byte digest `0x9a3f...71c2`.

When Alice invokes a payout or sends a shielded `DRGPOOL5` note from `Cell (7, 1)` to Bob's `Lair #99`, her `Lair` executes four stages:

#pseudocode("Lifecycle of a proof-carrying Lair turn (Alice's Lair #42)")[
  1. Frame private memory:
     Open only the active prefix `p_active = [0, 1]` (and read-only `[0, 0]`) in
     `PrefixRadixUmem`; replace the untouched 4 GiB sibling `[1]` with its
     50-byte `blindSibling` digest `0x9a3f...71c2`.

  2. Check capability caveats & step state:
     Verify `SwissCap` membership in `lair.exports`, live `MembraneRegistry` stack,
     and single-use third-party caveat `DischargeToken`s; compute `post_umem_root`
     and linear port commitments (48 B salted `DRGLINK/BUS/v1` digests).

  3. Weld sub-proofs inside `sem_vm`:
     Compose the `Bushel #7` method book with any required side-proofs (e.g., `Qrom128`
     Proof-of-Innocence, `.zolean` floor/policy theorem, or `pqtlsn` web attestation)
     by matching their shared 48 B `DRGLINK/BUS/v1` port digests in zero knowledge.

  4. Settle according to `OrderingDomain`:
     - If `@confluent` (Tier 0) or bilateral/cohort peer turn (Tier 1):
       Sign the next `BeltLatch` sequence link and transmit directly over P2P / onion SURB.
     - If stranger linear spend (Tier 2):
       Submit `Anchorcall` (or fold into a `DagPcd` Spine `RotateStmt`) burning the
       global `NullifierClass`-tagged nullifier in `StatelessGapAccumulator` / `ClockWheel`.
]

Throughout the next five chapters, we will watch this same treasury `Cell (7, 1)` guard its capabilities with membranes (Chapter 2), accept a permissionless circuit optimization dropping its proving cost from `1,000` rows to `600` rows while rejecting a `200`-row feature-dropping lobotomy (Chapter 3), pipeline an escrow deposit `s_2 = call_on_soon(s_1, deposit(...))` in a single network flight (Chapter 4), migrate from `LocalPeer` to Solana without interrupting sibling `Cell (7, 2)` (Chapter 5), and weld its hiding `ZKU1` receipt across a 48-byte cospan port to a `MicroVoleith` Proof-of-Innocence (Chapter 6).

#example-box("Running trace state map (Alice's Lair #42 across Chapters 1–6)")[
  For quick reference while reading the kernel chapters, the table below anchors the concrete identifiers carried through our running example:

  #manual-table(
    (74pt, 122pt, 1fr),
    [*Chapter*], [*Concrete objects*], [*Operation demonstrated*],
    [Ch. 2], [`Lair #42`, `Cell (7, 1)`, `[0, 1]` vs `[1]`], [Bob draws a stipend via attenuated `SwissCap` `0x104` under membrane `m_1`; `4 GiB` archive under `[1]` collapses to `50 B` digest `0x9a3f...71c2`; `BeltLatch` advances `17 -> 18`.],
    [Ch. 3], [`Bushel #7`, `AssetId = 7`], [Permissionless `MeasureRatchet` cuts proving cost `1,000 -> 600` rows with `AssetId = 7` intact; a `200`-row candidate dropping `spendPartial` is refused as `.goodhartFeatureLoss`.],
    [Ch. 4], [`Soonvar`s `s_1 -> s_2 -> s_3`], [Alice pipelines `openEscrow`, `call_on_soon(s_1, deposit(500))`, and `notify(s_2)` in one flight; `@confluent` narrowing `[0, ∞] -> [490, 510]` trips Bob's `lo >= 480` early guard.],
    [Ch. 5], [`Cell (7, 1)` vs `Cell (7, 2)`], [`Cell (7, 1)` freezes on `LocalPeer` (`epoch 4`) and activates on Solana (`epoch 5`) via `FinalityReceipt`, while sibling `Cell (7, 2)` continues serving turns uninterrupted.],
    [Ch. 6], [`48 B` port `0x4d8e...`], [Hiding `ZKU1` proof of `Bushel #7` welds horizontally to a `1.88 ms` `MicroVoleith` Proof-of-Innocence without cross-field recursion.],
  )
]

== Structure of this book

The chapters progress upward from the lowest capability and memory primitives to deployed financial, naming, and autonomous-agent protocols, followed by four self-contained pedagogical appendices for readers approaching DreggOS from either systems engineering or cryptography:

- *Chapters 2–5 (The capability operating system):* Chapter 2 specifies `Lair` confinement, `BeltLatch`, `SwissCap` membranes, `Cipherclerk` WebAuthn key derivation, and `PrefixRadixUmem` spatial framing. Chapter 3 specifies `Bushel`, reflective `MetaBushel`, `.zolean` safety-and-liveness upgrade floors, and permissionless `MeasureRatchet` optimization. Chapter 4 specifies `Soonvar<T>`, callee-target pipelining, `LVar` interval narrowing, and standing `EventStream` triggers. Chapter 5 specifies `NecessityState`, stateless sorted-gap and `ClockWheel` accumulators, two-phase per-cell migration, `Anchorcall`s, and `Powercall`s.
- *Chapters 6–7 (The semantic virtual machine and proof-carrying metatheory):* Chapter 6 specifies `sem_vm`, whole-book weakest-precondition verification (`SemBookWP`), hiding `ZKU1` openings, `DagPcd` causal-cone recursion, `48 B` `DRGLINK/BUS/v1` cospan cuts, and the four algebraic substrates. Chapter 7 specifies `.zolean` Lean 4 CIC verification, 128-bit SWAR custom inductives, and the four reflective tactic engines (`R_lrat_rup`, `R_farkas_lia`, `R_pac_grobner`, `R_cc_node`).
- *Chapters 8–12 (Financial, naming, interchain, network-privacy, and committee protocols):* Chapter 8 specifies `DRGPOOL5`, dual-tree `SpineLeafMirror` cross-layer nullifiers, zero-wait `Qrom128` Proof-of-Innocence, zero-capital Flash `CoReceipt`s, `GR(2^128, 5)` Dark CoW batch auctions, and `dregg-tab` PayWord channels. Chapter 9 specifies one-step zero-reveal `ObliviousNaming`, `EpochPIR`, and the four escrow-free post-quantum encryption regimes (`DRGDISC2`, `DRGRABE1`, `DRGWIBE1`, `DRGBLE1`). Chapter 10 specifies unbounded-hop `Ring71` `RLWE-IPFE` and post-quantum adaptor PTLCs. Chapter 11 specifies `dregg-onion` HORNET routing, `180 B` `AffineSurbEnvelope` blind reply blocks, post-quantum `pqtlsn` web attestation, `dregg-id`, and `keygate` non-possession brokering. Chapter 12 specifies pure-quintic `Quintic Hem` signature aggregation (`QSAGHQM2`, `zk-Hem v2`, `QSAGIVC2`), symmetric `Cut-the-Hash` threshold validator custody, and `UniformBlindVC` anonymous credentials.
- *Chapters 13–16 (Verifiable and confidential tensor computing, real-time worlds, the Public Operatorless Agent, and formal boundaries):* Chapter 13 specifies `TensorZoda` zero-overhead model availability, `StreamReinsPire` private-probe matrix-sketch auditing (`DRGRAA02`), batched `Four-Russians` and `WhirModelCheckpoint` verifiable inference, and VRF inverse-CDF sampling. Chapter 14 specifies `Dragon's Breath` (`DRGBRTH1`) two-axis droplet computing, $C_(127)^((7))$ Matrix-FHE private LoRA, `HFHSS` two-plane RNS truncation, `MaliciousTreeRam` DORAM, and collaborative `coAkita71`/`coZoda` proofs. Chapter 15 specifies kilohertz causal Silent-VOLE / fixed-point KKT physics, `aikwua` anti-kleptographic telemetry, and the *Public Operatorless Agent* (with dual Lean 4 and Veil 2.0 SMT verification). Chapter 16 records the eight-root Lean 4 mechanization ledger, outer trust boundaries, and bibliography.
- *Appendices A–D (Self-contained foundations):* #link(<app-cap-systems>)[Appendix A] develops capability kernels, KeyKOS `Sensory` pointers, E/CapTP promise pipelining, `LVars`, CALM, and hierarchical timing wheels. #link(<app-iops-proximity>)[Appendix B] develops multilinear extensions, sumcheck, additive-subspace FFTs, the Johnson bound, WHIR, LogUp, Twist & Shout, QROM Fiat–Shamir, and Silent-VOLE/QuickSilver. #link(<app-lattices-pq>)[Appendix C] develops cyclotomic rings, Module-LWE/SIS, gadget decomposition, smudged threshold decryption, laconic RBE/BLE, lattice PTLCs, and Galois rings `GR(2^128, 5)`. #link(<app-cic-numerics>)[Appendix D] develops the Calculus of Inductive Constructions, strict positivity, `Prop` elimination, LRAT/RUP SAT certificates, 640-bit Kulisch accumulators, and KKT contact complementarity.
