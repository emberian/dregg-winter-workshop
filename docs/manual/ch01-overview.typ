#import "_style.typ": *
#import "_diagrams.typ": *

= System Overview: Extending the Capability Kernel Across Trust Cuts

== The Two Questions Conflated by Conventional Blockchains

Whenever one machine asks another to accept a state change—moving a bearer asset, invoking a remote capability, or publishing the result of a computation—two distinct questions arise:

1. *Validity:* Did the computation obey the rules of its program and the authority of the capabilities it consumed?
2. *Ordering:* If two mutually distrusting strangers might try to consume the same scarce capability in two incompatible ways, which transition wins?

Validity is a purely mathematical property of a transition and its private witness. With a succinct zero-knowledge proof, any peer can check validity locally in a few milliseconds without re-running the computation, seeing the private memory it touched, or consulting a global network.

Ordering, by contrast, is only needed at the exact moment a linear, non-copyable capability crosses a *stranger trust cut* where equivocation (double-spending) is possible. Monotonic deductions (such as proving a theorem, notarizing an HTTPS response, or attesting an inference pass), commutative lattice updates (such as grow-only sets or interval bounds), and turns among a known bilateral channel or cohort require *zero* global consensus.

Conventional smart-contract virtual machines collapse validity, ordering, storage, and identity into one globally replicated computer. Every private step is forced onto public consensus, paying global gas fees, block latency, and permanent state disclosure even when no stranger equivocation hazard exists.

#rationale("seL4 Extended Transparently Into the Network")[
  On a single machine, a capability microkernel such as seL4 or KeyKOS enforces isolation without putting application policy inside the kernel. The kernel provides only unforgeable capability slots, guarded memory pages, and synchronous or asynchronous endpoints; filesystems, network stacks, and user servers live in confined userland address spaces.

  Across a network of mutually distrusting machines, hardware page tables stop at the chassis wall. In classic distributed object systems such as E and Agoric CapTP, capability discipline holds only if every remote vat host honestly runs its declared code. DreggOS closes that gap: across a trust cut, an IPC message carries a post-quantum `sem_vm` proof certifying that the sender's private execution locus obeyed its pinned class code and preserved untouched memory frames. Within a single trust domain, execution runs at native speed; across strangers, cryptographic proof replaces blind host trust, and an external ordering anchor is consulted only when burning a scarce nullifier.
]

#figure(
  diagram(
    spacing: (8pt, 16pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#eef4fa"), inset: 7pt, corner-radius: 4pt, width: 128pt)[
      #set par(justify: false, leading: 0.42em)
      *Alice's `Lair`* _(Private Locus)_\
      #text(size: 7.9pt)[
        • `PrefixRadixUmem` (`50 B` frames)\
        • `Cell` instances & `SoonTable`\
        • `BeltLatch` sequence chain
      ]
    ],
    node((2, 0), fill: rgb("#eef4fa"), inset: 7pt, corner-radius: 4pt, width: 128pt)[
      #set par(justify: false, leading: 0.42em)
      *Bob's `Lair` / Cohort* _(Peer)_\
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
    node((1, 1), fill: rgb("#f3f7ee"), inset: 8pt, corner-radius: 4pt, width: 220pt)[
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
  caption: [Separation of private execution (`Lair`s and `sem_vm`) from global ordering (`NecessityState` anchors). Peers exchange proof-carrying capability messages directly; an ordering anchor is invoked strictly to prevent stranger double-spends.],
) <fig-overview-arch>

== The Six Orthogonal Kernel Concepts

Every object and protocol in DreggOS is built from six non-overlapping concepts. Keeping them distinct prevents two recurring design errors in decentralized systems: treating a public blockchain as if it had private memory ("chain-as-vat"), and locking an application's asset identity to one fixed circuit hash or one inescapable chain.

#manual-table(
  (88pt, 1fr, 130pt),
  [*Concept*], [*Role in DreggOS*], [*What It Is Not*],
  [*1. `Lair`*],
  [Sovereign private execution and confinement home (a browser `Cipherclerk` vault, a local daemon, an attested hardware enclave, or a threshold virtual cohort) holding private radix memory, capability export tables, and an outbound `BeltLatch` anti-equivocation chain.],
  [*Not* a blockchain. Chains hold zero private state.],
  [*2. `Cell`*],
  [A mobile, membrane-bounded durable object instance (`CellId = (BushelId, InstanceId)`) living inside a `Lair` over `PrefixRadixUmem`. Each `Cell` carries its own independent `OrderingDomain` and can migrate across chains in two phases without freezing sibling `Cell`s.],
  [*Not* a raw memory slice, and *not* pinned forever to one chain.],
  [*3. `Bushel` & `MetaBushel`*],
  [An anchor-free protocol class defining state transitions, asset conservation laws (`AssetId == BushelId`), optional transfer hooks, and an immutable `.zolean` safety-and-liveness floor (`FloorTheory`). Every `Bushel` is itself an instance of `MetaBushel`.],
  [*Not* an immutable single-circuit VK that forks asset IDs on upgrade.],
  [*4. `Soonvar<T>`*],
  [A single-assignment, cryptographically constrained dataflow variable unifying asynchronous CapTP promises with pending proof holes. Supports calling methods *on* an unresolved target (`call_on_soon`), monotonic `@confluent` interval narrowing (`LVar`), deadline cascade, and standing multi-fire reactive streams.],
  [*Not* a blocking RPC that freezes the caller's `Lair`.],
  [*5. `NecessityState` Anchor*],
  [Minimal public finality and non-equivocation substrate maintaining only what strangers need to prevent double-spends: an eternal sorted-gap nullifier tree (`lo < nf < hi`), a mortal hierarchical `ClockWheel`, and append-only state/commitment roots.],
  [*Not* a general-purpose VM executing user application logic.],
  [*6. `Anchorcall` & `Powercall`*],
  [The narrow bidirectional syscall membrane between `Lair`s and external chains: `Anchorcall`s are 4-verb downcalls (`Lair -> Anchor`, plus chained `RotateStmt` root transitions); `Powercall`s are synchronous or offer-safe asynchronous upcalls (`Host Contract -> DreggOS`).],
  [*Not* ad-hoc per-application bridge contracts.],
)

== End-to-End Anatomy of a DreggOS Turn

Before examining each subsystem in detail, consider what happens during a typical cross-trust-cut interaction—for example, Alice's `Lair` paying a shielded `DRGPOOL5` note or invoking a capability on Bob's `Cell`:

#pseudocode("Lifecycle of a Proof-Carrying Lair Turn")[
  1. Frame private memory:
     Open only the touched radix prefixes `p_active` in `PrefixRadixUmem`;
     replace untouched gigabytes of sibling state with 50-byte `blindSibling` digests.

  2. Execute transition & check capability caveats:
     Verify `SwissCap` membership in `lair.exports`, live `MembraneRegistry` stack,
     and single-use third-party caveat `DischargeToken`s; compute `post_umem_root`
     and linear port commitments (`48 B` salted `DRGLINK/BUS/v1` digests).

  3. Weld sub-proofs inside `sem_vm`:
     Compose the `Bushel` method book with any required side-proofs (e.g., `Qrom128`
     Proof-of-Innocence, `.zolean` floor/policy theorem, or `pqtlsn` web attestation)
     by matching their shared `48 B` `DRGLINK/BUS/v1` port digests in zero knowledge.

  4. Choose settlement tier by `OrderingDomain`:
     - If `@confluent` (Tier 0) or bilateral/cohort peer turn (Tier 1):
       Sign next `BeltLatch` sequence link and transmit directly over P2P / onion SURB.
     - If stranger linear spend (Tier 2):
       Submit `Anchorcall` (or fold into a `DagPcd` Spine `RotateStmt`) burning the
       global `NullifierClass`-tagged nullifier in `StatelessGapAccumulator` / `ClockWheel`.
]

== Organization of This Manual

The remainder of this manual is organized from the lowest capability and memory primitives upward to user-facing financial, naming, and autonomous-agent constructions:

- *Chapters 2–5 (The DreggOS Capability Operating System):* Chapter 2 specifies `Lair` confinement, `SwissCap` membranes, `Cipherclerk` WebAuthn key derivation, `Cell` lifecycle, and `PrefixRadixUmem` spatial framing. Chapter 3 specifies `Bushel` and `MetaBushel`, `.zolean` safety/liveness upgrade floors, and permissionless anti-Goodhart self-optimization (`MeasureRatchet`). Chapter 4 specifies `Soonvar<T>`, callee/argument pipelining, `LVar` narrowing, and standing multi-fire `EventStream` triggers. Chapter 5 specifies `NecessityState`, stateless sorted-gap and `ClockWheel` accumulators, two-phase cross-anchor `Cell` migration, `Anchorcall`s, and `Powercall`s.
- *Chapters 6–7 (The Semantic Kernel and Proof-Carrying Metatheory):* Chapter 6 specifies `sem_vm` (`SemVmBook`, `SemBookWP`), the four algebraic field/ring substrates, hiding `ZKU1` openings, `DagPcd` causal-cone recursion, and `48 B` `DRGLINK/BUS/v1` cospan cuts. Chapter 7 specifies `.zolean` Lean 4 CIC verification, 128-bit SWAR custom inductives (`R_17..R_23`), and the four reflective tactic engines (`R_lrat_rup`, `R_farkas_lia`, `R_pac_grobner`, `R_cc_node`).
- *Chapters 8–10 (The `DRG*` Financial, Naming, and Interchain Protocols):* Chapter 8 specifies `DRGPOOL5`, zero-wait `Qrom128` Proof-of-Innocence, zero-capital Flash `CoReceipt`s, `GR(2^128, 5)` Dark CoW batch auctions, and `DTIK0001` PayWord tabs. Chapter 9 specifies 1-step zero-reveal `ObliviousNaming`, `EpochPIR`, and the four escrow-free post-quantum encryption regimes (`DRGDISC2`, `DRGRABE1`, `DRGWIBE1`, `DRGBLE1`). Chapter 10 specifies unbounded-hop `Ring71` `RLWE-IPFE` PTLCs and `180 B` `dregg-onion` blind reply envelopes.
- *Chapters 11–12 (Real-Time Worlds, Verifiable AI, the Public Operatorless Agent, and Formal Boundaries):* Chapter 11 specifies causal Silent-VOLE / fixed-point KKT physics, zero-multiplication quantized zkML, 0-council confidential LoRA & DORAM, and the *Public Operatorless Agent* architecture. Chapter 12 records the complete Lean 4 mechanization ledger, explicit outer trust boundaries, and bibliography.
