#import "_style.typ": *
#import "_diagrams.typ": *

= Lairs, Capabilities, Cells, and Prefix-Radix Spatial Memory

In a conventional single-machine capability kernel such as seL4 or KeyKOS, every process runs inside an isolated protection domain whose authority is completely determined by the capabilities in its CSpace and the memory frames mapped in its address space. DreggOS extends this confinement model across mutually distrusting networks through three core abstractions: the *Lair* (a sovereign private execution home), the *Cell* (a typed, mobile durable object instance), and *Prefix-Radix Spatial Memory* (a single-level binary radix store with constant-size blind frames).

== The Lair Confinement Model

A `Lair` is the sovereign execution and confinement home of a principal or cohort. Physically, a `Lair` may run inside a user's browser extension (`Cipherclerk`), as a local workstation daemon, inside an attested hardware enclave, or across a bonded virtual cohort. Cryptographically, it is identified by a numeric `LairId` and maintains six state components:

1. *`lairId`:* The sovereign identifier of this confinement home.
2. *`cells`:* The table of hosted durable `CellRecord` instances, each binding (`cellId`, `kind`, `classVk`, `controller`, `umemRoot`, `epoch`, `frozenTo`).
3. *`exports`:* The authoritative `LairExportEntry` capability registry mapping exported `swissId` handles to their pinned `SwissCap` and `DRGLINK/BUS/v1` port.
4. *`consumedDischarges`:* The monotonic retirement log preventing replay of single-use third-party caveat `DischargeToken`s.
5. *`soons`:* The local `SoonTable` tracking unresolved `Soonvar<T>` dataflow variables, causal dependencies, and settled replay identifiers (Chapter 4).
6. *`latch`:* The outbound `BeltLatch` anti-equivocation chain certifying every message emitted by this `Lair`.

Every durable object hosted in a `Lair` is addressed by a composite `CellId = (BushelId, InstanceId)` and tagged with exactly one `CellKind`: `tab` (a metered payment or streaming channel), `classInstance` (a general application object), `peerCohort` (a bilateral or multi-party off-spine session), or `agent` (an autonomous entity such as a Public Operatorless Agent). When `Lair.openCell` allocates a new `Cell`, it refuses any `CellId` already occupied in `lair.cells` regardless of kind, eliminating mixed-kind namespace collisions and epoch-0 overwrite attacks.

#rationale("Why Execution Lives in Lairs, Not on Chains")[
  Public blockchains make every node re-execute every private state transition, coupling application storage and throughput to global consensus. By confining private execution inside sovereign `Lair`s, ordinary turns execute locally at native speed with full data privacy. External peers never inspect a `Lair`'s private memory; they verify a succinct `sem_vm` proof certifying that the transition respected the `Cell`'s pinned `classVk`, obeyed its capability caveats, and preserved every untouched spatial memory frame.
]

== Monotonic Outbound Anti-Equivocation (`BeltLatch`)

Because a `Lair` operates privately off-chain, a dishonest or split-brain operator could clone its state and send two conflicting signed turns at the same sequence index to two different peers. Without a global log watching every bilateral turn, peers need a lightweight mechanism that makes equivocation immediately self-incriminating.

Every `Lair` therefore binds all outbound turns and receipts into a monotonic `BeltLatch` hash chain signed under FIPS 204 `ML-DSA-44` with domain context `"panzk-lair/belt-latch/v1"`. Starting from `nextSeq = 0` and an initial `genesisHead`, emitting an outbound commitment $d_n$ advances the head according to:
$ h_(n+1) = H_"50"("lair.belt_latch.head.v1" || "lairId" || n || h_n || d_n), $
incrementing `nextSeq` strictly by one and recording `(n, d_n)` in the latch history.

If a split-brain operator ever signs two distinct digests $d_1 != d_2$ at the same `(lairId, seq)`, the pair forms self-proving `EquivocationEvidence`. Any peer who observes both signed headers can submit them to any ordering anchor or peer court to slash the operator's bond immediately—without revealing any private state and without any possibility of framing an honest monotonic latch.

#invariant-box(
  "Honest BeltLatch Non-Equivocation",
  [Every honest `BeltLatch` maintains `HistoryUnique`: all recorded sequence numbers are strictly below `nextSeq` and pairwise distinct. Every call to `BeltLatch.emit` preserves `HistoryUnique`, so an honest monotonic `Lair` can never produce valid `EquivocationEvidence` against itself.],
  src: "PanZk/Bushel/Lair.lean (BeltLatch.init_historyUnique, BeltLatch.emit_preserves_historyUnique)",
)

== Authenticated Capability Exports, Membranes, and Worker Bonds

In capability-based distributed object protocols (such as E and Agoric CapTP), remote principals invoke methods by presenting an unforgeable reference called a `SwissCap`. In DreggOS, presenting a syntactic capability token is never enough on its own: the hosting `Lair` validates six invariants atomically inside `Lair.invokeSwissCap` before touching any `Cell` state (@fig-lair-cspace):

1. *Host binding:* `cap.hostVat` matches `lair.lairId`.
2. *Authoritative export lookup:* `cap.swissId` exists in `lair.exports` with an exact match on both `entry.cap` and the presented `DRGLINK/BUS/v1` port commitment `entry.port`.
3. *Transitive membrane liveness:* Every `MembraneId` in `cap.membranes` is currently live in `MembraneRegistry`. Revoking a single outer membrane instantaneously invalidates every capability transitively exported across it.
4. *Self-bound authorization context:* The caller's `AuthCtx` is bound to `ctx.target = target` and matches `cap.grant`, preventing confused-deputy replay of a valid grant intended for a sibling target.
5. *Operation and spatial scope:* The requested operation bit is permitted by `ctx.direct`, and `cap.regionScope` covers `(target, activePrefix)`.
6. *Exact caveat discharge retirement:* Any third-party caveat `DischargeToken`s consumed to authorize the call are retired atomically via `ctx.consumeUsedDischarges`, leaving unused tokens untouched while permanently blocking replay of spent discharges.

#figure(
  diagram(
    spacing: (22pt, 16pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#f5f8fc"), inset: 6pt, corner-radius: 4pt, width: 102pt)[
      #set par(justify: false, leading: 0.42em)
      *Remote Peer*\
      #text(size: 7.3pt)[
        Presents `SwissCap`,\
        `DrgLinkPort`, `AuthCtx`,\
        & `DischargeToken`s
      ]
    ],
    node((1, 0), fill: rgb("#fbf5ec"), inset: 6pt, corner-radius: 4pt, width: 106pt)[
      #set par(justify: false, leading: 0.42em)
      *Membrane Stack*\
      #text(size: 7.3pt)[
        `MembraneRegistry`\
        Transitive liveness &\
        attenuation gates
      ]
    ],
    node((2, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 120pt)[
      #set par(justify: false, leading: 0.42em)
      *Host `Lair` CSpace*\
      #text(size: 7.3pt)[
        1. `lair.exports` lookup\
        2. `ctx.target == target`\
        3. `RegionScope` check\
        4. Retire used discharges
      ]
    ],
    edge((0, 0), (1, 0), "->", label: text(size: 7.1pt)[call]),
    edge((1, 0), (2, 0), "->", label: text(size: 7.1pt)[live]),
    node((1, 1), fill: rgb("#fcf6f6"), inset: 5.5pt, corner-radius: 4pt, width: 106pt)[
      #set par(justify: false, leading: 0.42em)
      *Refuse (`none`)*\
      #text(size: 7.1pt)[
        Revoked membrane,\
        unexported `SwissCap`,\
        or replayed discharge
      ]
    ],
    edge((1, 0), (1, 1), "->", stroke: 0.75pt + rgb("#8a2424"), label: text(size: 7pt, fill: rgb("#8a2424"))[revoked]),
    edge((2, 0), (1, 1), "->", stroke: 0.75pt + rgb("#8a2424"), label-side: right, label: text(size: 7pt, fill: rgb("#8a2424"))[mismatch]),
    node((2, 1), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 120pt)[
      #set par(justify: false, leading: 0.42em)
      *Target `Cell` + `BeltLatch`*\
      #text(size: 7.3pt)[
        Step `p_active` prefix;\
        advance `ML-DSA-44` seq\
        $h_(n+1) = H_"50"(... || d_n)$
      ]
    ],
    edge((2, 0), (2, 1), "->", stroke: 0.85pt + rgb("#2f6b3c"), label: text(size: 7.1pt, fill: rgb("#2f6b3c"))[admit]),
  ),
  caption: [Lair capability traversal (`Lair.invokeSwissCap`). Every external invocation passes through transitive membrane checks, authoritative `lair.exports` verification, spatial `RegionScope` containment, and single-use discharge retirement before mutating a `Cell` and advancing `BeltLatch`.],
) <fig-lair-cspace>

=== Non-Self-Finding Optimistic Worker Bonds

When a `Lair` delegates proving or execution work to an optimistic worker who posts a collateral bond `bond >= valueAtRisk`, naive slashing designs reward whoever submits a fraud proof with a fraction (say 10%) of the bond and burn the remaining 90%. If the cheating worker is allowed to submit its own fraud proof (`finder == worker`), its net loss drops to 90% of the bond—turning a bond sized at `bond == valueAtRisk` into a profitable `9 < 10` self-finding discount loophole.

`Lair.slashBond` closes this loophole structurally by enforcing `finder != worker`. When a valid fault is proved by an independent finder, 10% rewards the finder and 90% is burned, so the dishonest worker always suffers the full forfeiture `bond >= valueAtRisk`.

#spec-card(
  "Lair Capability Invocation, BeltLatch, and Bond Slashing",
  tag: "Lair.invokeSwissCap / BeltLatch / Lair.slashBond",
  purpose: [Authenticate external capability invocations against a `Lair`'s export table and membrane stack, chain outbound turns against equivocation, and enforce full-bond slashing for optimistic workers.],
  inputs: [Hosted `Lair`, `MembraneRegistry`, presented `(SwissCap, DrgLinkPort)`, self-bound `AuthCtx`, target `(Target, activePrefix, opBit)`; or `(BondRecord, finder)` for slashing.],
  outputs: [Updated `Lair` with retired `consumedDischarges`, incremented `BeltLatch` sequence `(seq, nextHead)`, or deterministic `(finderReward, burned)` bond split.],
  law: [(1) `BeltLatch.emit` preserves `HistoryUnique`; (2) `Lair.openCell` guarantees unique `CellKind` per `CellId`; (3) `Lair.slashBond` enforces `finder != worker` so worker net loss equals full `bond >= valueAtRisk`.],
  refusals: [Any forged unexported `SwissCap`, revoked transitive membrane, mismatched `ctx.target` or `cap.grant`, out-of-scope prefix, replayed `DischargeToken`, non-controller `freezeCell`, or self-finding `finder == worker` slash attempt returns `none`.],
  proof: [PanZk/Bushel/Lair.lean (BeltLatch.emit_preserves_historyUnique, slashBond_full_worker_loss, tooth_forged_unexported_swisscap_rejected, tooth_unauthorized_migration_freeze_rejected)],
)

#tooth-box(
  "Forged Export and Unauthorized Cell Freeze Rejected",
  [Two mechanized refuters pin the capability boundary of `Lair`: `tooth_forged_unexported_swisscap_rejected` constructs a well-formed `SwissCap` with an empty membrane stack and a valid `AuthCtx`, yet proves `Lair.invokeSwissCap` returns `none` whenever the capability is absent from `lair.exports`. Similarly, `tooth_unauthorized_migration_freeze_rejected` proves that neither a non-controller caller nor a valid controller context bound to a sibling `CellId` can freeze a cell for migration.],
  src: "PanZk/Bushel/Lair.lean",
)

== Browser and Extension Custody (`Cipherclerk`)

End users should never paste 24-word mnemonics into browser local storage or rely on pre-quantum elliptic-curve signatures to control their `Lair`. `Cipherclerk` hosts an end-user `Lair` inside WebAssembly linear memory wrapped in `Zeroizing` guards and derives its entire post-quantum key hierarchy directly from a hardware-backed 32-byte `WebAuthn prf` (`CTAP2 hmac-secret`) output $s_"prf"$ via RFC 9861 `TurboSHAKE256` (domain separator `0x1F`):

#manual-table(
  (112pt, 138pt, 1fr),
  [*Derived Key*], [*Domain Separator (`TS256_0x1F`)*], [*Operational Role in User's `Lair`*],
  [`sk_spend` / `pk_prf`], [`"DRGPOOL5/SPEND/v1"`, `"DRGPOOL5/PK/v1"`], [Primary 32-byte spending secret and 1-block (`46 B`) pure-hash spending public key (`0` elliptic curves).],
  [`nk_view` / `vk_audit`], [`"DRGPOOL5/VIEW/v1"`, `"DRGPOOL5/VIEW-AUDIT/v1"`], [Incoming note decryption key and delegable read-only auditor viewing key.],
  [`(ek_1024, dk_1024)`], [`"DRGPOOL5/MLKEM1024/v1"`], [NIST Category-5 FIPS 203 `ML-KEM-1024` stealth discovery keypair indexed by a 32-byte `dir_id`.],
  [`sk_payword`], [`"DRGPOOL5/PAYWORD/v1"`], [Root secret for off-chain `DTIK0001` PayWord streaming micropayment hash chains.],
  [`sk_jorts`], [`"DRGPOOL5/JORTS/v1"`], [Stateful post-quantum hash-based signing secret for low-latency peer attestations.],
)

To avoid locking a user out permanently if a hardware authenticator is lost—or when authenticating from a roaming token without `WebAuthn prf`—every `DRGPOOL5` note and `ShieldedCoReceipt` commits to a single-block (`73 B <= 135 B`) two-branch ownership root:
$ "owner_root" = "TS256"_("0x1F")("DRGOWN/v1" || "pk_prf" || "guardian_policy_root")_[0..32]. $
Branch 0 executes ordinary daily spends using pure `TurboSHAKE256` with zero elliptic-curve operations. Branch 1 provides threshold recovery through a $(t, N)$ vendor-diverse `DRGCRED2` `GuardianPolicy` supporting up to 64 guardians—so losing a single hardware key never confiscates the user's assets, while daily spending pays zero guardian latency.

== Prefix-Radix Spatial Memory (`PrefixRadixUmem`)

Hardware page tables guard fixed 4 KiB pages on a single processor. Across zero-knowledge trust cuts, a `Cell` may own gigabytes of historical indices, sparse tables, and private memos while any given turn touches only a handful of kilobytes. Re-hashing the entire address space per turn would be prohibitive; exposing raw memory addresses to external verifiers would destroy privacy.

Inspired by KeyKOS's single-level store, every `Cell` stores its durable state in a binary prefix-radix `Digest50` tree (`PrefixRadixUmem`) whose addresses are bit paths `BitPrefix := List Bool` (`false` = left, `true` = right). Two prefixes $p_1$ and $p_2$ are *spatially orthogonal* (`BitPrefix.Disjoint p1 p2`, written $p_1 perp p_2$) if and only if they diverge at some bit index—equivalently, neither is a prefix of the other.

Every allocated prefix terminates in one of five atomic leaf kinds, chosen according to the access pattern and ordering tier of the data it holds:

#manual-table(
  (118pt, 108pt, 1fr),
  [*Leaf Kind*], [*Commitment Form*], [*Semantics & Performance Niche*],
  [`rwTwistPage`], [`(logWords, pageCommit)`], [Dense `UmemTwistZk` read/write RAM (`0` hashes per in-turn memory op), committed as one indivisible multilinear polynomial.],
  [`roShoutPage`], [`(logWords, tableCommit)`], [Read-only `Shout` ROM (`!` exponential comonad / transitive KeyKOS `Sensory`), freely duplicable across readers.],
  [`confluentJoin`], [`carrierDigest`], [`@confluent` join-semilattice requiring zero external ordering touches (Tier 0).],
  [`saltedSparseMap`], [`mapRoot`], [Fine-grained $O(m log K)$ salted sparse dictionary (`SaltedLeafSlab`) for sparse key-value indices.],
  [`sealedRegion`], [`(functor, payloadCommit)`], [Cryptographically sealed leaf typed by `SealFunctor`: `opaqueFrame`, `localZk prover`, `fheGraded owner noiseGrade`, or general `(t, N)` `mpcThreshold t cohort` with distinct operators (`0 < t <= |cohort|`).],
)

=== Constant-Size Blind Spatial Frames and Incremental Sync

When a turn executes on an active prefix $p_"active"$, the prover opens only the path from the root down to $p_"active"$ and replaces every untouched spatially disjoint subtree $T_"frame"$ ($p_"active" perp p_"frame"$) with a single `50 B` `blindSibling` digest (@fig-prefix-umem). Because the tree hashes bottom-up deterministically, substituting `blindSibling (T_frame.root H)` leaves the `50 B` root bit-identical before and after any transition confined to $p_"active"$ (`blindFrame_root_invariant`).

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Root
    rect((5.0, 4.95), (10.6, 5.75), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 0.8pt + rgb("#1f4e78"))
    content((7.8, 5.35), text(size: 8.2pt, weight: "bold")[`Cell` `umemRoot` (`50 B` `Digest50`)])

    // Branches from root
    line((6.4, 4.95), (4.2, 4.05), stroke: 0.9pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    content((4.95, 4.60), text(size: 7.4pt, weight: "bold", fill: rgb("#1f4e78"))[`0`])

    line((9.2, 4.95), (11.8, 4.05), stroke: 0.9pt + rgb("#7a4b1e"), mark: (end: ">", fill: rgb("#7a4b1e")))
    content((10.85, 4.60), text(size: 7.4pt, weight: "bold", fill: rgb("#7a4b1e"))[`1`])

    // Left internal node (opened)
    rect((2.0, 3.25), (6.4, 4.05), radius: 0.12, fill: rgb("#eef4fa"), stroke: 0.8pt + rgb("#1f4e78"))
    content((4.2, 3.65), text(size: 7.9pt, weight: "bold")[Opened Branch `[0]`])

    // Right pruned blindSibling subtree
    rect((8.8, 1.35), (14.8, 4.05), radius: 0.14, fill: rgb("#fdf8f2"), stroke: (paint: rgb("#7a4b1e"), thickness: 0.9pt, dash: "dashed"))
    content((11.8, 3.65), text(size: 8.2pt, weight: "bold", fill: rgb("#5c3612"))[`blindSibling` Frame (`50 B`)])
    line((9.1, 3.35), (14.5, 3.35), stroke: 0.4pt + rgb("#dcc0a3"))
    content((11.8, 2.35), box(width: 5.4cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.4pt)
      [• Prefix `[1]` ($perp$ `[0, 1]`)\
       • Untouched gigabytes of `saltedSparseMap`, `sealedRegion`, and archive subtrees\
       • Zero bytes opened; root invariant before and after turn]
    }))

    // Left-left leaf: !roShoutPage
    line((3.3, 3.25), (2.0, 2.25), stroke: 0.8pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
    content((2.35, 2.85), text(size: 7.2pt, weight: "bold", fill: rgb("#2f6b3c"))[`0`])
    rect((0.2, 0.75), (3.85, 2.25), radius: 0.12, fill: rgb("#f3faf4"), stroke: 0.8pt + rgb("#2f6b3c"))
    content((2.02, 1.92), text(size: 7.8pt, weight: "bold", fill: rgb("#1e4d28"))[`[0, 0]` `!roShoutPage`])
    content((2.02, 1.25), box(width: 3.3cm, align(center, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.1pt)
      [Read-only `Shout` ROM\ (transitive `Sensory`)]
    })))

    // Left-right leaf: active rwTwistPage
    line((5.1, 3.25), (6.3, 2.25), stroke: 1.0pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    content((6.0, 2.85), text(size: 7.2pt, weight: "bold", fill: rgb("#1f4e78"))[`1`])
    rect((4.3, 0.75), (8.25, 2.25), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 1.0pt + rgb("#1f4e78"))
    content((6.27, 1.92), text(size: 7.8pt, weight: "bold", fill: rgb("#163857"))[`[0, 1]` `p_active`])
    content((6.27, 1.25), box(width: 3.6cm, align(center, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.1pt)
      [Atomic `rwTwistPage`\ (indivisible multilinear poly)]
    })))

    // Bottom separation banner
    content((7.8, 0.25), text(size: 7.6pt, style: "italic", fill: luma(65))[
      Separating conjunction: `State = Opened(p_active) * BlindFrame(50 B)` — sub-slicing inside `rwTwistPage` is ill-typed
    ])
  }),
  caption: [Binary `PrefixRadixUmem` spatial framing. A turn mutating `[0, 1]` opens only its active path and read-only ROM dependencies while collapsing the entire untouched `[1]` branch into a single `50 B` `blindSibling` digest.],
) <fig-prefix-umem>

Because every internal node carries its `50 B` subtree digest, replicating state between two `Lair`s (or across backup devices) never scans unchanged subtrees. `PrefixRadixUmem::diff_since` traverses only branches whose roots differ, synchronizing $Delta$ modified leaves across a tree of depth $D$ in $O(Delta dot D)$ steps:

#pseudocode("Spatial Framing and O(Delta * depth) PrefixRadixUmem::diff_since")[
  fn frame\_for\_turn(tree, p\_active):\
  #h(1.2em);if p\_active == []: return tree\
  #h(1.2em);let (bit, rest) = (p\_active[0], p\_active[1..])\
  #h(1.2em);match tree:\
  #h(2.4em);Branch(left, right):\
  #h(3.6em);if bit == 0: Branch(frame\_for\_turn(left, rest), BlindSibling(root(right)))\
  #h(3.6em);else:        Branch(BlindSibling(root(left)), frame\_for\_turn(right, rest))\
\
  fn diff\_since(old\_node, new\_node, prefix, out):\
  #h(1.2em);if root(old\_node) == root(new\_node):\
  #h(2.4em);return   \/\/ Entire subtree unchanged: O(1) skip\
  #h(1.2em);match (old\_node, new\_node):\
  #h(2.4em);(Branch(ol, or\_), Branch(nl, nr)):\
  #h(3.6em);diff\_since(ol, nl, prefix ++ [0], out)\
  #h(3.6em);diff\_since(or\_, nr, prefix ++ [1], out)\
  #h(2.4em);(\_, leaf):\
  #h(3.6em);out.push((prefix, leaf))
]

#spec-card(
  "PrefixRadixUmem Spatial Framing & Sync",
  tag: "UmemTree / Frameable / diff_since",
  purpose: [Provide a single-level binary prefix-radix store with constant `50 B` blind frames, typed atomic leaves, and $O(Delta dot "depth")$ incremental synchronization.],
  inputs: [Tree root `Digest50`, target path `p_active : BitPrefix`, sibling frame path `p_frame : BitPrefix`, and leaf update payload.],
  outputs: [Updated `post_umem_root : Digest50` preserving every `BitPrefix.Disjoint` `blindSibling` frame unchanged, or minimal leaf diff stream.],
  law: [(1) `Disjoint p1 p2` iff `Diverges p1 p2` iff neither `IsPrefix p1 p2` nor `IsPrefix p2 p1`; (2) `blindFrame_root_invariant` preserves the exact `50 B` root before and after any transition confined to `p_active`; (3) `roShoutPage` obeys the `!` duplicable Iris PCM law.],
  refusals: [Attempting to frame a sub-slice inside a single `rwTwistPage` polynomial commitment is statically ill-typed; mutating a `roShoutPage` or a prefix outside `RegionScope` is rejected.],
  proof: [PanZk/Bushel/PrefixUmem.lean (disjoint_iff_diverges, blindFrame_root_invariant, tooth_subpage_rwTwist_not_frameable) · PanZk/Bushel/UmemPcm.lean],
)

#tooth-box(
  "Sub-Page Slicing Inside an rwTwistPage Is Not Frameable",
  [A tempting optimization is to split one dense `rwTwistPage` into two adjacent word ranges and frame half of it out during a turn. Because a `rwTwistPage` is committed as a single indivisible multilinear polynomial (`UmemTwistZk`), any partial modification alters the entire page commitment. `getAt` therefore never descends below a `UmemLeaf`, and `tooth_subpage_rwTwist_not_frameable` proves that framing across an internal page sub-slice is ill-typed—forcing independently frameable state (such as `S_floor` vs. `S_ext` in Chapters 3 and 11) onto disjoint bit prefixes.],
  src: "PanZk/Bushel/PrefixUmem.lean (tooth_subpage_rwTwist_not_frameable)",
)
