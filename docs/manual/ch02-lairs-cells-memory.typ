#import "_style.typ": *
#import "_diagrams.typ": *

= Lairs and spatial memory <ch-lairs>

In a single-machine capability microkernel such as seL4 or KeyKOS (#link(<appA-confused-deputy>)[Appendix A.1]), every process executes inside an isolated protection domain whose authority is completely determined by the capabilities in its `CSpace` and the memory frames mapped into its address space. DreggOS carries that same isolation model across mutually distrusting networks through three primitives: the *`Lair`* (a private execution home), the *`Cell`* (a typed, mobile durable object instance), and *`PrefixRadixUmem`* (a single-level binary prefix-radix store with constant-size blind frames).

== Inside a Lair

A `Lair` is the private execution and confinement home of a principal or cohort. Physically, a `Lair` may run inside a user's browser extension (`Cipherclerk`), as a local workstation daemon, inside an attested hardware enclave, or across a bonded virtual cohort. Cryptographically, it is identified by a numeric `LairId` (such as Alice's `Lair #42`) and maintains six state tables:

- `lairId`: the numeric identifier of this confinement home.
- `cells`: the table of hosted durable `CellRecord` instances, each binding `(cellId, kind, classVk, controller, umemRoot, epoch, frozenTo)`.
- `exports`: the authoritative `LairExportEntry` capability registry mapping exported `swissId` handles to their pinned `SwissCap` and `DRGLINK/BUS/v1` port.
- `consumedDischarges`: the monotonic retirement log preventing replay of single-use third-party caveat `DischargeToken`s.
- `soons`: the local `SoonTable` tracking unresolved `Soonvar<T>` dataflow variables, causal dependencies, and settled replay identifiers (Chapter 4).
- `latch`: the outbound `BeltLatch` anti-equivocation chain certifying every message emitted by this `Lair`.

Every durable object hosted inside a `Lair` is addressed by a composite `CellId = (BushelId, InstanceId)` and tagged with one of four `CellKind` values: `tab` (a metered payment or streaming channel), `classInstance` (a general application object), `peerCohort` (a bilateral or multi-party off-spine session), or `agent` (an autonomous entity such as a Public Operatorless Agent).

Why does `Lair.openCell` forbid reusing a `CellId` even under a different `CellKind`? Suppose a naive implementation keyed its cell table by `(cellId, kind)` instead of `cellId` alone. An attacker could open a fresh `tab` cell at the same `(BushelId, InstanceId)` already occupied by a live `classInstance`, shadowing or overwriting epoch-0 commitments across kind boundaries. Checking `cellId` occupancy globally across `lair.cells` eliminates mixed-kind namespace collisions and epoch-0 overwrite attacks at allocation time.

#rationale("Why execution lives in Lairs rather than on blockchains")[
  Public blockchains force every validator to re-execute every private state transition, tying application storage and throughput to global consensus. By confining private execution inside `Lair`s, ordinary turns run locally at native speed with full data privacy. External peers never inspect a `Lair`'s private memory; they verify a succinct `sem_vm` proof certifying that the transition ran the `Cell`'s pinned `classVk`, obeyed its capability caveats, and preserved every untouched spatial memory frame.
]

== Outbound anti-equivocation with BeltLatch

Suppose Alice's `Lair #42` exchanges bilateral turns directly with Bob's `Lair #99` and Carol's `Lair #105` without posting every message to a blockchain. If Alice simply signs each message individually with her signing key, a dishonest or split-brain host can clone `Lair #42`'s disk image, send turn #18 saying *"pay Bob 500"* to Bob, and simultaneously send an incompatible turn #18 saying *"pay Carol 500"* to Carol. Neither peer sees the other's message immediately, and because individual signatures carry no linear sequence binding, detecting and proving the split becomes messy.

Every `Lair` therefore chains all outbound turns and receipts through a monotonic `BeltLatch` signed under FIPS 204 `ML-DSA-44` (#link(<appC-galois-rings>)[Appendix C.6]) with domain context `"panzk-lair/belt-latch/v1"`. Starting from `nextSeq = 0` and an initial `genesisHead`, emitting an outbound commitment $d_n$ advances the latch head via
$ h_(n+1) = H_"50"("lair.belt_latch.head.v1" || "lairId" || n || h_n || d_n), $
incrementing `nextSeq` by one and recording `(n, d_n)` in the latch history.

In our running trace, when Alice's `Lair #42` sends turn #18 from `Cell (7, 1)` to Bob's `Lair #99`, `BeltLatch.emit` hashes `(42, 17, h_17, d_17)` into `h_18` and signs the header. If a split-brain copy of `Lair #42` ever signs a conflicting digest $d'_17 != d_17$ at the same `(42, 17)`, the pair of signed headers forms self-proving `EquivocationEvidence`. Any peer holding both headers can submit them to an ordering anchor or peer court to slash the operator's bond without disclosing private cell contents and without any risk of framing an honest monotonic latch.

#invariant-box(
  "Honest BeltLatch non-equivocation",
  [Every honest `BeltLatch` maintains `HistoryUnique`: all recorded sequence numbers lie below `nextSeq` and are pairwise distinct. Every call to `BeltLatch.emit` preserves `HistoryUnique`, so an honest monotonic `Lair` can never produce valid `EquivocationEvidence` against itself.],
  src: "PanZk/Bushel/Lair.lean (BeltLatch.init_historyUnique, BeltLatch.emit_preserves_historyUnique)",
)

== Capability exports, membranes, and worker bonds

In distributed object protocols such as E and Agoric CapTP (#link(<appA-captp>)[Appendix A.3]), remote peers invoke methods by presenting an unforgeable capability reference (`SwissCap`). A tempting shortcut is to treat a syntactically valid, signed capability token as self-authenticating without consulting a local host registry. That shortcut fails in two immediate ways: first, an attacker who guesses or forges an unexported handle format can bypass host accounting; second, revoking a delegated subgraph of capabilities becomes impossible once handles have been passed transitively to third parties.

In DreggOS, presenting a syntactic `SwissCap` is never enough on its own. Before touching any `Cell` state, `Lair.invokeSwissCap` enforces six conditions atomically (@fig-lair-cspace). The capability's `hostVat` must match `lair.lairId`, and its `swissId` must appear in `lair.exports` with a matching `entry.cap` and `DRGLINK/BUS/v1` port commitment `entry.port`. Every `MembraneId` in `cap.membranes` must still be live in `MembraneRegistry`, so revoking one outer membrane instantaneously invalidates every capability transitively exported across it. The caller's `AuthCtx` must be self-bound to `ctx.target = target` and match `cap.grant`, closing confused-deputy replay of a valid grant intended for a sibling cell (#link(<appA-confused-deputy>)[Appendix A.1]). The requested operation bit must be permitted by `ctx.direct`, and `cap.regionScope` must cover `(target, activePrefix)`. Finally, any third-party caveat `DischargeToken`s consumed to authorize the call are retired atomically through `ctx.consumeUsedDischarges`, leaving unused tokens intact while blocking replay of spent discharges.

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

=== Closing the self-finding bond loophole

When a `Lair` delegates proving or execution work to an optimistic worker who posts a collateral bond `bond >= valueAtRisk`, a naive slashing rule pays 10% of the bond to whoever submits a valid fraud proof and burns the remaining 90%. If the cheating worker can submit its own fraud proof (`finder == worker`), it recovers 10% of its own bond—dropping its net loss from `10` to `9` on a `10`-unit theft and making cheating profitable whenever `bond == valueAtRisk`.

`Lair.slashBond` eliminates that discount structurally by requiring `finder != worker`. When an independent finder proves a fault, 10% rewards the finder and 90% is burned, so the cheating worker always forfeits the full `bond >= valueAtRisk`.

#spec-card(
  "Lair capability invocation, BeltLatch, and bond slashing",
  tag: "Lair.invokeSwissCap / BeltLatch / Lair.slashBond",
  purpose: [Authenticate external capability invocations against a `Lair`'s export table and membrane stack, chain outbound turns against equivocation, and enforce full-bond slashing for optimistic workers.],
  inputs: [Hosted `Lair`, `MembraneRegistry`, presented `(SwissCap, DrgLinkPort)`, self-bound `AuthCtx`, target `(Target, activePrefix, opBit)`; or `(BondRecord, finder)` for slashing.],
  outputs: [Updated `Lair` with retired `consumedDischarges`, incremented `BeltLatch` sequence `(seq, nextHead)`, or deterministic `(finderReward, burned)` bond split.],
  law: [(1) `BeltLatch.emit` preserves `HistoryUnique`; (2) `Lair.openCell` guarantees unique `CellKind` per `CellId`; (3) `Lair.slashBond` enforces `finder != worker` so worker net loss equals full `bond >= valueAtRisk`.],
  refusals: [Any forged unexported `SwissCap`, revoked transitive membrane, mismatched `ctx.target` or `cap.grant`, out-of-scope prefix, replayed `DischargeToken`, non-controller `freezeCell`, or self-finding `finder == worker` slash attempt returns `none`.],
  proof: [PanZk/Bushel/Lair.lean (BeltLatch non-equivocation, full-bond worker loss, forged-export and unauthorized-freeze refuters)],
)

#counterexample-box(
  "Forged exports and unauthorized cell freezes are rejected",
  [Two mechanized refuters pin the capability boundary of `Lair`. Constructing a well-formed `SwissCap` with an empty membrane stack and a valid `AuthCtx` still causes `Lair.invokeSwissCap` to return `none` whenever the handle is absent from `lair.exports`. Likewise, neither a non-controller caller nor a valid controller context bound to a sibling `CellId` can freeze a cell for migration.],
  src: "PanZk/Bushel/Lair.lean",
)

== Browser custody with Cipherclerk

Asking end users to copy 24-word seed phrases into browser local storage invites phishing and key theft, while tying wallet signatures to elliptic curves leaves long-lived holdings exposed to future quantum adversaries. `Cipherclerk` runs an end-user `Lair` inside WebAssembly linear memory wrapped in `Zeroizing` guards and derives its full post-quantum key hierarchy directly from a hardware-backed 32-byte `WebAuthn prf` (`CTAP2 hmac-secret`) output $s_"prf"$ via RFC 9861 `TurboSHAKE256` (domain byte `0x1F`):

#manual-table(
  (112pt, 138pt, 1fr),
  [*Derived key*], [*Domain separator (`TS256_0x1F`)*], [*Operational role in user's `Lair`*],
  [`sk_spend` / `pk_prf`], [`"DRGPOOL5/SPEND/v1"`, `"DRGPOOL5/PK/v1"`], [Primary 32-byte spending secret and 1-block (`46 B`) pure-hash spending public key (`0` elliptic curves).],
  [`nk_view` / `vk_audit`], [`"DRGPOOL5/VIEW/v1"`, `"DRGPOOL5/VIEW-AUDIT/v1"`], [Incoming note decryption key and delegable read-only auditor viewing key.],
  [`(ek_1024, dk_1024)`], [`"DRGPOOL5/MLKEM1024/v1"`], [NIST Category-5 FIPS 203 `ML-KEM-1024` stealth discovery keypair indexed by a 32-byte `dir_id`.],
  [`sk_payword`], [`"DRGPOOL5/PAYWORD/v1"`], [Root secret for off-chain `DTIK0001` PayWord streaming micropayment hash chains.],
  [`sk_jorts`], [`"DRGPOOL5/JORTS/v1"`], [Stateful post-quantum hash-based signing secret for low-latency peer attestations.],
)

If a hardware authenticator is lost or damaged—or when authenticating from a roaming token without `WebAuthn prf`—single-key custody would confiscate the user's assets permanently. Every `DRGPOOL5` note and `ShieldedCoReceipt` therefore commits to a single-block (`73 B <= 135 B`) two-branch ownership root:
$ "owner_root" = "TS256"_("0x1F")("DRGOWN/v1" || "pk_prf" || "guardian_policy_root")_[0..32]. $
Branch 0 handles ordinary daily spends via pure `TurboSHAKE256` with zero elliptic-curve operations and zero guardian latency. Branch 1 authorizes threshold recovery through a $(t, N)$ vendor-diverse `DRGCRED2` `GuardianPolicy` supporting up to 64 guardians.

#example-box("Daily Branch-0 spend versus Branch-1 guardian recovery in Cipherclerk")[
  Suppose Alice initializes `Lair #42` on her laptop passkey (`pk_prf`) backed by a `(2, 3)` vendor-diverse `GuardianPolicy` spanning a hardware security key in a home safe, a trusted family member's `Lair`, and an independent recovery custodian (`guardian_policy_root`).
  - *Everyday spend (Branch 0):* Alice signs a payout from `Cell (7, 1)` via biometric `WebAuthn prf`. `Cipherclerk` derives `sk_spend` inside `Zeroizing` WASM memory, opens `owner_root` along Branch 0 in one `135 B` `TurboSHAKE256` block, and settles with zero guardian round trips and zero elliptic-curve operations.
  - *Lost-device recovery (Branch 1):* If Alice's laptop is destroyed, she registers a fresh passkey on a new device, collects `2` of her `3` guardian attestations, opens `owner_root` along Branch 1, and rotates `Cell (7, 1)`'s ownership root without exposing her private balances to the guardians.
]

== Prefix-radix spatial memory

Hardware page tables guard fixed 4 KiB pages inside a single machine. Across zero-knowledge trust cuts, a `Cell` may hold gigabytes of historical indices, sparse tables, and private memos while an individual turn touches only a few kilobytes. Re-hashing the whole address space per turn would choke the prover; exposing raw addresses to external verifiers would leak access patterns.

Following KeyKOS's single-level store (#link(<appA-keykos>)[Appendix A.2]), every `Cell` organizes its durable state as a binary prefix-radix `Digest50` tree (`PrefixRadixUmem`) whose addresses are bit paths `BitPrefix := List Bool` (`false` = left, `true` = right). Two prefixes $p_1$ and $p_2$ are *spatially disjoint* (`BitPrefix.Disjoint p1 p2`, written $p_1 perp p_2$) whenever they diverge at some bit index—equivalently, neither is a prefix of the other.

Every allocated prefix terminates in one of five atomic leaf types matched to its access pattern and ordering tier:

#manual-table(
  (118pt, 108pt, 1fr),
  [*Leaf kind*], [*Commitment form*], [*Semantics and performance niche*],
  [`rwTwistPage`], [`(logWords, pageCommit)`], [Dense `UmemTwistZk` read/write RAM (`0` hashes per in-turn memory op; #link(<appB-lookups>)[Appendix B.3]), committed as one indivisible multilinear polynomial.],
  [`roShoutPage`], [`(logWords, tableCommit)`], [Read-only `Shout` ROM (`!` exponential comonad / transitive KeyKOS `Sensory`), freely duplicable across readers.],
  [`confluentJoin`], [`carrierDigest`], [`@confluent` join-semilattice requiring zero external ordering touches (Tier 0; #link(<appA-lvars-calm-wheels>)[Appendix A.4]).],
  [`saltedSparseMap`], [`mapRoot`], [Fine-grained $O(m log K)$ salted sparse dictionary (`SaltedLeafSlab`) for sparse key-value indices.],
  [`sealedRegion`], [`(functor, payloadCommit)`], [Cryptographically sealed leaf typed by `SealFunctor`: `opaqueFrame`, `localZk prover`, `fheGraded owner noiseGrade`, or general `(t, N)` `mpcThreshold t cohort` with distinct operators (`0 < t <= |cohort|`).],
)

=== Blind spatial frames and incremental sync

When a turn executes on an active prefix $p_"active"$, the prover opens only the path from the root down to $p_"active"$ and replaces every untouched spatially disjoint subtree $T_"frame"$ ($p_"active" perp p_"frame"$) with a single `50 B` `blindSibling` digest (@fig-prefix-umem). Because internal nodes hash bottom-up deterministically, substituting `blindSibling (T_frame.root H)` leaves the `50 B` tree root bit-identical before and after any transition confined to $p_"active"$ (`blindFrame_root_invariant`).

#example-box("Framing Alice's treasury Cell (7, 1) during a payout turn")[
  Inside Alice's `Lair #42`, `Cell (7, 1)` mounts three prefixes:
  - `[0, 0]`: an immutable `!roShoutPage` holding `Bushel #7`'s fee table (read-only `Sensory` ROM).
  - `[0, 1]`: a dense `rwTwistPage` holding active treasury balances and nonces (`4 KiB`).
  - `[1]`: a `4 GiB` archive subtree combining closed invoice logs and a `saltedSparseMap`, whose `50 B` subtree digest is `0x9a3f...71c2`.

  When Bob invokes his attenuated `SwissCap` (`swissId = 0x104`, scoped to `RegionScope((7, 1), [0, 1])` under membrane `m_1`) to withdraw his quarterly stipend, `frame_for_turn` opens `[0, 1]` and `[0, 0]` while collapsing all `4 GiB` under `[1]` into `blindSibling(0x9a3f...71c2)`. Bob's `Lair #99` verifies the updated `post_umem_root` in milliseconds without seeing a single byte of the `4 GiB` archive. When Alice later backs up `Lair #42` to a second device, `diff_since` compares roots top-down, sees that prefix `[1]`'s digest `0x9a3f...71c2` is unchanged, skips all `4 GiB` in $O(1)$, and transfers only the modified `[0, 1]` leaf.
]

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Root
    rect((5.0, 4.95), (10.6, 5.75), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 0.8pt + rgb("#1f4e78"))
    content((7.8, 5.35), text(size: 8.2pt, weight: "bold")[`Cell (7, 1)` `umemRoot` (`50 B` `Digest50`)])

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
    content((11.8, 3.65), text(size: 8.2pt, weight: "bold", fill: rgb("#5c3612"))[`blindSibling` (`0x9a3f...71c2`, `50 B`)])
    line((9.1, 3.35), (14.5, 3.35), stroke: 0.4pt + rgb("#dcc0a3"))
    content((11.8, 2.35), box(width: 5.4cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.4pt)
      [• Prefix `[1]` ($perp$ `[0, 1]`)\
       • `4 GiB` of untouched `saltedSparseMap`, `sealedRegion`, and archive logs\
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
  caption: [Binary `PrefixRadixUmem` spatial framing for `Cell (7, 1)`. Mutating `[0, 1]` opens only the active path and read-only ROM dependencies while collapsing the untouched `4 GiB` `[1]` branch into a single `50 B` `blindSibling` digest.],
) <fig-prefix-umem>

Because every internal node carries its `50 B` subtree digest, replicating state between two `Lair`s or across backup devices skips unchanged subtrees in constant time. `PrefixRadixUmem::diff_since` traverses only branches whose roots differ, synchronizing $Delta$ modified leaves across a tree of depth $D$ in $O(Delta dot D)$ steps:

#pseudocode("Spatial framing and O(Delta * depth) PrefixRadixUmem::diff_since")[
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
  "PrefixRadixUmem spatial framing and sync",
  tag: "UmemTree / Frameable / diff_since",
  purpose: [Provide a single-level binary prefix-radix store with constant `50 B` blind frames, typed atomic leaves, and $O(Delta dot "depth")$ incremental synchronization.],
  inputs: [Tree root `Digest50`, target path `p_active : BitPrefix`, sibling frame path `p_frame : BitPrefix`, and leaf update payload.],
  outputs: [Updated `post_umem_root : Digest50` preserving every `BitPrefix.Disjoint` `blindSibling` frame unchanged, or minimal leaf diff stream.],
  law: [(1) `Disjoint p1 p2` iff `Diverges p1 p2` iff neither `IsPrefix p1 p2` nor `IsPrefix p2 p1`; (2) `blindFrame_root_invariant` preserves the `50 B` root before and after any transition confined to `p_active`; (3) `roShoutPage` obeys the `!` duplicable Iris PCM law.],
  refusals: [Attempting to frame a sub-slice inside a single `rwTwistPage` polynomial commitment is statically ill-typed; mutating a `roShoutPage` or a prefix outside `RegionScope` is rejected.],
  proof: [PanZk/Bushel/PrefixUmem.lean (disjointness equivalence, blind-frame root invariance, sub-page framing refuter) · PanZk/Bushel/UmemPcm.lean],
)

#counterexample-box(
  "Sub-page slicing inside an rwTwistPage is not frameable",
  [A tempting optimization is to split one dense `rwTwistPage` into two adjacent word ranges and frame half of it out during a turn. Because an `rwTwistPage` is committed as a single indivisible multilinear polynomial (`UmemTwistZk`; #link(<appB-lookups>)[Appendix B.3]), any partial write alters the entire page commitment. `getAt` therefore never descends below a `UmemLeaf`, and framing across an internal page sub-slice is proved ill-typed—forcing independently frameable regions (such as `S_floor` and `S_ext` in Chapters 3 and 11) onto disjoint bit prefixes.],
  src: "PanZk/Bushel/PrefixUmem.lean",
)
