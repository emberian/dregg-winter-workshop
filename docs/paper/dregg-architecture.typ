#set page(paper: "us-letter", margin: (x: 0.7in, y: 0.73in), columns: 2, numbering: "1")
#set text(font: "New Computer Modern", size: 9.5pt)
#set par(justify: true, leading: 0.45em)
#set heading(numbering: "1.1")
#set math.equation(numbering: none)
#show heading: set text(hyphenate: false)
#show heading: set par(justify: false)
#show math.equation: set text(size: 8.6pt)
#set figure(gap: 6pt)
#show heading: set block(above: 1.02em, below: 0.48em)
#show raw: it => {
  let s = it.text.replace("_", "_\u{200b}").replace(",", ",\u{200b}").replace("/", "/\u{200b}")
  let s2 = if it.text.len() > 20 {
    s.replace(regex("([a-z0-9])([A-Z])"), m => m.captures.at(0) + "\u{200b}" + m.captures.at(1))
  } else {
    s
  }
  let s3 = s2.replace(regex("([a-f0-9]{16})"), m => m.captures.at(0) + "\u{200b}")
  text(font: "DejaVu Sans Mono", size: 7.3pt, hyphenate: false, s3)
}

#let tbl(cols, ..cells) = {
  set par(justify: false)
  set align(left)
  text(size: 7.45pt, table(
    columns: cols,
    align: left + top,
    inset: (x: 3.1pt, y: 3.2pt),
    stroke: none,
    table.hline(stroke: 0.6pt),
    ..cells.pos(),
    table.hline(stroke: 0.6pt),
  ))
}

#let panel(body, fill: white, stroke-col: luma(60), align-body: left) = rect(
  width: 100%, inset: 5.5pt, stroke: 0.5pt + stroke-col, radius: 2pt, fill: fill,
  align(align-body, body)
)

#let stmt(kind, name, body, src: none, accent: luma(70), bg: luma(246), breakable: true) = block(
  width: 100%, inset: (x: 6.5pt, y: 5.2pt), above: 0.8em, below: 0.8em,
  stroke: (left: 1.4pt + accent), fill: bg, breakable: breakable,
)[
  *#kind#if name != none [ (#name)].* #body
  #if src != none {
    v(-0.22em)
    align(right, text(size: 7pt, fill: luma(60))[#src])
  }
]
#let theorem(name, body, src: none, breakable: true) = stmt("Theorem", name, body, src: src, breakable: breakable)
#let lemma(name, body, src: none, breakable: true) = stmt("Lemma", name, body, src: src, breakable: breakable)
#let definition(name, body, src: none, breakable: false) = stmt("Definition", name, body, src: src, breakable: breakable)
#let protocol(name, body, src: none, breakable: true) = stmt("Protocol", name, body, src: src, breakable: breakable)
#let tooth(name, body, src: none, breakable: true) = stmt(
  "Refutation Tooth", name, body, src: src, accent: rgb("#8a2424"), bg: rgb("#fbf6f6"), breakable: breakable
)
#let invariant(name, body, src: none, breakable: false) = stmt(
  "Invariant", name, body, src: src, accent: rgb("#1f4e78"), bg: rgb("#f5f8fb"), breakable: breakable
)
#let wire(name, body, src: none, breakable: false) = stmt(
  "Wire Format", name, body, src: src, accent: luma(100), bg: luma(249), breakable: breakable
)

#place(top + center, float: true, scope: "parent", clearance: 14pt)[
  #align(center)[
    #set par(justify: false)
    #set text(hyphenate: false)
    #text(size: 15.2pt, weight: "bold")[DreggOS: A Post-Quantum Capability Kernel, Semantic zkVM, and Composable Cryptographic Protocol Architecture]
    #v(6pt)
    #text(size: 11pt)[ember arlynx]
    #v(2pt)
    #text(size: 8.5pt, fill: luma(60))[`ember@lunar.town` · Technical Monograph · December 2026]
  ]
  #v(8pt)
  #block(inset: (x: 14pt))[
    #set par(justify: true, leading: 0.46em)
    *Abstract.* Conventional blockchain virtual machines conflate two distinct problems: *validity* (whether a state transition obeys a program's rules) and *ordering* (which of two conflicting spends by mutually distrusting principals takes precedence). Conflating them forces every private computation onto a replicated global computer. This monograph specifies *DreggOS*, an end-to-end post-quantum distributed capability operating system that separates mechanism from policy across six orthogonal primitives: sovereign private execution homes (`Lair`), mobile membrane-bounded durable instances (`Cell`), anchor-free reflective protocol classes (`Bushel` and `MetaBushel`), single-assignment constrained dataflow variables (`Soonvar<T>`) with standing multi-fire reactivity, minimal stateless consensus anchors (`NecessityState`, `StatelessGapAccumulator`, and hierarchical `ClockWheel`s), and a bidirectional host membrane (`Anchorcall` downcalls and `Powercall` upcalls). Execution rests on `sem_vm`, a dynamic multi-region 64-bit word zkVM compiled single-source from Lean 4 with hiding `ZKU1` (`UniformPlan`) openings, depth-2 `Qrom148` causal-cone recursion (`DagPcd`), and salted 48-byte `DRGLINK/BUS/v1` cospan ports that compose heterogeneous proofs without exposing boundary witnesses. On this kernel we construct proof-carrying metatheory (`.zolean` with 128-bit SWAR custom inductives and four reflective tactic engines), a post-quantum financial and naming suite (`DRGPOOL5`, zero-wait `Qrom128` Proof-of-Innocence, atomic flash `CoReceipt`s, 1-step zero-reveal `ObliviousNaming` with `EpochPIR`, four escrow-free encryption regimes `DRGDISC2`/`DRGRABE1`/`DRGWIBE1`/`DRGBLE1` at $>= 132.5$-bit ADPS16 quantum Core-SVP, unbounded-hop `Ring71` PTLCs, and `180 B` onion SURBs), real-time causal Silent-VOLE physics, zero-multiplication quantized zkML, confidential $C_(127)^((7))$ Matrix-FHE LoRA, malicious DORAM, and operatorless `CommonsMind` agents. Throughout, we pair positive soundness theorems with explicit refutation counterexamples (`#tooth`) and separate what Lean 4 proves (zero Mathlib, zero `sorry`, standard axioms only) from outer Rust, transcript, and host boundaries.
  ]
]

= Introduction and the Distributed Capability Kernel

A distributed system faces two logically independent questions whenever a principal claims to have moved a capability or settled a balance:

1. *Validity:* Does the claimed transition satisfy the mathematical specification of its protocol class and the authorization caveats attached to its inputs?
2. *Ordering:* Among two mutually exclusive transitions submitted by strangers over the same linear capability, which one came first?

Validity is a local property of a transition and its witness; checking a zero-knowledge proof requires zero consensus, zero replicated state, and zero shared clock. Ordering is an irreducible global obligation *only* when mutually distrusting principals can equivocate over a non-monotone predicate—such as spending a bearer note twice or deciding whether a deadline has elapsed. Conventional smart-contract virtual machines collapse validity, ordering, storage, identity, and execution into a single globally replicated state machine. Every private call pays the latency, disclosure, and bandwidth of global consensus.

DreggOS applies strict separation of concerns [KAE+09, Har85, Mil06, Mil09, Win86]. *Mechanism* is fixed once: a multi-region semantic zkVM (`sem_vm`), a prefix-radix single-level store (`PrefixRadixUmem`) with blind spatial frames, a 48-byte salted cospan bus (`DRGLINK/BUS/v1`), and stateless gap/wheel accumulators. *Policy*—asset conservation laws, upgrade floors, transfer hooks, reactive triggers, and ordering domain choices—is user-authored in Lean 4 [MU21] `protocol_class` definitions and verified by proof. Six orthogonal concepts carry the entire operating model (@fig-arch).

#figure(placement: top, scope: "parent", kind: image, supplement: [Figure], {
  set text(size: 7.5pt)
  set par(justify: false, leading: 0.36em)
  grid(
    columns: (1.05fr, 1.05fr, 1.05fr),
    gutter: 6pt,
    panel(fill: rgb("#f5f8fb"), stroke-col: rgb("#1f4e78"))[
      *1. `Lair` (Sovereign Confinement)*\
      • `BeltLatch` (`ML-DSA-44` seq chain)\
      • `PrefixRadixUmem` (`50 B` blind frames)\
      • `Cipherclerk` (`WebAuthn prf` + `(t,N)`)\
      • `Lair.exports` (`SwissCap` registry)\
      • `SoonTable` + `ReactiveTrigger`s
    ],
    panel(fill: rgb("#f8f9f5"), stroke-col: rgb("#425c2c"))[
      *2. `Cell` & 3. `Bushel`/`MetaBushel`*\
      • `CellId = (BushelId, InstanceId)`\
      • Per-cell `CellAnchorRecord` (mobile)\
      • Anchor-free `MetaState` (`vk`, `floorSpec`)\
      • `AssetId == BushelId` (upgrade-invariant)\
      • `.zolean` `Refines` $and$ `FloorLive` + `MeasureRatchet`
    ],
    panel(fill: rgb("#fbf6f6"), stroke-col: rgb("#8a2424"))[
      *4. `Soonvar<T>` & Reactivity*\
      • `48 B` `SoonPortHeader` (`SOONVR01`)\
      • `Arg` & `CalleeTarget` pipelining\
      • 7 constraint modes + `LVar` join $union.sq$\
      • `ClockWheel` expiry $->$ `BrokenReason`\
      • `EventStream` + `SlidingReactionBitmap512`
    ],
  )
  v(4pt)
  align(center)[
    #rect(width: 96%, inset: 4pt, stroke: 0.6pt + luma(80), fill: luma(246), radius: 2pt)[
      *`DRGLINK/BUS/v1` Cospan Port Bus* (`48 B` `Digest48` / `50 B` `Digest50` salted `TurboShake12` cuts)
      #h(8pt) $arrow.l.r$ #h(8pt)
      *`sem_vm` Kernel* (`SVB6` books · `ZKU1` `UniformPlan` · `Qrom148` `DagPcd`)
    ]
  ]
  v(4pt)
  grid(
    columns: (1.35fr, 1.35fr),
    gutter: 8pt,
    panel(fill: luma(250))[
      *5. `NecessityState` & Stateless Anchors* (hired *only* for Tier 2)\
      • `LocalPeer` (Tier 0 `@confluent` & Tier 1 bonded cohort: `0` touches)\
      • `StatelessGapAccumulator` (`48 B` root + `192 KiB` `4,096`-delta ring)\
      • Varghese `4 × 64` `HierarchicalClockWheel` (`64^4` span, `0 B` eviction)\
      • Global cross-namespace `NullifierClass` (`Eternal` / `Mortal`)
    ],
    panel(fill: luma(250))[
      *6. `Anchorcall` & `Powercall` Membrane (`IDreggPortal`)*\
      • *Downcalls (`Lair -> Anchor`):* `READ_ROOTS`, `BURN_NULLIFIERS`, `EMIT_COMMITS`, `HOST_IO`, chained `RotateStmt` (`SLOAD(prev) -> SSTORE(next)`)\
      • *Upcalls (`Host -> Lair`):* sync `consumePort` (`48 B` digest), async `sendAsync -> SoonId` (Zoe-offer-safe `minReturnFloor` + timeout refund)\
      • *Targets:* Layerless Spine · Solana `SBPFv3` (`104..=108`) · `Jaune` EVM (`DreggPortal.bin`)
    ],
  )
}, caption: [DreggOS six-concept architecture. Validity runs privately inside `Lair`s on `sem_vm`; external anchors are hired strictly for Tier-2 stranger equivocation cuts and cross-chain asset settlement via the symmetric `Anchorcall`/`Powercall` membrane.]) <fig-arch>

== `Lair`: Sovereign Execution, Anti-Equivocation, and `PrefixRadixUmem`

A `Lair` is the sovereign private execution and confinement locus (`LairId := Nat`, `u64` in Rust) hosting `1..N` durable `Cell`s. Its state tuple is `(lairId, cells, exports, consumedDischarges, soons, latch)`. Every `CellRecord` binds `(cellId, kind, classVk, controller, umemRoot, epoch, frozenTo)` with one strict tag `CellKind ∈ {tab, classInstance, peerCohort, agent}`. Opening a cell refuses any existing `CellId` regardless of kind (`Lair.openCell`), preventing mixed-kind namespace collisions.

*Outbound anti-equivocation (`BeltLatch`).* Every outbound turn or receipt emitted by a `Lair` advances a monotonic FIPS 204 [FIPS204] `ML-DSA-44` signed hash chain (`BELT_LATCH_MLDSA_CTX = "panzk-lair/belt-latch/v1"`):
$ h_(n+1) = H_"50" ("lair.belt_latch.head.v1" || "lairId" || n || h_n || d_n), $
incrementing `nextSeq` strictly by one. Any two distinct signed digests at the same `(lairId, seq)` constitute self-proving `EquivocationEvidence` that slashes a split-brain operator on any anchor without ever framing an honest monotonic latch (`BeltLatch.emit_preserves_historyUnique`).

*Authenticated capability exports and non-self-finding bonds.* External peers invoke capabilities exported from a `Lair` via `Lair.invokeSwissCap`, which checks six conditions atomically: (i) `cap.hostVat = lair.lairId`, (ii) membership in the authoritative `lair.exports` table with matching `(swissId, cap, port)`, (iii) every transitive membrane in `cap.membranes` is live in `MembraneRegistry`, (iv) `AuthCtx` is self-bound (`ctx.target = target`) and matches `cap.grant`, (v) operation bit and spatial `RegionScope` cover `(target, activePrefix)`, and (vi) `ctx.consumeUsedDischarges` retires only used third-party caveat discharges. Optimistic worker bonds enforce `finder != worker` (`Lair.slashBond`): 10% rewards the finder and 90% is burned, so the worker's net forfeiture equals the full `bond >= valueAtRisk` (`slashBond_full_worker_loss`), closing the self-finding `9 < 10` discount loophole.

#tooth("forged export and unauthorized freeze", src: [`PanZk/Bushel/Lair.lean`])[
  `tooth_forged_unexported_swisscap_rejected` constructively proves that a freshly fabricated `SwissCap` absent from `lair.exports` is refused (`= none`) even with an empty membrane stack and a valid `AuthCtx`. `tooth_unauthorized_migration_freeze_rejected` proves that neither a non-controller caller nor a context targeting a sibling `CellId` can freeze a cell.
]

*Single-level spatial store (`PrefixRadixUmem`).* Inspired by KeyKOS [Har85], every `Cell` stores its durable state in a binary prefix-radix `Digest50` tree (`UmemTree`) whose paths are `BitPrefix := List Bool`. Two prefixes are orthogonal (`Disjoint p1 p2`) iff they diverge at some bit (`disjoint_iff_diverges`), equivalently neither is a prefix of the other (`disjoint_iff_not_prefix`). Every allocated prefix terminates in one of five atomic leaf kinds:
- `rwTwistPage logWords pageCommit`: dense `UmemTwistZk` read/write RAM (`0` hashes per in-turn memory op), committed as one indivisible multilinear polynomial;
- `roShoutPage logWords tableCommit`: read-only `Shout` ROM (`!` exponential comonad / transitive KeyKOS `Sensory`, duplicable in the Iris resource PCM `UmemPcm.lean`);
- `confluentJoin carrierDigest`: `@confluent` join-semilattice requiring zero ordering touches;
- `saltedSparseMap mapRoot`: $O(m log K)$ salted sparse dictionary (`SaltedLeafSlab`);
- `sealedRegion functor payloadCommit`: cryptographically sealed leaf typed by `SealFunctor ∈ {opaqueFrame, localZk prover, fheGraded owner noiseGrade, mpcThreshold t cohort}` (general `(t, N)` with `0 < t <= |cohort|` and distinct operators).

Unopened sibling subtrees are carried as 50-byte `blindSibling` digests. Replacing an untouched disjoint subtree $T_"frame"$ with `blindSibling (T_frame.root H)` leaves the 50-byte root unchanged before and after any transition confined to `pActive` (`blindFrame_root_invariant`). State synchronization runs in $O(Delta dot "depth")$ via `PrefixRadixUmem::diff_since`. Crucially, `getAt` never descends inside a leaf, so framing a sub-slice inside one `rwTwistPage` polynomial commitment is ill-typed (`tooth_subpage_rwTwist_not_frameable`).

*Browser and extension custodian (`Cipherclerk`).* End-user `Lair`s run in the browser via `Cipherclerk` (`panzk-passkey::prf_custody`), deriving every post-quantum secret inside WASM linear memory (wrapped in `Zeroizing`, zero mnemonics in browser storage) from a 32-byte hardware `WebAuthn prf` (`CTAP2 hmac-secret`) output $s_"prf"$ via RFC 9861 [RFC9861] `TurboSHAKE256` (`0x1F`):
- `sk_spend` (`"DRGPOOL5/SPEND/v1"`), `pk_prf` (`"DRGPOOL5/PK/v1"`, `46 B`, 1 block);
- `nk_view` (`"DRGPOOL5/VIEW/v1"`) and scoped read-only `vk_audit` (`"DRGPOOL5/VIEW-AUDIT/v1"`);
- NIST Category-5 `ML-KEM-1024` [FIPS203] discovery keypair `(ek_1024, dk_1024)` (`"DRGPOOL5/MLKEM1024/v1"`) indexed by `32 B` `dir_id`;
- `sk_payword` (`"DRGPOOL5/PAYWORD/v1"`) and `sk_jorts` (`"DRGPOOL5/JORTS/v1"`, stateful hash-based signing [FIPS205]).

Every note and `ShieldedCoReceipt` commits to a single-block (`73 B <= 135 B`) two-branch ownership root:
$ "owner_root" &= "TS256"_("0x1F") paren.l "DRGOWN/v1" || "pk_prf" \
  &quad || "guardian_policy_root" paren.r_[0..32]. $
Branch 0 executes daily spends in pure `TurboSHAKE256` (`0` elliptic curves); Branch 1 recovers lost devices or supports roaming tokens without `prf` via a `(t, N)` vendor-diverse `DRGCRED2` `GuardianPolicy` (`<= 64` guardians).

== `Cell`: Mobile Instances and Two-Phase Cross-Anchor Migration

A `Cell` is identified by `CellId = (BushelId, InstanceId)`. Mutable ordering custody—which anchor currently sequences linear spends on the cell—lives strictly per-cell in `CellAnchorRecord = (cellId, anchorDomain, epoch, phase)` (`AnchorPhase ∈ {idle, live c, frozen c to}`), never on class-level `MetaState`. Freezing or migrating cell `(b, 1)` leaves every sibling cell `(b, 2)` of the same protocol class live and accepting transitions (`multiCell_freeze_preserves_siblings`, `tooth_freezing_one_cell_does_not_freeze_sibling_or_class`).

#protocol("two-phase cross-anchor migration", src: [`PanZk/Bushel/Meta.lean`, `migStep`])[
  To move a live cell from source domain `src` to target domain `to`:
  1. *Freeze (`freezeOnSource src to`):* `src` transitions `.live c -> .frozen c to` at its current `epoch` and stops accepting transitions (`frozen_source_refuses`).
  2. *Finality receipt:* `src` emits `FinalityReceipt = (src, to, c, epoch)`.
  3. *Activate (`activateOnTarget r`):* `to` verifies `w.finality r.source = some r` and `(w to).epoch <= r.epoch`, then transitions `to` to `⟨r.epoch + 1, .live c⟩`. Target activation requires a vacant slot on destination `Lair`s (`Lair.activateCell`) and consumes `r` strictly once (`receipt_single_use`).
]

#theorem("no dual-spend window across anchors", src: [`no_dual_spend_window_across_anchors`, `one_phase_migration_double_spends`])[
  Starting from `genesisWorld d_0 c_0` and applying any finite sequence of `MigEvent`s (`transition`, `freezeOnSource`, `activateOnTarget`) in any order, `MigInv` is preserved (at most one `Holder` exists and no anchor has seen a higher epoch). Hence two transitions can never be simultaneously admissible on distinct anchors `d_1 != d_2`. Conversely, activating `to` without freezing `d_0` (`one_phase_migration_double_spends`) allows both anchors to accept conflicting transitions from `c_0`.
]

== `Bushel`, `MetaBushel`, Proof-Carrying Floors, and `MeasureRatchet`

A `Bushel` is an anchor-free behavioral and conservation class; its own class descriptor is an object of `MetaBushel` (`metaBushelId := 0#64`), yielding the reflective fixed point `meta_is_instance_of_itself` (`InstanceOf (classInstance H 0 ms) (classInstance H 0 ms)` — `[Mechanized-Def]`). Its state `MetaState` carries:
- `vk : Digest50` (digest of `methodTable : List MethodEntry`),
- `floorSpec : Digest50` (immutable genesis floor specification),
- `upgradePolicy : AuthPolicy`, advisory `defaultDomain`, `minConservationGrade`,
- optional `transferHook : Option Digest50` (pinned `SVB6` `IssuerHook` residual membrane required on every non-zero `MixedJoint` / `CoReceipt` delta for that asset),
- `layout : Digest50` and monotonic `layoutEpoch : Nat`.

*Asset identity survives upgrades.* `AssetId` is defined as the issuer's `BushelId`, never a hash of `vk`. An accepted `upgradeVk` updates `vk` while keeping `bushelId`, `instanceId`, and `issuedAsset` fixed (`upgrade_keeps_identity`, `upgrade_keeps_instances`, `MixedJoint.commits_mapVk`). Any injective `vk`-derived asset ID forks on upgrade (`vk_derived_id_forks`).

*Threefold proof-carrying upgrade gate and permanent floor exit.* An `upgradeVk newTable newLayout cert` operation on `MetaBushel` passes only if: (1) the caller acts for `upgradePolicy.controller` on bit `0` of the class object (a grant scoped to the bushel's instances is refused even under a spoofed `AuthCtx.target`: `tooth_tab_grant_cannot_upgrade_class_selfBound`); (2) `FloorTheory.check (tableDigest newTable) floorSpec cert = true`, certifying *both* safety (`Refines`: every admitted behavior of `vk'` is permitted by `floorSpec`) and liveness (`FloorLive`: out of every live situation `σ`, `vk'` admits a progress behavior); and (3) if `newLayout != layout`, `checkLayout` certifies that every commitment readable under the old layout remains readable under `newLayout` (`upgrade_keeps_commitments_readable`, advancing `layoutEpoch` by 1).

#tooth("dead code refines every floor", src: [`PanZk/Bushel/Meta.lean`])[
  If `vk'` refuses every call (`T.Dead vk'`), then `T.Refines vk' floor` holds vacuously (`dead_code_refines_every_floor`). A safety-only upgrade gate would allow a controller to brick all instances permanently. Requiring `FloorLive` proves `dead_code_has_no_certificate` and forces `metaStep` to return `.refused .floorRegression` (`tooth_dead_upgrade_refused_by_metaStep`).
]

Even a live certificate does not force a malicious controller to publish the new proving circuit. Therefore `admitsTurnVk ms isExit turnVk` admits ordinary turns strictly under `ms.vk` (`tooth_floor_refused_for_non_exit`), but admits *exits* under either `ms.vk` or the immutable genesis `ms.floorSpec` (`unilateral_floor_exit_survives_any_upgrade`). When a class extends state spatially via `S_new = S_floor * S_ext` (`pFloor ⊥ pExt`), the genesis floor exit executes directly on `S_new` by carrying `S_ext` as a 50-byte `blindSibling` with zero layout-migration trust (`spatial_floor_exit_layout_free`).

*Permissionless `MeasureRatchet` and anti-Goodhart `PreservesDefined`.* Beyond controller-authorized semantic upgrades, `MetaOp.ratchetOptimize` (`PanZk/Bushel/Meta.lean`) allows *any* principal (whenever `upgradePolicy.ratchetMinDrop` names a positive minimum drop `ratchetDrop >= 1`, `openRatchet = true`, `stranger_optimization_accepted`) to replace `vk` with a strictly cheaper circuit `vk'` without controller intervention, bounded three ways:
1. *Floor preservation (`ratchet_preserves_floor_and_exit`):* `vk'` refines `floorSpec`, preserves `FloorLive`, and leaves the genesis floor exit intact.
2. *Anti-Goodhart behaviour preservation (`FloorTheory.PreservesDefined`, `ratchet_preserves_old_behaviours`):* Every behaviour admitted by the old `vk` remains admitted by `vk'`. A metric counting only circuit rows otherwise rewards refusing calls; replacing `{exit, spendPartial}` (measure `1,000`) with an exit-only lobotomy (measure `200`) refines the floor and keeps it live, yet is unconditionally refused as `.refused .goodhartFeatureLoss` (`ratchet_feature_loss_refused`, `RatchetDemo.tooth_goodhart_feature_lobotomy_refused`).
3. *Strict finite descent (`ratchet_strictly_decreases_measure`):* `s'.currentMeasure + ratchetDrop <= s.currentMeasure`. Zero-drop griefing is refused as `.refused .measureNotReduced` (`tooth_zero_drop_ratchet_grief_refused`), and any sequence of accepted ratchets has length bounded above by the initial measure (`ratchet_chain_finite_bounded_by_initial_measure`).

*Surface elaboration (`protocol_class`).* Authors declare classes in Lean 4 via `protocol_class` (`ProtocolClassElab.lean`), which elaborates packed `<= 64`-bit state layouts (`sem_packed`), named `DRGLINK/BUS/v1` ports (`conservation`, `promise`, `notify`, `issuerHook`), `@confluent` vs. `@ordered` methods, and exactly one `floor` exit whose selector sets `exitMethodBit = 0x8000000000000000` (cleared on all non-floor methods, checked statically by `validateProtocolClassSpec` and emitted as `<Class>.spec_valid`), compiling directly into canonical `SVB6` `.sembook` artifacts.

== `Soonvar<T>` and Standing Multi-Fire Reactivity

A `Soonvar<T>` (`PanZk/Bushel/Soonvar.lean`, `panzk-zkvm::soonvar`) unifies CapTP promises (`ZkPromise`) and pending workflow holes (`PendingHole`) into one single-assignment cryptographic dataflow variable. Conceptually, it combines three mechanisms:
1. *Yoneda / Coend pipelining (`call_on_soon`):* A caller may pass an unresolved `Soonvar` either as an operation argument (`PipelineMode.arg`) *or* as the unresolved callee capability target (`PipelineMode.calleeTarget`), propagating transitive `MembraneId` stacks and causal dependency edges without blocking on round trips.
2. *Kuper `LVar` `@confluent` lattice narrowing [Kup14]:* Unresolved `Soonvar`s carry an `IntervalBound ∈ {unbounded, range lo hi (lo <= hi), empty}` whose join `⊔` computes interval intersection (`mkRange (max l1 l2) (min h1 h2)`). Lean proves associativity, commutativity, and idempotence (`IntervalBound.join_{assoc,comm,idem}`). Once narrowing raises `lo >= thr`, early downstream threshold guards fire *before* full resolution (`join_preserves_lowerGuard`, `triggersLowerGuard_sound`). Empty intersection immediately collapses the `Soonvar` to `.broken .unsatisfiable`.
3. *Girard / `DagPcd` ZK cut elimination [Gir87]:* Resolution binds the concrete value across a salted 48-byte `DRGLINK/BUS/v1` port commitment (`SoonPortHeader`), allowing downstream proofs to discharge the hole without exposing private witnesses.

#wire([48-byte `SoonPortHeader`], src: [`Soonvar.lean`, `SCHEMA_SOONVAR_PORT_V1 = "SOONVR01"`])[
  `SoonPortHeader` hashes `(domSoonHeader = "SOONHDR1", soonId: u64, mode: u64, openEra: u64, expiryEra: u64, fullMembraneRoot: 32 B, stapledValueDigest: 32 B, latticeBoundDigest: 32 B, constraintBookVk: 50 B)` via `spongeFoldWords` into a `256`-bit payload, then commits via `drglinkBusCommit48` (`384`b / `48 B` `Digest48`) with a non-zero `256`-bit salt. Using the full 256-bit `fullMembraneRoot` eliminates 64-bit membrane-stack truncation; `soonPortHeader_binding_or_collision` reduces header forgery to an explicit finite `CollisionAmong H`.
]

A `SoonEntry` carries any combination of *seven constraint modes* (`SoonConstraint`): (i) `semVmPredicate` (`SemVmBook` predicate $P(x)$), (ii) `provenancePin` (book `vk` + holder principal), (iii) `lightconeWindow` (causal ancestor `Digest48` + `[openEra, expiryEra]` `ClockWheel` bounds), (iv) `stapledPool5Bounty` (`Pool5CellValuePort` grief-bond/bounty), (v) `veiledRabePolicy` (`DRGRABE1` policy digest), (vi) `crossSoonRace` (1-of-$K$ race atomically breaking losing peers with `.raceLost winnerId`), and (vii) `confluentLattice` (`IntervalBound` + optional early guard). `SoonTable.allocate` refuses duplicate `SoonId`s (`tooth_duplicate_soon_id_overwrite_refused`); `SoonTable.resolve` enforces exact `(soonId, header)` correlation (`tooth_wrong_header_cannot_resolve_soonvar`), live membranes (`tooth_revoked_membrane_blocks_soonvar_resolution`), window bounds, and permanent insertion into `settledIds` (`resolve_prevents_second_resolve`). When `ClockWheel` advances past `expiryEra`, `evictExpiredAndCascade` marks expired `Soonvar`s `.broken (.expired nowEra)` and transitively cascades `.upstreamBroken causeId` across all dependent pipelined chains (`tooth_expiry_cascades_across_pipelined_chain`) while leaving `settledIds` intact (`evictExpiredAndCascade_preserves_settledIds`).

*Standing multi-fire reactivity.* Because one-shot promises die upon settlement, recurring workflows subscribe a `ReactiveTrigger` to an append-only hash-chained `EventStream`. Each trigger maintains `cursorSeq` and a `64 B` `SlidingReactionBitmap512` (`0.938 ns` per check in Rust), firing repeatedly for every unseen event `seq > cursorSeq` passing `filterVk` while staying `active = true` and unconditionally refusing replays (`fireOnEvent_stays_active_and_blocks_replay`, `sliding_bitmap_at_most_once_sound`).

== `NecessityState`, `@confluent` Modalities, and Stateless Anchors

*When a chain is not needed.* `PanZk.Layerless.NecessityLaws` formalizes a three-tier placement classification grounded in CALM [HA20] and invariant confluence:
- *Tier 0 (Order-free):* Operations in a bushel's `ConfluentClass` must carry a Lean `IConfluentStep` proof (zero asset deltas, commutativity, idempotence). Any two replicas receiving the same set of calls in any order with any multiplicity converge identically (`IConfluent.converge`, `tier0_order_free`) with zero anchor touches (`anchorTouches_confluent`). Monotonic facts (`.zolean` theorems, `pqtlsn` web attestations, verified AI outputs, `Soonvar` narrowing) live purely in Tier 0.
- *Tier 1 (Bonded cohort):* Turns confined to a disjoint participant footprint commute globally (`disjoint_turns_commute`). Off-spine peer sessions execute arbitrarily many steps under `OrderingDomain.localPeer` with zero anchor touches (`session_zero_spine_touches`) and fold into one settlement receipt (`session_settles_in_one_touch`). Unanimous cohort signatures prevent forks as long as one member is honest (`one_honest_member_excludes_forks`, `fork_convicts_every_member`), whereas any partial quorum admits an unattributable fork (`partial_quorum_forks_without_culprit`). Contested exits progress unilaterally from the last unanimous checkpoint (`contestedPeerExit_unilateral_progress`).
- *Tier 2 (Irreducible common knowledge):* Three obligations provably require a shared ordering domain: (1) stranger double-spend exclusivity (`nf_exclusivity_not_iconfluent`, `live_local_rule_double_spends`), (2) causal timeouts (`no_local_deadline_decider`), and (3) open anonymous order-matching rendezvous (`rendezvous_strictly_better`).

*Pruned spine state (`NecessityState`).* The shared Layerless Spine (`SpineTransition.lean`, compatible with grassroots blocklace causal ordering [KLST26]) retains strictly the minimal Tier-2 root tuple:
$ (&"tctRoot", "nftRoot", "nftNextFree", "eraRing", "feeExcess", \
   &"height", "cumWork", "weightRegistryRoot", "mortalRing"). $
Output commitments live in an append-only Merkle Mountain Range (`tctRoot`, up to $2^(48)$ notes); validators keep only peaks while owners roll witnesses forward. Output nullifiers are derived reorg-invariantly as $rho_j = H("RHO" || "nf"_("in",0) || j)$ and $"nf" = H("NF" || "nk" || rho_j)$ (`nf_reorg_invariant`, `nf_distinct_or_collision`), eliminating position-dependent reorg fragility. Envelopes carry bucket-fixed silhouettes (`small` = 2 legs, `large` = 8 legs) with era-pinned burned fees whose signed `feeExcess` telescopes path-independently (`price_path_independent`, `miner_self_stuff_strictly_negative`); because `expiryEra` rides in the clear for mortal routing (`tooth_distinct_expiry_distinguishes_silhouette`), coarse quantization (`DEFAULT_MORTAL_BUCKET_STRIDE = 16`) preserves anonymity-set thickness and caps live mortal buckets to at most `5`.

*Stateless nullifier accumulators and hierarchical clock wheels.* Eternal bearer notes route to `StatelessGapAccumulator` (`SortedGapTree`, partitioning $(0, "MAX")$ into disjoint gap leaves `(lo, hi)` where `lo < nf < hi` certifies non-membership). Validators store only a `48 B` root plus a `192 KiB` ring buffer of the last `4,096` gap-split deltas: any stale client witness against `root_(t-j)` fast-forwards soundly whenever `nf` is absent from the `j` deltas (`stateless_delta_ring_fastforward_sound`, `stateless_stale_witness_sound_or_collision`), whereas naive multi-epoch archive splitting permits spent eternal notes to double-spend after rotation (`tooth_naive_epoch_archive_double_wakeup`). Mortal authorities (`NullifierClass::Mortal(exp)`) route to a 4-level $times$ 64-slot George Varghese `HierarchicalClockWheel` [Var87] (`span = 64^4 = 16,777,216` ticks). Level and slot selection uses XOR-MSB routing guarded against $2^(24)$ epoch wraparound (`tooth_naive_xor_wheel_cross_epoch_overflow`); higher levels cascade only when $64^L divides t$, strictly lowering item level ($<= 3$ cascades total, $O(1)$ amortized), and expired Level-0 buckets evict to `0 B` in $O(1)$ (`clock_wheel_level_routing_exact_and_o1_eviction_safe`). All nullifier classes share one global cross-namespace exclusion check on each portal. Complementarily, `UniformBlindVC` credentials pair `32 B` positive era-heartbeat leases with 1-era Wheel-0 emergency revocations (`positive_lease_non_amplification_and_wheel_eviction_sound`); omitting the positive lease bound allows an evicted revocation to resurrect (`tooth_unbounded_lease_resurrects_evicted_revocation`).

== `Anchorcalls` and `Powercalls` (`IDreggPortal`)

The boundary between a `Lair` and any external host chain (Layerless Spine, Solana `SBPFv3`, or Ethereum Cancun EVM) is a symmetric two-direction membrane (`anchor_powercall.rs`, `DreggPortal.lean`, `spine_vault.rs`):

- *Downcalls (`Anchorcall`, `Lair -> Anchor`):* Every settlement frame commits four orthogonal verbs against a pinned `vkKernel`:
  1. `READ_ROOTS`: `(stateRoot, era, eternalGapRoot, mortalWheelRoot)`;
  2. `BURN_NULLIFIERS`: eternal or mortal nullifiers checked against one global portal-wide namespace;
  3. `EMIT_COMMITS`: newly created commitments plus `32 B` `daPayloadRoot`;
  4. `HOST_IO`: signed host token balance deltas, optional atomic flash-loan sandwich (`lockKey`, borrowed/repay bounds), and `32 B` public PTLC signal digest.
  On stateful portals, consecutive anchor updates enforce a chained `RotateStmt` binding `prevStateRoot = SLOAD(pSlotStateRoot)` alongside `nextStateRoot` into the statement digest verified by `proofVerifier.verifyReceipt` (`PikkuFoldVerifier` or `Zku1SemVmVerifier`), atomically executing `SLOAD(prev) -> SSTORE(next)` so no unchained root overwrite can bypass prior state.
- *Upcalls (`Powercall`, `Host -> Lair` via `IDreggPortal`):* External host contracts invoke DreggOS in two modes:
  1. *Synchronous (`powercallConsumePort`, Solana opcode `104`):* Atomically verifies and retires a single-use `.zolean`, `pqtlsn`, `UniformBlindVC`, or `IssuerHook` proof bound to `(portalScope, classOrBookId, expectedPublicCtxHash, portDigest48)`, returning the `48 B` (`bytes32`, `bytes16`) `DRGLINK/BUS/v1` digest in the same transaction.
  2. *Asynchronous (`powercallSendAsync`, Solana opcode `105`):* Escrows attached native value (`ETH`/`SOL`), allocates a monotonic `SoonId`, mints a `48 B` outbound `DRGLINK/BUS/v1` request port (`SCHEMA_POWERCALL_REQ_V1 = "PWRCALL1"`), and increments the `expiryEra & 63` `ClockWheel` slot. Fulfillment (`fulfillPowercall`, opcode `106`) enforces Zoe offer safety [Mil06] (`delivered >= minReturnFloor`) before releasing escrowed input value to the fulfilling Lair relayer; past `expiryEra`, permissionless `refundExpiredPowercall` (opcode `107`) preempts fulfillment and refunds the caller in full.

= The Semantic zkVM (`sem_vm`), Algebraic Substrates, and Cospan Port Linking

== `SemVmBook` / `.sembook`, `SemBookWP`, and Hiding `ZKU1`

Traditional zkVMs emulate a flat fetch-decode-execute CPU loop over random-access memory, paying Twist/Spice RAM [ST25] penalties on every instruction fetch and register access. `sem_vm` (`panzk-zkvm::sem_vm`, `SemVmRegionsEmit.lean`) eliminates fetch/decode/register tax by making the *verified program book* (`SemVmProgram` / `SVB6` `.sembook`) the circuit itself:

- *Static multi-region books (`R_0 .. R_(K-1)`):* Each region is a Lean-compiled straight-line 64-bit word `WordSystem` with typed effects (`SemEffect`: subcalls, immutable arena reads/allocations, 1-block `TurboShake12`/`Keccak256` sponges, $64 times 64 -> 128$-bit `IntMul`, and `BinExt` ops). Rust contains zero circuit compiler; it loads Lean-emitted `.sembook` bytes and checks their `48 B` `SemVmBookDigest`.
- *Zero-cost untaken regions and ragged batching:* A region invoked $n_k = 0$ times allocates zero witness bits and zero prover/verifier work. All active regions ($n_k > 0$, padded to $2^("lane_vars")$ with mask `en = 0` on inactive lanes) are proved together by one `RaggedSimdWordAndCo` in $O(sum_k 2^(w_k))$ work (zero padding to a global max width $2^W$), followed by rank-1 inner sumcheck collapse so the verifier checks each active static region once in $O(|R_k| + log n_k)$ independent of recursion depth.
- *Pointer links and total fuel:* Every call port reads the 8-word record `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)` of its callee through a committed one-hot pointer (`PointerLinkCo`, Hotwire lookup link [DTW26]). Every region charges `cost >= 1` and every subcall enforces strictly decreasing fuel (`books_fuel_strict`), making infinite loops unsatisfiable; `fuel_in < cost` branches cleanly to `SemOutcome::OutOfFuel` and the entry boundary reverts `settled_root = (outcome == Ok) ? post_root : pre_root`.
- *Existential immutable arena and lazy Merkle DAGs:* Cons cells `(fst, snd)` and 256-bit hash records `(cell p, cell p^1)` live in one immutable arena segment queried via `PointerLinkCo`; only the $O("visited")$ hash compressions executed in the trace enter `KeccakSponge1BlockCo`. Explicitly (`StateRegime::ExistentialHeap`), `sem_vm`'s entry circuit certifies $exists "heap"$ consistent with all reads and wires `pre_root` solely into the revert mux; books that require input-state authentication explicitly hash their arena root inside the book.

*Whole-book relational verification (`SemBookWP`).* Rather than verifying individual gates informally, `PanZk.Zkvm.SemBookWP` assigns each region a relational contract `Spec_r(mem, arg0, arg1, carry, ret) : Prop` and proves whole-book soundness (`prove_sembook_sound`, `prove_sembook_entry_circuit_sound`) automatically via two backward WP engines: `SemBWP` (`sem_bvcgen`) over `SemDsl` and `OpsBWPEnv` (`sop_bvcgen`) over raw `List SOp` using an $O(N log N)$ structural binary-trie `ValEnv` (avoiding `BitVec` let-unfolding blowup on SWAR circuits). Two static invariants close critical circuit classes:
1. `CertifiedTable`: `BuildTableTree` freezes read-only pointer tables only after certifying `[0, 2^"depth")` *and* checking `cnt <= 2^depth` (`certifiedTable_of_tree_freeze`; omitting the bound lets a forged heap entry pass at `idx = 1`: `tooth_c01_uncertified_depth_overflow`).
2. `checkBookAnchors`: statically enforces unique region IDs, single-port chains, and *unconditionally active* row-0 anchoring (`callRow0`) across all peek/shift chained regions while forbidding unanchored `PointerLink` jumps into chained tables.

*Hiding `ZKU1` (`UniformPlan`) openings.* Transparent `sem_vm` proofs open via `BinPcs` (Lin–Chung–Han additive-subspace RS + ring-switching affine BaseFold [BCS16, BCIKS20, CWYZ26, DP24]) or compressed `SlabAkitaProof`. Private execution uses hiding `ZKU1` (`ZkPcsMode::Uniform`, `UniformPlan`, `J = 16` packing, `pad_null = 2^"pad_bits" - "queries" >= 5`, generalizing zero-knowledge BaseFold [Dia25] and WHIR [ACFY25, DKT26]) paired with characteristic-2 masked sumchecks (`Char2Mask`, where Libra's standard prime-field mask vanishes identically: `falsifier_libra_mask_vanishes_char2`). `UniformZkWholeProofHvzk.lean` proves whole-proof statistical honest-verifier zero knowledge over `(openedStage0Pads, claimCouplingExt5, sumcheckRoundPolys, foldChallengeFibers)` via an involutive affine bijection `uniform_whole_proof_two_witness_bijection` yielding exact `0` `pRHL` total-variation distance and zero retry/timing leakage (`uniform_whole_proof_zero_retry_leakage`).

#tooth([insufficient `ZKU1` pad nullspace leaks witness coupling], src: [`Dsig/Crypto/UniformZkWholeProofHvzk.lean`])[
  `tooth_pad_null_lt_five_leaks_claim_coupling` and `tooth_pad_null_lt_five_prhl_maximal_dist` prove over any field that whenever `2^pad_bits - queries < 5` on a 1-data-row layout, rank-nullity produces a nonzero pad-invariant functional $L$ that fails to cover all 5 `GF(2^64)` limbs of `BinExt = GF(2^320)`, distinguishing valid witnesses $w_0 != w_1$ with maximal TV distance. Hence `shipped_uniform_plans_pad_null_ge_five` pins `pad_null >= 5` across every deployed `ZKU1` profile (and on Vulkan RX 6750 XT GPU, `ZKU1` proves in `358 ms`).
]

*Capability-confined RV64IM (`rv64ImGptBook`).* Legacy or C/Rust binaries execute inside `sem_vm` through the 9-region `rv64im_gpt_mmap.sembook` (`Rv64ImGptMmap.lean`), which translates every memory access through an explicit KeyKOS `GptCNode` guarded page table (`gptTranslate_capability_no_ambient_authority` — zero ambient RAM) and reflects zero-copy `MmapVerifiedProofData` (`48 B` `mmapObjDigest48`) into `.zolean` predicates (`rv64PredExprHashDirect_eq_exprHash`) and native accelerators via `MmapSemanticPortal`.

== Causal-Cone `DagPcd`, Megacircuits, and Depth-2 Fixed-Point Recursion

Linear IVC chains ($h -> h + 1$) cannot natively merge independent parallel histories or diamond-shaped CapTP dependency graphs. `sem_vm` provides three recursive composition engines (`dag_pcd.rs`, `fixed_point_recursion.rs`):

1. *In-circuit claim folding (`recursive_claim_fold.sembook`):* Replays the `0x30` `TurboSHAKE12` word-duplex Fiat–Shamir transcript inside `sem_vm`, verifies $K$ deferred child proofs' `GF(2^320)` sumchecks, and folds their `CarriedMatrixClaim`s via random linear combination down to one parent `SemVmZkProof` plus one deferred `PendingMatrixClaims::decide` per distinct public matrix.
2. *Horizontal `MegacircuitSharder` (`megacircuit_shard.sembook`):* Splits long continuations sharing read-only `env_root` (`0` extra committed table bits) across $S$ parallel $2^k$-row shards linked associatively by 40-byte `BinExt` UFD grand products $product_s Delta_s (alpha, gamma) = 1$ (zero inter-shard Merkle re-hashing).
3. *Acyclic causal-cone `DagPcd` and closed fixed-point recursion:* `dag_pcd_node.sembook` verifies $m >= 0$ parent proofs (sources, chains, and reconvergent diamonds) over salted `48 B` `DRGLINK/BUS/v1` commitments (`DAG_PCD_BUS_SCHEMA = "DAGPCD\0\0"`). Under the `[CDHZ25]` QROM union bound across a causal cone of $M <= 2^(20) = 1,048,576$ proofs, per-node extraction errors add ($epsilon_"tree" <= M dot epsilon_"node"$). Raising each internal node's budget by `max_log2_cone_nodes = 20` bits to `BinZkProfile::Qrom148` (`285` RBR bits, `ZERO_LOSS_128_1M`) guarantees $epsilon_"tree" <= 2^(-128)$ with zero security degradation (`14.67 ms` diamond verification). `fixed_point_semvm_verifier.sembook` closes the recursion loop by verifying `UniformPlan` shape (`J = 16`, `pad_null >= 5`, `Qrom148` budget), child statements, and `vpBook` `DRGLINK/BUS/v1` port links inside a constant-arity fixed-point statement (`DOM_FP_VK = "SEMFPVK1"`, `DOM_FP_SETTLED = "SEMFPST1"`).

== The 48-Byte `DRGLINK/BUS/v1` Cospan Cut (`OpenPiop` & `BlindedPortZk`)

Composing heterogeneous proof systems—such as linking a `.zolean` theorem, a `DRGPOOL5` spend, a `MicroVoleith` Proof-of-Innocence, a `pqtlsn` web attestation, and a `Phi71LnpLiteZk` lattice proof—without running one verifier inside another requires a hiding algebraic boundary. In `Dsig.Category.OpenPiop`, each open proof module denotes a relation on boundary wire valuations; gluing shared wires forms a cospan whose semantics is a pullback, checked algebraically via Kirchhoff fractional-sum cancellation (`openPiop_kirchhoff_sound`, degree bound $|"poles"| - 1$).

To hide boundary witnesses between mutually distrusting provers, `Dsig.Category.BlindedPortZk` and `PanZk.Bushel.Spec` replace raw boundary values with a salted 48-byte (`384`-bit `Digest48`, injectively packed into `50 B` `Digest50` via `digest48ToDigest50_inj`) `DRGLINK/BUS/v1` commitment:

#wire([salted `DRGLINK/BUS/v1` cospan port], src: [`PanZk/Bushel/Spec.lean`, `drglinkBusCommit48`])[
  Given `domDrgLinkA = 0x2F4B4E494C475244` (`"DRGLINK/"`), `domDrgLinkB = 0x000031762F535542` (`"BUS/v1\0\0"`), 64-bit `schema`, 256-bit `payload`, and 256-bit CSPRNG `salt` ($!= 0$):
  $ "sh" &= H("domA", "domB", "schema", "salt"_(0..3), 6), \
    "lo" &= H("sh"_(0..3), "payload"_(0..3)), \
    "hi" &= H("domA" xor 1, "schema", ("payload" xor "salt")_(0..3), "lo"_0, "lo"_1), \
    C_"48" &= ("lo"_(0..3), "hi"_0, "hi"_1) in {0,1}^(384). $
  Every prover absorbs $(C_"48", "sideRole")$ into its Fiat–Shamir transcript *strictly before* drawing round-0 challenges.
]

#theorem("cospan composition-or-collision and ROM salt hiding", src: [`drglinkBusCommit48_or_collision`, `BlindedPortZk.lean`])[
  Following Rogaway's explicit-reduction discipline [Rog06] (never assuming uninhabited global hash injectivity on $512 -> 256$ bits), two accepting proofs bound to the same public $C_"48"$ deterministically return in `Type` either a valid composed witness $(x_A, y_"port", z_B)$ satisfying $R_A (x_A, y_"port") and R_B (y_"port", z_B)$ or an explicit finite `CollisionAmong H` over the queried sponge blocks (`blindedPort_compose_or_collision`). Against any $Q$-query random-oracle adversary, at most $Q$ of $2^(256)$ salts collide with queried preimages (`blindedPort_rom_salt_hiding`). Omitting the salt leaks the witness (`falsifier_unsalted_port_leaks_witness`), and absorbing $C_"48"$ *after* round-0 challenges lets a malicious prover adaptively splice incompatible ports onto a false composed relation (`falsifier_postChallenge_anchor_allows_splicing`).
]

#figure(placement: top, scope: "parent", kind: image, supplement: [Figure], {
  set text(size: 7.4pt)
  set par(justify: false, leading: 0.35em)
  grid(
    columns: (1.2fr, 0.25fr, 1.0fr, 0.25fr, 1.2fr),
    align: horizon,
    panel(fill: rgb("#f5f8fb"), stroke-col: rgb("#1f4e78"))[
      *Left Open Proof $Pi_A$*\
      • `R_lrat_rup` / `R_farkas_lia`\
      • `Pool5JoinSplit` (`12,992` w)\
      • `pqtlsn` Garbled-RAM TLS\
      • `Four-Russians` zkML (`Ext5`)\
      _Absorbs $(C_"48", "Export")$ pre-round-0_
    ],
    align(center)[#text(size: 11pt)[$arrow.r$]],
    panel(fill: rgb("#fbf8ee"), stroke-col: rgb("#8a6d1d"))[
      #align(center)[
        *Cospan Cut $C_"48"$*\
        `DRGLINK/BUS/v1`\
        `48 B` (`384`b QROM128)\
        `schema: u64` + `salt: 256b`\
        _Hidden boundary wire $y_"port"$_\
        _Zero cross-field recursion_
      ]
    ],
    align(center)[#text(size: 11pt)[$arrow.l$]],
    panel(fill: rgb("#f8f9f5"), stroke-col: rgb("#425c2c"))[
      *Right Open Proof $Pi_B$*\
      • `.zolean` (`ModusPonens`)\
      • `MicroVoleith` PoI (`Qrom128`)\
      • `ShieldedCoReceipt` / `Cell`\
      • `Phi71LnpLiteZk` (`DRGWIBE1`/`DRGBLE1`)\
      _Absorbs $(C_"48", "Import")$ pre-round-0_
    ],
  )
}, caption: [Cospan port welding over `DRGLINK/BUS/v1`. Heterogeneous proof systems in different algebraic characteristics compose strictly along shared blinded `48 B` port commitments absorbed before round-0 Fiat–Shamir challenges.]) <fig-cospan>

== Comparative Algebra of the Four Field Substrates

No single finite field or ring minimizes cost across symmetric hashing, hash-based signature aggregation, post-quantum lattice encryption, and quantized neural inference. DreggOS assigns each workload strictly to the algebraic structure whose arithmetic matches its native operations (@tbl-fields).

#figure(placement: top, scope: "parent", tbl(
  (1.15fr, 1.45fr, 0.72fr, 1.35fr, 1.55fr),
  [*Substrate*], [*Field / Ring Definition*], [*Size / 2-adicity*], [*Deployed Subsystems*], [*Exact Algebraic Niche*], table.hline(),
  [Binary tower (`dsig-binfield`)],
  [$FF_(2^64) = FF_2[X] slash (X^64 + X^4 + X^3 + X + 1)$;\ $E = FF_(2^64)[Y] slash (Y^5 + Y^2 + 1)$],
  [$|E| = 2^(320)$\ (char 2)],
  [`sem_vm`, `ZKU1`, `.zolean`, `MicroVoleith`, `DRGPOOL5`, `ObliviousNaming`, `StreamingVole`],
  [Free `XOR`, single-cycle `PCLMULQDQ`/`PMULL`, 64-wide SWAR bit-slicing gives $approx 51 times$ cheaper Keccak/cSHAKE256 [SP800-185] & ChaCha20; $2^(320)$ clears `Qrom148` (`285`b RBR) with zero grinding.],
  [Pure-quintic Goldilocks (`qsag`)],
  [$p_"GL" = 2^(64) - 2^(32) + 1$;\ $E_"GL" = FF_(p_"GL")[X] slash (X^5 - 3)$],
  [$|E_"GL"| > 2^(319.998)$\ ($2^(32)$ NTT)],
  [`QSAGHQM2`, `zk-Hem v2` (`QSAGZKH2`/`ZKS2`), `QSAGIVC2`],
  [Prime degree 5: zero proper intermediate subfields; diagonal Frobenius $sigma(X) = zeta_5 X$ in 4 base muls enables $5 times 5$ Vandermonde OOD blinding; clears `[CDHZ25]` `Qrom128` (`264.5`b RBR) with zero grinding.],
  [NTT `Fp61`, `Ring71`, & Mersenne `M61`],
  [$p_(61) = 2^(61) - 2^(54) + 1 = 127 dot 2^(54) + 1$;\ $"Ext"_5 = FF_(p_(61))[X] slash (X^5 - X - 5)$;\ $"Ring"_(71) = ZZ_(p_(61))[X] slash Phi_(71)(X) tilde.equiv FF_(p_(61)^(70))$;\ ($M_(61) = 2^(61) - 1$ for DORAM/CRT)],
  [$|"Ext"_5| approx 2^(304.94)$\ ($2^(54)$ NTT)],
  [`Akita` PCS, `DRGWIBE1`, `DRGBLE1`, `pq_ptlc`, `RLWE-IPFE`, `coAkita71`, `Ternary Bonsai`, `Four-Russians`, `LogUp-GKR`; `MaliciousTreeRam` ($M_(61)$)],
  [Shift-only mul-free reduction (`reduce122`); irreducible $Phi_(71)$ makes $"Ring"_(71)$ a *field* (every nonzero $Delta_g$ is a unit), giving norm-1 Ring-SIS, blinded threshold extraction, constant-norm PTLCs, and Cuckoo roommate isolation; `Ext5` gives 0-mul trit/Hadamard zkML sumchecks.],
  [Small-prime & matrix-FHE companions],
  [`BabyBear` ($p_"BB" = 15 dot 2^(27) + 1$, $"Ext"_4$/$"Ext"_(10)$);\ $C_(127)^((7))$ ($cal(O)_W[X] slash (X^(512)+1)$, $N = 9216$);\ $"GR"(2^(128), 5)$; `Pikku` $ZZ_(q_(49))[X] slash (X^(256)+1)$],
  [$|E_(10)| approx 2^(309.07)$;\ $q_(49)$ 4-lane SWAR],
  [Companion `zkml-research` (`MXFP4` `EinSumcheck`, `D1b` LogUp-GKR, `ZK1`); `C127` 0-council LoRA; `GR128` Dark FBA; EVM `PikkuFoldVerifier`],
  [31-bit `BabyBear` packs dense quantized ML activations (`1.94x` fewer felts on `MXFP4`) with `Ext10` clearing `128.8b` QROM; $C_(127)^((7))$ gives 18-slot exact `ct × ct` Matrix-FHE; `GR(2^128, 5)` lifts Shamir mod $2^(128)$; $q_(49)$ fits 4-lane 256-bit EVM SWAR.],
), caption: [The four algebraic field and ring substrates across DreggOS and its companion zkML research line. Note the distinction between the NTT-friendly prime $p_(61) = 2^(61) - 2^(54) + 1$ (2-adicity 54, used across `dsig-v2`, `Ring71`, and `Four-Russians`) and the Mersenne prime $M_(61) = 2^(61) - 1$ (used for `MaliciousTreeRam` DORAM and 4-prime CRT Horner).]) <tbl-fields>

= Proof-Carrying Metatheory: `.zolean`, Custom Inductives, and Reflective Tactics

A proof-carrying upgrade floor (`MetaBushel.upgradeVk`) or a permissionless `MeasureRatchet` requires verifying an arbitrary Lean 4 theorem without shipping the Lean runtime inside a verifier or revealing proprietary proof terms. `.zolean` (`PanZk/ZkLean/SemVmBook.lean`, `panzk-zkvm::zolean`) compiles Lean 4's Calculus of Inductive Constructions (CIC) kernel directly into a single-source `SVB6` `.sembook` executed on `sem_vm` under hiding `ZKU1` openings.

== Holographic `EnvRoot`, 24-Region `zklean_semvm.sembook`, and `zkhol_semvm.sembook`

Early prototypes passed the ambient environment linearly through public I/O (`O(|env| · 2^|lparams|)` words). `.zolean` replaces that prefix with a single 48-byte `TurboShake12` commitment `EnvRoot` (`domEnvRoot = "ZLENVRT1"`, `domEnvLeaf = "ZLENVLF1"`) over a Merkle-consed declaration and `exprHash` DAG (`domExprNode = "ZLEXPND1"`, `domLvlNode = "ZLLVLND1"`). Un-cited ambient declarations incur zero circuit cost; uninspected subterms travel as `O(1)` lazy `OpaqueSubterm` handles that short-circuit `Refl` and `OpKeep`.

Three kernel invariants hold by construction:
1. *Standard axiom whitelist (`StdAxiomKind`):* An explicit three-constructor enumeration admits strictly `propext`, `Classical.choice`, and `Quot.sound` with their closed canonical kernel types (`stdAxiomSpec_closed`). Every whitelisted axiom has `piArity >= 2`, whereas `sorryAx : ∀ α : Sort u, α` has `piArity = 1`, proving unconditionally that `sorryAx` can never enter `EnvRoot` (`tooth_sorryAx_refused`).
2. *Strict rank well-foundedness:* Every certified `Level`, `Expr`, `Fact`, `HolNode`, `HolMemo`, and `HolStep` lives in a rule-checked `SemRegion` enforcing `child_rank < my_rank` and `premise_rank < my_rank`. Cyclic derivations (`A :- B, B :- A`) are provably unsatisfiable (`tooth_cyclic_derivation_unsat`, `tooth_self_loop_unsat`).
3. *Closed constructor normal-form code reflection:* `isCtorNF` authenticates reflected runtime `CodeTerm`s as closed applications of `ConstKind.ctor` entries in `EnvRoot`, rejecting unreduced $beta$/$delta$-redexes (`tooth_unnormalized_code_reflect_rejected`, `tooth_defn_const_code_reflect_rejected`) with zero `native_decide` trust extension.

*Narrow ragged books and the HOL bridge.* `zklean_semvm.sembook` factors the CIC typechecker into 17 narrow specialized regions `R_0..R_16` (for example, `R_eq_struct` uses `27` words per fact versus `284` words in earlier flat slabs—a `10.5×` width reduction) plus 7 custom-inductive regions `R_17..R_23`. A companion 12-region universal rule-hiding book `zkhol_semvm.sembook` replaces `7.97 MB` unrolled HOL proofs and exports certified propositions across `DRGLINK/BUS/v1` (`ZOLEAN_PROP_BUS_SCHEMA = "PROPV1"`) into `zkLean` via `ModusPonens` (`modusPonens_busLink48_sound_on`). Offline, `zolean_export.rs` parses standard `lean4export` text files (`#NS`, `#NI`, `#U*`, `#E*`, `#RR`, `#AX`, `#DEF`, `#THM`, `#IND`, `#CTOR`, `#REC`) through a search-free `nanoda`-style DAG-memoized derivation compiler (`ZoleanDerivationCompiler`) producing topologically ranked witnesses.

== Zero-Rehash SWAR Universe-Polymorphic Custom Inductives (`R_17..R_23`)

Checking user-declared universe-polymorphic inductives inside a zkVM traditionally explodes circuit width because `Level.leq u v` must hold across all $2^k$ zero-assignments of `imax` expressions. `PanZk.ZkLean.InductiveKernelCheck` eliminates looping and branching via a two-word 128-bit SWAR normal-form algebra (`Swar128 = BitVec 64 × BitVec 64`) packing `20 × 6`-bit lanes covering all $2^3 = 8$ `imax` zero-sets for up to 3 universe parameters:

#definition("128-bit SWAR polymorphic universe comparison", src: [`InductiveKernelCheck.lean`, `level_leq_iff_swar128Leq`])[
  Let `evenMask60 = 0x003F_03F0_3F03_F03F` mask lanes `{0, 2, 4, 6, 8}` and `borrowGuard60 = evenOne60 <<< 6 = 0x0040_0400_4004_0040` place one guard bit directly above each even 6-bit lane. Five-lane unsigned `≤` executes in one subtraction without inter-lane borrow:
  $ "swarEvenLeq"(a_E, b_E) := \
    (((b_E | "guard") - a_E) \& "guard") == "guard". $
  Applying `swarEvenLeq` to even and odd halves of both 60-bit words decides full polymorphic `Level.leq u v` (`swar128Leq`) in straight-line bitwise ops (`0` loops, `0` branches). Exact zero is `(a.1 | a.2) == 0` (2 ops, `level_isZero_iff_swar128IsZero`), and `isNeverZero` is `(a.1 & 0x3F) != 0` (1 op).
]

The seven extension regions (`R_17: ind_swar_lvl`, `R_18: ind_expr_pos`, `R_19: ind_check_ctor`, `R_20: ind_check_minor_rhs`, `R_21: ind_check_rec_inst`, `R_22: ind_merkle_fold`, `R_23: custom_ind_root`) require zero multipliers and zero hash sponges in `R_17..R_20`, reusing already-authenticated `exprCertArr` / `lvlCertArr` DAG pointers:
- *Namespace isolation:* User-submitted custom inductive blocks reserve constant IDs `>= customIndConstIdBase = 2^48`, preventing shadowing of base `EnvRoot` axioms or types in $O(1)$ while letting later custom blocks reference earlier verified custom blocks `< indId` (`R_18`).
- *Strict positivity (`R_18`, `R_19`):* Linear-pass `checkCustomInductive` verifies every recursive occurrence of $I$ appears strictly to the right of arrows ($Pi y s, I "params" "idx"$), rejecting negative positions (`(Bad -> False) -> Bad`), alias wrappers (`Hide Bad`), and `OpaqueSubterm` smuggling (`inductiveCheck_strict_positivity_sound`, `tooth_nonpositive_inductive_bad_rejected`).
- *Universe bounds and `Prop` large-elimination guard (`R_17`, `R_19`, `R_21`):* Every constructor field satisfies `swar128Leq u_j u_res` when `¬ swar128IsZero u_res` (`tooth_universe_bump_smuggling_rejected`). Matching Lean 4's `smallOnlyOf`, `Prop` inductives permit large elimination iff they have 0 constructors or 1 constructor whose every field lies in `Prop` or occurs as a result index (`inductiveCheck_prop_large_elim_guard_sound`, `tooth_prop_two_ctor_large_elim_rejected`, `tooth_r21_smallOnly_nonzero_motive_traps`).
- *Recursor and $iota$-reduction synthesis (`R_20`, `R_21`):* Synthesizes canonical recursor types `(params, motive, minors, indices, major)` and proves the emitted `RecRule` $iota$-reduction equations in `PanZk.ZkLean.DefEq` (`recursorSynth_iota_sound`).

== `ProofCompiler`, First-Futamura Specialization, and Four Reflective Tactics

`proof_compiler.rs` (`PanZk.ZkLean.ProofCompiler`) shrinks `.zolean` proofs along two orthogonal halves:
- *Half B (`ProofCompiler`, fixed universal `book_digest`):* Four semantics-preserving passes over `ZoleanWitness` keep `zklean_semvm.sembook`'s `book_digest`, `env_root`, and `goal_expr_hash` unchanged: (1) bottom-up structural hash-consing of levels and expressions; (2) `CertCut` computational reflection collapsing `Nat.add`/`Nat.mul` chains to 1-row `R_14` steps and replacing closed sub-proofs via `CiteEnv` or `BusImportHyp`; (3) elimination of reflexive `TyConv`/`Symm`/`Trans`/`CongApp` scaffolding; and (4) `Prop`-irrelevant minimum-cost sub-DAG quotienting (`quotientPropDag`) followed by backward reachability pruning.
- *Half A (`OneTimeFutamuraBridge`):* Specializes frequent public policies (e.g., `futamura_upgrade_policy.sembook`: `44` `WordAnd` rows, `0` `IntMul` rows) into a compact `SemBook`, linked once to a hiding `.zolean` meta-implication `FastCheckOk -> Goal` via `DRGLINK/BUS/v1`.

*Pre-verified reflective tactic engines (`reflective_tactics.sembook`).* Rather than replaying SAT, linear arithmetic, or Gröbner derivations as massive CIC proof terms, the 15-region `reflective_tactics.sembook` (`ReflectiveTacticBooks.lean`, `reflective_tactics.rs`) checks four compact certificate families natively in `sem_vm` and exports the proven proposition across `R_11: bus_export` into `.zolean` (`reflective_zolean_bus_bridge_sound_on`):
1. `R_lrat_rup` (`R_1..R_4`): 0-hash, 0-mutable-RAM generation-stamped LRAT RUP refutation checker (`lratRupBook_sound`, `lratRupBook_u64_roundtrip_forall_sound`).
2. `R_farkas_lia` (`R_5..R_6`): Integer Linear Arithmetic Farkas refutation checker (`farkasLiaBook_sound`, `SignedCoeff` 31-bit signed magnitudes).
3. `R_pac_grobner` (`R_7..R_9, R_13..R_14`): Characteristic-safe $ZZ[x_0..x_3]$ polynomial ideal membership in exact sparse-merge mode (`subMode = 0`, `pacMergeBook_sound`) and 4-prime 61-bit CRT Horner mode (`subMode = 1`, `pacCrt4Book_sound`) over `CRT4_PRIMES_61` ($2^(61)-1$, $2^(61)-31$, $2^(61)-45$, $2^(61)-229$).
4. `R_cc_node` (`R_10`): 0-hash ranked Union-Find congruence closure (`ccBook_sound`, `ccBook_defEq_sound`).

== Kernel Soundness Teeth and Measured `Standard128` Benchmarks

Each subtle soundness trap discovered during hostile auditing of `zklean_semvm.sembook` is permanently pinned by a mechanized `#tooth` refuter over `evalSrc`:

#tooth([sealed `.zolean` kernel soundness boundaries], src: [`ZkLeanStructuralSound.lean`, `zolean_tests.rs`])[
  1. *`R_10` `HashEquiv` relocated-cell bypass:* `R_10` (`sub = 10`) unconditionally opens `eL` via `CallOk ⟨12, lhs, ...⟩` and compares `readHash4 mem (eL + 2) = readHash4 mem (eR + 2)` (`tooth_hashEquiv_mismatched_hash_rejected_by_R10`), sealing a bypass where an un-opened `eL` could match relocated hash cells.
  2. *`R_14` `Nat.mul` 64-bit overflow mask:* Checking only `prodHi & 1 == 0` allowed even nonzero high words such as $2^(63) times 4$ (`prodLo = 0, prodHi = 2`) to pass as `0`. `R_14` enforces full `prodHi == 0`, pinned by `tooth_r14_nat_mul_even_prodHi_traps`, `tooth_r14_nat_mul_odd_prodHi_traps` ($2^(63) times 2$), and `tooth_r14_nat_mul_u64max_traps`.
  3. *`R_6` `bvar`/`fvar` wraparound (`N-1`):* Bounding `index + 1` in 64-bit arithmetic let `bvar (2^64 - 1)` wrap to range `0` and masquerade as closed; `R_6` now traps directly on `bvar >= 65535` and `fvar = 0xFFFF_FFFF`.
]

@tbl-zolean summarizes the reproducible `Standard128` (`ZkPcsMode::Uniform`, zero synthetic `EnvRoot` axioms) proving and verification costs.

#figure(tbl((1.65fr, 0.72fr, 0.72fr, 0.95fr),
  [*Workload (`Standard128`)*], [*Prove*], [*Verify*], [*Engine / Regions*], table.hline(),
  [`one_add_one` (`.export` CIC)], [1.72 s], [21.5 ms], [`zklean_semvm` (`R_0..16`)],
  [`∀ x : UInt64, u64_roundtrip x` (standalone)], [0.83 s], [—], [`R_lrat_rup` (`reflective`)],
  [`∀ x : UInt64, u64_roundtrip x` (linked `.zolean`)], [1.59 s], [25.1 ms], [`R_lrat_rup` $->$ `.zolean` bus],
  [Custom inductive (`#IND/#CTOR/#REC`)], [615 ms], [23.8 ms], [`zklean_semvm` (`R_17..23`)],
), caption: [Reproducible `Standard128` hiding `.zolean` proving and verification times (`zklean_reproducible_bench`, `0` synthetic axioms).]) <tbl-zolean>

= The `DRG*` Cryptographic and Financial Protocol Suite

Every financial, naming, messaging, and custody protocol in DreggOS is authored with fixed-width domain-separated wire envelopes and composes across `DRGLINK/BUS/v1`. @tbl-drg inventories the deployed `DRG*` wire formats and their cryptographic linkage.

#figure(placement: top, scope: "parent", tbl(
  (1.05fr, 0.92fr, 1.05fr, 0.95fr, 1.65fr),
  [*Protocol / Magic*], [*Wire Width*], [*Substrate*], [*Security*], [*Role & `DRGLINK/BUS/v1` Linkage*], table.hline(),
  [`DRGPOOL5` (`DRGPN5\x01`, `DRGNF5\x01`)],
  [`135 B` note,\ `111 B` nf,\ `10,096 B` pool],
  [`TurboSHAKE256`\ (`Keccak-p12`)],
  [`Qrom128` (`BinPcs` / `ZKU1`)],
  [Multi-asset variable-amount depth-12 4-ary pool ($4^(12)$ notes); welds to `Cell` `DeltaVec` via `Pool5CellValuePort` (`P5CELL\x00\x01`).],
  [`Pool5JoinSplit` + `MicroVoleith` PoI],
  [`12,992` w JS,\ `9,297` w PoI],
  [`GF(2^320)` `QuickSilver` + Half-Tree],
  [`Qrom128` ($tau=32, d=8$, `265`b RBR)],
  [Gasless 2-in/2-out transfer spliced via `POOL5_POI_BUS_SCHEMA_V1` (`134 B`) to `CleanInclusion` $and$ `BadGapExclusion` (`610.1 ms` WASM).],
  [`CoReceipt` (`DRGFLSH1`, `PQMMRA02`)],
  [`135 B` note,\ `0 B` perm. rent],
  [`TurboSHAKE256` + `GR(2^128,5)`],
  [`Qrom128` + `CBD(2)` RLWE],
  [Rolling partial-fill zero-capital flash swaps (`ix 99/100`), Dark CoW FBA (`@farkas_cert`), `< 1,000 CU` MMR `.zolean`/`pqtlsn` link.],
  [`DTIK0001` / `DRGPAYW/v1`],
  [`108 B` frame,\ `98 B` domain],
  [`Keccak-p12` / `sol_keccak256`],
  [`256`-bit preimage],
  [2-party streaming PayWord hash chains (`~137 CU/tick`); 1-note-1-nullifier dual-note settlement (`ix 102`, `26` pub words).],
  [`ObliviousNaming` (`DRGNREC1`)],
  [`50 B` key,\ `2,048 B` ct,\ `1,976` w SLBC],
  [`TurboSHAKE256` + `BsgsSubring`],
  [`Qrom128` + `0`-loss `pRHL`],
  [1-step zero-reveal registration (`37.5 ms` prove / `6.0 ms` verify), 4 namespaces, `7.6–13.2 ms` 2-phase gap-verified `EpochPIR`.],
  [`DRGDISC2`],
  [`2,126 B` fixed (`512 B` bucket)],
  [FIPS 203 `ML-KEM-1024`],
  [NIST Cat-5 (`>= 256`b)],
  [Registered online stealth note discovery; `2 B` ephemeral blinded FMD hint avoids `99.9985%` decapsulations (`0` cleartext `dir_id`).],
  [`DRGRABE1`],
  [`2,158–3,940 B` (`<= 4,096 B`)],
  [Shared-`U` `ML-KEM-1024`],
  [NIST Cat-5 ($beta > 850$)],
  [0-PKG, 0-round offline multi-role / `PrefixRadixUmem` subtree broadcast for `S = 1..12` self-custodied roles (`162 B`/slot).],
  [`DRGWIBE1`],
  [`22,984 B` mpk,\ `18,212 B` ct,\ `64 B` L1 / slash],
  [`Ring71` ($k=43$) + `Phi71LnpLiteZk`],
  [`132.5`b ADPS16 Q-Core-SVP],
  [Unbounded $Q = infinity$ `(t, N)` blind Witness-KEM + `ML-KEM-1024` share blinding + zero-NIZK `64 B` `seed_i` fault slash; graduates to `DRGDISC2`.],
  [`DRGBLE1`],
  [`96 B` L1 anchor,\ `6,062 B` `PikkuFold`],
  [3-Choice Cuckoo Ternary `Ring71`],
  [`>= 129.8`b Q-Core-SVP + MSIS],
  [Grief-free air-gapped RBE (`3^(12)` slots, `3.12 ms` decrypt) over `TensorZoda` DA + prime-field unit roommate isolation.],
  [`pq_ptlc` + `RLWE-IPFE`],
  [$B_y = 2^(17)$ const (`H = ∞`)],
  [`Ring71` + `Phi71LnpLiteZk`],
  [$beta = 548..770$, `0`-loss `pRHL`],
  [Unbounded-hop constant-norm PTLCs, affine 18-bit hop-link proof, `K`-network conservation-cycle netting, 0-round `RLWE-IPFE`.],
  [`DRGHOR03` (`AffineSurbEnvelope`)],
  [`180 B` 1-MAC,\ `276 B` 2-MAC],
  [`ML-KEM-768` + `Decaf448`],
  [Hybrid PQ + active-tag immune],
  [1-RTT 3-hop HORNET onion data plane (`132 B` compact fwd hdr; `21.6x` SURB shrink vs `3,892 B`); blind relayer ingress.],
  [`UniformBlindVC` + `pqtlsn`],
  [`7,943` w VC,\ `355 B` stmt],
  [`ZKU1` + `X25519MLKEM768`],
  [`Qrom128` + `ML-DSA-87`/`Jorts`],
  [Zero-hop-leak `CapFold` + `32 B` positive era leases; 1-RTT PQ TLS 1.3 deferred-release `SATS_0` web/fiat oracle (`DRGLINK/BUS/v1`).],
), caption: [Master `DRG*` wire format, algebraic substrate, post-quantum security, and `DRGLINK/BUS/v1` linkage table.]) <tbl-drg>

== `DRGPOOL5`, Zero-Wait Proof-of-Innocence, `CoReceipt` Flash Swaps, Dark CoW, and `DTIK0001` Tabs

*Single-block `135 B` shielded notes and `Cell` conservation bridge.* Every `DRGPOOL5` note (`pool5.rs`, `Pool5CellBridge.lean`) fits inside *one* `Keccak-p[1600, 12]` (`TurboSHAKE256`, domain `0x1F`) rate block (`135 B` exact, `Pool5Note.preimageBytes_eq_135`):
$ "cm" &= "TS256"_("0x1F") paren.l "DRGPN5\x01" || "asset"_32 || "amt"_8 \
       &quad || "owner"_32 || "appTag"_32 || "salt"_24 paren.r_[0..32], \
  "nf" &= "TS256"_("0x1F") paren.l "DRGNF5\x01" || "sk"_32 || "cm"_32 \
       &quad || "idx"_8 || "poolScope"_32 paren.r_[0..32], $
where `poolScope = keccak256("DRGPOOL5/SCOPE/v1" || program_id || cluster_genesis || pool_id)` prevents cross-deployment nullifier replay (`111 B <= 135 B`). Notes accumulate in a depth-12 4-ary `TurboSHAKE256` Merkle tree (`4^12 = 16,777,216` notes, `10,096 B` zero-copy account state, `208` recent roots + `64` checkpoint roots). Value flows losslessly between `DRGPOOL5` notes and stateful `Bushel`/`Cell` `DeltaVec` ports across `Pool5CellValuePort` (`schemaPool5CellPortV1 = "P5CELL\x00\x01"`): an injective `AssetBridge` forbids cross-asset aliasing (`tooth_pool5_cell_cross_asset_laundering_rejected`), and `pool5_cell_port_delta_conservation` proves exact per-asset conservation $sum "notes"_"in" + "cellDelta" = sum "notes"_"out"$ and multi-turn zero-inflation (`pool5_cell_port_seq_zero_inflation`), paired with `#tooth` refuters rejecting `+1` change inflation, non-zero `appTag` notes, and unmapped shadow mints.

*Gasless `Pool5JoinSplit` and zero-wait `Qrom128` Proof-of-Innocence.* `pool5JoinSplitCircuit` (`12,992` words at `depth = 12`, `42` public I/O words, `pool5_joinsplit.rs`) proves 2-in / 2-out conservation with in-circuit distinctness `nf_0 != nf_1`, zero-value random-nullifier dummy inputs, in-circuit `relayer_fee`, and a `94 B` `relayer_recipient_binding` (`"DRGJS5/BIND/v1"`). To satisfy compliance without waiting for withdrawal delays or revealing deposit indices, each non-dummy input exports a `134 B` salted `DRGLINK/BUS/v1` commitment (`POOL5_POI_BUS_SCHEMA_V1 = 0x504F493500000001`) linking `(note_cm, deposit_leaf_idx, pool_scope, is_dummy)` to `pool5AssociationProofCircuit` (`9,297` words at `depth = 12`), which proves *both* `CleanInclusion` (membership in a 4-ary clean association-set tree, `"DRGPOI/CLN/v1"`) *and* `BadGapExclusion` (sorted-gap non-membership in a bad-deposit gap tree, `"DRGPOI/GAP/v1"`). Executing PoI on `MicroVoleithProver` (`micro_voleith.rs`, Half-Tree `TurboSHAKE128` GGM + `GF(2^320)` `QuickSilver` with `2^(-319)` per-gate soundness, `MicroVoleithAndFoldSound.lean`) at `Qrom128` ($tau = 32$, depth $8$, $n_Delta = 256$, $w_"grind" = 10 => 265$ RBR bits, $q_"QROM" >= 128.6$b) runs in `1.88 ms` native (`1.17 ms` `Fast128`) and `610.1 ms` warm for two `Qrom128` PoI proofs inside browser WASM with `+simd128` (`2.16×` speedup).

*Zero-capital atomic flash `CoReceipt`s and `GR(2^128, 5)` Dark CoW FBA.* A user places a shielded limit/Dutch-auction order by minting a `135 B` `DRGPOOL5` note whose `app_tag` (`"DRGCOREC/v1"`) commits to `(sell_mint, buy_mint, total_sell, start_min_buy, end_min_buy, auction_slots, expiry_slot, min_lot, receive_precommit, owner_root, predicate_vk_digest, linked_context_digest, nonce)`. A solver fills any lot `0 < sold <= rem_sell` with zero upfront inventory in one Solana or EVM transaction:
1. `FLASH_BEGIN_CORECEIPT_FILL` (opcode `99`): verifies the fill ZKP receipt (and optional `< 1,000 CU` `PQMMRA02` inclusion proof of a linked `.zolean` theorem or `pqtlsn` fiat/oracle fact sharing `C_bus`), burns the note's nullifier, creates an ephemeral `FlashFillLock` (`DRGFLSH1`), checks that a matching settle instruction follows later in the same transaction, and flash-disburses `sold` of `sell_mint` from the vault.
2. Intermediate DEX / AMM / cross-fill CPI instructions convert `sell_mint` to `buy_mint`.
3. `FLASH_SETTLE_CORECEIPT_FILL` (opcode `100`): asserts `buy_delivered >= min_buy_required`, pulls `buy_delivered` into the buy vault, mints `BuyProceedsNote(buy_delivered, receive_precommit)` passing 100% of price improvement to the maker, mints `RemainderCoReceiptNote(rem_sell - sold)` if partial, and closes `DRGFLSH1` (`0 B` permanent rent).

#figure(kind: image, supplement: [Figure], {
  set text(size: 7.2pt)
  set par(justify: false, leading: 0.34em)
  stack(dir: ttb, spacing: 3.5pt,
    panel(fill: rgb("#f5f8fb"), stroke-col: rgb("#1f4e78"))[
      *1. `FLASH_BEGIN_CORECEIPT_FILL` (`ix 99`)*\
      Verify `PQVERF02` fill ZKP + optional `PQMMRA02` (`< 1,000 CU`) `.zolean`/`pqtlsn` `C_bus` $->$ burn `nf`, open `DRGFLSH1`, flash-disburse `sold` of `sell_mint`.
    ],
    align(center)[$arrow.b$ #text(size: 6.9pt)[_Intermediate DEX / AMM / Dark CoW CPI swap (`sell_mint` $->$ `buy_mint`)_] $arrow.b$],
    panel(fill: rgb("#f8f9f5"), stroke-col: rgb("#425c2c"))[
      *2. `FLASH_SETTLE_CORECEIPT_FILL` (`ix 100`)*\
      Enforce `buy_delivered >= min_buy_required` $->$ pull `buy_mint`, mint `BuyProceedsNote` (100% surplus to maker) + `RemainderCoReceiptNote`, close `DRGFLSH1` (`0 B` rent).
    ],
  )
}, caption: [Zero-capital atomic rolling partial-fill `CoReceipt` flash sandwich in one Solana or EVM transaction.]) <fig-flash>

Before hitting public AMMs, `InterchainCoWNetter` (`dreggfi_router.rs`) matches opposing shielded orders inside a secret-shared uniform-price Frequent Batch Auction (`GaloisRingRlweFba.lean`). Because even differences have no multiplicative inverse modulo $2^(128)$ (`even_diff_no_inverse_mod_pow2`), threshold RLWE clearing lifts Shamir interpolation to the Galois ring $"GR"(2^(128), 5) = ZZ_(2^(128))[Y] slash (Y^5 + Y^2 + 1)$ via 7-step Hensel lifting (`gr128_all_31_points_pairwise_diffs_invertible`, `shamir_gr128_reconstruct_exact`). Boolean-gated monotone demand curves prevent spoofing (`monotone_step_curve_no_spoof`), complementary slackness guarantees users receive the entire book surplus (`per_order_complementary_slackness_prevents_surplus_theft`), and sqrt-free integer Fenchel duality (`@farkas_cert`, `farkas_cert_global_gap_sound`) certifies global optimality over multi-pool + limit-order networks without floating-point square roots.

*Streaming PayWord micropayments (`DTIK0001` / `DRGPAYW/v1`).* Two-party metered streams (AI inference tokens, onion relay ticks, Xanadu transclusion at `245 ns/tick`) run off-chain via hash chains: `chan_domain` (`98 B`, `"DRGPWDOM/1"`) binds `(max_ticks, unit_price, expiry_slot, payee_owner_root, payer_refund_owner_root)`, `pay_root = H_(ts12)^("max_ticks")("pay_seed")` (`72 B` step `"DRGPW12\x01"`), and `app_tag` embeds the channel inside a single `DRGPOOL5` note (`pool5_payword.rs`). On Solana `DRGTAB01` (`tab_escrow.rs`), incremental claims verify `104 B` `sol_keccak256` steps at `~137 CU/tick`; inside `DRGPOOL5` (`SETTLE_OR_REFUND_POOL5_PAYWORD`, opcode `102`), one 26-public-word ZKP proves $H^k ("tick"_k) = "pay_root"$ and outputs both `PayeeProceedsNote(k · unit_price)` and `PayerRefundNote(deposit - paid)`. Requiring `auth_sk` to open `payee_owner_root` for `settle_mode = 0` (`k > 0`) stops the payer—who knows all preimages—from front-running a smaller $k$, while `settle_mode = 1` (`k = 0`) unlocks full payer refund strictly at `current_slot >= expiry_slot`.

== 1-Step Zero-Reveal `ObliviousNaming` and `BsgsSubringEngine` `EpochPIR`

Classical on-chain naming registries (such as ENS) require a two-round `Commit -> Reveal` protocol solely because validators demand cleartext names to check ASCII syntax and length, leaking plaintext names and registration timing permanently. `Dreggference.ObliviousNaming` (`ObliviousNaming.lean`, `oblivious_naming.rs`) eliminates the `Reveal` step altogether:

1. *Single-source 1-step registration circuit (`oblivious_name_v1.slbc`):* Emitted directly from Lean (`1,976` words, `33` public I/O words, `1,993` AND rows, `0` mul/shout rows), proving in one `37.5 ms` proof (`6.0 ms` verify): (i) secret 64-byte zero-padded name has length $3 <= L <= 63$, every active byte $i < L$ lies in `[a-z0-9-]` (verified via SWAR bit-slices), `byte[0] != '-'`, `byte[L-1] != '-'`, and all padding bytes $i >= L$ are `0x00`; (ii) 50-byte `Digest50` directory key `name_key = TS256("DRGNAME/KEY/v1" || le8(L) || name64)` (`86 B <= 135 B`); (iii) FaceID-PRF `owner_auth_root`; (iv) single-use `fee_nullifier` (`"DRGNAME/FEENF/v1"`, `128 B`); and (v) tamper-proof `action_digest` (`"DRGNAME/ACT/v1"`, `126 B`) binding `record_ct_digest`, `new_owner_auth_root`, `lease_era`, and `action_kind ∈ {Register, Update}`.
2. *Constant-width AEAD and four unified namespaces:* Records are padded to `2,048 B` (`RECORD_PLAINTEXT_BYTES`, comfortably holding `1,568 B` `ML-KEM-1024` `ek`, metadata, and either `180 B` 1-MAC or `276 B` 2-MAC `AffineSurbEnvelope` with zero length side-channel) and encrypted under $K_"enc" = "TS256"("DRGNAME/AEAD/v1" || "le8"(L) || "name64")$. Four domain-separated namespaces coexist cleanly on one `ObliviousDirectory`: `ScopedSecret`, `ScopedPublic` (`ML-KEM-1024` reader-scoped), `WebAttested` (1-RTT `X25519MLKEM768` `pqtlsn` ownership of `github:handle`, ATProto PDS, or DNS TXT records), and `GlobalHandle`.
3. *Coordinator-free insertion, forced inclusion, and Sprague–Miller petnames:* `SortedGapTree` enforces `name_key` uniqueness (`zero_reveal_name_syntax_and_gap_uniqueness_sound`) with zero privileged coordinator; an L1 `forced_box` (`MAX_FORCED_BOX_LEN = 4,096`) blocks epoch advancement past `enqueuedSlot + forceWindow` while allowing permissionless draining. Locally, `PetnameBook` pins human petnames bidirectionally to `(owner_auth_root, name_key)` and refuses Unicode homograph/confusable skeletons and unexpected owner swaps.
4. *Zero-leak 2-phase `EpochPIR` (`BsgsSubringEngine`):* The 400-bit key space partitions into $2^b$ contiguous prefix buckets. Phase 1 fetches the target bucket from an untrusted mirror via `BsgsSubringEngine` EpochPIR (`7.6–13.2 ms`, checking a 3-probe `BsgsSubringSketch` *before* touching any secret key) and verifies the `SortedGapTree` Merkle opening against `DirectoryRoot`—yielding either existence (`lo = name_key` at `slot_idx`) or cryptographic non-existence (`lo < name_key < hi`). Phase 2 *always* issues a second `EpochPIR` slot query (`slot_idx` on hit, dummy slot `0` on miss) so hit/miss traffic is indistinguishable (`pir_lookup_gap_verifies_existence_and_nonexistence`, `pir_query_zero_leak_pRHL`, `directory_zone_non_enumerable_pRHL`).

== The Four-Regime Escrow-Free Post-Quantum Encryption Hierarchy

No single encryption primitive serves online registered recipients, multi-role capability broadcasts, pre-onboarding identity claims, and air-gapped offline payments simultaneously. DreggOS organizes key distribution into four strictly ordered, escrow-free regimes—every one calibrated to $>= 129.8"–"132.5$ bits ADPS16 [ADPS16] quantum Core-SVP (`0.265 · β >= 128`, verified live by `lwe_estimator.rs`) with zero trusted PKG holding persistent decryption power (@tbl-enc):

#figure(placement: top, scope: "parent", tbl(
  (0.85fr, 1.15fr, 1.05fr, 0.9fr, 1.6fr),
  [*Regime*], [*Target Audience*], [*Trust / Setup*], [*Wire / L1 Cost*], [*Key Mechanism & Soundness Property*], table.hline(),
  [`DRGDISC2`],
  [Registered online user (`EpochPIR`)],
  [Zero PKG, zero committee],
  [`2,126 B` fixed (`512 B` bucket)],
  [FIPS 203 `ML-KEM-1024` + `2 B` ephemeral blinded FMD hint (`99.9985%` skip rate); `0` cleartext `dir_id`.],
  [`DRGRABE1`],
  [$S in [1, 12]$ registered roles / `Umem` subtree],
  [Zero PKG, zero committee, 0-round],
  [`2,158–3,940 B` (`<= 4,096 B`)],
  [Shared-`U` (`1,408 B`) `ML-KEM-1024` header + `162 B`/role slot (`2 B` hint + `160 B` $v_"ct"$); SIV key-committing.],
  [`DRGWIBE1`],
  [Unregistered handle (`github:`, DNS) or `SemVmBook` policy],
  [Dealer-free `(t, N)` `SEC` committee; $Q = infinity$],
  [`18,212 B` ct,\ `64 B` L1 / slash],
  [1-column `Ring71` ($k = 43, beta = 500$, `132.5`b) + `Phi71LnpLiteZk` $Pi_"wf"$ + `ML-KEM-1024` share blind + `64 B` `seed_i` fault slash; graduates to `DRGDISC2`.],
  [`DRGBLE1`],
  [Registered user, air-gapped sender (`0` PIR)],
  [Transparent 3-choice Cuckoo curator, zero PKG],
  [`96 B` L1 anchor,\ `6,062 B` `PikkuFold`],
  [Ternary depth-12 `Ring71` Module-BLE (`3^(12)` slots, `3.12 ms` decrypt) on `TensorZoda` DA + hiding $Pi_"wf"$ + prime-field unit roommate isolation.],
), caption: [The four-regime escrow-free post-quantum encryption hierarchy across DreggOS.]) <tbl-enc>

1. *`DRGDISC2` (Registered Stealth Discovery):* Senders resolve a recipient's `ML-KEM-1024` `ek_1024` via `EpochPIR` and seal notes into uniform `512 B`-bucketed envelopes (`2,126 B` wire for standard `151 B` notes, `247 B` PayWord memos, and `431–463 B` `CoReceipt` memos, eliminating memo-kind fingerprinting). A 16-bit ephemeral blinded FMD hint tag (`"DRGPOOL5/DISCOVER-HINT/v2"`) lets clients skip `99.9985%` of envelopes without running `ML-KEM-1024` decapsulation and without leaking any static `dir_id`.
2. *`DRGRABE1` (Zero-PKG `< 4 KB` Multi-Role Policy KEM):* To broadcast a capability or `PrefixRadixUmem` subtree key to $S in [1, 12]$ self-custodied roles offline in zero rounds without any PKG, `prf_custody.rs` shares one deterministic `ML-KEM-1024` matrix $A$ and one `1,408 B` ciphertext vector $U$ across all $S$ role keys, appending only `162 B` (`2 B` FMD hint + `160 B` $v_"ct"$) per role plus a `32 B` key-committing SIV tag. Lean proves exact wire widths `2,158 / 2,644 / 3,292 / 3,940 B` for $S = 1, 4, 8, 12$ (`rabe1_wire_bytes_exact_and_le_4096`) and `tooth_rabe1_slot_13_exceeds_4096`.
3. *`DRGWIBE1` (Unbounded $Q = infinity$ `(t, N)` Threshold Blind Witness-KEM):* To pay an unregistered identity (e.g., `github:handle`, ATProto PDS, or DNS domain verified later via `pqtlsn`) or lock funds behind an arbitrary-depth `SemVmBook` / `.zolean` predicate with $O(1)$ lattice noise, a dealer-free `(t, N)` committee runs linear `SEC` everywhere-short sharing [AES+26] (`sec_dealer_free_dkg_homomorphism`, `sec_everywhere_short_share_bound`) over `Ring71` (`k = 43, eta = 4, beta = 500`, `132.5b` ADPS16 Q-Core-SVP) with a *single* master public key column (`22,984 B` `mpk`, `18,212 B` ciphertext via `Compress(48, 10)`). Naive $m_s$-column noise-free linear extraction suffers full master-secret recovery after $m_s$ linearly independent Sybil queries (`tooth_noisefree_projection_sybil_matrix_recovery`); `DRGWIBE1` instead performs fresh-syndrome smudged per-ciphertext decryption with 4-bit nibble encoding (`> 60×` deterministic margin at `(2, 3)` and `> 40×` at `(3, 5)`, `shipped_wibe1_ring71_noise_lt_p61_div_32`), closes the chosen-`U` oracle via a `Phi71LnpLiteZk` [BBL+26] ciphertext well-formedness proof $Pi_"wf"$, blinds each seat's `2,170 B` partial share under a one-time recipient `ML-KEM-1024` key `eph_root`, and achieves zero-NIZK `64 B` court slashing (`honest_seat_never_slashed`, `bad_share_deterministically_convicted`, `fault_seed_isolation`). Upon first claim, the claimant automatically graduates into `ObliviousDirectory` (`DRGDISC2`) so subsequent payments require zero committee involvement.
4. *`DRGBLE1` (Grief-Free Air-Gapped 3-Choice Cuckoo Ternary Module-BLE):* When a sender is completely air-gapped (holding only `(crs_seed, root_y)` with zero PIR queries and zero committee), users register plain normal-form Module-LWE keys $p k_"id" = B s_"id" + e_"pk" mod p_(61)$ into a transparent 3-choice Cuckoo ternary tree [FKdP23] (`MAX_TREE_DEPTH = 12`, $3^(12) = 531,441$ slots, `> 90%` load factor, transactional kick rollback, `384`-bit identity tag). Lean proves ternary arity $k = 3$ uniquely minimizes path column blocks globally (`bleTreeCols 3 256 = 486 < 512 = bleTreeCols 2 256`, `ble_arity_cost_minimized_at_ternary`; naive 256-ary Verkle trees blow up `16.85×` to `8,192` blocks: `tooth_arity256_blows_up_16x`). Internal levels use an approximate drop-36 gadget ($G_"int" = 2^(36) I_kappa$), while leaves bind both identity tag and public key:
   $ y_"leaf" = A_"tag" G_"tag"^(-1)("tag") + A_"pk" G_"leaf"^(-1)("pk") mod p_(61). $
   Because $"Ring"_(71) tilde.equiv FF_(p_(61)^(70))$ is a prime-extension *field*, every distinct Cuckoo roommate's tag difference $Delta_g != 0$ is an invertible unit, giving exact `0`-loss `pRHL` roommate isolation (`ble_leaf_corrupted_roommate_hop`).

#figure(kind: image, supplement: [Figure], {
  set text(size: 7.2pt)
  set par(justify: false, leading: 0.34em)
  stack(dir: ttb, spacing: 3.5pt,
    panel(fill: rgb("#fbf6f6"), stroke-col: rgb("#8a2424"))[
      *Pre-Onboarding / Policy (`DRGWIBE1`)*: `18,212 B` ct + `Phi71LnpLiteZk` $Pi_"wf"$ $->$ `(t, N)` `ML-KEM-1024`-blinded shares (`64 B` fault slash)
    ],
    align(center)[$arrow.b$ #text(size: 6.9pt)[_1st claim registers `ML-KEM-1024` key in `ObliviousDirectory` (0-reveal)_] $arrow.b$],
    grid(columns: (1fr, 1fr), gutter: 4pt,
      panel(fill: rgb("#f5f8fb"), stroke-col: rgb("#1f4e78"))[
        *Online (`EpochPIR` $->$ `DRGDISC2` / `DRGRABE1`)*\
        `2,126 B` stealth / `<= 3,940 B` 1–12 roles (`0` PKG)
      ],
      panel(fill: rgb("#f8f9f5"), stroke-col: rgb("#425c2c"))[
        *Air-Gapped (`DRGBLE1`)*\
        3-Choice Cuckoo + `TensorZoda` DA $->$ `96 B` L1 anchor
      ],
    ),
  )
}, caption: [Escrow-free encryption graduation: unregistered `DRGWIBE1` claimants automatically graduate into committee-free `DRGDISC2`, `DRGRABE1`, and air-gapped `DRGBLE1`.]) <fig-enc>

#tooth("omitting leaf tag lets a Cuckoo roommate decrypt", src: [`Dsig/Crypto/CuckooModuleBleRbe.lean`])[
  `tooth_missing_leaf_tag_lets_cuckoo_roommate_decrypt` proves that without $A_"tag" G_"tag"^(-1)("tag")$, a corrupted Cuckoo roommate occupying one of the recipient's three candidate slots distinguishes and decrypts with advantage `1`. `cuckoo_ble_ind_cpa_security_bound` composes all top-down Module-LWE and smudging hops across all 3 candidate paths and depth $L$, while `cuckoo_tree_binding_extracts_short_msis` computably extracts a short normal-form Module-SIS solution from any colliding opening.
]

To prevent griefing (publishing an undecryptable `1.75 MiB` ciphertext off-chain), `DaIntermediatedBleEscrow` collapses on-chain state to a `96 B` `OnChainBleAnchor = (cm_note_48B, da_root_48B)` over `TensorZoda` [EMA25] erasure-coded DA (`da_proof_intermediated_ble_grief_free_sound`) backed by a hiding `Phi71LnpLiteZk` proof (`6,062 B` `PikkuFoldKeccak` proof [LS18], `139.97 ms` prove / `9.31 ms` verify; recipient decrypts in `3.12 ms`).

== Unbounded-Hop `Ring71` PQ-PTLCs, `180 B` Blind SURBs, and Multi-Chain Settlement

*Constant-norm unbounded-hop PQ-PTLCs (`PqPtlcUnboundedHops.lean`, `pq_ptlc.rs`).* Lattice adaptor signatures avoid the 2024–2026 Evasive-LWE pitfalls by operating strictly on plain normal-form Module-SIS/MLWE over `Ring71`, but chaining $H$ hops naively breaks along three sharp counterexamples mechanized as `#tooth`s:
- *Additive hop noise (`y_k = y_(k+1) + r_k`):* Witness norm grows linearly in $H$, breaching every finite bound $B_"max"$ at $H = floor(B_"max" slash B) + 1$ (`tooth_additive_ptlc_norm_blowup`).
- *Two-valued sign flip ($y_k in {-2^(17), +2^(17)}^m$):* Multiplying $Y + 2^(17) A bold(1)$ by $(2^(18))^(-1) mod p_(61)$ collapses the instance directly into `{0, 1}` binary-LWE (`tooth_binary_sign_flip_scalar_inversion_collapse`).
- *Fixed-magnitude sign flip:* Preserving magnitudes leaks $|y_k [i]| = |y_(k+1) [i]|$ with probability `1` vs. $1 slash B$ post-settlement (`tooth_sign_only_flip_leaks_magnitude_correlation`).

DreggOS solves all three simultaneously: each hop $k <= H$ embeds a 256-bit sign key $s_k = s_(k+1) xor delta_k$ with *fresh* per-hop magnitudes $m_k(rho_k) in [1, 2^(17)]^(256)$ and fresh tail noise $u_k(rho_k) in [-2^(17), 2^(17)]^(70 m - 256)$ derived from the onion seed $rho_k$. Thus $norm(y_k)_infinity <= 2^(17)$ is strictly constant for *all* $H in NN$ (`ptlc_unbounded_hop_norm_const`, BKZ $beta = 548..770$ at `Standard128`), and publishing $(y_k, y_(k+1))$ post-settlement has exact `0` total-variation distance from two independent transactions (`ptlc_post_settlement_prhl_zero_loss_256`). Because $(delta_k, rho_k)$ are known to intersection Vat $B_k$, $y_k$ is an exact *affine* function of the 256 sign bits $s_(k+1)$, and every coordinate admits an exact affine 18-bit signed decomposition
$ y_(k+1)[i] = (2^(17) + 1) s_i + sum_(j=0)^(16) 2^j e_(i,j) - 2^(17) $
with zero quadratic sign-magnitude gates (`ptlc_signed_bit_decomp_exact`), proved pre-forward via `Phi71LnpLiteZk` (`|C_71^+| > 2^(136.7)` palindromic challenges, `3` trace-dual checks $< 2^(-182)$). Backward adaptation either deterministically extracts $y_k$ with zero aborts or yields an explicit short Module-SIS kernel vector (`ptlc_atomic_extract_or_msis`). Complementarily, `RlweIpfeAndPqAdaptor.lean` mechanizes 0-round `RLWE-IPFE` (`shipped_ipfe_profiles_noise_valid`, `rlwe_ipfe_orthogonal_kernel_prhl_zero_loss`) and tightened-box PQ adaptor signatures (`tooth_untightened_adaptor_box_leaks_witness_sign`), while `detect_and_clear_conservation_cycles` nets arbitrary $K$-network cycles with exact integer rate-product feasibility and zero wrapped IOU minting.

*Interchain conservation and refund preemption.* Across $C$ chains plus the Layerless Spine (`InterchainConservation.lean`), `multichain_value_conserved` proves global supply invariance ($"totalChainReserves" + "spineTreasury" + "totalWithdrawn" = "totalDeposited"$), and `tooth_cannot_both_fill_target_and_refund_origin` proves that target fills (`now <= expiry`, zero origin inspection required) and origin refunds (`now >= expiry + gracePeriod`) are strictly mutually exclusive across every reachable trace.

*Post-quantum onion routing and `180 B` blind SURBs (`dregg-onion` `DRGHOR03`).* Three-hop circuits (`R_1 -> R_2 -> R_3`) establish forward-secret keys in 1 RTT using hybrid `ML-KEM-768 + Decaf448` (`1,144 B`/hop capsule) with epoch-rotated relay keys (`0 B` per-flow relay RAM in stateless mode; `132 B` `CompactForwardPacket` headers in stateful mode). Active-tagging immunity enforces a `16 B` symmetric pre-screen cookie MAC before `ML-KEM-768` work and per-hop POLYVAL tags. For anonymous replies and relayer ingress (`/v1/onion/submit`), `AffineSurbEnvelope` compiles backward return paths to `180 B` (1-MAC, `21.6×` smaller than `3,892 B` raw SURBs) or `276 B` (2-MAC, `>= 128`-bit multi-attempt integrity).

*Multi-chain host verification (Solana `SBPFv3` and Lean-verified `Jaune` EVM).* On Solana `SBPFv3` (`dreggference-program`), opcodes `91` (`OP_SETTLE_SPINE_TIP_VERIFIED`), `96..=103` (`DRGPOOL5`, flash `CoReceipt`s, `PayWord`, `JoinSplit`), and `104..=108` (`Powercall` + `Anchorcall` portal) execute zero-copy against `PQVERF02` receipts. On Ethereum Cancun EVM, all five contracts are authored single-source in Lean 4 structured `EvmDsl` (`0` Solidity, `0` `solc`) and refined directly against `emberian/jaune` [Bae26] via `dreggFiArtifacts_refine_entered` (`VaultRefine.lean`), with `evm_frame` storage/world-purity and `evm_vcgen` EIP-1153 `TSTORE` reentrancy revert proofs: `KeccakReceiptVerifier.bin` (`2,630 B`), `DreggPortal.bin` (`8,220 B`), `PikkuFoldVerifier.bin` (`17,294 B`, executing 4-lane 49-bit SWAR `swarAdd4 = 674` gas to verify a `Standard128` $N = 2^(28)$ proof in `12.77M–15.34M` gas = 1 Ethereum transaction), `DreggFiSpineBridge.bin` (`19,240 B`), and `DreggFiVault.bin` (`22,956 B`).

= Real-Time Physics, Verifiable and Confidential AI, and `CommonsMind`

The same kernel abstractions—binary causal VOLE, `Fp61/Ext5` self-adjoint optics, `Ring71` lattice commitments, $C_(127)^((7))$ Matrix-FHE, and `PrefixRadixUmem` spatial separation—extend directly from payment and naming rails to real-time verifiable physics, zero-multiplication quantized AI inference, confidential training/LoRA, and operatorless public agents.

== Causal Silent-VOLE (`1–4 kHz`), Bitvector KKT Physics, and Law \#1 Flappy DREGGon

Interactive physics and real-time games cannot tolerate batch proving latencies. `StreamingVoleSession` (`Dsig/Crypto/StreamingVoleAndKkt.lean`, `dsig-slab::streaming_vole`) streams per-frame `QuickSilver` checks over `BinExt320` ($2^(-319)$ per gate) using `Rmfe96_320` bit-sliced kernel projections (`0` FFTs, `0` per-frame Merkle trees). Commit-before-challenge `gamma` derivation binds masked wires before verifier challenges, `K`-frame pipelined checkpoints refuse to seal unverified buffered ticks (`pipeline_state_machine_checkpoint_verified_only`), `SlidingReactionBitmap512` enforces strict at-most-once consumption across out-of-order datagrams in `0.938 ns/op` (`sliding_bitmap_at_most_once_sound`), and fresh one-time VOLE masks `(u*, v*)` yield exact `0`-loss `pRHL` witness hiding.

*Bitvector-refined rigid-contact KKT physics.* Multi-body collision dynamics run over fixed-width two's-complement bitvectors (`BitVec 20` Euler/wall bounds, `BitVec 23` momentum conservation, `BitVec 6` contact normals with lossless `BitVec 13` squared norm and `BitVec 19` separating dot product) refined directly to exact `Int` Karush–Kuhn–Tucker contact certificates (`kkt_bitvec_euler_wall_refines_int`, `kkt_bitvec_momentum_refines_int`, `kkt_bitvec_sep_normal_13bit_refines_int`), proving global momentum conservation, complementarity, and non-penetration via integer Cauchy–Schwarz (`kkt_contact_certificate_conserves_momentum_and_nonpenetration`). Measured throughput reaches `3,562.6 Hz` (`280.7 µs/tick`) for 16 rigid bodies (with `#tooth` refuters sealing the `+2^22` translation wraparound cheat and the `(-32, 0)` 10-bit vs. 13-bit normal-squaring wrap).

*Playable `60 Hz` Flappy DREGGon and Law \#1 `.slbc` bounty circuit.* The playable browser WASM demo (`427 KiB` binary, `0` floating-point ops) advances `(x, y, vy)` in exact signed Q16.16 fixed-point arithmetic (`GRAVITY_Q16 = 540`, `WIND_UPDRAFT_Q16 = -680`, `WIND_DOWNDRAFT_Q16 = +460`, terminal velocity clamp `±13,500`, signed 24-bit range checks preventing modular wraparound; note `expected_accel ∈ {-140, +320, +540, +1000}` is never zero, sealing consistent zero-gravity cheats) at `40 µs/frame` causal VOLE. At run completion, a single-source Lean-emitted `SlabDsl` circuit `Dreggference.FlappyRunSlabEmit` (`flappy_run_v1.slbc`, `35` full-width public I/O words, zero truncation) chains three exact 1-block `TurboSHAKE256` commitments (`"FDPK001"`, `"FDRUN1A"`, `"FDRUN1B"`) binding `dungeonRoot`, `inputTapeCommit`, `causalVoleRoot`, `bountyAppTag`, `winnerOwnerRoot`, `finalScore`, `ticks`, `crystalsPortals`, and `bountyAmount` (`bountyEnabled = 1 -> bountyAmount != 0`, `clearedFlag = 1 -> ticks != 0`), proving a `Qrom128` `MicroVoleith` run-bounty receipt in `34.9 ms` that settles directly against a `DRGPOOL5` `ShieldedCoReceipt`.

== Zero-Multiplication Quantized zkML (`Dreggference` / `HFHSS` / Companion `zkml-research`)

Verifying large neural models inside generic arithmetic circuits is bottlenecked by $O(N K)$ multiplications and commitment width. DreggOS combines three zero-multiplication quantized proving engines over `Fp61/Ext5` (plus companion `zkml-research` architectures over `BabyBear`) with exact cross-hardware floating-point consensus:

1. *Self-adjoint $H_(1024)$ `Optic + Shout` for `Ternary Bonsai 2.5 27B` (`ternary_bonsai.rs`, `optic_shout.rs`, `HypergraphOptic.lean`):* Each folded projection (`48` Gated-DeltaNet + `16` full-GQA layers, $K = 5,120$, $N = 17,408$, `g128` group scales) evaluates
   $ z = 1 / 32 (I_(K slash 1024) times.o H_(1024))(s dot.o x), \
     y_i = sum_(g=0)^(K slash 128 - 1) alpha_(i,g) sum_(u=0)^(127) W_"tern" [i, 128 g + u] z[128 g + u], $
   where $H_(1024)$ is 10 stages of Sylvester Walsh–Hadamard butterflies ($H^T = H$, $H^2 = 1024 I$, `hadamard_selfAdjoint`, `hadamard_hadamard` in `HypergraphOptic.lean`, with exact $32^(-1) mod p_(61)$). Pulling output cotangent $q = "eq"(r_"out", dot)$ backward through $alpha_(i,g)$ costs $128 times$ fewer scalar multiplies than $N K$; scattering across twin 64-bit `(pos_words, neg_words)` trit bitmasks uses *zero multiplications* (`trit_muls = 0`, `0` ops on zero trits); applying $H_(1024)$ in-place uses *zero multiplications* and *zero committed butterfly wires* (`committed_butterfly_wires = 0`). Nonlinear activations compose cleanly via `Optic + Shout` (`optic_shout.rs`, `40 B` `Ext5` seam) and discharge `ZkMlBonsaiCaveat` third-party `Bushel` caveats (`zkml_oracle.rs`).
2. *Hoisted-LUT Four-Russians (`3^4 = 81`) Ternary Sumcheck and 1-Uniform VRF Sampling (`four_russians_sumcheck.rs`):* Grouping 4 consecutive rows of $W_"tern"$ into one base-3 byte index in `0..=80` (`2.0 bits/weight`) lets `eval_w_mle_four_russians` build an 81-entry `B61Ext5` lookup table *once* per 4-row strip outside L1-resident 512-column tiles (`7`-strip lazy `u64` SIMD accumulation without overflow since `8 · p61 < 2^64`), while exact dyadic `PTQ1_0` scales $M_(r,g) = s_(r,g) dot 2^(24)$ (`0` rounding error on every finite IEEE-754 `f16`) verify via a degree-3 scale-product sumcheck against `Standard128` `Akita` `ColumnKind::Ternary` PCS openings (`tier1_muls = 0`). Token decoding uses `VrfInverseCdfProof` (`TurboSHAKE256` VRF into `[0, total_mass)` with out-of-vocab zero-mass Merkle boundary proof) so workers cannot cherry-pick tokens.
3. *Exact `0-ULP` Ziv canonical `bf16`, `Dispute58`, and `Dark-PoUW` `DPWT`:* For optimistic bonded inference (`--prove=stapled`, `DRGSTPL1`) and `DPWT` useful-inference checkpoints, `ZivCanonicalMatmul.lean` mechanizes IEEE-754 `bf16` round-to-nearest-even [KBF26] (`round_bf16_rn`, `lemma1_binade_half_widths`) and proves `ziv_cross_hardware_bit_deterministic`: any two hardware accumulators whose certified error lies strictly below midpoint distance produce bit-identical `bf16` outputs (`0` ULP drift across CPU/GPU vendors, closing `ziv_knife_edge_tooth_flips_bf16_lsb`). Fraudulent outputs are slashed via `Dispute58`.
4. *Companion `zkml-research` frontier (explicitly distinguished as research-lane proofs):* In the companion `zkml-research` tree, `7-bucket MXFP4` (`Q ∈ {0, ±1, ±2, ±3, ±4, ±6, ±8, ±12}` + per-32 power-of-two scales) uses native 3-operand cubic `EinSumcheck` (`ikb,jkb,jk -> ij`, `1.94×` fewer committed felts across `gpt-oss-20b`'s `19.11B` MoE weights), un-repeated GQA (`8×` fewer `Ext4` muls), helper-free fraction-tree `D1b` `LogUp-GKR` [Hab22, PH23] (`m + 2^b` cells — `5×` fewer than committed-inverse `D1a`, winning for $m >= 2^(16)$, also implemented over `Ext5` in `dsig-piop::logup`), `BabyBear Ext10` (`|Ext10| approx 2^(309.07)`) `ZK1` 24-layer Qwen verification (`128.825b` QROM, `38.10 ms` verify), and `ChunkBuf(W = 32)` speculative/prefill $T$-batch amortization (`bonsai-model::ChunkBufSpecTrace`, power-of-2 row bucketing mitigating acceptance-count leakage).

== 0-Council Confidential LoRA ($C_(127)^((7))$ Matrix-FHE), `coAkita71`, and `MaliciousTreeRam`

Confidential inference and fine-tuning span both single-server (0-council) and `(t, N)` threshold regimes:

- *0-Council $C_(127)^((7))$ Matrix-FHE LoRA (`c127_ctct_lora.rs`, `celeritas_argand.rs`):* Evaluates encrypted rank-$r$ LoRA adapters $X dot A dot B$ over the Gaussian-period subring $cal(O)_W = C_(127)^((7))$ [GL25, HLS+26] ($deg_W = 18$, $R = cal(O)_W [X] slash (X^(512)+1)$, $N = 9,216$, 54-bit RNS primes $equiv 1 mod (127 dot 2048)$, `162`-bit $Q P$ modulus exceeding 128-bit classical Core-SVP). In the tensor ring $R_2 = R_X times.o R_Z$, encrypted `ct × ct` products compile to `(2n × K) · (K × 2n)` modular GEMMs per `(prime, W-slot)`, relinearized via `GaloisBsgs` baby-step/giant-step orbit untwist [LHJ26] and a 3-pass cyclic Galois trace over $W$. The `Argand` $s$-$t$ min-cut deferred relinearization scheduler [ZLW+26] cuts key-switches by `3.00×` on `BilinearGlu` and `6.86×` on `PowerRetentionP2`; output ciphertexts switch down to a 38-bit prime `Q_OUT = 274,876,735,489` (`C127OutputSwitch.lean`), and two 21-bit plaintext primes (`T_PRIMES`, product $> 2^(41.9)$) guarantee exact integer CRT recovery.
- *Malicious `(t, N)` collaborative proving (`coAkita71`, `CoAkita71.lean`):* Proves confidential inference receipts jointly across `(t, N)` custodians (`ConfidentialStapledReceipt`) with `0` MPC hashes via homomorphic `Ring71` Ajtai commitment aggregation (`homomorphic_blinded_ajtai_commit_sum`). Telescoping 40-bit-smudged shares fit in 4 balanced base-$2^(11)$ limbs (`<= 8.79 × 10^(12)`) and sum over `ZZ` with zero wraparound modulo $p_(61)$ for all $N <= 65,536$ (`no_mod_p61_wrap_of_bounded_shares`). A pre-opening randomized check [GGJ+25] $[lambda] dot [R_"batch"] == 0$ over `Ext5` catches any invalid residual with probability $>= 1 - 2^(-304)$ while leaking `0` bits on abort (`ext5_pre_open_randomized_check_unconditional`, `pre_open_nonzero_lambda_zero_leakage_prhl`). Conversely, running unmasked `FastBool` projections on private witness shares leaks secret bits with probability `1` (`tooth_unmasked_fastbool_projection_distinguishes_prob_one`), and omitting `mlwe_hiding` before gadget decomposition fails because $G^(-1)(t_1 + t_2) != G^(-1)(t_1) + G^(-1)(t_2)$ (`tooth_gadget_inv_nonlinear_sum_mismatch`).
- *Malicious post-quantum sublinear DORAM (`MaliciousTreeRam`, `malicious_tree.rs`):* Replaces semi-honest 4-round/tree AES-GGM ORAM with 100% post-quantum `TurboSHAKE128/256` over Mersenne $M_(61) = 2^(61) - 1$ authenticated `(2, 3)` RSS shares (`Ext2M61` MACs $> 2^(121.99)$, compact `O(1)` polynomial vector tags for $W >= 8$ words). Single-traversal Direct-to-RSS DPF/DCF [JLC+26] outputs `(2, 3)` RSS shares with `0` reshare rounds, cutting recursive traversal from `4` to `3` rounds/tree ($O(Z log^2 N)$ total slots, `0` $O(N)$ scans). `VeriFSS` [XLC+26] 3-moment checks `(R^mass, R^pos, R^sup)` and `FlIopBatchAccumulator` over `Ext3M61` ($> 2^(182)$) enforce pre-open MAC checks (zero selective-failure leakage) and deterministic `IdentifiableAbort { culprit }` localization.

== `CommonsMind`: Operatorless Public Agents

A `CommonsMind` (`PanZk/Bushel/CommonsMindModel.lean`, `commons_mind.rs`) is an operatorless, "anyone-can-progress" public agent with zero human admin key, living inside a `PrefixRadixUmem` tree partitioned spatially as $S_"floor" * S_"ext"$ (`BitPrefix.Disjoint`). Four invariants prevent griefing, grinding, and treasury drain:

1. *Dual first-class cognition substrates (`CognitionSubstrate`):*
   - *`openWeights` (`DreggWorker` `ScanSlash`):* A strict 2-phase commit (`sealInboxFrontier` *before* `revealBeacon`) fixes deterministic `seed = H(constitution, epoch, cortex, sealedInbox, beacon)` and one unique admissible next thought (`openWeights_unique_next_thought`), defeating frontier-grinding and rerolling keepers.
   - *`frontierZkTls` (`panzk-zktls::threshold_notary`):* Keepers acquire a bonded `(t, N)` deferred-decryption notary lease (requiring explicit `NotaryAccessStructure::TeeAndCommittee` in production) for `(agentId, episodeSeq)` pinning a strictly positive request `temperature` (never `0`, preventing free local preview). Notaries withhold `SATS_0` until $t$ seats attest `(episodeSeq, reqDigest, respDigest)`, and abandoning a lease forfeits `leaseBond` (`forfeitAbandonedLease`). If a corporate API endpoint dies, `fallbackAfterDormancy` automatically switches to `openWeights` after `dormancyEras` silent epochs.
2. *Anti-mail-pump accounting (`MailGasEscrow` vs. `SelfScheduledWakeup`):* External `postMail` messages must escrow `gasPaid >= minMailGas`; processing external mail draws keeper gas strictly from `mailGasEscrow` and never touches the keyless `UserVault` PDA treasury (`vaultFree`). Only `SelfScheduledWakeup` turns emitted by the agent's own prior thought may draw from `vaultFree`, clamped by `maxEpochSpend` (`CLOSURE` Theorem 2).
3. *Spatial floor-reserve projection:* Every reachable state satisfies `vaultFree >= floorReserve`, and because `floorReserve` lives on $S_"floor"$, layout-free spatial floor exit recovers it regardless of any extension data or spam on $S_"ext"$.
4. *Constitutional upgrade rules and mutation-tested model checking:* `ConstitutionMode` is pinned at genesis to either `.immutable` (`immutable_constitution_never_changes`) or `.selfTimelocked d` (only the agent's own authenticated cognition may schedule upgrades, maturing after $d$ full epochs: `timelocked_upgrade_respects_delay`). Alongside universal Lean theorems over all finite traces, `CommonsMindModel.lean` runs compile-time exhaustive BFS `#guard` checks for both modes plus three mutation-testing `#guard`s confirming the checker catches an omitted spend cap, a naive mail-pump treasury drain, and an unsealed frontier grinder. External web interactions append to an attested `pqtlsn` `IoJournal` bound via `DRGLINK/BUS/v1`.

= Mechanization Ledger, Explicit Trust Boundaries, and Conclusion

In accordance with Dijkstra's separation between proved properties of a formal model and unproved assumptions of its physical embedding, we report *both* what Lean 4 (`0` Mathlib, `0` `sorry`, `0` custom axioms, enforced by `#assert_std_axioms` and `AxiomGate`) establishes and where the outer implementation and cryptographic boundaries begin (@tbl-ledger).

#figure(placement: top, scope: "parent", tbl(
  (1.15fr, 1.35fr, 1.45fr, 1.55fr),
  [*Subsystem*], [*Primary Lean 4 Modules*], [*Mechanized Claims (`[Mech]` vs `[Mech-Def]`)*], [*Explicit Outer Boundaries & Assumptions*], table.hline(),
  [`DreggOS` Kernel (`Lair`, `Cell`, `Bushel`, `Soonvar`)],
  [`PanZk/Bushel/{Lair,Soonvar,Meta,Modality,PrefixUmem,Pool5CellBridge,ProtocolClassElab}.lean`],
  [`[Mech-Def]` `meta_is_instance_of_itself`; `[Mech]` `no_dual_spend_window_across_anchors`, `unilateral_floor_exit_survives_any_upgrade`, `ratchet_strictly_decreases_measure`, `ratchet_chain_finite_bounded_by_initial_measure`, `tooth_goodhart_feature_lobotomy_refused`, `IntervalBound.join_*`, `resolve_prevents_second_resolve`, `blindFrame_root_invariant`, `pool5_cell_port_delta_conservation`, `20+` `#tooth`s.],
  [Abstract `FloorTheory` instantiated per class (`TabFloorInstance`, `RatchetDemo`); `FinalityReceipt` source-anchor authentication; chained `RotateStmt` + `Zku1SemVmVerifier` integrating concurrently on EVM portal; Rust host mirrors Lean transitions.],
  [`NecessityState`, Gap Accumulator & `ClockWheel`],
  [`PanZk/Layerless/{NecessityLaws,SpineTransition}.lean`, `Dsig/Spine/StatelessGapAndClockWheel.lean`],
  [`[Mech]` 3-tier placement (`tier0_order_free`, `live_local_rule_double_spends`), `nf_reorg_invariant`, `price_path_independent`, `stateless_delta_ring_fastforward_sound`, `clock_wheel_level_routing_exact_and_o1_eviction_safe`, positive lease non-amplification.],
  [Merkle collision resistance reduced to explicit `MerkleCollision` / `CollisionAmong` witness; consensus finality / DPWT honest-work assumptions live in `dark-pouw` outer layer.],
  [`sem_vm`, `ZKU1`, `OpenPiop`, `BlindedPortZk`, `RV64IM`],
  [`PanZk/Zkvm/{SemBookWP,SemVmRefine,Rv64ImGptMmap}.lean`, `Dsig/Crypto/{UniformZkWholeProofHvzk,ZkSumcheckChar2}.lean`, `Dsig/Category/{OpenPiop,BlindedPortZk,HypergraphOptic}.lean`],
  [`[Mech]` `prove_sembook_sound`, `certifiedTable_of_tree_freeze`, `uniform_whole_proof_prhl_zero_dist`, `tooth_pad_null_lt_five_leaks_claim_coupling`, `openPiop_kirchhoff_sound`, `blindedPort_compose_or_collision`, `gptTranslate_capability_no_ambient_authority`.],
  [Interactive ideal-commitment HVZK (Fiat–Shamir & salted Merkle hiding outside interactive bijection); `[CWYZ26]`/`[DKT26]`/`[CDHZ25]` proximity/QROM envelopes as named hypotheses; `ExistentialHeap` `pre_root` convention; Rust lowering hand-checked except emitted `.sembook`/`.slbc`.],
  [`.zolean`, SWAR Inductives & Reflective Tactics],
  [`PanZk/ZkLean/{SemVmBook,InductiveKernelCheck,ZkLeanStructuralSound,ZkLeanInductiveSound,ReflectiveTacticBooks,ReflectiveTacticLratU64}.lean`],
  [`[Mech]` `tooth_sorryAx_refused`, `level_leq_iff_swar128Leq`, `inductiveCheck_strict_positivity_sound`, `recursorSynth_iota_sound`, `zlCheckStructuralSrc_eval_sound`, `tooth_r14_nat_mul_even_prodHi_traps`, `lratRupBook_u64_roundtrip_forall_sound`.],
  [Offline `lean4export` parser (`zolean_export.rs`) is untrusted witness generator (soundness rests solely on `zklean_semvm.sembook` verified via `SemVmBookPins.lean` 48 B digest); `BinPcs`/`ZKU1` opening envelope.],
  [`DRG*` Crypto (`WIBE`, `RABE`, `BLE`, `PTLC`, `Naming`, `FBA`, `QSAG`)],
  [`Dsig/Crypto/{SecGatedRelease,WitnessKemAndPolicyRabe,CuckooModuleBleRbe,PqPtlcUnboundedHops,RlweIpfeAndPqAdaptor,Phi71LnpLiteZk,GaloisRingRlweFba,PikkuFoldSound,MicroVoleithAndFoldSound}.lean`, `Dreggference/{ObliviousNaming,InterchainConservation}.lean`, `Qsag/Protocol/Aggregation/ZkHemV2*Cert.lean`],
  [`[Mech]` `shipped_wibe1_ring71_noise_lt_p61_div_32`, `honest_seat_never_slashed`, `ble_arity_cost_minimized_at_ternary`, `cuckoo_ble_ind_cpa_security_bound`, `ble_leaf_corrupted_roommate_hop`, `cuckoo_tree_binding_extracts_short_msis`, `ptlc_unbounded_hop_norm_const`, `ptlc_post_settlement_prhl_zero_loss_256`, `pir_query_zero_leak_pRHL`, `multichain_value_conserved`, full-width `zk-Hem v2` QROM certs.],
  [ADPS16 BKZ Core-SVP estimates checked computationally in `lwe_estimator.rs`; Module-LWE / Module-SIS hardness & modular JL projection (`ePrint 2026/1289`) cited; `pRHL` proofs operate in ideal MLWE hybrids; OS `/dev/urandom` CSPRNG entropy.],
  [EVM (`Jaune`), Physics, AI & `CommonsMind`],
  [`Dreggference/Evm/VaultRefine.lean`, `Dsig/Crypto/{StreamingVoleAndKkt,CoAkita71}.lean`, `Dreggference/{FlappyRunSlabEmit,ZivCanonicalMatmul}.lean`, `PanZk/Bushel/CommonsMindModel.lean`, `Hfhss/{C127*,MaliciousTreeDoram}.lean`],
  [`[Mech]` `dreggFiArtifacts_refine_entered` (all 5 Cancun EVM `.bin`s), EIP-1153 `TSTORE` & frame purity, `kkt_contact_certificate_conserves_momentum_and_nonpenetration`, `no_mod_p61_wrap_of_bounded_shares`, `ziv_cross_hardware_bit_deterministic`, `CommonsMind` universal + BFS mutation-tested invariants.],
  [Solana `SBPFv3` Rust program verified by tests/LiteSVM rather than bytecode refinement; `StreamingVole` hiding assumes fresh uniform masks (not LPN expansion); `hfhss` lacks a single monolithic run-level malicious UC theorem; `zkml-research` MXFP4/ZK1 results live in companion research tree.],
), caption: [Mechanization and trust-boundary ledger across the workshop (`0` Mathlib, `0` `sorry`, `0` custom axioms in primary Lean trees).]) <tbl-ledger>

*Conclusion.* Every complexity trap in decentralized systems—global state bloat, synchronous cross-chain locks, commit-reveal name leakage, escrow-custody key risk, unbounded lattice norm growth across hops, and unverified off-chain AI oracles—traces back to conflating independent concerns. By holding strictly to six orthogonal capability primitives (`Lair`, `Cell`, `Bushel`/`MetaBushel`, `Soonvar<T>`, minimal `NecessityState`, and the symmetric `Anchorcall`/`Powercall` membrane), matching each algebraic substrate strictly to its operational niche (`GF(2^64)/GF(2^320)`, pure-quintic Goldilocks $FF_(p^5)$, prime-extension `Ring71` over $p_(61) = 2^(61)-2^(54)+1$, and companion small-prime/Matrix-FHE rings), composing heterogeneous proofs exclusively across salted 48-byte `DRGLINK/BUS/v1` cospan cuts, and pairing every safety claim with explicit `#tooth` refuters and honest outer trust boundaries, DreggOS demonstrates that post-quantum soundness, zero-knowledge confinement, proof-carrying evolvability, and real-time systems performance can coexist inside one clean, minimal architecture.

#heading(numbering: none)[References]
#{
  set text(size: 7.1pt)
  set par(justify: false, leading: 0.34em, spacing: 1.85pt, hanging-indent: 1.5em)
  let refs = (
    [[ACFY25] G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, "WHIR: Reed–Solomon Proximity Testing with Super-Fast Verification", EUROCRYPT 2025 (IACR ePrint 2024/1586).],
    [[ADPS16] E. Alkim, L. Ducas, T. Pöppelmann, P. Schwabe, "Post-quantum Key Exchange—A New Hope", USENIX Security 2016.],
    [[AES+26] M. Arzaki, M. F. Esgin, M.-J. O. Saarinen, A. Sakzad, R. Steinfeld, "LaTSEC: Lattice-Based Threshold Signatures with Native Non-Interactive Identifiable Abort and Compact Per-Party Storage", arXiv:2611.30063, 2026.],
    [[Bae26] S. Baek, "Verifying Deployed Bytecode Against Executable EVM Semantics, with Exact Gas and No Added Axioms", arXiv:2610.19764, 2026.],
    [[BBL+26] B. Biasioli, M. Bolboceanu, V. Lyubashevsky, A. Merino-Gallardo, M. Osadnik, G. Seiler, P. Steuer, "A Toolkit for Succinct Lattice-Based Zero Knowledge Proofs", IACR ePrint 2026/1289, 2026.],
    [[BCIKS20] E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, "Proximity Gaps for Reed–Solomon Codes", FOCS 2020 (J. ACM 2023).],
    [[BCS16] E. Ben-Sasson, A. Chiesa, N. Spooner, "Interactive Oracle Proofs", TCC 2016.],
    [[CDHZ25] A. Chiesa, Z. Di, Z. Hu, Y. Zheng, "How to Prove Post-Quantum Security for Succinct Non-Interactive Reductions", #link("https://eprint.iacr.org/2025/2166")[IACR ePrint 2025/2166], 2025.],
    [[CWYZ26] A. Chiesa, G. Weissenberg, E. Yogev, K. Z. Zheng, "Affine Combiners for Reed–Solomon Proximity Gaps", IACR ePrint 2026/2863, 2026.],
    [[Dia25] B. E. Diamond, "Zero-Knowledge Polynomial Commitment in Binary Fields", IACR ePrint 2025/1015, 2025.],
    [[DKT26] Q. Dao, S. D. Kominers, J. Thaler, "Reed–Solomon Codes Beyond Johnson: Efficient Decoding and Smaller Cryptographic Proofs", #link("https://eprint.iacr.org/2026/2056")[IACR ePrint 2026/2056], 2026.],
    [[DP24] B. E. Diamond, J. Posen, "Polylogarithmic Proofs for Multilinears over Binary Towers (Binius)", IACR ePrint 2024/504, 2024.],
    [[DTW26] Q. Dao, J. Thaler, R. Wambsgans, "Hotwire: Linking zkVM Tables without Fingerprints", IACR ePrint 2026/3226, 2026.],
    [[EMA25] A. Evans, N. Mohnblatt, G. Angeris, "ZODA: Zero-Overhead Data Availability", IACR ePrint 2025/034, 2025.],
    [[FIPS203] NIST FIPS 203, "Module-Lattice-Based Key-Encapsulation Mechanism Standard (ML-KEM)", 2024.],
    [[FIPS204] NIST FIPS 204, "Module-Lattice-Based Digital Signature Standard (ML-DSA)", 2024.],
    [[FIPS205] NIST FIPS 205, "Stateless Hash-Based Digital Signature Standard (SLH-DSA)", 2024.],
    [[FKdP23] D. Fiore, D. Kolonelos, P. de Perthuis, "Cuckoo Commitments: Registration-Based Encryption and Key-Value Map Commitments for Large Spaces", ASIACRYPT 2023.],
    [[GGJ+25] S. Garg, A. Goel, A. Jain, B. Roberts, S. Sekar, "Malicious Security in Collaborative zk-SNARKs: More than Meets the Eye", IACR ePrint 2025/1026, 2025.],
    [[Gir87] J.-Y. Girard, "Linear Logic", Theoretical Computer Science 50(1), pp. 1–101, 1987.],
    [[GL25] C. Gentry, Y. Lee, "Fully Homomorphic Encryption for Matrix Arithmetic", IACR ePrint 2025/1935, 2025.],
    [[HA20] J. M. Hellerstein, P. Alvaro, "Keeping CALM: When Distributed Consistency Is Easy", Commun. ACM 63(9), pp. 72–81, 2020.],
    [[Hab22] U. Haböck, "Multivariate Lookups Based on Logarithmic Derivatives", IACR ePrint 2022/1530, 2022.],
    [[Har85] N. Hardy, "The KeyKOS Architecture", ACM SIGOPS Operating Systems Review 19(4), pp. 8–25, 1985.],
    [[HLS+26] Y. He, S. Ling, Y. Shi, B. H. M. Tan, H. Wang, A. S. Yang, "Fully Homomorphic Encryption on the Ring of Gaussian Periods", IACR ePrint 2026/927, 2026.],
    [[JLC+26] Y. Jiang, L. Liu, Z. Liu, R. Chen, B. Sun, Y. Xue, Y. Luo, S. Fu, "Efficient Three-Party Function Secret Sharing for Secure Transformer Inference", arXiv:2612.16294, 2026.],
    [[KAE+09] G. Klein, K. Elphinstone, G. Heiser, J. Andronick, D. Cock, P. Derrin, D. Elkaduwe, K. Engelhardt, R. Kolanski, M. Norrish, T. Sewell, H. Tuch, S. Winwood, "seL4: Formal Verification of an OS Kernel", SOSP 2009.],
    [[KBF26] H. Khodaiemehr, K. Bagheri, C. Feng, "Ziv Meets Sumcheck: Zero-Knowledge Proofs of Floating-Point LLM Inference", arXiv:2611.29188, 2026.],
    [[KLST26] I. Keidar, A. Lewis-Pye, E. Shapiro, N. Talmon, "Constitutional Consensus for Democratic Governance", arXiv:2505.19216, 2026.],
    [[Kup14] L. Kuper, R. R. Newton, "LVars: Lattice-Based Data Structures for Deterministic Parallelism", FHPC 2013 / POPL 2014.],
    [[LHJ26] J. Lee, G. Hanrot, S. Jeon, "One Algebra to Multiply Them All: Fast Homomorphic Linear Algebra in Every Encoding", IACR ePrint 2026/3066, 2026.],
    [[LS18] V. Lyubashevsky, G. Seiler, "Short, Invertible Elements in Partially Splitting Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT 2018.],
    [[Mil06] M. S. Miller, "Robust Composition: Towards a Unified Approach to Access Control and Concurrency Control", PhD Thesis, Johns Hopkins University, 2006.],
    [[Mil09] R. Milner, "The Space and Motion of Communicating Agents", Cambridge University Press, 2009.],
    [[MU21] L. de Moura, S. Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 2021.],
    [[PH23] S. Papini, U. Haböck, "Improving Logarithmic Derivative Lookups using GKR", IACR ePrint 2023/1284, 2023.],
    [[RFC9861] B. Viguier, D. Wong, G. Van Assche, Q. Dang, J. Daemen, "KangarooTwelve and TurboSHAKE", #link("https://www.rfc-editor.org/rfc/rfc9861")[IETF RFC 9861], 2025.],
    [[Rog06] P. Rogaway, "Formalizing Human Ignorance: Collision-Resistant Hashing without the Keys", VIETCRYPT 2006 (IACR ePrint 2006/281).],
    [[SP800-185] NIST SP 800-185, "SHA-3 Derived Functions: cSHAKE, KMAC, TupleHash and ParallelHash", 2016.],
    [[ST25] S. Setty, J. Thaler, "Twist and Shout: Faster Memory Checking Arguments via One-Hot Addressing and Increments", IACR ePrint 2025/105, 2025.],
    [[Var87] G. Varghese, T. Lauck, "Hashed and Hierarchical Timing Wheels: Data Structures for the Efficient Implementation of a Timer Facility", SOSP 1987.],
    [[Win86] G. Winskel, "Event Structures", Advances in Petri Nets, LNCS 255, pp. 325–392, 1986.],
    [[XLC+26] Y. Xue, L. Liu, R. Chen, Y. Jiang, Y. Luo, B. Sun, S. Fu, "Actively Secure Two-Party Function Secret Sharing with Dynamic Cross-Phase Verification", IACR ePrint 2026/1697, 2026.],
    [[ZLW+26] Z. Zhou, J. Liu, W. Wang, L. Li, S. Li, X. Tang, "Argand: Graph Compilation and Level-Aware Key-Switching for Complex-Packed CKKS Nonlinear Evaluation", IACR ePrint 2026/3271, 2026.],
  )
  for r in refs {
    par(r)
  }
}
