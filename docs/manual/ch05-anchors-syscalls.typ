#import "_style.typ": *
#import "_diagrams.typ": *

= Stateless Anchors, Two-Phase Cell Migration, Anchorcalls, and Powercalls

Chapters 2 through 4 showed how `Lair`s, `Bushel`s, and `Soonvar<T>`s execute private logic and asynchronous capability dataflow with zero blockchain interaction. This chapter answers the converse question: *when* is a shared public ordering substrate genuinely unavoidable, what minimal state must it keep, how does a live `Cell` migrate safely from one anchor to another, and what is the exact bidirectional syscall ABI across the host membrane?

== The Three Ordering Tiers and `NecessityState`

Grounded in the CALM theorem and invariant confluence, DreggOS classifies every state transition into exactly one of three ordering tiers:

#manual-table(
  (84pt, 108pt, 1fr, 78pt),
  [*Tier*], [*Ordering Domain*], [*Formal Characterization & Workloads*], [*Chain Touches*],
  [*Tier 0*\ _Order-Free_],
  [`ConfluentClass`\ (`@confluent`)],
  [Operations carrying a Lean `IConfluentStep` proof (zero asset deltas, commutativity, idempotence). Replicas receiving calls in any order with any multiplicity converge identically. Covers `.zolean` proofs, `pqtlsn` web attestations, verified AI outputs, and `Soonvar` `LVar` narrowing.],
  [`0`],
  [*Tier 1*\ _Cohort_],
  [`localPeer` /\ Bonded Cohort],
  [Turns confined to a disjoint participant footprint commute globally. Off-spine peer sessions execute arbitrarily many turns locally and settle in one folded receipt. Unanimous cohort signatures prevent forks whenever at least one member is honest; contested exits progress unilaterally from the last unanimous checkpoint.],
  [`0` per turn\ (`1` to settle)],
  [*Tier 2*\ _Stranger Cut_],
  [`NecessityState`\ Anchor],
  [Provably irreducible common-knowledge obligations: (1) stranger double-spend exclusivity (`nf_exclusivity_not_iconfluent`), (2) causal timeouts (`no_local_deadline_decider`), and (3) open anonymous order-matching rendezvous (`rendezvous_strictly_better`).],
  [`1` per linear\ stranger cut],
)

=== Minimal Pruned Anchor State

Because validators never execute application bytecode or hold private user memory, the shared Layerless Spine maintains only a minimal nine-field root tuple called `NecessityState`:
$ (&"tctRoot", "nftRoot", "nftNextFree", "eraRing", "feeExcess", \
   &"height", "cumWork", "weightRegistryRoot", "mortalRing"). $

Output commitments append into a Merkle Mountain Range (`tctRoot`, supporting up to $2^(48)$ notes) where validators retain only the logarithmic peaks while note owners roll witnesses forward. Output nullifiers are derived reorg-invariantly from the first input nullifier and output slot index—$rho_j = H("RHO" || "nf"_("in",0) || j)$ and $"nf" = H("NF" || "nk" || rho_j)$—so chain reorganizations never invalidate derived nullifiers. Transaction envelopes adopt two fixed silhouettes (`small` = 2 legs, `large` = 8 legs) with era-pinned burned fees whose signed `feeExcess` telescopes path-independently. Because mortal expiry horizons must ride in the clear for wheel routing, coarse quantization (`DEFAULT_MORTAL_BUCKET_STRIDE = 16`, capping live mortal buckets to at most `5`) preserves anonymity-set thickness.

== Stateless Gap Accumulators and the `4 × 64` Hierarchical Clock Wheel

Every nullifier burned on a DreggOS anchor carries an explicit `NullifierClass`—either `Eternal` (permanent bearer notes that may be spent years later) or `Mortal(expiryEra)` (time-bounded authorities, promises, powercalls, and revocation notices)—checked against one global cross-namespace exclusion predicate on each portal. Separating permanent and mortal nullifiers lets DreggOS keep validator storage strictly bounded without ever allowing double-spends (@fig-gap-and-wheel):

1. *`StatelessGapAccumulator` (`SortedGapTree`) for Eternal Nullifiers:* Instead of storing a growing set of spent hashes on every validator, the eternal nullifier tree partitions the entire key space $(0, "MAX")$ into sorted disjoint open intervals `(lo, hi)`. A client proves that `nf` has never been spent by supplying a Merkle opening to the unique leaf `(lo, hi)` satisfying `lo < nf < hi`. Spending `nf` atomically splits that interval into `(lo, nf)` and `(nf, hi)`. Validators store only a `48 B` tree root plus a `192 KiB` ring buffer of the last `4,096` gap-split deltas: any client holding a slightly stale witness against `root_(t-j)` fast-forwards soundly whenever `nf` does not collide with those `j` recent deltas (`stateless_delta_ring_fastforward_sound`).
2. *Varghese `4 × 64` `HierarchicalClockWheel` for Mortal Nullifiers:* Time-bounded items route to a 4-level by 64-slot timing wheel spanning $64^4 = 16,777,216$ eras. Level and slot indices are selected via XOR-MSB routing explicitly guarded against $2^(24)$ epoch wraparound. Higher levels cascade downward only when $64^L divides t$, strictly lowering an item's level at most three times ($O(1)$ amortized work). Once the clock passes a Level-0 slot, its entire bucket evicts to `0 B` in $O(1)$ time.
3. *Positive Era Leases for `UniformBlindVC`:* Because evicted Wheel-0 revocations occupy zero bytes, credentials pair `32 B` positive era-heartbeat leases with 1-era Wheel-0 emergency revocations (`positive_lease_non_amplification_and_wheel_eviction_sound`), ensuring an expired revocation can never resurrect a revoked credential.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Left Panel: StatelessGapAccumulator
    rect((0.0, 0.2), (7.55, 5.55), radius: 0.14, fill: rgb("#f5f8fc"), stroke: 0.75pt + rgb("#1f4e78"))
    content((3.77, 5.20), text(size: 8.2pt, weight: "bold", fill: rgb("#163857"))[(a) `StatelessGapAccumulator` (`Eternal`)])
    line((0.3, 4.90), (7.25, 4.90), stroke: 0.4pt + rgb("#c5d5e6"))

    // Before split interval
    content((3.77, 4.55), text(size: 7.3pt, fill: luma(60))[Before spend: non-membership witness `lo < nf < hi`])
    rect((0.55, 3.70), (7.0, 4.28), radius: 0.08, fill: rgb("#eef4fa"), stroke: 0.7pt + rgb("#1f4e78"))
    content((1.2, 3.99), text(size: 7.4pt, weight: "bold")[`lo`])
    line((3.77, 3.70), (3.77, 4.28), stroke: (paint: rgb("#8a2424"), thickness: 0.8pt, dash: "dashed"))
    content((3.77, 3.99), box(fill: rgb("#eef4fa"), inset: (x: 3pt, y: 1pt), text(size: 7.3pt, fill: rgb("#8a2424"), weight: "bold")[`nf` _(fresh)_]))
    content((6.35, 3.99), text(size: 7.4pt, weight: "bold")[`hi`])

    // Down arrow
    line((3.77, 3.65), (3.77, 3.12), stroke: 0.9pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    content((5.25, 3.38), text(size: 7.0pt, fill: rgb("#1f4e78"))[split leaf atomically])

    // After split intervals
    rect((0.55, 2.48), (3.62, 3.06), radius: 0.08, fill: rgb("#f3faf4"), stroke: 0.7pt + rgb("#2f6b3c"))
    content((2.08, 2.77), text(size: 7.4pt, weight: "bold", fill: rgb("#1e4d28"))[`(lo, nf)`])
    rect((3.92, 2.48), (7.0, 3.06), radius: 0.08, fill: rgb("#f3faf4"), stroke: 0.7pt + rgb("#2f6b3c"))
    content((5.46, 2.77), text(size: 7.4pt, weight: "bold", fill: rgb("#1e4d28"))[`(nf, hi)`])

    // Delta ring box
    rect((0.55, 0.55), (7.0, 2.05), radius: 0.10, fill: white, stroke: 0.65pt + luma(140))
    content((3.77, 1.72), text(size: 7.5pt, weight: "bold")[Validator State: `48 B` Root + `192 KiB` Ring])
    content((3.77, 1.05), box(width: 6.1cm, align(center, {
      set par(justify: false, leading: 0.40em)
      set text(size: 7.0pt, fill: luma(55))
      [
        Stores last `4,096` split deltas; stale client witnesses against `root_(t-j)` fast-forward soundly whenever `nf` is absent from those `j` deltas.
      ]
    })))

    // Right Panel: 4 x 64 HierarchicalClockWheel
    rect((8.05, 0.2), (15.8, 5.55), radius: 0.14, fill: rgb("#fdf8f2"), stroke: 0.75pt + rgb("#7a4b1e"))
    content((11.92, 5.20), text(size: 8.2pt, weight: "bold", fill: rgb("#5c3612"))[(b) `4 × 64` `HierarchicalClockWheel` (`Mortal`)])
    line((8.35, 4.90), (15.5, 4.90), stroke: 0.4pt + rgb("#dcc0a3"))

    let levels = (
      (4.25, "L3", [$64^3$ stride (262,144)], rgb("#f7eadb")),
      (3.30, "L2", [$64^2$ stride (4,096)], rgb("#f9efe3")),
      (2.35, "L1", [$64^1$ stride (64)], rgb("#fbf4ec")),
      (1.40, "L0", [$64^0$ stride (1 era)], rgb("#f3faf4")),
    )
    for (idx, lv) in levels.enumerate() {
      let y = lv.at(0)
      rect((8.45, y - 0.26), (14.1, y + 0.26), radius: 0.06, fill: lv.at(3), stroke: 0.65pt + rgb("#7a4b1e"))
      content((9.0, y), text(size: 7.4pt, weight: "bold")[#lv.at(1)])
      line((9.55, y - 0.26), (9.55, y + 0.26), stroke: 0.4pt + luma(160))
      content((11.82, y), text(size: 7.1pt)[`64` slots · #lv.at(2)])
      if idx < 3 {
        line((11.2, y - 0.28), (11.2, y - 0.66), stroke: 0.75pt + rgb("#7a4b1e"), mark: (end: ">", fill: rgb("#7a4b1e"), scale: 0.75))
      }
    }
    content((14.95, 3.05), box(width: 1.4cm, align(center, {
      set par(justify: false, leading: 0.38em)
      set text(size: 6.7pt, fill: rgb("#5c3612"))
      [Cascade\ on $64^L divides t$\ ($<= 3$ hops)]
    })))
    // Eviction arrow
    line((9.5, 1.12), (9.5, 0.56), stroke: 0.85pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
    content((12.55, 0.80), text(size: 7.1pt, weight: "bold", fill: rgb("#1e4d28"))[Past `expiryEra`: $O(1)$ `0 B` evict])
  }),
  caption: [Stateless nullifier architecture. Eternal bearer notes split sorted `(lo, hi)` gap leaves backed by a `192 KiB` fast-forward delta ring; mortal items route through a `4 × 64` Varghese wheel (`64^4` span) that evicts expired buckets to zero bytes in $O(1)$.],
) <fig-gap-and-wheel>

#tooth-box(
  "Three Accumulator Failure Modes Refuted",
  [`StatelessGapAndClockWheel.lean` pins three subtle expiry bugs: (1) `tooth_naive_epoch_archive_double_wakeup` proves that rotating eternal nullifiers into separate per-epoch archives lets an old spent eternal note replay after archive rotation; (2) `tooth_naive_xor_wheel_cross_epoch_overflow` catches unguarded XOR-MSB slot routing wrapping across $2^(24)$-era boundaries; and (3) `tooth_unbounded_lease_resurrects_evicted_revocation` proves that omitting positive era-heartbeat leases lets an evicted Wheel-0 revocation resurrect a revoked credential.],
  src: "Dsig/Spine/StatelessGapAndClockWheel.lean",
)

== Two-Phase Per-Cell Cross-Anchor Migration

No `Cell` is imprisoned permanently on a single blockchain. Because mutable ordering custody lives strictly per-cell in `CellAnchorRecord = (cellId, anchorDomain, epoch, phase)` (`AnchorPhase ∈ {idle, live c, frozen c to}`), never on class-level `MetaState`, migrating cell `(b, 1)` from the Layerless Spine to Solana or Cancun EVM never freezes sibling cell `(b, 2)` of the same `Bushel` class (`multiCell_freeze_preserves_siblings`).

Moving a live cell safely from source anchor `src` to target anchor `to` requires a strict two-phase protocol (@fig-two-phase-migration):

1. *Phase 1 — Freeze on Source (`freezeOnSource src to`):* Authorized by the cell's controller, `src` transitions `.live c -> .frozen c to` at its current `epoch` and immediately refuses all subsequent state transitions (`frozen_source_refuses`).
2. *Finality Proof (`FinalityReceipt`):* Once frozen, `src` emits a verifiable `FinalityReceipt = (src, to, c, epoch)` certifying the exact frozen state commitment `c` and destination `to`.
3. *Phase 2 — Activate on Target (`activateOnTarget r`):* `to` verifies `r` against `src`'s finality, checks `(w to).epoch <= r.epoch` and slot vacancy on the destination `Lair`, transitions to `⟨r.epoch + 1, .live c⟩`, and retires `r` strictly once (`receipt_single_use`).

#figure(
  sequence-ladder(
    (
      ("Source Anchor", "e.g. Spine (epoch e)", rgb("#eef4fa")),
      ("Cell Lair", "Cell (b, 1) Owner", rgb("#fdf8f2")),
      ("Target Anchor", "e.g. Solana / EVM", rgb("#f3f7ee")),
    ),
    (
      ("msg", 1, 0, "1. freezeOnSource(cell (b,1), target)", "Authorized by cell controller; sibling (b,2) stays live"),
      ("note", 0, ".live c -> .frozen c to\n(rejects late spends)"),
      ("msg", 0, 1, "2. Emit FinalityReceipt(src, to, c, e)", "Pins exact frozen commitment c & destination"),
      ("msg", 1, 2, "3. activateOnTarget(FinalityReceipt)", "Verifies finality, epoch <= e, & vacant target slot"),
      ("note", 2, ".live c at epoch e+1\n(receipt retired once)"),
      ("msg", 1, 0, "Late conflicting spend on Source -> REFUSED", "frozen_source_refuses (0 dual-spend window)"),
    ),
    col-spacing: 5.2,
    row-step: 0.94,
  ),
  caption: [Two-phase per-cell cross-anchor migration (`migStep`). Freezing the source before emitting `FinalityReceipt` eliminates any dual-spend window across anchors while leaving sibling cells of the same `Bushel` uninterrupted.],
) <fig-two-phase-migration>

#invariant-box(
  "Zero Dual-Spend Window Across Anchors",
  [Starting from `genesisWorld d_0 c_0` and applying any finite sequence of `MigEvent`s (`transition`, `freezeOnSource`, `activateOnTarget`) in any order, `MigInv` holds inductively: at most one anchor holds a live cell at any instant, and no anchor has observed a higher epoch. Consequently, two distinct anchors `d_1 != d_2` can never simultaneously admit conflicting transitions.],
  src: "PanZk/Bushel/Meta.lean (no_dual_spend_window_across_anchors, multiCell_freeze_preserves_siblings)",
)

#tooth-box(
  "One-Phase Migration Double-Spends (and Sibling Independence)",
  [`one_phase_migration_double_spends` proves constructively that activating a target anchor without first freezing the source leaves both anchors `.live c_0`, enabling simultaneous conflicting transitions from the same state. Complementarily, `tooth_freezing_one_cell_does_not_freeze_sibling_or_class` confirms that freezing `(b, 1)` leaves `(b, 2)` live and accepting turns.],
  src: "PanZk/Bushel/Meta.lean (one_phase_migration_double_spends, tooth_freezing_one_cell_does_not_freeze_sibling_or_class)",
)

== The Bidirectional Syscall Membrane: `Anchorcall`, `RotateStmt`, and `Powercall`

External blockchains—the Layerless Spine, Solana `SBPFv3`, and Ethereum Cancun EVM (`DreggPortal.bin`, authored single-source in Lean 4 `EvmDsl` and refined against `Jaune`)—communicate with DreggOS `Lair`s strictly through one narrow symmetric membrane (`IDreggPortal`): *`Anchorcall`* downcalls (`Lair -> Anchor`), *chained `RotateStmt`* tip updates, and *`Powercall`* upcalls (`Host Contract -> DreggOS`).

=== Downcalls (`Anchorcall`) and Chained Root Rotation (`RotateStmt`)

Every settlement frame submitted from a `Lair` to an anchor (`EXECUTE_ANCHORCALL`, Solana opcode `108`; `executeAnchorcall` on `DreggPortal.bin`) executes four orthogonal verbs verified against the portal's pinned `vkKernel`:
1. *`READ_ROOTS`:* Asserts that the frame's (`era`, `stateRoot`, `eternalGapRoot`, `mortalWheelRoot`) match the portal's currently pinned roots. An `Anchorcall` reads pinned roots and *never* modifies them.
2. *`BURN_NULLIFIERS`:* Checks and burns eternal or mortal nullifiers against one portal-wide global exclusion namespace.
3. *`EMIT_COMMITS`:* Records newly emitted output commitments together with a 32-byte `daPayloadRoot`.
4. *`HOST_IO`:* Settles signed native/token balance deltas, optional atomic flash-loan sandwiches (`lockKey`, borrow/repay bounds), and 32-byte public PTLC signal digests.

To advance the portal's pinned roots cleanly without allowing an attacker to overwrite storage using a proof constructed against foreign roots, stateful portals expose a dedicated chained rotation entrypoint (`rotateSpineTip` on `DreggPortal.bin`; upfront verified settlement opcode `91` `SETTLE_SPINE_TIP_VERIFIED` on Solana). Crucially, `rotateSpineTip` *never* accepts previous roots from caller calldata: it `SLOAD`s (`prevEra`, `prevStateRoot`, `prevGapRoot`, `prevWheelRoot`) straight from contract storage, hashes them together with (`nextEra`, `nextStateRoot`, `nextGapRoot`, `nextWheelRoot`, `batchDaRoot`, `outboxRoot`, `reserveDelta`) under domain tag `"DRG/SPINE/ROTATE/v1"`, verifies the kernel proof via `proofVerifier.verifyReceipt`, checks `nextEra >= prevEra` and `nextStateRoot != 0`, and atomically executes `SSTORE(next*)`.

#spec-card(
  "Anchorcall Downcall & Chained RotateStmt Tip Transition",
  tag: "DRG/ANCHORCALL/FRAME/v1 · DRG/SPINE/ROTATE/v1",
  purpose: [Settle linear stranger cuts against pinned anchor roots (`Anchorcall`), and advance pinned anchor roots strictly along a cryptographically chained state trajectory (`RotateStmt`).],
  inputs: [`AnchorcallFrame` (`READ_ROOTS`, `BURN_NULLIFIERS`, `EMIT_COMMITS`, `HOST_IO`) + kernel proof; or `rotateSpineTip` next-root tuple + proof bound to `SLOAD`ed `(prevEra, prevStateRoot, prevGapRoot, prevWheelRoot)`.],
  outputs: [Burned global nullifiers, recorded commits and PTLC signals, host token/ETH outflows; or atomically `SSTORE`d `(nextEra, nextStateRoot, nextGapRoot, nextWheelRoot)` on valid `RotateStmt`.],
  law: [(1) `Anchorcall` never mutates pinned roots; (2) `rotate_chained` and `rotate_two_steps_chain` prove every accepted rotation proof started from the exact roots left pinned by the preceding step, with `prevEra <= nextEra` and `nextStateRoot != 0`.],
  refusals: [Mismatched `vkKernel`, foreign or stale `READ_ROOTS`, duplicate/spent nullifier, zero `nextStateRoot`, backwards `nextEra < prevEra`, insufficient reserve, or re-entry (`EIP-1153` `TSTORE` mutex).],
  proof: [Dreggference/Evm/DreggPortal.lean · Dreggference/Evm/VaultRefine.lean (dreggPortal_refine_entered, rotate_chained, rotate_two_steps_chain)],
)

#tooth-box(
  "Unchained Root Rotation Accepts Foreign Previous Roots",
  [`tooth_unchained_rotation_accepts_foreign_prev` proves constructively that if a portal's rotation statement omits the currently stored `prev` roots, a valid proof generated from a completely different state `prev != cur` overwrites the portal's pinned `cur` roots. Packing the `SLOAD`ed `prev` tuple directly into `"DRG/SPINE/ROTATE/v1"` (`rotateStep`) unconditionally rejects the foreign proof.],
  src: "Dreggference/Evm/VaultRefine.lean (tooth_unchained_rotation_accepts_foreign_prev)",
)

=== Upcalls (`Powercall` / `IDreggPortal`)

External host smart contracts—such as Solidity vaults on Ethereum or Solana `SBPFv3` programs—invoke DreggOS through two symmetric `Powercall` modes (Solana opcodes `104..=107`, EVM `DreggPortal.bin` entrypoints):

1. *Synchronous Port Consumption (`powercallConsumePort`, Solana opcode `104`):* Atomically verifies and retires a single-use `.zolean`, `pqtlsn`, `UniformBlindVC`, or `IssuerHook` proof bound to (`portalScope`, `classOrBookId`, `expectedPublicCtxHash`, `portDigest48`), returning the `48 B` (`bytes32`, `bytes16`) `DRGLINK/BUS/v1` digest (`SCHEMA_POWERCALL_PORT_V1 = "PWRPORT1"`) directly in the same host transaction.
2. *Offer-Safe Asynchronous Upcall (`powercallSendAsync -> SoonId`, Solana opcode `105`):* Escrows attached native value (`ETH`/`SOL`), allocates a strictly monotonic `SoonId`, mints an outbound `48 B` `DRGLINK/BUS/v1` request port (`SCHEMA_POWERCALL_REQ_V1 = "PWRCALL1"`), and increments the `expiryEra & 63` `ClockWheel` occupancy counter. Later, `fulfillPowercall` (opcode `106`) enforces Zoe offer safety (`delivered >= minReturnFloor`) before releasing escrowed input value to the fulfilling `Lair` relayer. If `currentEra > expiryEra` arrives without fulfillment, permissionless `refundExpiredPowercall` (opcode `107`) preempts fulfillment and returns the escrowed input value to the caller in full.

#manual-table(
  (96pt, 72pt, 124pt, 1fr),
  [*Operation*], [*Solana `SBPFv3`*], [*EVM `DreggPortal`*], [*Membrane Semantics*],
  [Verified Spine Tip], [Opcode `91`], [`rotateSpineTip`], [Upfront PQ validity settlement / chained `DRG/SPINE/ROTATE/v1` root advance.],
  [Sync Port Upcall], [Opcode `104`], [`powercallConsumePort`], [Single-use verified `.zolean`/`pqtlsn`/`VC`/`IssuerHook` `48 B` port read.],
  [Async Upcall], [Opcode `105`], [`powercallSendAsync`], [Escrow native value, allocate `SoonId`, mint `PWRCALL1` port + wheel slot.],
  [Async Fulfillment], [Opcode `106`], [`fulfillPowercall`], [Enforce Zoe `delivered >= minReturnFloor`, pay relayer, retire `SoonId`.],
  [Timeout Refund], [Opcode `107`], [`refundExpiredPowercall`], [Past `expiryEra`, preempt fulfillment and refund caller in full (`O(1)`).],
  [Lair Downcall], [Opcode `108`], [`executeAnchorcall`], [4-verb settlement (`READ_ROOTS`, `BURN_NULLIFIERS`, `EMIT_COMMITS`, `HOST_IO`).],
)

#spec-card(
  "Powercall Bidirectional Host Upcalls (IDreggPortal)",
  tag: "PWRPORT1 / PWRCALL1 · Solana 104..=107 · DreggPortal.bin",
  purpose: [Allow external Solana and EVM smart contracts to consume DreggOS proofs synchronously or dispatch Zoe-offer-safe asynchronous requests bridged into `Lair` `SoonTable`s.],
  inputs: [Sync: `(classOrBookId, expectedPublicCtxHash, portDigest48, proof)`; Async: attached native value, target `Cell`, `minReturnFloor`, `expiryEra`, callback metadata.],
  outputs: [Sync: verified `48 B` `DRGLINK/BUS/v1` digest retired once; Async: monotonic `SoonId` + `48 B` `PWRCALL1` port settled via `fulfillPowercall` or refunded via `refundExpiredPowercall`.],
  law: [(1) Synchronous ports execute strictly once (`pMapConsumedPorts`); (2) Asynchronous requests satisfy Zoe offer safety: either the caller receives `>= minReturnFloor` before `expiryEra` or receives a 100% refund after `expiryEra` (never both, never neither).],
  refusals: [Replayed consumed port, mismatched `portalScope` or `expectedPublicCtxHash`, fulfillment delivering `< minReturnFloor`, fulfillment after `expiryEra`, or refund before `expiryEra`.],
  proof: [Dreggference/Evm/DreggPortal.lean · Dreggference/Evm/VaultRefine.lean · panzk-zkvm/src/anchor_powercall.rs],
)
