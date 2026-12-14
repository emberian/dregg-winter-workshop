#import "_style.typ": *
#import "_diagrams.typ": *

= Ordering anchors and host calls <ch-anchors>

Chapters 2 through 4 showed how `Lair`s, `Bushel`s, and `Soonvar<T>`s execute private state transitions and pipelined capability dataflow without touching a blockchain. This chapter addresses the boundary where a shared public ledger genuinely becomes unavoidable: which obligations provably require consensus, how little state an ordering anchor needs to keep, how a live `Cell` migrates safely from one anchor to another, and what bidirectional syscall ABI connects external chains to DreggOS.

== Ordering tiers and NecessityState

Hellerstein's CALM theorem (#link(<appA-lvars-calm-wheels>)[Appendix A.4]) proves that a distributed computation can converge without coordination if and only if it is logically monotonic. Non-monotonic checks—most notably asking *"has this bearer note never been spent before?"* across strangers—cannot be decided safely by purely local rules (`live_local_rule_double_spends`). DreggOS therefore classifies every transition into one of three ordering tiers:

#manual-table(
  (84pt, 108pt, 1fr, 78pt),
  [*Tier*], [*Ordering domain*], [*Formal characterization and workloads*], [*Chain touches*],
  [*Tier 0*\ _Order-free_],
  [`ConfluentClass`\ (`@confluent`)],
  [Operations carrying a Lean `IConfluentStep` proof (zero asset deltas, commutativity, idempotence). Replicas receiving calls in any order with any multiplicity converge identically. Covers `.zolean` proofs, `pqtlsn` web attestations, verified AI outputs, and `Soonvar` `LVar` narrowing.],
  [`0`],
  [*Tier 1*\ _Cohort_],
  [`localPeer` /\ Bonded cohort],
  [Turns confined to a disjoint participant footprint commute globally. Off-spine peer sessions execute arbitrarily many turns locally and settle in one folded receipt. Unanimous cohort signatures prevent forks whenever at least one member is honest; contested exits progress unilaterally from the last unanimous checkpoint.],
  [`0` per turn\ (`1` to settle)],
  [*Tier 2*\ _Stranger cut_],
  [`NecessityState`\ Anchor],
  [Provably irreducible common-knowledge obligations: (1) stranger double-spend exclusivity (`nf_exclusivity_not_iconfluent`), (2) causal timeouts (`no_local_deadline_decider`), and (3) open anonymous order-matching rendezvous (`rendezvous_strictly_better`).],
  [`1` per linear\ stranger cut],
)

=== Minimal pruned anchor state

Because validators never execute application code or store user memory, the shared Layerless Spine maintains only a minimal nine-field root tuple called `NecessityState`:
$ (&"tctRoot", "nftRoot", "nftNextFree", "eraRing", "feeExcess", \
   &"height", "cumWork", "weightRegistryRoot", "mortalRing"). $

Output commitments append into a Merkle Mountain Range (`tctRoot`, supporting up to $2^(48)$ notes) where validators retain only the logarithmic peaks while note owners roll witnesses forward. Output nullifiers are derived reorg-invariantly from the first input nullifier and output slot index—$rho_j = H("RHO" || "nf"_("in",0) || j)$ and $"nf" = H("NF" || "nk" || rho_j)$—so chain reorganizations never invalidate derived nullifiers. Transaction envelopes use two fixed silhouettes (`small` = 2 legs, `large` = 8 legs) with era-pinned burned fees whose signed `feeExcess` telescopes path-independently. Because mortal expiry horizons must appear in the clear for timing-wheel routing, coarse quantization (`DEFAULT_MORTAL_BUCKET_STRIDE = 16`, capping live mortal buckets to at most `5`) preserves anonymity-set thickness.

== Stateless gap accumulators and the hierarchical clock wheel

Every nullifier burned on a DreggOS anchor carries a `NullifierClass`—either `Eternal` (permanent bearer notes that may be spent years later) or `Mortal(expiryEra)` (time-bounded authorities, promises, powercalls, and revocation notices)—checked against one global cross-namespace exclusion predicate on each portal.

How should validators store spent nullifiers without unbounded RAM growth? Consider two naive designs that fail. Storing every spent eternal hash in a validator-resident hash table forces validator memory to grow linearly forever. Trying to prune eternal nullifiers by rotating them into per-epoch archives is even worse: once an older archive rotates out, an adversary can wake up an old spent eternal note and spend it a second time.

DreggOS keeps validator storage bounded in constant space by pairing two stateless data structures (@fig-gap-and-wheel):

For `Eternal` nullifiers, *`StatelessGapAccumulator`* (`SortedGapTree`) partitions the key space $(0, "MAX")$ into sorted disjoint open intervals `(lo, hi)`. A client proves that `nf` has never been spent by supplying a Merkle opening to the unique leaf `(lo, hi)` with `lo < nf < hi`; burning `nf` splits that interval atomically into `(lo, nf)` and `(nf, hi)`. Validators store only a `48 B` root plus a `192 KiB` ring buffer of the last `4,096` gap-split deltas: a client whose proof was built against a slightly stale `root_(t-j)` fast-forwards soundly whenever `nf` does not collide with those `j` recent deltas (`stateless_delta_ring_fastforward_sound`).

For `Mortal` nullifiers, a Varghese `4 × 64` *`HierarchicalClockWheel`* (#link(<appA-lvars-calm-wheels>)[Appendix A.4]) spans $64^4 = 16,777,216$ eras in constant per-tick work. Level and slot indices are chosen by XOR-MSB routing guarded explicitly against $2^(24)$ epoch wraparound. Higher levels cascade downward only when $64^L divides t$, lowering an item at most three times ($O(1)$ amortized work). Once the clock passes a Level-0 slot, its entire bucket evicts to `0 B` in $O(1)$ time. Because an evicted Wheel-0 revocation occupies zero bytes, `UniformBlindVC` credentials pair `32 B` positive era-heartbeat leases with 1-era Wheel-0 emergency revocations (`positive_lease_non_amplification_and_wheel_eviction_sound`), ensuring an expired revocation entry can never resurrect a revoked credential.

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

#counterexample-box(
  "Three accumulator expiry bugs refuted",
  [`StatelessGapAndClockWheel.lean` constructs concrete counterexamples for three subtle pruning mistakes: (1) rotating eternal nullifiers into separate per-epoch archives lets a previously spent eternal note replay after archive rotation; (2) unguarded XOR-MSB timing-wheel routing wraps incorrectly across $2^(24)$-era epoch boundaries; and (3) omitting positive era-heartbeat leases allows an evicted Wheel-0 revocation to resurrect a revoked credential.],
  src: "Dsig/Spine/StatelessGapAndClockWheel.lean",
)

#example-box("Fast-forwarding a slightly stale StatelessGapAccumulator witness")[
  Suppose Alice's browser `Lair #42` proves non-membership of an eternal note nullifier `nf = 0x5200` against `root_(t-2)`, opening the sorted gap leaf `(0x4000, 0x6000)`. While Alice's proof is in flight over `dregg-onion`, two unrelated strangers spend `nf_a = 0x1100` (splitting `(0x0000, 0x4000)` at block `t-1`) and `nf_b = 0x7800` (splitting `(0x6000, 0xFFFF)` at block `t`), advancing the validator's pinned root to `root_t` and pushing both deltas into the `4,096`-entry `192 KiB` ring buffer.
  - *Honest disjoint spend:* The validator scans the `j = 2` ring deltas since `root_(t-2)`, checks `0x1100 ∉ [0x4000, 0x6000]` and `0x7800 ∉ [0x4000, 0x6000]` (and `nf ∉ {0x1100, 0x7800}`), and fast-forwards Alice's proof soundly without forcing her browser to regenerate a ZKP!
  - *Conflicting spend:* Had block `t-1` burned `0x5200` (or split `(0x4000, 0x6000)` at `0x5000`), the delta-ring scan detects the overlap in $O(j)$ time and rejects the stale witness immediately.
]

== Two-phase per-cell migration

No `Cell` is tied permanently to a single anchor. Because live ordering custody is stored per-cell in `CellAnchorRecord = (cellId, anchorDomain, epoch, phase)` (`AnchorPhase ∈ {idle, live c, frozen c to}`) rather than on class-level `MetaState`, migrating `Cell (7, 1)` never stalls sibling `Cell (7, 2)` of the same `Bushel #7` (`multiCell_freeze_preserves_siblings`).

Why can a cell not migrate in a single phase by simply posting its latest state commitment on the destination chain? Suppose Alice tries to move `Cell (7, 1)` from `LocalPeer` (or the Layerless Spine) to Solana without freezing the source first. Both anchors briefly hold `.live c_0`, creating a dual-spend window in which Alice can spend `500` units of `AssetId = 7` on the source anchor while simultaneously spending the same `500` units on Solana (`one_phase_migration_double_spends`).

Safe migration therefore proceeds in two phases (@fig-two-phase-migration). In Phase 1, the cell's controller invokes `freezeOnSource src to` on the source anchor, transitioning `.live c -> .frozen c to` at the current `epoch` and immediately rejecting any subsequent state transition (`frozen_source_refuses`). Once frozen, `src` emits a verifiable `FinalityReceipt = (src, to, c, epoch)` committing to the frozen state `c` and destination `to`. In Phase 2, the destination anchor runs `activateOnTarget r`: it verifies `r` against `src`'s finality, checks `(w to).epoch <= r.epoch` and slot vacancy on the destination `Lair`, advances to `⟨r.epoch + 1, .live c⟩`, and retires `r` once (`receipt_single_use`).

#example-box("Migrating Alice's Cell (7, 1) to Solana while Cell (7, 2) stays live")[
  At `epoch = 4`, Alice's treasury `Cell (7, 1)` operates on `LocalPeer` while her sibling grant pool `Cell (7, 2)` (also an instance of `Bushel #7`) accepts regular payouts on the Layerless Spine. To plug `Cell (7, 1)` into Solana DEX liquidity, Alice submits `freezeOnSource(Cell (7, 1), Solana)` at `epoch = 4`. The source transitions `Cell (7, 1)` to `.frozen c_4 Solana` and emits `FinalityReceipt(LocalPeer, Solana, c_4, 4)`; any late turn sent to `Cell (7, 1)` on `LocalPeer` is rejected immediately. Alice submits the receipt to Solana's portal, activating `Cell (7, 1)` at `epoch = 5` with `.live c_4`. Throughout both phases, `Cell (7, 2)`'s independent `CellAnchorRecord` stays `.live` on the Spine without missing a single turn.
]

#figure(
  sequence-ladder(
    (
      ("Source Anchor", "LocalPeer (epoch 4)", rgb("#eef4fa")),
      ("Alice's Lair #42", "Cell (7, 1) Owner", rgb("#fdf8f2")),
      ("Target Anchor", "Solana (epoch 5)", rgb("#f3f7ee")),
    ),
    (
      ("msg", 1, 0, "1. freezeOnSource(Cell (7,1), Solana)", "Controller auth; sibling Cell (7,2) stays live"),
      ("note", 0, ".live c_4 -> .frozen c_4 Solana\n(rejects late spends)"),
      ("msg", 0, 1, "2. Emit FinalityReceipt(src, Solana, c_4, 4)", "Pins frozen commitment c_4 & destination"),
      ("msg", 1, 2, "3. activateOnTarget(FinalityReceipt)", "Verifies finality, epoch <= 4, & vacant slot"),
      ("note", 2, ".live c_4 at epoch 5\n(receipt retired once)"),
      ("msg", 1, 0, "Late conflicting spend on Source -> REFUSED", "frozen_source_refuses (0 dual-spend window)"),
    ),
    col-spacing: 5.2,
    row-step: 0.94,
  ),
  caption: [Two-phase per-cell cross-anchor migration (`migStep`). Freezing the source before emitting `FinalityReceipt` eliminates any dual-spend window across anchors while leaving sibling `Cell (7, 2)` of `Bushel #7` uninterrupted.],
) <fig-two-phase-migration>

#invariant-box(
  "Zero dual-spend window across anchors",
  [Starting from `genesisWorld d_0 c_0` and applying any finite sequence of `MigEvent`s (`transition`, `freezeOnSource`, `activateOnTarget`) in any order, `MigInv` holds inductively: at most one anchor holds a live cell at any instant, and no anchor has observed a higher epoch. Two distinct anchors `d_1 != d_2` can therefore never simultaneously admit conflicting transitions.],
  src: "PanZk/Bushel/Meta.lean (no_dual_spend_window_across_anchors, multiCell_freeze_preserves_siblings)",
)

#counterexample-box(
  "One-phase migration double-spends, while per-cell freezes preserve siblings",
  [Constructively activating a target anchor without first freezing the source leaves both anchors in `.live c_0`, admitting simultaneous conflicting transitions from the same state (`one_phase_migration_double_spends`). Conversely, freezing `Cell (7, 1)` leaves sibling `Cell (7, 2)` and class descriptor `Bushel #7` completely live and unaffected.],
  src: "PanZk/Bushel/Meta.lean",
)

== Bidirectional host calls: Anchorcall, RotateStmt, and Powercall

External chains—the Layerless Spine, Solana `SBPFv3`, and Ethereum Cancun EVM (`DreggPortal.bin`, authored single-source in Lean 4 `EvmDsl` and refined against `Jaune`)—interact with DreggOS `Lair`s through one narrow symmetric membrane (`IDreggPortal`): *`Anchorcall`* downcalls (`Lair -> Anchor`), chained *`RotateStmt`* tip updates, and *`Powercall`* upcalls (`Host Contract -> DreggOS`).

=== Downcalls and chained root rotation

Every settlement frame sent from a `Lair` to an anchor (`EXECUTE_ANCHORCALL`, Solana opcode `108`; `executeAnchorcall` on `DreggPortal.bin`) executes four verbs checked against the portal's pinned `vkKernel`:
- `READ_ROOTS`: asserts that the frame's `(era, stateRoot, eternalGapRoot, mortalWheelRoot)` match the portal's pinned roots. An `Anchorcall` reads pinned roots and never mutates them.
- `BURN_NULLIFIERS`: checks and burns eternal or mortal nullifiers against one portal-wide global exclusion namespace.
- `EMIT_COMMITS`: records newly emitted output commitments together with a `32 B` `daPayloadRoot`.
- `HOST_IO`: settles signed native/token balance deltas, optional atomic flash-loan sandwiches (`lockKey`, borrow/repay bounds), and `32 B` public PTLC signal digests.

Advancing a portal's pinned roots requires special care. Suppose a naive `rotateSpineTip` entrypoint accepted both `(prevRoots, nextRoots)` from caller calldata and checked a validity proof from `prevRoots` to `nextRoots`. An attacker could build a completely valid proof advancing some *foreign* genesis root `prev != cur` to an attacker-chosen `next`, submit it, and overwrite the portal's pinned state!

Stateful portals (`rotateSpineTip` on `DreggPortal.bin`; upfront verified settlement opcode `91` `SETTLE_SPINE_TIP_VERIFIED` on Solana) close that attack completely: `rotateSpineTip` never reads previous roots from calldata. Instead, it `SLOAD`s `(prevEra, prevStateRoot, prevGapRoot, prevWheelRoot)` straight from contract storage, hashes them together with `(nextEra, nextStateRoot, nextGapRoot, nextWheelRoot, batchDaRoot, outboxRoot, reserveDelta)` under `"DRG/SPINE/ROTATE/v1"`, verifies the kernel proof via `proofVerifier.verifyReceipt`, checks `nextEra >= prevEra` and `nextStateRoot != 0`, and atomically executes `SSTORE(next*)`.

#spec-card(
  "Anchorcall downcall and chained RotateStmt tip transition",
  tag: "DRG/ANCHORCALL/FRAME/v1 · DRG/SPINE/ROTATE/v1",
  purpose: [Settle linear stranger cuts against pinned anchor roots (`Anchorcall`), and advance pinned anchor roots along a cryptographically chained state trajectory (`RotateStmt`).],
  inputs: [`AnchorcallFrame` (`READ_ROOTS`, `BURN_NULLIFIERS`, `EMIT_COMMITS`, `HOST_IO`) + kernel proof; or `rotateSpineTip` next-root tuple + proof bound to `SLOAD`ed `(prevEra, prevStateRoot, prevGapRoot, prevWheelRoot)`.],
  outputs: [Burned global nullifiers, recorded commits and PTLC signals, host token/ETH outflows; or atomically `SSTORE`d `(nextEra, nextStateRoot, nextGapRoot, nextWheelRoot)` on valid `RotateStmt`.],
  law: [(1) `Anchorcall` never mutates pinned roots; (2) `rotate_chained` and `rotate_two_steps_chain` prove every accepted rotation proof started from the roots left pinned by the preceding step, with `prevEra <= nextEra` and `nextStateRoot != 0`.],
  refusals: [Mismatched `vkKernel`, foreign or stale `READ_ROOTS`, duplicate/spent nullifier, zero `nextStateRoot`, backwards `nextEra < prevEra`, insufficient reserve, or re-entry (`EIP-1153` `TSTORE` mutex).],
  proof: [Dreggference/Evm/DreggPortal.lean · Dreggference/Evm/VaultRefine.lean (dreggPortal_refine_entered, rotate_chained, rotate_two_steps_chain)],
)

#counterexample-box(
  "Unchained root rotation accepts foreign previous roots",
  [`VaultRefine.lean` proves constructively that omitting the currently stored `prev` roots from a portal's rotation statement lets a valid proof constructed from a foreign state `prev != cur` overwrite the portal's pinned `cur` roots. Packing the `SLOAD`ed `prev` tuple directly into `"DRG/SPINE/ROTATE/v1"` (`rotateStep`) rejects every foreign proof.],
  src: "Dreggference/Evm/VaultRefine.lean",
)

=== Host upcalls

External host smart contracts—such as Solidity vaults on Ethereum or Solana `SBPFv3` programs—call into DreggOS through two symmetric `Powercall` modes (Solana opcodes `104..=107`, EVM `DreggPortal.bin` entrypoints).

Synchronous port consumption (`powercallConsumePort`, Solana opcode `104`) verifies and retires a single-use `.zolean`, `pqtlsn`, `UniformBlindVC`, or `IssuerHook` proof bound to `(portalScope, classOrBookId, expectedPublicCtxHash, portDigest48)`, returning the `48 B` (`bytes32`, `bytes16`) `DRGLINK/BUS/v1` digest (`SCHEMA_POWERCALL_PORT_V1 = "PWRPORT1"`) inside the same host transaction.

Offer-safe asynchronous upcalls (`powercallSendAsync -> SoonId`, Solana opcode `105`) apply Agoric Zoe offer safety (#link(<appA-captp>)[Appendix A.3]) across the chain boundary. The host contract escrows attached native value (`ETH` or `SOL`), allocates a monotonic `SoonId`, mints an outbound `48 B` `DRGLINK/BUS/v1` request port (`SCHEMA_POWERCALL_REQ_V1 = "PWRCALL1"`), and increments the `expiryEra & 63` `ClockWheel` counter. When a `Lair` relayer later calls `fulfillPowercall` (opcode `106`), the portal checks `delivered >= minReturnFloor` before releasing the escrowed input to the relayer. If `currentEra > expiryEra` arrives unfilled, permissionless `refundExpiredPowercall` (opcode `107`) preempts fulfillment and returns 100% of the escrowed input value to the caller.

#manual-table(
  (96pt, 72pt, 124pt, 1fr),
  [*Operation*], [*Solana `SBPFv3`*], [*EVM `DreggPortal`*], [*Membrane semantics*],
  [Verified spine tip], [Opcode `91`], [`rotateSpineTip`], [Upfront PQ validity settlement / chained `DRG/SPINE/ROTATE/v1` root advance.],
  [Sync port upcall], [Opcode `104`], [`powercallConsumePort`], [Single-use verified `.zolean`/`pqtlsn`/`VC`/`IssuerHook` `48 B` port read.],
  [Async upcall], [Opcode `105`], [`powercallSendAsync`], [Escrow native value, allocate `SoonId`, mint `PWRCALL1` port + wheel slot.],
  [Async fulfillment], [Opcode `106`], [`fulfillPowercall`], [Enforce Zoe `delivered >= minReturnFloor`, pay relayer, retire `SoonId`.],
  [Timeout refund], [Opcode `107`], [`refundExpiredPowercall`], [Past `expiryEra`, preempt fulfillment and refund caller in full (`O(1)`).],
  [Lair downcall], [Opcode `108`], [`executeAnchorcall`], [4-verb settlement (`READ_ROOTS`, `BURN_NULLIFIERS`, `EMIT_COMMITS`, `HOST_IO`).],
)

#spec-card(
  "Powercall bidirectional host upcalls (IDreggPortal)",
  tag: "PWRPORT1 / PWRCALL1 · Solana 104..=107 · DreggPortal.bin",
  purpose: [Allow external Solana and EVM smart contracts to consume DreggOS proofs synchronously or dispatch Zoe-offer-safe asynchronous requests bridged into `Lair` `SoonTable`s.],
  inputs: [Sync: `(classOrBookId, expectedPublicCtxHash, portDigest48, proof)`; Async: attached native value, target `Cell`, `minReturnFloor`, `expiryEra`, callback metadata.],
  outputs: [Sync: verified `48 B` `DRGLINK/BUS/v1` digest retired once; Async: monotonic `SoonId` + `48 B` `PWRCALL1` port settled via `fulfillPowercall` or refunded via `refundExpiredPowercall`.],
  law: [(1) Synchronous ports execute once (`pMapConsumedPorts`); (2) Asynchronous requests satisfy Zoe offer safety: either the caller receives `>= minReturnFloor` before `expiryEra` or receives a 100% refund after `expiryEra` (never both, never neither).],
  refusals: [Replayed consumed port, mismatched `portalScope` or `expectedPublicCtxHash`, fulfillment delivering `< minReturnFloor`, fulfillment after `expiryEra`, or refund before `expiryEra`.],
  proof: [Dreggference/Evm/DreggPortal.lean · Dreggference/Evm/VaultRefine.lean · panzk-zkvm/src/anchor_powercall.rs],
)
