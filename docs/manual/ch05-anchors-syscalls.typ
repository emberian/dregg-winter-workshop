#import "_style.typ": *
#import "_diagrams.typ": *

= Ordering anchors and host calls <ch-anchors>

Bob receives two messages from Alice's treasury in `Cell (7, 1)`. One says the stipend falls between 490 and 510 units. The other offers him a note for 500. Bob can combine the first message with a tighter bound as soon as it arrives. To spend the note, he needs a way to settle competing claims on the same input. If Alice disconnects, he also needs the opening and the means to update it. These requirements lead to different interfaces.

== Choosing who orders a turn

Start with the state that two participants can change independently. Imagine each partition receiving a valid spend of nullifier 5, one paying Bob and one paying Carol. A rule that accepts every locally fresh spend accepts both. The union violates exclusivity. This is the precise availability assumption in `live_local_rule_double_spends` in `Layerless/NecessityLaws.lean`. Giving one party exclusive custody in advance changes that assumption. See #link(<appA-lvars-calm-wheels>)[Appendix A] for the connection with monotonic computation.

#manual-table(
  (84pt, 155pt, 1fr),
  [*Ordering tier*], [*What the application must establish*], [*What the recipient can do*],
  [0 · Confluent], [Updates commute and tolerate repetition. The class has no asset delta.], [Merge a narrower `Soonvar` interval. Repeating it leaves the result unchanged. Releasing money on a trigger requires its own authority.],
  [1 · Cohort], [Each turn reads and changes only the participants' state. Disjoint participant sets commute.], [Order treasury turns with the treasury's peers. Retain the agreed checkpoint and the evidence needed for any contested exit. Check for shared balances before treating the grant pool as independent.],
  [2 · Shared], [Competing consumers rely on the same spend order or deadline clock.], [Ask the selected anchor whether an input was consumed and which result survived. Apply the finality rule for that domain.],
)

A local view compatible with times on either side of a deadline cannot decide which side the world is on. Sharing an era supplies the missing observation. Finding a counterparty is another reason to share information. In `rendezvous_strictly_better` a bid at 15 meets an ask at 10 only when the two orders appear together. The example establishes a gain of five from pooling. It leaves the choice of matching protocol open.

== What a Spine checkpoint remembers

`NecessityState` summarizes a Layerless Spine transition with nine fields.

$ (&"tctRoot", "nftRoot", "nftNextFree", "eraRing", "feeExcess", \
   &"height", "cumWork", "weightRegistryRoot", "mortalRing"). $

The commitment tree appends outputs to a Merkle mountain range with a configured capacity up to $2^48$ leaves. Its peaks suffice to extend it. Bob retains his leaf position, opening and spend key, and uses the published additions to update his path. The nullifier tree and mortal buckets record consumption. The era ring pins the tree root and fee excess at each retained era start. `feeExcess` accumulates the signed differences between block load and target. The `Small` and `Large` envelopes carry two and eight slots per side. The height, work and registry fields belong to ordering.

A running `LayerlessSpineHost` also holds the Bushel host, the current chain, accumulator data and proof policy. Applying a block checks its content, work and time against local state, the applicable fees, conservation and authorizations, and the new accumulator roots. Compatible turns can share one proof opening while retaining these individual checks. A receiver starting from an older checkpoint needs the intervening state changes.

#counterexample-box(
  "Same block, different rights",
  [Two test hosts start from one genesis. The first admits a single co-receipt and a four-party batch through the Bushel interface. Both hosts then accept the same block. Their Spine states and Sheetpan cursors agree. The second host can still accept the first co-receipt. Five earlier Bushel log entries explain the difference. For Bob's next spend, recover the journal of the service that actually consumed the input.],
  src: "layerless_spine.rs · standard128_checkpoint_omits_prior_bushel_receipts",
)

=== Admission and recovery on Spined

`panzk-spined` exposes the Bushel and Spine services over framed TCP. A tagged `DRGSPNJ2` journal chains the genesis and ordered mutations. The writer stages a mutation, appends and syncs its frame, then installs the staged host. On reopen it checks the journal, validates a snapshot against its recorded head and replays the tail. A stale or malformed snapshot falls back to a full replay. A journal read error can still stop recovery. A valid older journal can still omit the last payment. Retain the expected head independently.

#manual-table(
  (87pt, 142pt, 1fr),
  [*RPC opcode*], [*What the daemon admits*], [*What to check after a restart*],
  [3, 4, 6, 7], [Signed turn, PayWord voucher, single or batched co-receipt], [Read the Bushel log and the affected tab or vault. A voucher authorizes a cumulative payment. The application checks the service that earned it.],
  [8], [Checkpoint block, optionally with a shared proof], [Compare the tip, state, peaks and spent set. Include earlier direct calls when reconstructing the Bushel history.],
  [17, 18], [Submit or export the latest `SSC1` cursor proof], [Resupply it after restart. Pin the predecessor independently. The step covers eternal insertions and declared fee accounting. The host checks the actual charged fee and turns.],
  [19, 20], [Extend or read a registered application transition], [The cumulative proof survives restart. The registration confers no checkpoint or vault authority.],
)

The private `cap-fold` deployment has its own genesis and admits mutations 3 and 21. Its operator pins the initial Bushel checkpoint, keys, credential and registry roots, grant and signed evidence policy. The node installs the evidence requirement before restoring the checkpoint. A single writer must advance an external head before releasing a response. A failed publication stops acknowledgements and leaves the synced request available for audit. The ordinary command-line loader refuses this genesis.

#example-box("Recovering a delegated payment after a lost response")[
  Before submitting, save `delegation::request_id`, a 50-byte digest of the exact packet. In the local Everyday80 run a delegate settled 350 of 1,000 on tab `(7, 1)`. A retry failed the sequence check. A newly signed request for 351 failed because the earlier approval had been consumed. `Deployment::audit` recovered the original acceptance by its locator and `tab_position` showed 650 remaining and a payee vault balance of zero. The receipt records what the delegate could do at execution. To establish collection, Bob still needs the payout evidence. This deployment used a fixed era and test identities. See `docs/notes/personal-log.md` and #link(<ch-operations>)[Chapter 22].
]

== Stateless gap accumulators and the hierarchical clock wheel

Bob can hold an eternal note for years. Pruning old spends by age would make a spent note usable again. A sorted gap tree keeps open intervals of unspent keys. Inserting `nf` replaces one leaf `(lo, hi)` with `(lo, nf)` and `(nf, hi)`. A prover holding the tree supplies the paths. A validator can check a batch against a Merkle root and the next free index, then commit the result in 48 bytes.

The `StatelessGapAccumulator` keeps a ring of 4,096 insertions. Multiplying 4,096 by 48 gives 192 KiB for the compact digests alone. The Rust records also contain split and snapshot information. `fixed_ram_bytes` measures that implementation. A host retaining the full prover mirror pays for the tree as well.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Left Panel: StatelessGapAccumulator
    rect((0.0, 0.2), (7.55, 5.55), radius: 0.14, fill: rgb("#f5f8fc"), stroke: 0.75pt + rgb("#1f4e78"))
    content((3.77, 5.20), text(size: 8.2pt, weight: "bold", fill: rgb("#163857"))[(a) `StatelessGapAccumulator` (`Eternal`)])
    line((0.3, 4.90), (7.25, 4.90), stroke: 0.4pt + rgb("#c5d5e6"))

    // Before split interval
    content((3.77, 4.55), text(size: 7.3pt, fill: luma(60))[Open a gap containing `lo < nf < hi`])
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
    content((3.77, 1.72), text(size: 7.5pt, weight: "bold")[`48 B` commitment and a ring of split records])
    content((3.77, 1.05), box(width: 6.1cm, align(center, {
      set par(justify: false, leading: 0.40em)
      set text(size: 7.0pt, fill: luma(55))
      [
        Authenticate a retained batch boundary and check each later insertion for `nf`. The ring holds `4,096` insertions.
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
    content((12.55, 0.80), text(size: 7.1pt, weight: "bold", fill: rgb("#1e4d28"))[Process entries due at this tick])
  }),
  caption: [Two retention rules. An eternal insertion changes a persistent root. A timed entry remains in a wheel bucket until its scheduled deadline.],
) <fig-gap-and-wheel>

#example-box("A second spend inside the same old gap")[
  Alice opened `(0x4000, 0x6000)` for `0x5200`. Someone then inserted `0x5000`. The original interval has split, but `0x5200` remains fresh. `verify_non_membership` checks the old opening against a retained batch boundary and scans subsequent insertions for the exact key. It refuses a later insertion of `0x5200`, a snapshot midway through a batch, or one older than the retained history. The freshness check alone produces no updated path. To insert against the new root, roll the witness forward with published batch deltas or fetch a new one.
]

A mortal burn stays live through its expiry era $e$. The validator schedules eviction at $e + 1$. A `HierarchicalClockWheel` has four levels of 64 slots, with strides of 1, 64, 4,096 and 262,144 ticks (@fig-gap-and-wheel). It checks the distance against $64^4$ and handles a boundary crossing even when the deadline is one tick away. Buckets cascade toward level zero. The number of levels bounds moves per entry. Processing a busy bucket still costs work proportional to the entries handled.

A block rejects duplicates across burn classes. An eternal insertion checks live mortal buckets. A mortal insertion checks those buckets and the recent eternal deltas. Once the ring has lost any history, even a fresh mortal spend requires a full eternal mirror matching the Merkle root and next free index. A stateless validator without that mirror refuses the spend. A credential with a short revocation window likewise needs positive renewal once the revocation expires.

== Two-phase per-cell migration

Suppose Alice wants Solana to order the treasury while the grant pool in `Cell (7, 2)` continues on its own anchor. Posting the current commitment on Solana would leave two hosts willing to spend it. The migration model in `PanZk/Bushel/Meta.lean` assigns each cell its own map from ordering domain to epoch and phase. It can represent a moment when *neither* anchor can serve a turn.

#example-box("Moving ordering custody at epoch 4")[
  Freeze `(7, 1)` on `LocalPeer` for Solana at commitment $c_4$. The source refuses further transitions and its finality receipt names the source, target, commitment and epoch. In `migStep` the destination checks that exact receipt against the frozen source and requires its own epoch to be at most 4. It becomes live at $c_4$ with epoch 5. The same receipt is now too old. The sibling's slots have stayed unchanged throughout. Solana here is a label for a `checkpointSpine` domain in the model.
]

#figure(
  sequence-ladder(
    (
      ("Source Anchor", "LocalPeer (epoch 4)", rgb("#eef4fa")),
      ("Alice's Lair #42", "Cell (7, 1) Owner", rgb("#fdf8f2")),
      ("Target Anchor", "Solana (epoch 5)", rgb("#f3f7ee")),
    ),
    (
      ("msg", 1, 0, "1. freezeOnSource(Cell (7,1), Solana)", "Cell (7,2) keeps its own slot"),
      ("note", 0, ".live c_4 -> .frozen c_4 Solana\n(rejects late spends)"),
      ("msg", 0, 1, "2. Emit FinalityReceipt(src, Solana, c_4, 4)", "Pins frozen commitment c_4 & destination"),
      ("msg", 1, 2, "3. activateOnTarget(receipt)", "Check frozen source and epoch"),
      ("note", 2, ".live c_4 at epoch 5\n(receipt retired once)"),
      ("msg", 1, 0, "Late conflicting spend on Source -> REFUSED", "frozen_source_refuses"),
    ),
    col-spacing: 5.2,
    row-step: 0.94,
  ),
  caption: [The modeled migration of the treasury. A destination host must obtain both the frozen state and evidence of source finality.],
) <fig-two-phase-migration>

#invariant-box(
  "At most one live ordering domain",
  [From genesis, `MigInv` preserves one holder, either a live slot or an outstanding frozen handoff. If transitions can be admitted on two domains after the same history, the domains coincide. The argument assumes a consistent view of the source. Liveness requires someone to carry the handoff.],
  src: "PanZk/Bushel/Meta.lean · no_dual_spend_window_across_anchors",
)

In Rust, `BushelHost::activate_on_target` asks a supplied `FinalityOracle`, checks the cell identifiers, epoch, commitment and class compatibility, and refuses to overwrite a live occupant. `CellSnapshot` contains the class and its sequence plus either a tab with sequence and hold flag or a class instance commitment. A returning cell must retain its kind. The source refuses to freeze a cell with an agent or PayWord state.

Before freezing, drain outstanding waits or establish a separate way to restore them. The snapshot omits Alice's archive, keys, grants and pending callbacks. To resume the treasury, restore those objects under the destination policy and show that a late reply cannot spend the old right. See #link(<ch-foreign>)[Chapter 20] for foreign evidence.

== Anchorcall and the host's effect

A Lair requests settlement through four verbs. Each host defines its own encoding and effects.

#spec-card(
  "Local Anchorcall",
  tag: "AnchorPortalHost",
  purpose: [Stage one change on the in-memory Rust portal.],
  inputs: [`AnchorcallFrame`, grouped burn witnesses and a function that checks the pinned kernel and frame digest.],
  outputs: [`BURN_NULLIFIERS` and `EMIT_COMMITS` update the accumulators. `HOST_IO` applies reserve deltas and records an optional signal.],
  law: [`READ_ROOTS` accepts a retained state root with the current era, gap and wheel roots. Flash terms constrain principal and repayment.],
  refusals: [Stale roots or witnesses, duplicate burns, insufficient reserves or failure of the supplied verification function.],
  proof: [panzk-zkvm/src/anchor_powercall.rs · prepare_anchorcall],
)

=== What the treasury publishes

`Lair::anchor_journal` gives the verifier function a concrete job. The application first verifies a suffix of operations (#link(<ch-semvm>)[Chapter 6]) and chooses whether to publish it. The Lair rechecks the checkpoint under exclusive access. It derives the kernel from the registration, Lair, principal and signer, then constructs the exact frame it will authorize.

+ Burn the eternal nullifier derived from the kernel and previous checkpoint pin. Two competing choices from that pin meet at the same nullifier.
+ Append a commitment to the kernel and new pin. Put the new pin in `da_payload_root`. Leave `HOST_IO` empty.
+ Check the kernel and frame digest against that decision. Sign the latch entry before committing the staged changes. A failed signature leaves the old checkpoint usable.

An observer with the prior latch head, next sequence, signer and observed portal roots can use `JournalObservation::confirms` to check the Lair's decision. The example authorizes no withdrawal. Recovery in the test restarts the application receiver while the portal and Lair stay live. Persisting all three together requires additional storage guarantees.

=== Chain portals and tip changes

#manual-table(
  (78pt, 1fr, 1fr),
  [*Operation*], [*EVM · `DreggPortal`*], [*Solana · Spine vault*],
  [Downcall], [`executeAnchorcall` compares all four pinned fields, verifies one nullifier, records optional commitment and signal, and can send ETH from the reserve.], [Opcode 108 requires the finalized height and binds the vault's finalized tip, supplied roots, recipient and amount into the verified statement. It creates a payout marker and can send lamports above the reserved outbox liability.],
  [Tip change], [`rotateSpineTip` loads the previous tuple from storage. It verifies the scoped transition under `vkKernel`, writes the next tuple and emits the batch data root, outbox root and reserve delta.], [Opcode 91 consumes one verified whole-tip stage under an admitted key. It checks the preceding tip and agent state roots. Paying tips debit the source domain cap.],
)

Both chain downcalls leave the pinned tip in place. The EVM rotation reports its reserve delta as event data. On Solana the program checks the verification key against its registry. The admitted relation must justify the supplied roots against the finalized tip. The statement domains are `DRG/ANCHORCALL/FRAME/v1` locally, `DRG/ANCHORCALL/EVM/v1` on the EVM and `DRG/ANCHORCALL/SOL/v2` on Solana.

#counterexample-box(
  "Starting a rotation on another branch",
  [A valid transition from a foreign predecessor cannot justify overwriting the treasury's current head. The EVM statement `DRG/SPINE/ROTATE/v1` includes the stored predecessor, portal scope, kernel, next tuple and batch fields. In the state model `rotate_chained` assumes a sound verifier and an injective statement hash. Under those assumptions the attested predecessor must be the stored one.],
  src: "Dreggference/Evm/DreggPortal.lean · VaultRefine.lean",
)

== Powercall and the right to answer

A host sends a *Powercall* into the Lair. The receiver decides whether the request may run. In synchronous mode a caller wants to consume a certified result now. In asynchronous mode it reserves a callback, possibly with value attached, and awaits evidence.

=== Synchronous consumption

The Rust registry recognizes `Zolean`, `Pqtlsn`, `UniformBlindVc` and `IssuerHook`. Registration trusts the issuer to check the proof. The portal rejects zero fields and indexes the result by class or book and public context. Consumption returns the 48-byte digest and permanently retires that key. EVM `powercallConsumePort` and Solana opcode 104 include the digest itself and host scope in their replay keys. Each calls its configured verifier or consumes a verified stage. For a right that must be exercised once across several valid answers, enforce consumption of the original request as well.

#example-box("Consuming the Catena reply once")[
  For the parked calls in #link(<ch-soonvars>)[Chapter 4], `powercall_evidence.rs` retains a `Pin` with a target, a 50-byte form digest and a 32-byte context binding host and handler. With `Target::bytes` these fields total 140 bytes. Even an indexed cell uses an eight-byte Bushel ID and a 50-byte object name. The issuer checks the proof for that exact form before registering an `IssuerHook`. The receiver reconstructs the expected `PWRPORT1` digest from its parked answer.

  Delivery first consumes the port on a copy. The receiver resumes a copy of the host under the live handler, checks the old and new memory roots and requires empty asset deltas. Only then does it install both copies. A failed resume leaves the port available. A stale host sharing the same live portal cannot consume the successful reply again.
]

=== Asynchronous fulfillment and expiry

#manual-table(
  (78pt, 1fr, 1fr),
  [*Host*], [*Open and fulfill before expiry*], [*At or after expiry*],
  [Rust portal], [Allocate `SoonId`, commit the request under `PWRCALL1` and debit the attached balance. A supplied verifier checks the response. The model credits the callback and releases escrow to the target.], [`advance_era` processes due entries and stages refunds of pending amounts to the original callers. The caller must advance the clock successfully.],
  [EVM], [`powercallSendAsync` allocates an ID and holds ETH. `fulfillPowercall` forwards the fulfiller's value to the callback and the escrow to the fulfiller.], [Anyone may call `refundExpiredPowercall` once the pinned era reaches expiry. The slot counter tracks occupancy. A transaction must return the ETH to the caller.],
  [Solana], [Opcode 105 uses a supplied ID and creates an escrow account under the vault. Opcode 106 checks the stage and sends lamports from the fulfiller to the callback, closing escrow to the fulfiller.], [Opcode 107 checks the current slot and closes the escrow to its recorded caller. Keep the vault, account and request digest with the ID.],
)

All three require a pending request, time strictly below expiry and delivery of at least the requested floor. The fulfillment statement must tie the ID, original request digest, response digest and delivered amount together. The Rust request uses a salted bus commitment. Both chain implementations derive 48 bytes with their own scoped Keccak encodings. Compare the complete value under the correct scheme. A refund right still depends on clock progress, inclusion and successful delivery.

== Following an externally funded Powercall

The named SOL-to-ETH rehearsal uses a local Powercall with zero attached and returned amounts. A strict origin program holds the SOL. The Lair remembers which outcome the owner asked it to observe. Crediting the callback with a second spendable payment would duplicate that obligation.

+ Start with the signed terms and funding pin from #link(<ch-soonvars>)[Chapter 4]. Recover the original 48-byte request port from the approval and compare the funded reservation with that order.
+ The original callback expires at local era 13. At 15 a replacement controller attaches another observation. Only the wait changes. The funded order retains its original port.
+ Check the historical evidence and actual terminal account. A local timeout alone says nothing about the right to a chain refund.
+ Resolve the callback for the active request. In `lair/continuation.rs` the local Anchorcall burns a nullifier derived from the original funding pin. It commits to the outcome, account and response, and records a public signal. Replacing the callback does not replenish the funding right.

In the paid branch, a new browser recovered a 1,588-byte opening from the settled reservation. With its wallet key and the 596-byte order it withdrew 100 wei from the local vault. The test used LiteSVM, Osaka Anvil, a trusted bank and an injected checkpoint. A refund ran on a separate fork. See `docs/notes/solana-exit.md` and #link(<ch-browser>)[Chapter 19].
=== Recovering the decision

Two controllers can both hold valid copies of the last image. If the signer disappears after choosing a message, which controller may finish it? The local `publish_successor` service puts one choice at a name derived from the kernel and predecessor. The candidate belongs in the record, outside that name. All writers must share a trusted directory supporting atomic creation by hard link and directory sync. A repeat of the same choice yields `Replay`. A different candidate gets a conflict with the winner. Copying the directory can fork the decision.

In a separate personal continuation experiment, the executor saves the selected draft before signing. A holder with a narrowly scoped grant can ask the controller to finish that draft with the executor’s key. The bank has already decided the result. The holder cannot substitute another payout or start a new order. Separately, an encrypted recovery image with two data shards and one parity shard survived loss of one store. Recovery still needed the protected key, trusted manifest digest and fresh publication heads. This experiment used local processes and test credentials.

#manual-table(
  (109pt, 1fr, 1fr),
  [*Returning party*], [*Retain independently*], [*Check before acting*],
  [Controller], [Policy, enrollment, approval and funding pin], [Recover the chosen message and terminal digest. Reconcile a lost reply before considering a new request.],
  [Recipient], [Wallet key, exact order and access to the settled reservation], [Recover the output position and opening. Check the current root and whether the output has since been spent.],
  [Service worker], [Voucher and collection request, private wallet material, trusted ledger head], [Verify the payment, consumed input and actual unspent outputs. A service can remain open after the other order is refunded.],
)

In `docs/notes/personal-departure.md` a ten-unit service deposit produced outputs of six and four on a separate private ledger. A signed parent index lets the returning owner find both children. Each ledger still decides its own payment. For Alice's treasury the corresponding test is to take Alice offline and let Bob recover and spend his stipend while the grant pool continues. That full scenario remains a proposed acceptance test.
