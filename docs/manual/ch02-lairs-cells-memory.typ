#import "_style.typ": *
#import "_diagrams.typ": *

= Lairs and spatial memory <ch-lairs>

Bob has lost the treasury's reply. If Alice goes offline too, what can he
still recover? Which records would convince a replacement host that the
treasury has already paid? Start by drawing the boundary of Alice's *Lair*,
the private execution home that holds her objects, checks calls and remembers
unfinished work. Some of its state can be shown to Bob as a short commitment.
Somebody still has to keep the state that opens that commitment.

== Inside a Lair

The Rust Bushel host addresses a *Cell* by `(BushelId, InstanceId)`.
Alice's treasury `(7, 1)` and grant pool `(7, 2)` share a class but can
have different states and ordering domains. The host embeds the numeric
index in a 50-byte `ObjectName` to form the target used in Lean.
`Bushel/Lair.lean` records a kind, class key, controller, memory root,
epoch and possible migration destination per cell. A tab, class instance,
peer cohort and agent all draw from the same address space. Once the treasury
occupies `(7, 1)`, opening a tab there fails even if the tab table is empty.

The Rust `Lair` in `panzk-zkvm/src/lair.rs` puts several components under
one caller's control. Follow the owner of each fact when saving a machine.

#manual-table(
  (93pt, 154pt, 1fr),
  [*Component*], [*Question it answers*], [*State to account for*],
  [`CapTpVat`], [What can Bob invoke remotely?], [Exports, local slots, vat cells and the capabilities passing across a call. Supply the live membrane registry too.],
  [`BushelHost`], [What turn may the object accept?], [Class tables, object state, grants, spent approvals, agent waits and the host log. Restore under the right deployment.],
  [`SoonTable`], [Which requests can still resolve?], [Headers, bounds, dependencies and settled identifiers. Some applications reconstruct them by replay.],
  [Pool5 ledger], [What value did this local turn consume or create?], [An optional ledger with its own funded state and replay checks. Holders keep private spending witnesses.],
  [Streams and triggers], [Which events has a subscriber processed?], [Event history, filters and subscriber cursors.],
  [`BeltLatch`], [Which messages did this Lair sign in order?], [Signed entries and a separately trusted current tip.],
)

The numeric `LairId` selects a home. Peers need a trusted binding to its key
and deployment. A component checkpoint covers only its own format. In
particular, moving a `CellSnapshot` carries the class and its sequence, with
optional tab state or an instance commitment. It leaves out the vat, private
pages and outstanding callbacks. Drain the work or arrange a separate
verified handoff before relying on a move (#link(<ch-anchors>)[Chapter 5]).

== From a handle to a debit

Suppose Bob holds an attenuated `SwissCap` under membrane $m_1$ and scoped
to balance prefix `[0, 1]`. A membrane is a revocable
boundary carried by references crossing it (#link(<appA-captp>)[Appendix A]).
The Rust vat looks up the 32-byte Swiss number and checks the port against
its retained salt. The export names a vat-local cell number as well as the
target. The vat combines the stored and presented membrane stacks, checks
their liveness, and checks the operation and prefix against the export and
the operation against its backing local slot. Capabilities listed as arguments
must already carry the required membranes. The vat wraps the capabilities
listed for return in the effective stack.

In the Lean rule `Lair.invokeSwissCap`, the authorization context must also
name this target and match the exported grant. The rule retires the
third-party approvals used by the call (@fig-lair-cspace). A perfectly formed
handle missing from the export table fails. A grant for the sibling grant pool
cannot stand in for the treasury's grant.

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
        `DrgLinkPort`, `AuthCtx`\
        and discharges
      ]
    ],
    node((1, 0), fill: rgb("#fbf5ec"), inset: 6pt, corner-radius: 4pt, width: 106pt)[
      #set par(justify: false, leading: 0.42em)
      *Membrane Stack*\
      #text(size: 7.3pt)[
        `MembraneRegistry`\
        Check liveness of\
        every membrane
      ]
    ],
    node((2, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 120pt)[
      #set par(justify: false, leading: 0.42em)
      *Host `Lair` CSpace*\
      #text(size: 7.3pt)[
        1. `lair.exports` lookup\
        2. Match target\
        3. `RegionScope` check\
        4. Retire approvals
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
      *Admitted call*\
      #text(size: 7.3pt)[
        Keep updated Lair\
        and consumed keys\
        for the next call
      ]
    ],
    edge((2, 0), (2, 1), "->", stroke: 0.85pt + rgb("#2f6b3c"), label: text(size: 7.1pt, fill: rgb("#2f6b3c"))[admit]),
  ),
  caption: [The admission rule in `Lair.lean`. A successful check updates the spent approvals. Executing a method and signing a receipt are further steps.],
) <fig-lair-cspace>

In Rust, `invoke_exported_cap` gives a supplied function the whole mutable
vat cell. The function must respect the declared prefix. Its ordinary result
bypasses the wrapping step, so list returns separately.
The application must still relate the operation, prior state, payee and
amount to the Bushel call and to any ledger turn. A permit to invoke
withdrawal says little about whether a particular withdrawal has settled.
#link(<ch-bushels>)[Chapter 3] follows a delegated call across a lost reply.

#spec-card(
  "Local Pool5 settlement",
  tag: "Lair::settle_pool5_cell_turn",
  purpose: [Stage an authorized value change and sign its outbound record.],
  inputs: [An attached ledger, value port, `AuthorizedCellTurn`, input witnesses, bus salt, signer and optional notification stream.],
  outputs: [The latch signs a digest of the bus commitment, journal head and post-state commitment. The Lair commits the prepared turn and optionally appends an event.],
  refusals: [A missing ledger, failed preparation or failed latch signature leaves the turn uncommitted. The Lair checks stream sequence capacity before signing.],
  law: [This ordering protects the in-memory operation. An external signer can still lose its reply after signing. Durable recovery requires a decision about the exact message that may be retried.],
)

== Opening a small part of private memory

A `PrefixRadixUmem` tree names regions by paths of bits. A zero selects the
left child and a one selects the right. Paths are *disjoint* when they diverge
at some bit. Thus `[0, 1]` is disjoint from `[1]` and overlaps its ancestor
`[0]`. The Rust implementation shares unchanged branches and caches their
50-byte roots. A leaf commits to one region.

#manual-table(
  (113pt, 125pt, 1fr),
  [*Region*], [*Committed data*], [*Use*],
  [`RwTwistPage`], [Size and page commitment], [An exclusive page of mutable memory.],
  [`RoShoutPage`], [Size and table commitment], [Read-only tables. Two views can share the same leaf.],
  [`ConfluentJoin`], [Carrier digest], [The application supplies the join. The leaf itself is exclusive.],
  [`SaltedSparseMap`], [Map root], [Sparse indices with individually addressed entries.],
  [`SealedRegion`], [Seal, regime, payload commitment and optional witness digest], [An opaque frame, local prover, graded encrypted value or threshold cohort.],
)

#block(breakable: false)[
#example-box("Two ways to read the treasury")[
  Alice keeps fees at `[0, 0]`, balances at `[0, 1]` and a 4 GiB archive at
  `[1]`. Calling `frame_view` on the balance path replaces *both* the fee
  page and the archive with sibling digests. If the payout also reads fees,
  Alice can blind only `[1]` with `blind_at`, as in @fig-prefix-umem. She
  must separately authorize the fee read. The balance grant alone covers a
  narrower region.
]
]

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Root
    rect((5.0, 4.95), (10.6, 5.75), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 0.8pt + rgb("#1f4e78"))
    content((7.8, 5.35), text(size: 8.2pt, weight: "bold")[Cell (7, 1) · 50-byte root])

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
    content((11.8, 3.65), text(size: 8.2pt, weight: "bold", fill: rgb("#5c3612"))[Blind sibling · 50 bytes])
    line((9.1, 3.35), (14.5, 3.35), stroke: 0.4pt + rgb("#dcc0a3"))
    content((11.8, 2.35), box(width: 5.4cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.4pt)
      [Archive at `[1]`, disjoint from `[0, 1]`\
       4 GiB of historical memos\
       Digest `0x9a3f...71c2` unchanged]
    }))

    // Left-left leaf: !roShoutPage
    line((3.3, 3.25), (2.0, 2.25), stroke: 0.8pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
    content((2.35, 2.85), text(size: 7.2pt, weight: "bold", fill: rgb("#2f6b3c"))[`0`])
    rect((0.2, 0.75), (3.85, 2.25), radius: 0.12, fill: rgb("#f3faf4"), stroke: 0.8pt + rgb("#2f6b3c"))
    content((2.02, 1.92), text(size: 7.8pt, weight: "bold", fill: rgb("#1e4d28"))[Fee table · 00])
    content((2.02, 1.25), box(width: 3.3cm, align(center, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.1pt)
      [Read-only\ `RoShoutPage`]
    })))

    // Left-right leaf: active rwTwistPage
    line((5.1, 3.25), (6.3, 2.25), stroke: 1.0pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    content((6.0, 2.85), text(size: 7.2pt, weight: "bold", fill: rgb("#1f4e78"))[`1`])
    rect((4.3, 0.75), (8.25, 2.25), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 1.0pt + rgb("#1f4e78"))
    content((6.27, 1.92), text(size: 7.8pt, weight: "bold", fill: rgb("#163857"))[Active balances · 01])
    content((6.27, 1.25), box(width: 3.6cm, align(center, {
      set par(justify: false, leading: 0.42em)
      set text(size: 7.1pt)
      [Writable\ `RwTwistPage`]
    })))

    // Bottom separation banner
    content((7.8, 0.25), text(size: 7.6pt, style: "italic", fill: luma(65))[
      The fee page can be shared. The balance page is one exclusive leaf.
    ])
  }),
  caption: [A treasury view with both fee and balance leaves available. The archive under `[1]` contributes one digest to both root computations.],
) <fig-prefix-umem>

Let $F$ be the fee digest, $B$ the balance digest and $A$ the archive
digest. Write $N$ for the ordered branch hash. If the turn changes only
the balances, the two roots are
$ r = N(N(F, B), A), quad r' = N(N(F, B'), A). $
The verifier needs the same $F$ and $A$ on both sides and a justified change
from $B$ to $B'$. Blinding a sibling preserves the root of *that snapshot*.
A successful write normally changes the root. The public `BlindFrameSpine`
exposes the path and sibling roots. Hiding the path takes a separate relation
in `prefix_umem_circuit.rs`.

#invariant-box(
  "What can be put back together",
  [`pcm_op` combines compatible views of one snapshot. A blind sibling accepts an opening with the same root. Two open views can share a read-only page. Two claims to the same writable page conflict, even if the intended writes touch different words. Choose disjoint prefixes for regions that must evolve independently.],
  src: "Bushel/PrefixUmem.lean · Bushel/UmemPcm.lean · prefix_umem.rs",
)

For incremental synchronization, `diff_since` walks intersecting paths in a
requested scope, skips shared children and stops at equal roots. For a fixed
shape with $k$ changed leaves at depth at most $D$, the walk visits
$O(1 + k D)$ nodes. It reports changed paths and roots with a new slot when
available. A backup holding only $A$ gets no archive bytes from an unchanged
branch. To open a historical invoice later, keep the archive separately.

== Which history can Bob rely on?

Alice's eighteenth outbound entry has sequence 17. Starting from a genesis
head, `BeltLatch` derives the next 50-byte head from the Lair ID, sequence,
previous head and payload digest. Its ML-DSA-44 signature covers those
fields and the new head under `panzk-lair/belt-latch/v1`. To restore,
`from_signed_history` checks a consecutive single-key chain from genesis and
compares both length and head with a trusted checkpoint.

#block(breakable: false)[
#counterexample-box(
  "Two copies at sequence 17",
  [Bob sees a signed payment to Bob. Carol sees a signed payment to Carol.
  Both entries can verify under Alice's key. On comparison, `EquivocationProof`
  checks the same Lair and sequence and a difference in payload or previous
  head. The pair exposes the conflict. Each copy alone can still have the
  unique sequence numbers proved by `HistoryUnique`. An old signed prefix
  also verifies until the reader compares its tip with a current one.],
  src: "Bushel/Lair.lean · BeltLatch and EquivocationProof in lair.rs",
)
]

A bond policy can assign consequences to evidence. The Lean `slashBond`
rule requires distinct worker and finder principals and a bond covering the
value at risk. It awards the finder the integer quotient of the bond by ten
and burns the remainder. Applying the rule requires a judge and custody of
the bond. Distinct identifiers alone say little about collusion.

=== Choosing a successor

When a paid operation admits competing successors, put the decision where
all consumers will see it. Every candidate must refer to the same accepted
predecessor. Including the proposed worker in the predecessor key would
give two workers separate slots.

#manual-table(
  (106pt, 160pt, 1fr),
  [*Consumer*], [*Shared decision*], [*Recovery requirement*],
  [SemVM account], [`anchor_journal` compares the verified suffix's prior pin with the live journal, burns an eternal nullifier for that pin and emits a new checkpoint commitment.], [Use the same portal and registered kernel. Keep the journal image and current pin. The signed observation authenticates the publication. It grants no withdrawal.],
  [Local controllers], [`publish_successor` links one synced record into a trusted directory under a kernel and predecessor key. The caller must bind the target into the winner digest.], [Save the eligible private intent first. On retry, reconcile the published winner before effects. A conflict returns the winning digest.],
)

Directory synchronization makes the local decision recoverable across
processes on supporting storage. Copying the directory into two independent
authorities, or rolling back the portal, can give each branch its own winner.
#link(<ch-recursion>)[Chapter 18] follows the evidence behind a checked
suffix. The choice of an authoritative history remains with its consumer.

== Leaving work behind

A person may leave while a payment and a metered service are both open.
The workshop's `lair/obligations.rs` gives the parent Lair a signed *Book*.
The owner admits a child commitment and names its finisher. The finisher
may attach one terminal commitment for that child. Each child keeps its own
authority over money. Its verifier must check the original request and the
outcome before the caller records completion.

#example-box("The second child finishes first")[
  The owner admits the service, then the payment. The payment finishes
  while the worker still has an unpaid voucher. The parent orders each
  event at its next sequence, independent of admission order. It saves the
  signed actor decision before the executor signs the latch. If the executor
  stops there, `check_current` rejects the old snapshot and `catch_up` can
  finish the chosen row without asking the owner to sign again. The bounded
  Book reserves room for completions and admits at most 1,024 children.
]

The payment uses a dedicated Lair identity and a single outbound slot.
Before funding, the owner can authorize a holder to finish that slot.
`FinishGate` checks the mandate, holder signature, exact object, zero-budget
grant and current slot lineage against the controller's clock and grant head.
Grant writers must share the controller's lock. The holder answers a challenge
for the selected draft. The executor stays with the controller. The bank
has already determined the payout (#link(<ch-soonvars>)[Chapter 4]).

The service watcher can request collection. The worker still needs its
private voucher and the spending proof. An unspent channel may still be
collectible. A spent input alone leaves the destination unknown. Matching
payer evidence can establish the payout and change.

=== Recovering the private bodies

In the SDK's `personal/recovery.rs`, `MachineImage` seals selected payment
and controller bytes before encoding two data shards and one parity shard.
Any two current shards suffice with the recovery key, matching publications
and an independently protected digest. Keep key custody and the latest
digest separate from the restore set. Erasure coding addresses loss of a
store. It cannot identify the newest valid backup.

In the run recorded in `docs/notes/personal-departure.md`, the controller
recovered 40,904 private bytes from two shards of 20,609 bytes each after
losing a signature. Once a service
payment had arrived but its acknowledgement was missing, each surviving
shard occupied 165,669 bytes. This second image had to restore 331,000
bytes including evidence for the service. These sizes exclude the bank,
publications and key custody. The earlier shards failed the later context
check even though they were still intact.

`ReturnView` opens a disposable controller, checks the payment receipt and
destination opening, then reopens the service ledger, grants and encrypted
watch. It reads the supplied heads and clocks twice and refuses a change.
The caller must supply fresh authenticated observations. The two ledgers
can advance separately.

#example-box("Reading a saved workshop run")[
  Set `RUN` to the private directory printed by
  `scripts/check-personal-continuation`. In the same build environment,
  run the read-only checks below. Keep the directory private. The fixture uses local banks and test custody.

  ```sh
  swarm-build scripts/return-personal "$RUN"
  swarm-build scripts/return-personal "$RUN/refund"
  ```

  The paid run recovers a 100 wei note opening at insertion. Current
  spendability needs an ownership and unspentness check. Three service
  ticks worth six units reconcile to six paid and four returned. The refund
  run shows the maker's principal returned while the service remains open.
]

These exercises recover particular private records after a process exits.
They depend on surviving publications, bank state, keys and independent
heads. #link(<ch-browser>)[Chapter 19] follows wallet custody. For Bob's
stipend, the decisive test is still to take Alice offline and have Bob
recover and spend from his own retained material.
