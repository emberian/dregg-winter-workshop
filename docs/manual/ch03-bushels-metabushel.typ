#import "_style.typ": *
#import "_diagrams.typ": *

= Protocol classes and upgrades <ch-bushels>

Bob goes offline with a claim against Alice's treasury. While he is away,
the class controller changes the program. Can Bob still identify his asset?
Can he use the old exit circuit? Is there anything left to withdraw? Each
question needs a different invariant. A fourth question arises if Bob left
a call pending. The new program may owe him a particular reply handler.

== The address of a class

A *Bushel* defines the behavior of a class of cells. Its own descriptor is
a cell of `MetaBushel`, class zero. The descriptor for class 7 lives at
`(0, 7)`. The reflective base case is `(0, 0)`, the class object of
`MetaBushel` itself. Bob's power to invoke a method on `(7, 1)` gives him
no corresponding authority over `(0, 7)`.

#figure(
  diagram(
    spacing: (10pt, 18pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((1, 0), fill: rgb("#eaf0f6"), inset: 6.5pt, corner-radius: 4pt, width: 175pt)[
      #set par(justify: false, leading: 0.42em)
      *`MetaBushel` (`metaBushelId = 0`)*\
      #text(size: 7.4pt)[
        Class operations\
        `upgradeVk` · `ratchetOptimize` · `setTransferHook`
      ]
    ],
    node((2, 0), stroke: none, fill: none, inset: 4pt, width: 105pt)[
      #set par(justify: false, leading: 0.42em)
      #text(size: 7.3pt, fill: rgb("#1f4e78"))[
        *`InstanceOf`*\
        _Meta is its own class_
      ]
    ],
    edge((1, 0), (2, 0), "->", bend: -24deg, stroke: 0.8pt + rgb("#1f4e78")),
    edge((2, 0), (1, 0), "->", bend: -24deg, stroke: 0.8pt + rgb("#1f4e78")),
    node((1, 1), fill: rgb("#f3f7ee"), inset: 6.5pt, corner-radius: 4pt, width: 214pt)[
      #set par(justify: false, leading: 0.42em)
      *`Bushel` Class Object (`BushelId = 7`)*\
      #text(size: 7.4pt)[
        • Fixed `BushelId = 7`, `floorSpec`, `AssetId == 7`\
        • Mutable `vk` (method table), `layout` + `layoutEpoch`, transfer hook
      ]
    ],
    edge((1, 0), (1, 1), "->", label-side: right, label: text(size: 7.2pt)[`classInstance 7`]),
    node((0, 2), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 105pt)[
      #set par(justify: false, leading: 0.42em)
      *`Cell (7, 1)`*\
      #text(size: 7.3pt)[
        Treasury\
        Survives `vk -> vk'`
      ]
    ],
    node((1, 2), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 105pt)[
      #set par(justify: false, leading: 0.42em)
      *`Cell (7, 2)`*\
      #text(size: 7.3pt)[
        Grant pool\
        Independent ordering record
      ]
    ],
    node((2, 2), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 105pt)[
      #set par(justify: false, leading: 0.42em)
      *Issued Asset*\
      #text(size: 7.3pt)[
        `AssetId == 7`\
        Upgrade-invariant\
        class identifier
      ]
    ],
    edge((1, 1), (0, 2), "->"),
    edge((1, 1), (1, 2), "->"),
    edge((1, 1), (2, 2), "->", stroke: 0.8pt + rgb("#7a4b1e")),
  ),
  caption: [Class 7 is object `(0, 7)`. Replacing its table preserves the identifiers of the class, both cells and the issued asset. Each cell retains its own ordering record.],
) <fig-metabushel-hierarchy>

The class identifier names the asset (`issuedAsset_classInstance` in
`Bushel/Meta.lean`). With that identifier fixed, `upgrade_keeps_identity`
gives the same asset after a change. Naming the asset by the program
digest would give it a new name whenever the digest changed.

#manual-table(
  (148pt, 1fr),
  [*Rust `MetaState` fields*], [*Meaning to the receiving host*],
  [`vk`, `method_table`], [The digest covers ordered entries with a 64-bit selector, 50-byte circuit digest and flags for confluence and reading the era.],
  [`floor_spec`, `controller`], [The fixed safety and progress commitment and the upgrade principal.],
  [`layout`, `layout_epoch`], [The state encoding and a counter incremented on accepted layout changes.],
  [`ratchet_min_drop`, `current_measure`], [The optimization threshold and current cost in the receiver's measure.],
  [`default_domain`], [A suggested ordering domain for new cells. Existing cells have their own records.],
  [`min_conservation_grade`, `transfer_hook`], [Required conservation grade and optional issuer condition for value transfers. Check the actual transfer path for enforcement.],
)

The method table names circuits. The receiver must resolve those names,
choose its checker and connect the checked statement to the proposed
table. For authoring and compiling methods see
#link(<ch-compiler>)[Chapter 17].

== What an upgrade must preserve

The *floor* specifies permitted behavior and identifies situations in
which progress is due. The controller can propose `UpgradeVk` against the
class object. The host authenticates the call, checks its target and
sequence, and asks its configured `FloorChecker` about the new table.
The Lean interface `FloorTheory` states the contract of a successful check.

- *Refinement* requires every behavior of the candidate to be permitted
  by the floor.
- *Liveness* requires some progress behavior of the candidate from each
  situation the floor counts as live.
- *Layout compatibility* requires the new layout to read the commitments
  readable by its predecessor. The host checks compatibility on a layout
  change and refuses overflow of the layout epoch.

#rationale("Why an empty program passes the first test")[
  A program refusing every call admits no forbidden behavior. It satisfies
  refinement vacuously. If the floor names even one live situation, that
  program cannot provide a progress step there. A floor that promises some
  progress may still permit losing a particular method. Write down what
  counts as progress before entrusting value to the class.
]

These are semantic obligations of the checker. A Rust trait implementation
can return a Boolean for any reason. The argument in `Meta.lean` assumes
soundness, and each deployment has to supply it. The witness format and
admitted propositions depend on that deployment
(#link(<ch-zolean>)[Chapter 7]).

=== Carrying the old exit

An owner who retained the floor table and its exit circuit may be able to
leave even when the new circuit is unavailable. `admits_turn_vk` allows
the current table for ordinary methods, and also the immutable floor digest
for exits. The high bit of the selector marks an exit.

#spec-card(
  "A user-supplied exit circuit",
  tag: "submit_floor_exit_with_witness_circuit",
  purpose: [Let a user bring the floor table and serialized slab circuit to a host that lacks them.],
  inputs: [A class turn under the floor digest, the ordered floor table and the exit circuit. The user needs enough current state and witness data to prove the turn.],
  law: [The table must hash to `floor_spec`. The first entry matching the circuit digest must mark an exit even if the floor is also current. The proof binds the instance, table, circuit, nullifier and next commitment.],
  refusals: [Frozen cell, wrong table, non-exit, missing instance, stale pre-state, mismatched post-state, repeated nullifier, wrong proof configuration or failed proof.],
  outputs: [The host records the nullifier, installs the next commitment and journals an acceptance with an empty asset delta vector. A payment needs a value path that consumes the authorized result.],
  proof: [`bushel_host.rs`, `verify_and_journal_class_turn`],
)

Check how the class was registered. This path needs a table whose digest
actually equals the floor. A deployment using a commitment to a theorem
statement as its floor needs its own link to executable exit code. A
theorem digest alone supplies no such table.

=== Keeping value behind the exit

Separate the protected region of memory from the extension. If the
original exit sees all its inputs at $p_F$ and $p_F perp p_E$, the
extension at $p_E$ can be replaced by its digest. The layout result in
`PrefixUmem.lean` gives the same exit deltas and post-root with either
view whenever the floor exit succeeds.

#counterexample-box(
  "A successful exit returning nothing",
  [In `UmemPcm.lean` an exit returns 100 units for a funded page. A new
  method changes that page to a drained one while preserving both paths.
  The exit still runs on the full and blinded trees. Both return empty
  deltas. The agreement is exact, and the owner gets nothing.],
  src: "tooth_spatial_upgrade_without_reserve_drains_exit_value",
)

The stronger theorem starts with a funded, separated state. Every method
in the sequence must preserve the spatial split and a predicate describing
the protected reserve. The original exit must recover the promised value
whenever that predicate holds. By induction the reserve survives, and the
exit recovers its value with the extension hidden. A method confined to a
disjoint subtree preserves the reserve automatically. A method touching the
treasury needs a semantic argument about what remains owed. The full statement is
`spatial_upgrade_preserves_floor_exit_value` in `Bushel/UmemPcm.lean`.

For Bob, require the right asset and amount in the recovery predicate.
It sees only a vector of signed asset changes. Check the recipient and
the expected post-root separately. Merely requiring a nonempty vector
would allow a change of one unit.

== Opening optimization to a contributor

A *ratchet* is a replacement that preserves every previously admitted
behavior and decreases a natural-number measure. With a positive
`ratchet_min_drop` the class permits any authenticated principal to offer
one. With zero or no threshold, the controller retains the right and
must still improve the measure by at least one.

#figure(
  manual-table(
    (103pt, 130pt, 1fr),
    [*Condition*], [*`UpgradeVk`*], [*`RatchetOptimize`*],
    [Authority], [Acts for the controller on the upgrade operation.], [Acts for the controller on the ratchet operation or the class opens this operation.],
    [Measure], [Record the new measure on acceptance.], [Checked addition of new measure and minimum drop must fit and be at most the old measure.],
    [Floor], [Refinement and liveness.], [Same floor check.],
    [Old behavior], [Bounded by the floor.], [Also require `check_preserves` for this ordered pair of tables.],
    [Layout], [Check changes and increment epoch.], [Same compatibility and epoch checks.],
    [Live handlers], [Preserve all unexpired reservations.], [Same host check before installation.],
  ),
  caption: [Two routes through `bushel_host.rs`. An ordinary upgrade looks up the new measure after the floor and layout checks. A ratchet tests it before those checks. The host then checks both routes against suspended calls.],
) <fig-upgrade-ratchet-gates>

#example-box("Why the smallest table can lose")[
  Suppose the treasury admits exit and partial spend. The program has a
  measure of 1,000 rows and a required drop of 100. A 600-row candidate
  preserving both methods clears the measure test. A 200-row version
  keeping only exit can satisfy the floor yet fail `PreservesDefined`.
  Repeating the 600-row version after installation fails the measure test.
  Row counts here illustrate the rule. Elapsed proving time needs its own
  measurement.
]

For a run of ratchets with fixed minimum drop $d >= 1$ and initial
measure $m$, at most $floor(m/d)$ can succeed. An ordinary controller
upgrade can establish a new starting measure. This bounds one descending
sequence, leaving the cost of processing rejected proposals unbounded.

The measure and the preservation check belong to the receiver's floor
checker (`measure_of` and `check_preserves`). The two checkers in
`floor_checker.rs` implement neither, so under them every ratchet is
refused. The rehearsal below and the lab page bring checkers of their own.
The lab looks each table up in a list that the server fills. For treasury
circuits, `RatchetGate` in `ratchet_floor.rs` checks a proof that the same
updates cost fewer constraint rows, with no increase in gate steps or
witness reads (@ch-zolean). `RatchetOptimize` does not use that gate.

=== A reservation that can delay installation

A caller may need a handler that a future table will install. With
`suspend_agent_for_method`, owner and class controller both authenticate the
pending form digest and the exact method entry. A plain suspension creates
no such reservation. For each unexpired reservation the proposed table
must have exactly one entry with that selector, with the required circuit
and both flags. `missing_agent_handler` reports the first blocking instance,
form and method. The host applies this check to both routes in
@fig-upgrade-ratchet-gates.

In the funded workshop example, two calls on agent `(5, 2)` reserve
different implementations of selector 2. No table can cover both. The
second proof arrives early and the host parks it. The first reservation
blocks the replacement through era 1. At era 2 it expires, the identical
signed proposal passes and the second reply becomes deliverable. The
result is a write to the captured cell. The handler check establishes
availability of the descriptor. It never executes an arbitrary replacement
method on a suspended stack.

=== One proposal, three policies

In this rehearsal `UpgradeFloor.Code` picks one of five instructions for
each of four cases. A tab is a phase and a budget. The theorem covers
this interpreter. The method table names the floor and code by a combined
digest. This proof stops short of the compiled circuit.

The rehearsal in `scripts/check-funded-upgrade` replaces repeated spend
with saturating batch subtraction. In the local model, spending eight
from thirteen leaves five on either version. The measure counts tab
constructions for this operation and drops from nine to one. Each receiver
pins the original zkLean floor, the exact supported code pair and a
preservation argument for that pair.

#manual-table(
  (65pt, 182pt, 1fr),
  [*Receiver*], [*Replacement evidence*], [*Observed result*],
  [A], [Reflected zkLean floor], [Waited for the old handler, then installed and awarded the funded bounty.],
  [B], [zkLean and an independent zkHOL table], [Refused A's authentication and a local Lean-only proposal. Accepted both proofs together.],
  [C], [zkHOL with a local interpretation and separate batch induction], [Installed in a new process without the replacement Lean certificate.],
)

C relies on an explicit correspondence between the pinned code, the
observations verified in HOL and the batch rule. The connection from
`UpgradeBridge.lean` to the Rust encoding and interpreter is a manual
argument for these definitions. Changing an entry or a flag changes what
the receiver has to establish.

For A, `ratchet_optimize_class` prepares a Pool5 reward for the specified
class and cost ceiling. It checks the measure actually being installed
and signs the receipt before committing the prepared turn. A failed
signature leaves the previous class, log and ledger available for retry.
The successful test gives the designated contributor a 25-unit note.
The contributor spends it in a separate signed turn. Delivering the
parked reply pays no second reward.

In `scripts/check-funded-recovery` each worker follows the local portal's
published decisions from a trusted setup and funded prefix. The selected
image binds the host, ledger and signed latch. It includes the parked
Catena evidence (45,868 bytes in `docs/notes/funded-upgrade.md`). Withholding
the paid image blocked delivery even with the earlier image intact.
Restoring the exact paid image let the next process continue.

== Keeping the rules across a restart

A restart can change an answer by losing a rule. Suppose Alice requires
a signed price observation for a delegated withdrawal. Registration tells
the host what a valid observation looks like. A requirement tells it which
grant root and object need that observation. A spent set tells it whether
the approval was used already. Reconstruct all three before replay.

The private deployment in `spined/delegation.rs` starts with independently
held principal public keys, issuer and credential pins, minimum epoch, grant
registry, root grant, object, signed PQTLSN terms and initial checkpoint
digest. It rebuilds the verifier, registers the declaration and installs
the requirement with `require_delegated_oracle`. Only then does it restore
the private checkpoint. For a nonempty policy the Bushel snapshot binds a
digest of declarations and requirements. It records spent approvals by
`(verifier, discharge_nonce)` across caveats of that verifier. A receipt
log alone omits those keys.

Consider a restore that keeps a signed oracle declaration and drops the
requirement. Every signature still verifies, but a subsequent delegate
could omit the evidence altogether. The checkpoint comparison rejects
a changed policy before opening. For a different test, keep both rules
and drop the spent keys. On an otherwise valid new action the host would then have no record
of a previously used approval. Protect the full checkpoint independently
and replay from that authenticated state.

=== Reading after a lost acknowledgement

#block(breakable: false)[
#spec-card(
  "Recover a lost answer without another submission",
  tag: "Deployment::audit",
  purpose: [Find the first acceptance of an exact signed packet in a private tagged journal.],
  inputs: [Save the 50-byte `request_id` before sending. Keep the deployment, handoff checkpoint, journal and an independently trusted prefix. Reproving may change the packet and its locator.],
  outputs: [Replay includes refusals. A match returns the receipt, principals, object, folded statement and approval keys. `tab_position` reads the tab, sequence, vault balances and which of those keys are spent at the replayed head.],
  law: [An auditor can start with a known prefix. Authenticate the resulting tip before treating it as current. A writer requires the exact latest head.],
)
]

`Deployment::create` establishes the genesis head once. `Deployment::open`
takes the independently held latest head and a callback that durably
compares and advances it. The writer syncs a request and advances that pin
before releasing the answer. If publication fails after sync, the frame can still be found
by audit. The writer stops acknowledging mutations. Reconcile the extra
frame with the external authority before reopening.

#example-box("A delegate settles 350 of 1,000")[
  In the private loopback run in `docs/notes/personal-log.md`, a prepared
  two-hop delegation works with the owner and approver offline. A duplicate
  packet fails sequence checking. A new request for tick 351 using the
  original approval fails the spent check. The auditor recovers the first
  acceptance. The tab has 650 left and the grant interval ends 150 above
  the settled tick. The payee vault balance is zero. The delegate's key
  fails on the payer's request to extend the tab. With the payer's
  signature the owner rolls expiry from 100 to 200 without another settlement.
]

This mode uses fixed policy and a genesis-era clock, replays the full
journal and has its own genesis format. The caller selects this deployment in Rust. The ordinary daemon loader
rejects its genesis. Moving to a live clock and rotating requirements
would need authenticated ordering for those changes.
A parked tool reply uses the agent checkpoint and live delivery checks
of #link(<ch-soonvars>)[Chapter 4]. Its evidence and authority must survive
independently of a receipt for a previous turn.
