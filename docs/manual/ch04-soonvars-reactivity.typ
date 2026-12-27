#import "_style.typ": *
#import "_diagrams.typ": *

= Dataflow variables and reactivity <ch-soonvars>

A reply can arrive after its caller has gone away, after a deadline or
after a change of program. Before acting on it, the receiver needs to
recover the original question. A similar-looking request issued today
may have different authority, a different recipient or a different place
to put the answer.

Three records in the Rust implementation help distinguish those cases.
An application can use them independently. When it uses more than one,
it must establish the links between them.

#manual-table(
  (117pt, 143pt, 1fr),
  [*Record*], [*What it names*], [*What must still happen*],
  [CapTP `ZkPromise`], [A send, the vat that can answer and the ports through which a dependent call can use the answer.], [Route and authenticate the response under the inherited membranes.],
  [`Soonvar`], [A local single-assignment result with a header, dependencies and constraints.], [Check the candidate value and stage the required evidence before settling the entry.],
  [`AgentPendingForm`], [A suspended turn with a captured state, tool request and destination for the result.], [Check evidence against that form and authorize the effect against live state.],
)

== Using a result before it arrives

Alice wants to open an escrow, deposit 500 and notify Bob. She knows
the factory and Bob's address. She has no address for the escrow yet.
A caller can use an unresolved result as an argument or as the target
of a subsequent call.

#figure(
  sequence-ladder(
    (
      ("Alice", "Treasury (7, 1)", rgb("#eef4fa")),
      ("Factory", "Creates escrow", rgb("#f3f7ee")),
      ("Escrow", "Target via s1", rgb("#fdf8f2")),
      ("Bob", "Waits on s2", rgb("#f6f2fa")),
    ),
    (
      ("msg", 0, 1, "s1 = openEscrow()", "expect a capability"),
      ("msg", 0, 2, "s2 = call_on_soon(s1, deposit(500))", "use s1 as the target"),
      ("msg", 0, 3, "s3 = notify(s2)", "use s2 as an argument"),
      ("msg", 1, 2, "resolve s1", "check target authority"),
      ("msg", 2, 3, "narrow s2 to [490, 510]", "Bob can test the lower bound"),
      ("msg", 2, 3, "resolve s2", "check final evidence"),
    ),
    col-spacing: 3.9,
    row-step: 1.08,
  ),
  caption: [Dependencies in the proposed escrow workflow. The first three calls can be described together. The arrows show logical destinations and leave forwarding and network scheduling to the transport.],
) <fig-soon-pipeline-ladder>

In `captp_vat.rs`, `pipeline_send` prepares a packet for a known target.
It includes the awaited promise's origin material and carries membranes
from both the promise and the target. In `soonvar.rs`, `call_on_soon`
takes a `Soonvar<SwissCap>`, merges its membranes with additional ones and
records the parent as a dependency of a new entry. The returned call
description includes the operation, both IDs and the child's expected
header and port. These local operations describe how to connect the calls
in @fig-soon-pipeline-ladder. Delivering the whole example in one network
flight would also require a transport that forwards unresolved targets.

=== Narrowing the possible answers

Suppose the only useful early question for Bob is whether a successful
deposit will be at least 480. A producer can supply successively tighter
bounds. The join on intervals is intersection,
$ [l_1, h_1] union.sq [l_2, h_2] =
    [max(l_1, l_2), min(h_1, h_2)]. $
An inverted interval denotes the empty set. The unbounded interval is
the identity. Replicas receiving the same bounds in different orders agree
on the intersection because the operation is associative, commutative
and idempotent (#link(<appA-lvars-calm-wheels>)[Appendix A]).

#example-box("Preparing a receipt early")[
  Bob first learns `[100, 900]` and then `[490, 510]`. His lower-bound
  guard becomes true on the second update. Another replica seeing the
  narrower range first can prepare the receipt immediately. Every value
  surviving further narrowing will be at least 480. A later update of
  `[200, 300]` leaves no possible value. Bob can discard a draft receipt.
  He would have trouble recovering goods already released.
]

`narrow_lattice` records the guard in pending state. The result stays true
across subsequent nonempty intersections. This makes it useful for
speculative work. The application still decides who may supply bounds,
how they are justified and what to do on eventual failure.

== What is committed at allocation?

`SoonTable` rejects a reused identifier, an inverted era window, a dead
membrane or a stack exceeding 64 entries. It intersects the supplied bound
with the lattice constraints and commits the initial result. Subsequent
narrowings update the table under the same original header.

#figure(
  kind: image,
  stack(dir: ttb, spacing: 10pt,
    align(center, text(size: 8.6pt, weight: "bold", fill: rgb("#163857"))[
      Header in the order both Lean and Rust absorb it
    ]),
    bitfield-ruler((
      (40, [Domain, ID, mode], [Open and expiry], rgb("#eaf0f6")),
      (32, [Membrane root], [Stack], rgb("#fbf5ec")),
      (32, [Stapled value], [Digest], rgb("#fdf8f2")),
      (32, [Initial bound], [Digest], rgb("#f6f2fa")),
      (56, [Constraint book], [Padded Digest50], rgb("#f1f5f9")),
    ), total-width-cm: 15.8),
    align(center, text(size: 8.6pt, weight: "bold", fill: rgb("#163857"))[
      Word port under `SOONVR01` with a nonzero four-word salt
    ]),
    bitfield-ruler((
      (32, [Low digest], [Four words], rgb("#eaf0f6")),
      (16, [Additional output], [Two words], rgb("#f3f7ee")),
    ), total-width-cm: 15.8),
  ),
  caption: [`SoonPortHeader::payload_words` folds the 192 bytes above into four words. The salted bus commitment to those words occupies 48 bytes.],
) <fig-soon-port-header>

Lean's `SoonPortHeader.canonicalWords` and Rust's `canonical_words` lay out
24 little-endian 64-bit words in @fig-soon-port-header. The first word is
`SOONHDR1`. The last seven hold the 50-byte verification key digest followed
by six zero bytes. Starting from `[SOONHDR1, SOONVR01, 0, 0]`, each call to
`ts12` takes the four accumulator words and the next four header words.
The sixth call returns the payload. There are no field lengths or closing block.

#example-box("Checking the header codec")[
  Lean's `Soonvar.Kat.sampleHeader` and the Rust test
  `soon_port_header_and_membrane_root_match_lean_kat` use ID 42 in callee-target mode,
  eras 100 through 500, membranes 11, 22 and 33, key bytes 0 through 49
  and digest words `0x101` through `0x104` and `0x201` through `0x204`.
  Both check the same four payload words in order.
  ```
  0x0f09a46408d4d0cb  0xa71a7ecca27aa232
  0x3c0b3294e2555c1f  0xa106e1ec3cc07a6d
  ```
]

`commit_port` uses the direct 48-byte commitment for the origin port.
It also returns a separate 256-bit commitment and its lift to 48 bytes.
For equal direct commitments, `soonPortHeader_binding_or_collision` in
`Bushel/Soonvar.lean` gives equal payloads and salts or a collision among
the bus commitment blocks. The application still has to compare the
original header and enforce the constraints named by its book.

=== Resolving or breaking an entry

The table requires every dependency to have resolved and checks the proposed
scalar against the current interval. The registered constraints determine
what else it checks in the witness and in its own records.

#manual-table(
  (126pt, 144pt, 1fr),
  [*Constraint*], [*Local check*], [*Responsibility of the caller*],
  [`SemVmBookPredicate`], [Expected predicate tag.], [Verify the actual predicate on the intended book and inputs.],
  [`ProvenancePin`], [Expected holder identifier.], [Authenticate the source and its relation to the answer.],
  [`LightconeWindow`], [Ancestor port and inclusive era range.], [Obtain a trusted clock and identify the correct ancestor.],
  [`StapledPool5Bounty`], [Expected Pool5 port commitment.], [Validate and settle the authorized value turn.],
  [`VeiledRabePolicy`], [Expected policy digest.], [Enforce access to the encrypted payload.],
  [`CrossSoonRace`], [Add this scalar to the values of distinct other peers already resolved here. Without a sum, the entry joins a race.], [Select the peers and required sum, or have each competitor declare the same race group.],
  [`ConfluentLattice`], [Membership in the initial interval as well as the narrowed bound.], [Relate the scalar to the result being proved.],
)

#spec-card(
  "Single assignment in a SoonTable",
  tag: "resolve_staged",
  purpose: [Settle one pending identifier after matching the original header, checking the live membrane stack, era and constraints, and staging the result port.],
  inputs: [Header, membranes, current registry and era, scalar, four output words, optional capability, resolution witness and a caller-supplied staging function.],
  outputs: [The table saves the result, records the settled ID and breaks pending race peers. Failure propagates to their pending dependents.],
  refusals: [A broken or settled entry, unresolved dependency, header mismatch, stripped membrane, era outside the window, violated constraint or staging error prevents commitment.],
  law: [The staging function receives the header and output words. It must enforce the required proof and port relationship. An error leaves the table unchanged. External effects of that function need their own recovery rules.],
)

A clock tick breaks expired entries when `now > expiry` and checks for
revoked membranes, including entries in future expiry buckets. A queue
carries failure down the dependency graph. In the Rust test the parent
expires at 20, its child at 500 and the grandchild at 999. At era 25 the
parent is expired and both descendants are already broken. A late answer
cannot reopen the branch. The sweep retains settled IDs. A freshly created
table needs the relevant history restored or reconstructed to make the
same decision.

== Reattaching to the original request

A callback can time out while an external order remains funded. The
private SOL-to-EVM exercise in `lair/continuation.rs` illustrates how to
wait again without creating a second order. It uses one dedicated Lair
per payment. The original owner approves a particular request before
the bank sees any funding transaction.

=== Building the request without a cycle

The order includes a 48-byte request port. That port in turn depends on
the allocated `SoonId` and the request payload. Asking the port to commit
to the final order including itself would make the definition circular.

+ Start with independently chosen terms and a zeroed port field. The
  request also binds local policy, deployment information and latch genesis.
+ Allocate the asynchronous Powercall. Its port commits to the ID, caller,
  target, method, payload, attached and return terms, deadline and callback
  target. Insert all 48 bytes into the order.
+ Review the completed terms. Save the owner's signed approval binding the
  actual handle, including the wheel commitment, and the completed order.
  Reserve the callback slot before the maker funds the bank account.
+ Check the actual bank opening against the approved one. Preserve the
  64-byte pin containing the funding key and admission digest. The funding
  key depends on origin scope and nullifier. A lost acknowledgement can
  be recovered with `Policy::find` and the saved approval.

The handle locates a particular wait. The funded admission identifies the
work that may still be completed. A correctly signed second order one
lamport larger fails the reserved slot check.

#example-box("The boundary at era 13")[
  The portal excludes its deadline. The local Soonvar includes its last
  era. For portal deadline 13 the Lair therefore stores 12. At era 12 the
  original handle, ID 1, is usable. In separate cold reconstructions at
  eras 13 and 15 the old wait has broken. The host checks that local
  refunds were zero and allocates ID 2 with a reattachment method and
  the original admission digest as payload. The new window lasts as long
  as the original. The order still contains its original port.
]

=== Who actually paid?

`plan` checks the destination evidence against the configured checkpoint
authority, scope and exact order. It predicts the terminal reservation
account. The bank adapter has to read the actual outcome and acknowledge
that account under the same admission. In this exercise the origin program
pays the solver named by the verified fill or refunds the maker on verified
absence after the order expires. A local callback deadline supplies
neither form of evidence.

The Lair resolves the active wait with a result binding the original
admission, intent, checkpoint, terminal bytes, destination root and active
request port. It consumes a local observation right and publishes a
commitment and signal. Both the local attached and returned amounts are
zero. Crediting the solver again at this layer would duplicate the bank
payment.

Before signing the outbound latch, the controller reserves the exact draft
under the executor key, Lair ID and sequence zero. The draft fixes the era,
admission, evidence and message digest. After a lost signature, `resume`
uses the chosen era even if the current clock has moved. Once the signatures
are published, `recover_at` can reconstruct the receipt without a signing
key and compare a separately retained terminal digest. Replaying this
private computation sends no bank transaction.

This experiment assumes a trusted publication directory, a live local
bank and a configured checkpoint authority. The private reader in
#link(<ch-lairs>)[Chapter 2] checks its result. #link(<ch-anchors>)[Chapter 5]
describes the portal operations.

== When a checked reply is still waiting

Consider the two Catena requests in #link(<ch-bushels>)[Chapter 3].
Their 18 input words and their four output words agree. If either proof
could resume either caller, which result cell should change?

`AgentPendingForm` binds the owner, instance, captured memory boundary,
tool ID and specification, result cell, optional membrane and action bounds,
predicate, deadline, parent and proof configuration. The digest of that
form supplies the context for the kernel proof. A reserved method adds the
owner's and controller's consent to the exact descriptor.

#counterexample-box(
  "Equal answers to two different calls",
  [The `powercall_evidence` example produces two valid proofs with the
  same kernel statement and output digests. Projecting either public
  answer onto the requested context gives the same port. The sibling's
  proof fails verification with the intended form digest. An issuer
  registers the port only after checking the proof in that context.],
  src: "panzk-zkvm/examples/powercall_evidence.rs",
)

#block(breakable: false)[
#manual-table(
  (84pt, 1fr),
  [*Stage*], [*An owner-signed kernel call on the Bushel host*],
  [Suspend], [Authenticate the form at the current boundary. For a bounded action, capture the grant identity if the slot is occupied. Other forms may remain pending.],
  [Park], [Verify the answer under this form and its registered kernel. Keep the proof even if its handler is unavailable. A different parked reply is refused.],
  [Restore], [Check the checkpoint against a trusted head, rebuild supported registrations and check retained evidence again. Preserve the difference between an open and a blinded view of the same root.],
  [Deliver], [Require a live, unfrozen pending form and any reserved handler. Check the owner's tag over form, output and proposed action. Recheck the kernel proof. An action also needs its membrane proof, the captured grant, current authority and room for the cumulative debit.],
  [Commit], [Apply the designated write to live memory, retaining compatible sibling writes. Consume this form and record the result. Refuse a conflicting change to the result cell.],
)
]

`agent_call_status` reports availability, expiry, freeze state, parked
output, spending and grant headroom. In the three-process restart test a
grant of 500 has already authorized a debit of 120. A second request for
450 fails even though it would have fit at suspension. A debit of 90
succeeds, leaving both writes and 210 spent. Removing the grant on a
separate branch prevents the action.

`LiveUpgrade.lean` proves single delivery along a modeled history with
faithful restoration. A fork can retain an older pending form. In the
Powercall example a shared portal refuses a second use of the same consumed
port even on a stale host. Distinct requests can still succeed on distinct
branches. Selecting one actor history requires a shared decision at the
relevant predecessor.

=== Replaying a paid controller

The recorded buyer in `paid_service/client/recorded.rs` follows another
recovery rule. Start with the approved lease, authenticated history and latest
independent pin. Reconstruct the original calls at their historical eras,
checking the policy and request commitments. Only then advance the portal
to the fresh bank observation, reattach the handles and compare the job
with the authenticated token history. This dedicated lease refuses a
request expiring during that advance. A rejected restore leaves the
original portal and Soonvar state available for a corrected retry.

In the lost-acknowledgement test a worker saves its proof, the controller
confirms the callback and the buyer stops before paying. The worker must
still supply the matching proof on restart. After the buyer issues a
payment frame and the worker accepts it, a second interruption loses the
acknowledgement. Reopening both journals
and comparing the exact payment frame reconciles that tick. Redelivery
advances zero additional ticks. #link(<ch-purchase>)[Chapter 21] follows
the buyer and worker through collection.

== Recurring events

A price monitor needs to hear about many events. `EventStream` chains
each stream ID, sequence, era and four payload words to the previous head.
`ReactiveTrigger` tracks a subscription, a cursor and a 512-bit sliding
bitmap. The caller supplies a filter and handler.

`fire_on_event` rejects the wrong stream, an inactive trigger and any event
at or below the cursor or already marked. Although the bitmap can represent
gaps, the cursor requires increasing delivery. Filtering an event out still
advances the cursor. A successful handler advances it and increments the
fire count up to its maximum. Both leave the subscription active.

A handler error leaves that trigger's cursor unchanged. `publish_and_react`
has already appended the event, and earlier subscribers may have run.
Retry that event for the failed and skipped subscribers before delivering
later events. If a handler can move value, bind the effect to an
independently consumed right. A cursor
alone cannot tell Bob whether the treasury paid before a crash.
