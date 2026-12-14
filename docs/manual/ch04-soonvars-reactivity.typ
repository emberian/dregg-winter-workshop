#import "_style.typ": *
#import "_diagrams.typ": *

= Dataflow variables and reactivity <ch-soonvars>

When a `Cell` invokes another `Cell` across a trust cut—or waits on a web attestation, an off-chain solver fill, or a cross-chain receipt—the simplest design is a blocking remote procedure call that suspends the calling `Lair` until the reply arrives. Across wide-area links and multi-millisecond proving latencies, blocking serializes every multi-step workflow into a slow chain of sequential round trips. Reaching for the usual asynchronous fix—raw untyped callbacks—solves the stall but weakens capability confinement: an unconstrained callback loses track of the membrane stack that authorized the original call, leaves downstream continuations stranded when an upstream call times out, and offers no algebraic hook for zero-knowledge proof composition.

DreggOS handles asynchronous distributed workflows through two paired primitives: *`Soonvar<T>`*, a single-assignment cryptographically constrained dataflow variable, and standing multi-fire *`ReactiveTrigger`* subscriptions over append-only hash-chained *`EventStream`* logs.

== Unifying promises and proof holes

A `Soonvar<T>` merges two concepts that traditionally live in separate layers—an asynchronous distributed capability promise (`ZkPromise` in CapTP; #link(<appA-captp>)[Appendix A.3]) and an unresolved zero-knowledge proof input (`PendingHole`)—into a single table entry managed by each `Lair`'s `SoonTable`.

Three mechanisms work together on every `Soonvar<T>`. First, *callee-target and argument pipelining* (`call_on_soon`) lets a caller pass an unresolved `Soonvar` either as a method argument (`PipelineMode.arg`) or as the target capability itself (`PipelineMode.calleeTarget`). Forwarding an unresolved target propagates the transitive `MembraneId` stack and causal dependency edges in the same network flight, eliminating intermediate round trips. Second, *monotonic lattice narrowing* (`LVar`; #link(<appA-lvars-calm-wheels>)[Appendix A.4]) lets replicas tighten an `IntervalBound` constraint on an unresolved `Soonvar` via interval intersection $union.sq$. Because interval intersection is associative, commutative, and idempotent, narrowing runs purely in Tier 0 with zero global consensus; the moment the lower bound crosses a registered threshold (`lo >= thr`), downstream threshold guards fire without waiting for full settlement. Third, *zero-knowledge cut elimination* resolves the `Soonvar` once a producer supplies a witness satisfying all attached constraints, binding the concrete value across a salted `48 B` `DRGLINK/BUS/v1` commitment (`SoonPortHeader`, schema `"SOONVR01"`). Downstream `sem_vm` proofs import that `48 B` commitment to discharge the proof hole without learning any private producer witness.

#example-box("Pipelining Alice's escrow deposit from Cell (7, 1) in one network flight")[
  Continuing our trace from Chapters 1–3, Alice's `Lair #42` wants to ask a remote factory `Cell` to open a project escrow (`s_1 = factory.openEscrow()`), deposit `500` units of `AssetId = 7` from `Cell (7, 1)` into that escrow (`s_2 = s_1.deposit(500)`), and alert Bob's `Lair #99` (`s_3 = bob.notify(s_2)`) with an early lower-bound guard `lo >= 480`.

  Under blocking RPC, Alice waits for `openEscrow` to return a concrete address before sending `deposit`, and waits again before notifying Bob—paying three sequential network round trips plus three proof latencies. Even argument-only futures stall on `s_1` because `s_1` is the *target* of `deposit`, not an argument. With `PipelineMode.calleeTarget`, Alice sends all three messages in one flight (@fig-soon-pipeline-ladder), attaching `s_1`'s `48 B` `SoonPortHeader` as the target of `s_2` and `s_2`'s header as the argument of `s_3`. As the factory and escrow narrow `s_2`'s `@confluent` interval from `[0, infinity]` to `[490, 510]`, Bob's `lo >= 480` threshold guard fires early over Tier 0 before full settlement finishes.
]

=== Wire commitment layout

A subtle vulnerability in naive promise headers is truncating the transitive membrane stack to a 64-bit hash to save space—a birthday collision at $2^(32)$ work would let an attacker splice an unrevoked membrane tag onto a revoked capability chain. Every `Soonvar` therefore packs its full 256-bit transitive `fullMembraneRoot` together with five 64-bit header scalars, stapled value and lattice digests, and its `50 B` `constraintBookVk` into a deterministic `186 B` preimage hashed under `"SOONHDR1"` into a `32 B` payload, which is then committed with a non-zero 256-bit salt into a `48 B` `DRGLINK/BUS/v1` port digest (@fig-soon-port-header).

#figure(
  kind: image,
  stack(dir: ttb, spacing: 10pt,
    align(center, text(size: 8.1pt, weight: "bold", fill: rgb("#163857"))[
      (a) Canonical `SoonPortHeader` Preimage (`186 B` hashed under `"SOONHDR1"` $->$ `32 B` `payload`)
    ]),
    bitfield-ruler((
      (40, [`header scalars`], [`5 × u64`], rgb("#eaf0f6")),
      (32, [`membraneRoot`], [`stack`], rgb("#fbf5ec")),
      (32, [`stapledValue`], [`Pool5`], rgb("#fdf8f2")),
      (32, [`latticeBound`], [`LVar`], rgb("#f6f2fa")),
      (50, [`constraintBookVk`], [`Digest50`], rgb("#f1f5f9")),
    ), unit-name: "B", total-width-cm: 15.8),
    align(center, text(size: 8.1pt, weight: "bold", fill: rgb("#163857"))[
      (b) Salted `48 B` `DRGLINK/BUS/v1` Wire Commitment (`schema = "SOONVR01"`, `salt != 0`)
    ]),
    bitfield-ruler((
      (32, [`lo[0..3]` (`H(sh || payload)`)], [`256b low digest`], rgb("#eaf0f6")),
      (16, [`hi[0..1]` (`H(domA^1, ...)`)], [`128b QROM128 tail`], rgb("#f3f7ee")),
    ), unit-name: "B", total-width-cm: 15.8),
  ),
  caption: [Wire commitment layout of `SoonPortHeader` (`SOONVR01`). Five header scalars (`domSoonHeader`, `soonId`, `mode`, `openEra`, `expiryEra`), the full 256-bit `fullMembraneRoot`, stapled/lattice digests, and `50 B` `constraintBookVk` fold into a `32 B` payload before salted `48 B` `DRGLINK/BUS/v1` commitment.],
) <fig-soon-port-header>

#figure(
  sequence-ladder(
    (
      ("Alice's Lair #42", "Cell (7, 1)", rgb("#eef4fa")),
      ("Factory Cell", "Producer (s1)", rgb("#f3f7ee")),
      ("Escrow Cell", "Target (s2)", rgb("#fdf8f2")),
      ("Bob's Lair #99", "Guard (lo >= 480)", rgb("#f6f2fa")),
    ),
    (
      ("note", 0, "Blocking RPC:\n3 sequential RTTs"),
      ("msg", 0, 1, "1. openEscrow() -> SoonId s1", "Allocates s1 with SoonPortHeader(SOONVR01)"),
      ("msg", 0, 2, "2. call_on_soon(s1, deposit(500)) -> s2", "Same flight! PipelineMode.calleeTarget + membranes"),
      ("msg", 0, 3, "3. notify(s2) + LVar guard(lo >= 480)", "Same flight! PipelineMode.arg + early threshold"),
      ("msg", 1, 2, "4. Narrow LVar: [0, inf] -> [490, 510]", "@confluent Tier-0 join (0 chain touches)"),
      ("note", 3, "490 >= 480:\nearly guard fires!"),
      ("msg", 2, 3, "5. Resolve s1, s2 over 48 B DRGLINK/BUS/v1", "ZK cut elimination; settledIds records s1, s2 once"),
    ),
    col-spacing: 3.9,
    row-step: 0.94,
  ),
  caption: [One-flight `Soonvar<T>` callee-target and argument pipelining (`call_on_soon`) combined with `@confluent` `LVar` interval narrowing. Bob's threshold guard fires once narrowing establishes `lo >= 480`, before full settlement completes.],
) <fig-soon-pipeline-ladder>

== Constraint families and monotonic lattice narrowing

A `SoonEntry` may carry any conjunction of seven `SoonConstraint` modes, covering guarded bounties, multi-provider races, confidential outputs, and progressive bounds:

#manual-table(
  (118pt, 1fr, 118pt),
  [*Constraint mode*], [*Checked property at narrowing or resolution*], [*Typical application*],
  [`semVmPredicate`], [Concrete witness $x$ satisfies an arbitrary `SemVmBook` predicate $P(x)$ pinned by `constraintBookVk`.], [Type-checked oracle payloads, `.zolean` proofs.],
  [`provenancePin`], [Resolution must originate from a specified book `vk` and authorized holder principal.], [Attested `pqtlsn` notary or trusted issuer.],
  [`lightconeWindow`], [Causal ancestor `Digest48` matches the lightcone, and resolution occurs within `[openEra, expiryEra]` on `ClockWheel`.], [Timeout-bounded settlement and freshness.],
  [`stapledPool5Bounty`], [Binds a `Pool5CellValuePort` grief-bond or keeper bounty released atomically upon valid resolution.], [Permissionless solver and keeper incentives.],
  [`veiledRabePolicy`], [Pins a `DRGRABE1` multi-role encryption policy digest controlling who may read the resolved payload.], [Confidential multi-party workflow outputs.],
  [`crossSoonRace`], [Links a 1-of-$K$ group of sibling `Soonvar`s: the first valid resolution atomically breaks every losing peer with `.raceLost winnerId`.], [Competitive RFQ fills and hedged failover.],
  [`confluentLattice`], [Attaches an `IntervalBound` plus optional early lower-bound guard `thr`; updates via Tier-0 `@confluent` join $union.sq$.], [Progressive bid bounds and early risk checks.],
)

=== Interval narrowing over Tier 0

Each `confluentLattice` constraint maintains a closed integer interval `IntervalBound` drawn from `{unbounded, range lo hi (lo <= hi), empty}`. Narrowing combines two bounds via interval intersection:
$ [l_1, h_1] union.sq [l_2, h_2] = "mkRange"(max(l_1, l_2), min(h_1, h_2)), $
where `mkRange lo hi` collapses directly to `.empty` whenever $h < l$. Why does a raw `readInterval()` call violate determinism, whereas a threshold predicate `lo >= thr` remains deterministic? Two replicas receiving narrowings `[100, 900]` and `[490, 510]` in opposite orders observe different intermediate endpoints, yet both cross `lo >= 480` monotonically and converge to the same intersection `[490, 510]` (#link(<appA-lvars-calm-wheels>)[Appendix A.4]).

#invariant-box(
  "LVar join-semilattice and early guard soundness",
  [`IntervalBound.join` is associative, commutative, and idempotent (`IntervalBound.join_{assoc,comm,idem}`). Whenever a narrowed interval satisfies `lo >= thr`, every future valid narrowing preserves `lo' >= thr` (`join_preserves_lowerGuard`), so any early downstream guard triggered by `triggersLowerGuard` remains permanently sound (`triggersLowerGuard_sound`). If conflicting bounds yield `hi < lo`, the `Soonvar` collapses immediately to `.broken .unsatisfiable`.],
  src: "PanZk/Bushel/Soonvar.lean (IntervalBound.join_assoc, join_comm, join_idem, triggersLowerGuard_sound)",
)

== Lifecycle discipline and expiry cascades

Every `Soonvar` passes through a single-assignment lifecycle inside `SoonTable`: it begins `.pending`, may undergo zero or more monotonic `LVar` narrowings, and ends permanently in either `.resolved digest` or `.broken reason` (`BrokenReason` covers `.expired nowEra`, `.upstreamBroken causeId`, `.unsatisfiable`, `.raceLost winnerId`, and `.membraneRevoked`).

Consider what goes wrong if a promise table drops resolved IDs during garbage collection or expires an upstream promise without touching its pipelined children. Reclaiming an old ID after its deadline allows an attacker to re-allocate the same `SoonId` and resolve it a second time, breaking single-assignment semantics. Leaving downstream pipelined promises `s_2` and `s_3` lingering in `.pending` after `s_1` expires strands escrowed collateral and traps waiting `Cell`s indefinitely.

`SoonTable` eliminates both hazards through four state invariants. First, `SoonTable.allocate` rejects any `SoonId` already present in `entries` or `settledIds`. Second, `SoonTable.resolve` requires a matching `(soonId, expectedHeader)`, verifies that every membrane in the transitive stack is still live in `MembraneRegistry`, enforces `openEra <= nowEra <= expiryEra`, and permanently inserts `soonId` into `settledIds`. Third, when `ClockWheel` (#link(<appA-lvars-calm-wheels>)[Appendix A.4]) advances past `expiryEra`, `evictExpiredAndCascade` marks every expired pending `Soonvar` `.broken (.expired nowEra)` and walks downstream causal edges to mark every dependent pipelined `Soonvar` `.broken (.upstreamBroken causeId)`. Fourth, sweeping expired entries never deletes records from `settledIds`, so an already-resolved `SoonId` can never be re-allocated or resolved again after its deadline passes.

#pseudocode("SoonTable resolution and transitive ClockWheel expiry cascade")[
  fn resolve(table, reg, now\_era, soon\_id, presented\_hdr, witness):\
  #h(1.2em)if soon\_id in table.settledIds:                 return none\
  #h(1.2em)let Some(entry) = table.pending(soon\_id)        else return none\
  #h(1.2em)if entry.header != presented\_hdr:               return none\
  #h(1.2em)if !all\_membranes\_live(reg, entry.membranes):   return none\
  #h(1.2em)if !(entry.openEra <= now\_era <= entry.expiryEra): return none\
  #h(1.2em)if !check\_all\_7\_constraints(entry, witness):    return none\
  #h(1.2em)table.mark\_resolved(soon\_id, witness.commit48)\
  #h(1.2em)table.settledIds.insert(soon\_id)\
  #h(1.2em)for peer in entry.race\_peers:\
  #h(2.4em)table.mark\_broken(peer, BrokenReason.raceLost(soon\_id))\
  #h(1.2em)return some(table)\
\
  fn evictExpiredAndCascade(table, now\_era):\
  #h(1.2em)let worklist = [id for (id, e) in table.pending if e.expiryEra < now\_era]\
  #h(1.2em)for id in worklist:\
  #h(2.4em)table.mark\_broken(id, BrokenReason.expired(now\_era))\
  #h(1.2em)while let Some(cause) = worklist.pop():\
  #h(2.4em)for dep in table.dependents(cause):\
  #h(3.6em)if table.is\_pending(dep):\
  #h(4.8em)table.mark\_broken(dep, BrokenReason.upstreamBroken(cause))\
  #h(4.8em)worklist.push(dep)\
  #h(1.2em)\/\/ Invariant: table.settledIds is never pruned!
]

#spec-card(
  "Soonvar<T> allocation, resolution, and expiry cascade",
  tag: "SoonTable / SOONVR01 / evictExpiredAndCascade",
  purpose: [Manage single-assignment constrained dataflow variables supporting argument and callee-target pipelining, `@confluent` narrowing, and deterministic timeout failure propagation.],
  inputs: [`SoonTable`, `MembraneRegistry`, `nowEra`, `SoonId`, `48 B` `SoonPortHeader` commitment, and constraint satisfaction witness.],
  outputs: [Updated `SoonTable` with resolved `SoonId` recorded permanently in `settledIds`, losing race peers broken, or transitive `.upstreamBroken` cascade on expiry.],
  law: [(1) `soonPortHeader_binding_or_collision` reduces header forgery to an explicit finite `CollisionAmong H`; (2) `resolve_prevents_second_resolve`; (3) `evictExpiredAndCascade_preserves_settledIds`.],
  refusals: [Duplicate `SoonId` overwrite, mismatched `SoonPortHeader`, revoked transitive membrane, out-of-window `nowEra`, unsatisfied constraint predicate, or second resolution of a settled `SoonId`.],
  proof: [PanZk/Bushel/Soonvar.lean (soonPortHeader_binding_or_collision, resolve_prevents_second_resolve, evictExpiredAndCascade_preserves_settledIds)],
)

#counterexample-box(
  "Four Soonvar attacks refuted",
  [`Soonvar.lean` proves four adversarial attacks fail by construction: (1) attempting to overwrite a live `Soonvar` with a fresh header under the same `SoonId` returns `none`; (2) presenting a tampered constraint or membrane header fails header correlation; (3) revoking an export membrane blocks resolution of every pipelined promise carrying that membrane; and (4) advancing past an upstream `Soonvar`'s `expiryEra` deterministically breaks every downstream pipelined dependent across the chain.],
  src: "PanZk/Bushel/Soonvar.lean",
)

== Standing reactivity over event streams

Because a `Soonvar<T>` is single-assignment, it terminates permanently once resolved or broken. Long-lived services—such as monitoring an oracle price feed, auto-rebalancing a `DRGPOOL5` vault, or waking a Public Operatorless Agent on every new inbox event—need standing subscriptions that fire across arbitrarily many deliveries without allowing the same event to trigger twice.

DreggOS provides standing multi-fire reactivity through two structures. An *`EventStream`* is an append-only hash-chained sequence of typed event records indexed by increasing sequence numbers `seq`. A *`ReactiveTrigger`* is a persistent subscription `(streamId, filterVk, cursorSeq, bitmap, active)` carrying a `64 B` `SlidingReactionBitmap512` that records at-most-once delivery across a 512-sequence sliding window (`0.938 ns` per membership check in native Rust).

Whenever an event with `seq > cursorSeq` passes `filterVk` (verified via a `sem_vm` or `DRGLINK/BUS/v1` filter proof), `fireOnEvent` invokes the subscribed handler, sets `seq`'s bit in `SlidingReactionBitmap512`, advances the window cursor when needed, and keeps `active = true` so future events continue firing indefinitely. Any replayed sequence number or stale event below the sliding window floor is refused.

#spec-card(
  "Standing multi-fire reactivity",
  tag: "EventStream / ReactiveTrigger / SlidingReactionBitmap512",
  purpose: [Subscribe a `Cell` to recurring events on an append-only hash-chained stream with multi-fire liveness and at-most-once replay protection.],
  inputs: [`ReactiveTrigger` state, stream event `(seq, payloadDigest)`, and `filterVk` acceptance witness.],
  outputs: [Triggered handler invocation plus updated `cursorSeq` and `64 B` `SlidingReactionBitmap512`, keeping `active = true`.],
  law: [(1) `fireOnEvent_stays_active_and_blocks_replay`: firing on a fresh `seq` preserves `active = true` while making any subsequent fire on the same `seq` fail; (2) `sliding_bitmap_at_most_once_sound`: out-of-order deliveries within the 512-tick window are accepted at most once, and stale events below the window floor are refused.],
  refusals: [Replayed `seq` already set in `SlidingReactionBitmap512`, stale `seq` below the sliding window floor, inactive trigger, or event failing `filterVk`.],
  proof: [PanZk/Bushel/Soonvar.lean (fireOnEvent_stays_active_and_blocks_replay) · Dsig/Crypto/StreamingVoleAndKkt.lean (sliding_bitmap_at_most_once_sound)],
)
