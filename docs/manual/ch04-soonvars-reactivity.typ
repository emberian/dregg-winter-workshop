#import "_style.typ": *
#import "_diagrams.typ": *

= Soonvars, Pipelined Dataflow, Lattice Narrowing, and Standing Reactivity

When a `Cell` calls another `Cell` across a trust cut—or awaits a web attestation, an off-chain solver fill, or a cross-chain proof—blocking the calling `Lair` until the remote computation finishes serializes distributed workflows into slow round-trip chains. Conversely, resolving a future via an unconstrained callback weakens capability confinement and breaks zero-knowledge composition.

DreggOS solves both problems with two complementary primitives: *`Soonvar<T>`*, a single-assignment cryptographically constrained dataflow variable, and *standing multi-fire `ReactiveTrigger`s* over append-only hash-chained `EventStream`s.

== Unifying CapTP Promises and Pending Proof Holes (`Soonvar<T>`)

A `Soonvar<T>` consolidates two mechanisms that historically lived in separate layers—asynchronous distributed capability promises (`ZkPromise` in CapTP) and unresolved zero-knowledge proof inputs (`PendingHole`)—into one canonical object managed by each `Lair`'s `SoonTable`. Its semantics combine three formal pillars:

1. *Yoneda / Coend Pipelining (`call_on_soon`):* A caller may pass an unresolved `Soonvar` either as an invocation argument (`PipelineMode.arg`) *or* as the unresolved callee capability target itself (`PipelineMode.calleeTarget`). Pipelining propagates transitive `MembraneId` stacks and causal dependency edges forward in one message flight without waiting for intermediate round trips.
2. *Kuper `LVar` `@confluent` Lattice Narrowing:* Before its exact concrete value is revealed, an unresolved `Soonvar` can monotonically tighten an `IntervalBound` constraint via join $union.sq$ (interval intersection). Because interval intersection is commutative, associative, and idempotent, narrowing runs purely in Tier 0 with zero ordering consensus; as soon as the lower bound crosses a registered threshold (`lo >= thr`), downstream threshold guards fire early without waiting for full settlement.
3. *Girard / `DagPcd` Zero-Knowledge Cut Elimination:* When the producer finally supplies a concrete witness satisfying all attached constraints, resolution binds the value across a salted 48-byte `DRGLINK/BUS/v1` commitment (`SoonPortHeader`, schema `"SOONVR01"`). Downstream proofs import that same 48-byte port commitment to discharge the proof hole without learning any private producer witness.

#rationale("Why Pipelining Callee Targets Eliminates Round-Trip Stalls")[
  Suppose Alice asks a remote factory `Cell` to open an escrow (`s1 = factory.openEscrow()`) and immediately wants to deposit coins into that escrow (`s2 = s1.deposit(coins)`) and route the receipt to Bob (`s3 = bob.notify(s2)`). With argument-only futures, Alice must wait one full network round trip (plus proof generation) to learn `s1`'s address before sending `deposit`. With `PipelineMode.calleeTarget`, Alice dispatches all three invocations in a single flight, attaching `s1`'s `48 B` `SoonPortHeader` directly as the target of `s2` and `s2`'s header as the argument of `s3` (@fig-soon-pipeline-ladder).
]

=== Canonical `SoonPortHeader` Wire Commitment (`SOONVR01`)

Every `Soonvar` binds its complete security envelope—including its full 256-bit transitive `fullMembraneRoot` (eliminating 64-bit membrane-stack truncation attacks)—into a deterministic canonical word preimage hashed under domain `"SOONHDR1"` into a 32-byte payload, which is then committed with a non-zero 256-bit salt into a `48 B` `DRGLINK/BUS/v1` port digest (@fig-soon-port-header).

#figure(
  kind: image,
  stack(dir: ttb, spacing: 10pt,
    align(center, text(size: 8.1pt, weight: "bold", fill: rgb("#163857"))[
      (a) Canonical `SoonPortHeader` Preimage (`186 B` hashed under `"SOONHDR1"` $->$ `32 B` `payload`)
    ]),
    bitfield-ruler((
      (40, [`header scalars`], [`5 × u64`], rgb("#eaf0f6")),
      (32, [`fullMembraneRoot`], [`stack`], rgb("#fbf5ec")),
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
  caption: [Wire commitment layout of `SoonPortHeader` (`SOONVR01`). Five header scalars (`domSoonHeader`, `soonId`, `mode`, `openEra`, `expiryEra`), the full 256-bit `fullMembraneRoot`, stapled/lattice digests, and `50 B` `constraintBookVk` fold into a 32-byte payload before salted `48 B` `DRGLINK/BUS/v1` commitment.],
) <fig-soon-port-header>

#figure(
  sequence-ladder(
    (
      ("Alice's Lair", "Caller", rgb("#eef4fa")),
      ("Factory Cell", "Producer (s1)", rgb("#f3f7ee")),
      ("Escrow Cell", "Target (s2)", rgb("#fdf8f2")),
      ("Bob's Lair", "Observer / Guard", rgb("#f6f2fa")),
    ),
    (
      ("note", 0, "Legacy RPC:\n3 sequential RTTs"),
      ("msg", 0, 1, "1. openEscrow() -> SoonId s1", "Allocates s1 with SoonPortHeader(SOONVR01)"),
      ("msg", 0, 2, "2. call_on_soon(s1, deposit(coins)) -> s2", "Same flight! PipelineMode.calleeTarget + membranes"),
      ("msg", 0, 3, "3. notify(s2) + LVar guard(lo >= thr)", "Same flight! PipelineMode.arg + early threshold"),
      ("msg", 1, 2, "4. Narrow LVar: [0, inf] -> [thr, max]", "@confluent Tier-0 join (0 chain touches)"),
      ("note", 3, "lo >= thr:\nearly guard fires!"),
      ("msg", 2, 3, "5. Resolve s1, s2 over 48 B DRGLINK/BUS/v1", "ZK cut elimination; settledIds records s1, s2 once"),
    ),
    col-spacing: 3.9,
    row-step: 0.94,
  ),
  caption: [One-flight `Soonvar<T>` callee-target and argument pipelining (`call_on_soon`) combined with `@confluent` `LVar` interval narrowing. Downstream threshold guards fire as soon as narrowing establishes `lo >= thr`, without waiting for full resolution.],
) <fig-soon-pipeline-ladder>

== The Seven Constraint Families and Monotonic Lattice Narrowing

A `SoonEntry` may attach any conjunction of seven orthogonal constraint families (`SoonConstraint`), enabling workflows ranging from guarded financial bounties to multi-provider races:

#manual-table(
  (118pt, 1fr, 118pt),
  [*Constraint Mode*], [*Checked Property at Narrowing or Resolution*], [*Typical Application*],
  [`semVmPredicate`], [Concrete witness $x$ satisfies an arbitrary `SemVmBook` predicate $P(x)$ pinned by `constraintBookVk`.], [Type-checked oracle payloads, `.zolean` proofs.],
  [`provenancePin`], [Resolution must originate from a specified book `vk` and authorized holder principal.], [Attested `pqtlsn` notary or trusted issuer.],
  [`lightconeWindow`], [Causal ancestor `Digest48` matches the lightcone, and resolution occurs within `[openEra, expiryEra]` on `ClockWheel`.], [Timeout-bounded settlement and freshness.],
  [`stapledPool5Bounty`], [Binds a `Pool5CellValuePort` grief-bond or keeper bounty released atomically upon valid resolution.], [Permissionless solver and keeper incentives.],
  [`veiledRabePolicy`], [Pins a `DRGRABE1` multi-role encryption policy digest controlling who may read the resolved payload.], [Confidential multi-party workflow outputs.],
  [`crossSoonRace`], [Links a 1-of-$K$ group of sibling `Soonvar`s: the first valid resolution atomically breaks every losing peer with `.raceLost winnerId`.], [Competitive RFQ fills and hedged failover.],
  [`confluentLattice`], [Attaches an `IntervalBound` plus optional early lower-bound guard `thr`; updates via Tier-0 `@confluent` join $union.sq$.], [Progressive bid bounds and early risk checks.],
)

=== Monotonic `IntervalBound` Narrowing

Each `confluentLattice` constraint maintains a closed integer interval `IntervalBound` drawn from `{unbounded, range lo hi (lo <= hi), empty}`. Narrowing combines two bounds via interval intersection:
$ [l_1, h_1] union.sq [l_2, h_2] = "mkRange"(max(l_1, l_2), min(h_1, h_2)), $
where `mkRange lo hi` collapses directly to `.empty` whenever $h < l$. Because $union.sq$ is associative, commutative, and idempotent, replicas can exchange partial bounds in any order over Tier-0 gossip and always converge to the exact same interval.

#invariant-box(
  "LVar Join-Semilattice and Early Guard Soundness",
  [`IntervalBound.join` is associative, commutative, and idempotent (`IntervalBound.join_{assoc,comm,idem}`). Whenever a narrowed interval satisfies `lo >= thr`, every future valid narrowing preserves `lo' >= thr` (`join_preserves_lowerGuard`), so any early downstream guard triggered by `triggersLowerGuard` remains permanently sound (`triggersLowerGuard_sound`). If conflicting bounds yield `hi < lo`, the `Soonvar` collapses immediately to `.broken .unsatisfiable`.],
  src: "PanZk/Bushel/Soonvar.lean (IntervalBound.join_assoc, join_comm, join_idem, triggersLowerGuard_sound)",
)

== Lifecycle Discipline and Transitive `ClockWheel` Expiry Cascades

Every `Soonvar` passes through a strict single-assignment lifecycle inside `SoonTable`: it begins `.pending`, may undergo zero or more monotonic `LVar` narrowings, and terminates permanently in either `.resolved digest` or `.broken reason` (`BrokenReason` covers `.expired nowEra`, `.upstreamBroken causeId`, `.unsatisfiable`, `.raceLost winnerId`, and `.membraneRevoked`).

Four invariants prevent state corruption across pipelined dependency graphs:
1. *No duplicate allocation:* `SoonTable.allocate` refuses any `SoonId` already present in `entries` or `settledIds`.
2. *Exact header correlation & single-use settlement:* `SoonTable.resolve` requires exact `(soonId, expectedHeader)` match, checks that every membrane in the `Soonvar`'s transitive stack is still live in `MembraneRegistry`, verifies `openEra <= nowEra <= expiryEra`, and permanently inserts `soonId` into `settledIds`.
3. *Transitive expiry cascade:* When the `ClockWheel` advances past `expiryEra`, `evictExpiredAndCascade` transitions every expired pending `Soonvar` to `.broken (.expired nowEra)` and walks downstream causal edges to mark every dependent pipelined `Soonvar` `.broken (.upstreamBroken causeId)`.
4. *Replay-bit preservation:* Sweeping expired entries never deletes records from `settledIds`, so an already-resolved `SoonId` can never be re-allocated or resolved a second time after its deadline passes.

#pseudocode("SoonTable Resolution and Transitive ClockWheel Expiry Cascade")[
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
  #h(1.2em)\/\/ Invariant: table.settledIds is strictly unchanged!
]

#spec-card(
  "Soonvar<T> Allocation, Resolution, and Expiry Cascade",
  tag: "SoonTable / SOONVR01 / evictExpiredAndCascade",
  purpose: [Manage single-assignment constrained dataflow variables supporting argument and callee-target pipelining, `@confluent` narrowing, and deterministic timeout failure propagation.],
  inputs: [`SoonTable`, `MembraneRegistry`, `nowEra`, `SoonId`, `48 B` `SoonPortHeader` commitment, and constraint satisfaction witness.],
  outputs: [Updated `SoonTable` with resolved `SoonId` recorded permanently in `settledIds`, losing race peers broken, or transitive `.upstreamBroken` cascade on expiry.],
  law: [(1) `soonPortHeader_binding_or_collision` reduces header forgery to an explicit finite `CollisionAmong H`; (2) `resolve_prevents_second_resolve`; (3) `evictExpiredAndCascade_preserves_settledIds`.],
  refusals: [Duplicate `SoonId` overwrite, mismatched `SoonPortHeader`, revoked transitive membrane, out-of-window `nowEra`, unsatisfied constraint predicate, or second resolution of a settled `SoonId`.],
  proof: [PanZk/Bushel/Soonvar.lean (soonPortHeader_binding_or_collision, resolve_prevents_second_resolve, evictExpiredAndCascade_preserves_settledIds)],
)

#tooth-box(
  "Four Soonvar Failure Modes Refuted",
  [`Soonvar.lean` pins four adversarial attacks as explicit `#tooth` theorems: (1) `tooth_duplicate_soon_id_overwrite_refused` blocks overwriting a live `Soonvar` with a fresh header; (2) `tooth_wrong_header_cannot_resolve_soonvar` blocks resolving a `SoonId` with a tampered constraint or membrane header; (3) `tooth_revoked_membrane_blocks_soonvar_resolution` prevents resolving a pipelined promise after its export membrane is revoked; and (4) `tooth_expiry_cascades_across_pipelined_chain` verifies that expiring an upstream `Soonvar` deterministically breaks every downstream pipelined dependent.],
  src: "PanZk/Bushel/Soonvar.lean",
)

== Standing Multi-Fire Reactivity (`EventStream` and `ReactiveTrigger`)

Because a `Soonvar<T>` is single-assignment by design, it terminates permanently once resolved or broken. Long-lived workflows—such as monitoring an oracle price stream, auto-rebalancing a `DRGPOOL5` vault, or waking an autonomous agent on every new inbox event—require standing multi-fire subscriptions that survive arbitrarily many deliveries without opening replay holes.

DreggOS provides standing reactivity through two paired structures:
- *`EventStream`:* An append-only hash-chained sequence of typed event records indexed by strictly increasing sequence numbers `seq`.
- *`ReactiveTrigger`:* A persistent subscription binding `(streamId, filterVk, cursorSeq, bitmap, active)`. Each trigger carries a compact `64 B` `SlidingReactionBitmap512` tracking exact at-most-once delivery across a 512-sequence sliding window (`0.938 ns` per membership check in native Rust).

Whenever an event with `seq > cursorSeq` passes `filterVk` (verified via a `sem_vm` or `DRGLINK/BUS/v1` filter proof), `fireOnEvent` dispatches the subscribed handler, marks `seq` in `SlidingReactionBitmap512`, advances the window cursor when needed, and keeps `active = true` so subsequent events continue firing indefinitely. Any replayed or out-of-window sequence number is unconditionally refused.

#spec-card(
  "Standing Multi-Fire Reactivity",
  tag: "EventStream / ReactiveTrigger / SlidingReactionBitmap512",
  purpose: [Subscribe a `Cell` to recurring events on an append-only hash-chained stream with guaranteed multi-fire liveness and strict at-most-once replay protection.],
  inputs: [`ReactiveTrigger` state, stream event `(seq, payloadDigest)`, and `filterVk` acceptance witness.],
  outputs: [Triggered handler invocation plus updated `cursorSeq` and `64 B` `SlidingReactionBitmap512`, keeping `active = true`.],
  law: [(1) `fireOnEvent_stays_active_and_blocks_replay`: firing on a fresh `seq` preserves `active = true` while making any subsequent fire on the same `seq` fail; (2) `sliding_bitmap_at_most_once_sound`: out-of-order deliveries within the 512-tick window are accepted at most once, and stale events below the window floor are refused.],
  refusals: [Replayed `seq` already set in `SlidingReactionBitmap512`, stale `seq` below the sliding window floor, inactive trigger, or event failing `filterVk`.],
  proof: [PanZk/Bushel/Soonvar.lean (fireOnEvent_stays_active_and_blocks_replay) · Dsig/Crypto/StreamingVoleAndKkt.lean (sliding_bitmap_at_most_once_sound)],
)
