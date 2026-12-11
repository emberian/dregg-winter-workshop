# Survey lane `breadstuffs-substrate`: breadstuffs as a world computer

Scope: `/Users/ember/dev/breadstuffs` (HEAD as of 2026-12-10, repo dirty with other lanes' work),
minus the epistemic/sheaf thread and the `fhegg-*` crates (other lanes). Read whole: `README.md`,
`GOALS-INDEX.md`, `STATUS.md`, `GOAL-FEDERATION.md`, `GOAL-DISTRIBUTED-DEOS.md`, `GOAL-PQ.md`,
`GOAL-VERIFIED-SYSTEM.md`, `GOAL-GREENS-THAT-MEAN-SOMETHING.md`, the three named plans,
`/Users/ember/dev/BREADSTUFFS_MINIDREGG_SUBSUMPTION_AUDIT_2026-08-09.md`. Read in part:
`GOAL-HONEST-VERIFICATION.md` (first ~15 KB), `GOAL-MULTICHAIN-SETTLEMENT.md` (first 150 lines of a
90K-token file, plus its heading list), the two audits (header, verdict, findings, and the seams in
my area), `HORIZONLOG.md` (21,257 lines: heading index plus the entries cited below). Crates: lib.rs
module docs of every crate named in the brief, plus `captp/src/{verified_gate,fraud_proof,custody}.rs`
headers. Lean: the modules cited below, read around their statements. **Every Lean statement below
is quoted from source and is unchecked by me** (I built nothing).

Tags: [R] = read in source/doc; [I] = my inference.

Two dating facts matter for everything below:
- The plans (`plans/*.md`) and audits (`audits/AUDIT-*.md`) date from **2026-05-23..26**, before the
  "dregg3" eight-verb kernel, the Lean-executor cutover and the PQ hybrid sweep. They cite paths
  that no longer exist (`cell/src/note_bridge.rs`, `turn/src/executor.rs:7247`). Read them as the
  design intent of May, not as the state of HEAD. [R: `git log` first/last dates]
- **Breadstuffs is now reference material.** HORIZONLOG 2026-09-19: "Ember selected **Mini as the
  New World construction home**, with Bread as reference." The 2026-08-09 subsumption audit lays out
  what minidregg must take over and how. [R: `HORIZONLOG.md:44-49`]

---

## 1. Inventory

### 1.1 The world-computer model as breadstuffs states it

- **Kernel sentence** [R, `README.md:165-168`]: "A turn is the exercise of an attenuable,
  proof-carrying token over owned state, leaving a verifiable receipt."
- **Four substances, eight verbs** [R, `README.md:172-189`]: value (linear balances; "an asset *is*
  its issuer cell, which carries −supply, so every asset's sum is identically zero"), state
  (programmable slots), authority ("a capability tree that grows only by authorized,
  receipt-disclosed production from held connectivity and narrows freely"), evidence ("monotone
  nullifier / commitment / epoch ledgers"). Verbs `create · write · move · grant · revoke ·
  shield/unshield · lifecycle · exercise`, with minimality/completeness theorems in
  `metatheory/Dregg2/Substrate/VerbRegistry.lean` (not read by me).
- **One `Pred` algebra for four guard polarities** [R, `README.md:200-203`]: caveat (imposed on
  delegated power), program (maintained on self), precondition (required of a turn), intent demand
  (wanted of the world).
- **Five assurance guarantees A–E + R** [R, `README.md:282-326`], with an honest 2026-07-30 scoping of
  E: the deployed light client's fold "carries no capability chain, no nullifier and no revocation
  epoch, so authority and freshness are not merely unproven there — they are **not inputs to the
  fold**. A light client also does not learn that a history was *finalized* rather than a
  well-formed fork unless it separately checks a committee certificate".

### 1.2 Crates in my area (size, live span, what they are) [R]

| crate | Rust lines | first..last commit | what it is |
|---|---:|---|---|
| `captp` | 17,688 | 05-23..07-31 | sturdy refs (swiss numbers), handoff certs, distributed GC, store-and-forward, OCapN netlayer, custody receipts, fraud proofs, data-plane Bus, verified-gate seam |
| `blocklace` | 20,142 | 05-23..08-09 | Cordial-Miners DAG, tau ordering, constitution/governance votes, equivocation evidence, hybrid PQ block signing |
| `federation` | 18,656 | 05-19..09-30 | after Morpheus died: BLS threshold QCs, attested revocation roots, checkpoints, epochs, solo mode |
| `intent` | 27,679 | 05-20..09-29 | intent engine: matcher, ring solver, PIR, delay pool, commit-reveal, agent mandates, 7-layer "trustless" protocol, verified settle |
| `cell` | 62,416 | 05-19..09-30 | cell state, programs/`StateConstraint`, ledger, migration, commitments |
| `credentials` | 3,684 | 05-24..08-01 | macaroon-backed credentials + STARK presentations |
| `bridge` | 48,345 | 05-19..08-11 | token↔ZK bridge, Solana/ETH/Mina/Midnight/Stripe rails, interchain adapters |
| `chain` | 2,080 | 05-20..09-25 | EVM settlement (DreggVault, CredentialGate, IDreggSettlement), gnark wrap |
| `cosmos-lightclient` / `-lock` / `-settlement` | 3,115 / 1,035 / 1,510 | 07-11..08-08 | Tendermint+ICS-23 verification; CosmWasm escrow; CosmWasm Groth16 verifier |
| `collective-choice` | 1,764 | 07-06..07-24 | vote engine welding WriteOnce ballots, Monotonic tally, AffineLe quorum, non-amplifying delegation |
| `commons-arbiter` | 1,412 | 07-06..08-03 | "AI authority nobody owns": attested ruling + ⌊2n/3⌋+1 operator quorum |
| `confined-swarm` | 1,521 | 07-06..08-03 | N forked confined agents, one source each, budget split, attested reports |
| `attested-dm` | 18,315 | 07-06..08-08 | attested AI dungeon master with certified prompt |
| `braid-hook` | 588 | 07-22..08-07 | entity composition through the Custom-VK door, outcome welded to a committed cell field |
| `dfa-federation` | 262 | 06-24..07-27 | BLS-threshold-governed DFA route-table swaps |

### 1.3 Key Lean definitions and theorems (quoted; unchecked by me)

**Authority grades / the structural-rule ladder**

- `metatheory/Dregg2/Spec/Conservation.lean:78` and, separately, `metatheory/Dregg2/Exec/Effect.lean:55`:
  ```lean
  inductive LinearityClass where
    | Conservative | Monotonic | Terminal | Generative | Annihilative | Neutral
  ```
  (Spec version capitalized, Exec version lowercase; "Exactly six, mirroring `turn/src/action.rs`".)
  `requiresPairedSibling` is true only for `conservative`; `disclosesNonConservation` only for
  `generative`/`annihilative` (`Exec/Effect.lean:68-85`).
- `metatheory/Dregg2/Resource/TokenAutonomy.lean:117`:
  ```lean
  theorem no_substitution_of_idempotent
      {P : Type u} {F : Type v} [CommMonoid P] [CommMonoid F] [IsCancelMul F]
      {a : P} (hidem : a * a = a) (hne : a ≠ 1) (s : SoundSubstitution P F) : False
  ```
  Doc: "'Have-it-twice = have-it-once' is idempotence; it is the algebraic signature of
  *authority/membership*, the opposite of a *quantity*." A protocol whose conserved resource has a
  non-unit idempotent (caps, nullifier sets) cannot be losslessly carried by a cancellative token
  (money).
- `collective-choice/src/lib.rs` doc [R]: one-vote via `StateConstraint::WriteOnce` (an affine slot),
  tally via `StateConstraint::Monotonic`, quorum via `StateConstraint::AffineLe { M·RESOLVED − Σ TALLY_i ≤ 0 }`,
  liquid delegation via `Mandate::sub_delegate` ("AND-only macaroon attenuation") with
  `DelegTree::no_amplify`, plus a nullifier set; "a double vote is refused three independent ways".
- `metatheory/Dregg2/Authority/AffineBridge.lean` doc [R]: two independently grown `affineSum`s
  (`Exec.Program.affineSum : Option Int`, fail-closed on absent field; `RelationalClosure.affineSum : Int`,
  `getD 0`) proved to coincide where both are defined (`programAffineSum_eq_relClosure`).

**Liveness, GC, forgetting** (`metatheory/Dregg2/Liveness.lean`)

- `:244` `theorem dead_undecidable (n : ℕ) : ¬ ∃ d : Code → Bool, Computable d ∧ (∀ c : Code, d c = true ↔ Dead (haltGraph ((eval c n).Dom)) 1)` — by reduction from `ComputablePred.halting_problem`.
- `:294` `theorem lease_completes_deadness (g) (l : Lease) (now) (c) (hdead : Dead g c) (hexp : leaseExpired l now = true) : ¬ Live g l now c`, where `Live g l now c := reachable g c ∨ leaseExpired l now = false`.
- `:330` `theorem gc_safety_local (g) (c) (hlocal : LocalEvidence g c) : ¬ hasInbound g c` (proof: `exact hlocal`; `LocalEvidence` is definitionally `refcountZero`).
- `:367` `theorem revocation_needs_consensus (parties) (d) (view) (hsound : CrossVatSound parties d view) (hgate : ∀ v, view v d → d.agreeing v) : Consensus parties d` (proof: `exact hgate v (hsound v hv)`).
- `:445` `theorem crossvat_cycle_leaks (col : SoundLocalCollector) (g) (a b) (hcyc : CrossVatCycle g a b) : col.collect g a = false ∧ col.collect g b = false`.
- `:473` `theorem leak_bounded_by_lease … : ¬ Live g l now a`.
- `metatheory/Dregg2/Distributed/CheckpointPrune.lean` (header): "pruning a checkpoint NEVER drops a
  finalized turn from the RECOVERABLE history, and a node that recovers from a checkpoint reaches the
  SAME finalized executed state", modeling `RetentionPolicy::would_prune` (`:150 forever_prunes_nothing`,
  `:156 wouldPrune_below_checkpoint`); the header says the recovery reduction is "proved RELATIVE to"
  a hypothesis (line 65).

**Availability (in the DA sense)**

- `metatheory/Dregg2/Storage/Availability.lean:34`:
  ```lean
  theorem verifiable_erasure_recovers (k n : ℕ) (p candidate : F[X])
      (hp : p.natDegree < k) (hc : candidate.natDegree < k)
      (pts : Fin n → F) (hinj : Function.Injective pts)
      (S : Finset (Fin n)) (hk : k ≤ S.card)
      (haudit : ∀ i ∈ S, encodeShard candidate (pts i) = encodeShard p (pts i)) :
      candidate = p
  ```
  composed in prose with `Retrievability.por_sound_or_collides` (`:67`, "genuine, or here is the collision").
- `metatheory/Dregg2/Lightclient/NonOmissionAttack.lean:169 recStateCommit_admits_receipt_omission`
  (the kernel-digest limb is unchanged when a receipt is dropped) and `:141`:
  ```lean
  theorem newRoot_binds_log … (hCompressN : compressNInjective compressN)
      (s s' : ChainStep) (ht : s.turn = s'.turn)
      (h : ChainStep.newRoot CH RH cmb compress compressN s = ChainStep.newRoot CH RH cmb compress compressN s') :
      s.post.log = s'.post.log
  ```
  plus an `_orBreak` form (`:123`) that yields a collision instead of assuming injectivity.
- `captp/src/custody.rs` / `captp/src/fraud_proof.rs` (Rust, mirrors `Dregg2/Exec/CustodyReceipt.lean`):
  a relay signs a `CustodyReceipt` promising delivery-or-refund by `accept_by`; `FraudProof::verify`
  "convicts IFF the operator signed `X`, the deadline has passed, and the owner-anchored fact shows
  `not-X`"; Lean headline names `accepted_and_dropped_is_convictable`, `honest_relay_not_slashable`.
  "The verdict is a PURE FUNCTION of two owner-held inputs … no global ledger / no consensus round."

**Economics** (`metatheory/Dregg2/Distributed/Economics.lean`)

- `:102` `theorem spam_work_bounded_by_fees (φ : FeeSchedule) (hcover : φ.marginalJunkCost ≤ φ.fee) (k : Nat) : φ.networkWork k ≤ φ.feesCollected k` (proof: `Nat.mul_le_mul_left k hcover`).
- `:120` negative tooth `spam_work_unbounded_when_fee_too_low` (fee 1, proveCost 10); `:170 griefing_unprofitable`;
  `:213 proposer_reward_covers_cost` over the deployed 50/30/~20 fee split reused from `Exec.Admission`.
  `proveCost`/`submitCost` are "OPEN" named parameters.
- `metatheory/Dregg2/Storage/ProviderMarket.lean:100 unauthorized_claim_rejected`, `:116 slash_decreases_collateral` (deal cells; not read further).

**Time / knowledge-at-a-time** (`metatheory/Dregg2/Time/`)

- `Deadline` is a sum type forcing `causalAfter` (a lightcone fact: `CausalAfter B E now := precedes B E now`, `Time/Causal.lean`) versus `frameWithin` (an attested wall-clock predicate with explicit skew `δ`, `Time/Frame.lean`).
- `Time/Deadline.lean:183`:
  ```lean
  def WaitCausality (B : Lace) (rt : Frontier → Time) (fs : FrameStatement) (E start now : Frontier) : Prop :=
    waited B rt start now (2 * fs.δ) → FrameHonesty fs (rt start) → CausalAfter B E now
  ```
  `:197 theorem commit_wait_bridge … (_hacc : FrameWithin reg stmtOf fs att) (hw : waited B rt start now (2 * fs.δ)) (hhonest : FrameHonesty fs (rt start)) (hcw : WaitCausality B rt fs E start now) : CausalAfter B E now`
  and `:241 commit_wait_needs_full_2delta` (waiting only δ yields no causal conclusion).

**Meaning / intents** (`metatheory/Dregg2/Intent/`)

- `Intent/Core.lean:70` `structure Intent (R) (B : Lace) (reg) (stmtOf)` with four faces
  `offered wanted : R`, `predicate : R → Prop`, `resource : EscrowWitness offered`,
  `validity : Deadline B reg stmtOf`. Doc: "An **intent** is a *co-receipt*: the same string-diagram
  a receipt attests, but with the interior left as a TYPED HOLE."
- `Intent/Core.lean:129` `theorem fulfill_discharges … : (fulfill i f hpred hlock).outcome = i.wanted ∧ i.predicate (fulfill i f hpred hlock).outcome ∧ (fulfill i f hpred hlock).spentEscrow.locked = false` (proof `⟨rfl, …satisfied, rfl⟩`); `:148 no_double_fulfill`.
- `Intent/Resource.lean`: a resource theory is a symmetric monoidal category; "LINEARITY … is encoded by *withholding* the cartesian copy/delete"; `Converts a c := Nonempty (a ⟶ c)` is "exactly the intent-match relation".
- `Intent/Match.lean`: `Match(A, C) = ∫^B Offer(A → B) × Offer(B → C)` via mathlib's `Types.coend`; `:224 theorem match_iff_converts {A C : R} : Nonempty (Match A C) ↔ Converts A C`; the co-Yoneda collapse is stated as proved (`collapseIso`).
- `Intent/Lifecycle.lean`: publish/fulfill/refund as verified transfers through `recKExecAsset` on the real `bal` ledger (`:124 fulfill_is_settleRing_leg`, `:241 refund_restores`).
- `Intent/Centers.lean`: escrow monad `(– ⊗ M)` over a commutative central monoid in the Drinfeld center (Flake–Laugwitz–Posur); steps 3–5 "explicitly DEFERRED".

**Federation and translation between machines**

- `metatheory/Metatheory/Bridge/InterchainAdapter.lean:53`:
  ```lean
  inductive TrustRung | proof | optimisticWatchtower | committee | rpc
  ```
  "how a foreign chain's finality is trusted, weakest-last … It carries NO proof power by itself — it
  names the epistemic posture".
- `metatheory/Dregg2/Bridge/VerifiedLightClient.lean`: every per-chain client must discharge
  `NoForgery`, `FailClosed`, `NonVacuous` over a `CryptoLeaf` whose `sigSound`/`hashCR` are visible
  structure fields; `toAdapter_foreignFinal_discharged` turns a client into a `proof`-rung adapter.
- `metatheory/Dregg2/Bridge/ConditionalInterchainAdapter.lean` (header): binding foreign evidence to
  local federation, nullifier, recipient, amount; attack model = recipient substitution,
  cross-federation replay, event splicing, Nomad zero defaults, check/use drift.
- `metatheory/Dregg2/Distributed/Fibration.lean`: guarantees as fibres over
  `B = Topology × FaultModel × CryptoStrength` (FaultModel = Sridhar et al.'s 4-dimension space);
  `:222 lift_collapse` (bound 0 at the apex `(single-machine, honest, ideal)`), `:240 not_apex_of_violation`.
- `metatheory/Dregg2/Distributed/CellMigration.lean`: two-phase cross-federation handoff
  (`prepare/accept/commit`), `:220 accept_refuses_double`, `:324 handoff_unique_home` (no double-existence).
- `metatheory/Dregg2/Distributed/FinalizedLightClient.lean:187 light_client_accepts_finalized_history`:
  aggregate verifies ∧ `finalRoot = finalizedRoot` ∧ finality cert is a super-ratification quorum.
- `metatheory/Dregg2/Distributed/LeaveDrain.lean:226 drained_crossing_is_assemblable`, `:242 drain_preserves_pinned`
  (the reconfiguration rule; see §3).

**Trust roots / upgrades** (`metatheory/Dregg2/Upgrade.lean`)

- `:286`:
  ```lean
  theorem genealogy_sound {J : Type*} {jsound : J → Prop} {vouches : J → J → Prop} {Jline : Nat → J}
      (hv : VouchSound jsound vouches) (h0 : jsound (Jline 0))
      (hfc : ForwardCertified vouches Jline) : ∀ n, jsound (Jline n)
  ```
  (ported from "svenvs"; "Modus ponens folded over `Nat`: no Löb"), `:298 identity_vouch_unconditional`.
- `:384 theorem upgrade_never_bricks (live stored : AirVersion) : ∃ auth : UpgradeAuth, setProgramAdmissible live stored auth`
  and `:406 stale_version_falls_back_to_signature`. Its own docstring: "This follows from
  `adminBySignature` alone … `bumpEdge := True` makes the forward edge vacuous".

---

## 2. Map onto the frame

### Ingredient 1 (representation) and 3 (state and time)
- Receipts are the unit of state change; a turn's receipt binds the whole post-state ("anti-ghost")
  [R, README]. The non-omission work is the clearest *morphism opening* in my area: the kernel-digest
  limb is provably blind to the receipt log (`recStateCommit_admits_receipt_omission`), so the
  deployed commit was rotated to `hash_many [d, iroot]` to absorb the log root
  (`newRoot_binds_log`). Theorem-level, tied to a named deployed file
  (`circuit/src/effect_vm/trace_rotated.rs`, `B_IROOT = 37`) [R]. Depth: theorem + deployed.
- Determination-eager, witness-lazy: `WitnessMode::Symbolic` defers witnesses but never admission
  gates (authority, conservation, freshness); a symbolic turn "is structurally local and
  unpublishable until collapsed" [R, `README.md:260-268`]. This is *deferred opening* as an execution
  mode. The subsumption audit names this "the strongest metatheory idea to carry forward" (old
  `Exec/GuardedHole.lean`) [R].

### Ingredient 4 (knowledge): only the pieces outside the epistemic lane
- **Knowledge at a time** is the best-developed modality here [R]. `Deadline` forces every deadline
  to declare itself a lightcone fact (no trust) or a frame convention (trusted authority, explicit δ).
  Anti-frontrunning is typed as `CausalAfter revealBlock fillBlock`. The commit-wait "bridge" upgrades
  frame time to causal time after 2δ. **But** [R]: the bridge's content is the carrier `WaitCausality`,
  which *is* the implication `waited 2δ → honest → CausalAfter`; `commit_wait_bridge` applies it. The
  real theorem is the negative one, `commit_wait_needs_full_2delta`. Depth: definitions, one
  modus-ponens keystone, one genuine counterexample.
- **Restricted knowledge**: threshold-encrypted intents (layer 1 of `intent/src/trustless.rs`), PIR
  for browsing intents (`intent/src/pir.rs`), delay pools, Dandelion++, stealth addresses. In
  `trustless.rs` the 7-layer protocol (SUBMIT/BATCH/DECRYPT/SOLVE/PROVE/SELECT/SETTLE) is used only by
  `intent/tests/*`; grep found no production caller [R]. The privacy-governance plan (May) is a
  design survey, mostly unbuilt [R].
- **Common knowledge, approximated**: the federation goal is the most concrete evidence in the survey
  that finality is bought, not proven. See §3 (the verified finality gate).

### Ingredient 5 (availability)
What exists [R]:
1. **Retrievability + erasure recovery** (`verifiable_erasure_recovers`): a client holding only the
   root, auditing ≥ k shards genuine, decodes the true blob. Theorem-level, axiom-pinned. This is
   availability *of a stored object to its owner*.
2. **Accountable custody**: a relay that accepted custody and dropped a message is convictable by
   an owner-held fraud proof; an honest relay is "provably safe" (`captp/src/custody.rs`,
   `fraud_proof.rs`, `Exec/CustodyReceipt.lean`). Withholding is not prevented; it is made
   *punishable after the deadline*. Executable Rust + Lean model; real Ed25519.
3. **Non-omission of history** (above): a server cannot drop a receipt without moving the published
   commit or exhibiting a collision.
4. **Checkpoint-prune safety**: what can be forgotten without losing recoverability (`CheckpointPrune`).

What does not exist [R by grep]: no data-availability sampling, no network-scale LTC, no
validity-vs-availability separation at the consensus layer. A grep for DAS / "data availability" /
"availability sampling" in the Lean tree hits only `Storage/Retrievability.lean`, and in Rust only a
vendored servo image cache.

**Name collision** [R]: in HORIZONLOG and the circuit work, "availability weld" / "GAP #4
availability wrap-forgery" (`HORIZONLOG.md:10265`, `:18046`–`:18306`) means *balance* availability:
"borrow-gated, amount range-checked, wrap structurally impossible", i.e. a transfer cannot spend
more than the cell holds by wrapping the field. It is a conservation gadget, not DA. A synthesis
that greps for "availability" in breadstuffs will be misled.

**The frame's availability principle shows up as a bug** [R, `GOAL-DISTRIBUTED-DEOS.md`, Pillar 2b]:
multi-box speak-caps "do NOT yet hold over a real `NodeWorldSink`, because the node's
`/api/cell/{id}` exposes a capability COUNT, not the c-list EDGES, so a NodeWorldSink crawl
reconstructs cells with an EMPTY `CapabilitySet` → every authority read is uniformly false". The
information that a remote verifier of authority needed had been compressed away at the API. It
fails closed, which is safe and not live.

### Ingredient 6 (authority, with grades)
This is where breadstuffs is richest [R]:
- **Six linearity colors** on effects: conservative (Σδ = 0, needs a paired sibling), monotonic,
  terminal, generative/annihilative (disclosed non-conservation, bound into the receipt), neutral.
  Note "disclosed non-conservation": weakening and minting are allowed only when *announced* in the
  receipt. [I] That is the frame's ladder with a fourth option the frame lacks: a rule may be
  broken if the breach is published.
- **Slot-level grades** in cell programs: `WriteOnce` (affine one-shot), `Monotonic` (append-only /
  only-increase), `AffineLe` (linear-arithmetic quorum guards). `collective-choice` composes all
  three into a vote engine. Executable, in the deployed executor.
- **Copyable vs linear as algebra**: `no_substitution_of_idempotent` says authority/membership
  (idempotent, contraction-admissible) can never be carried by a cancellative token (money,
  contraction-forbidden). [I] This is the cleanest statement anywhere in my area of "contraction is a
  property of the resource algebra, not of the type system". Theorem; I found no consumer.
- **Attenuation**: "Delegation can only *attenuate* (`granted ≤ held`), enforced at the dispatcher";
  macaroon caveats; the CapTP handoff's non-amplification decision is now Lean-only and *refuses*
  when the gate is absent (`captp/src/verified_gate.rs`, 2026-07-24 twin deletion) [R].
- **Revocation vs collection**: `gc_safety_local` / `revocation_needs_consensus` are meant to place
  the consensus boundary exactly at revocation ("kill-while-wanted"). [R] Both proofs are one line:
  `gc_safety_local` is definitional, and `revocation_needs_consensus` takes as hypothesis
  `hgate : view v d → d.agreeing v`, which is the conclusion pointwise. The *design claim* (GC is
  local and needs no consensus, revocation needs agreement) is CALM-shaped and well cited (ORCA,
  OCapN). The theorems do not establish it.
- **What the subsumption audit says is wrong with authority** [R, audit §"weakness ledger" 2–4]:
  evidence modes (Custom/CapTP/Bearer/Token) return early around one uniform policy judgment;
  capability lineage is not in the committed leaf; `stored_epoch = None` is a migration exemption;
  and **the `credentials` package stores the issuer HMAC root key inside every credential**, so a
  holder can act as issuer (`credentials/src/issuance.rs:86`, `presentation.rs:257`). The proposed
  fix is `Holder = Bearer | Bound SubjectId` and one request-indexed `Authorized request` judgment.

### Ingredient 7 (physics): out of my area, with one exception
`dead_undecidable` + `Lease` [R]: global deadness is undecidable (halting reduction) and also not
co-witnessable across distrusting vats (`crossvat_cycle_leaks`), so a cell's death is *timed out*,
never decided. [I] This is the operational analogue of "weakening costs something": dropping
authority you cannot prove is unreachable costs a lease, and that cost is paid in time.

### Ingredient 8 (economics: proofs give safety, never liveness)
- `Economics.lean` [R]: fee ≥ marginal cost ⇒ attacker-forced work ≤ fees paid; griefing
  unprofitable iff fee ≥ victim loss; proposer reward covers proving cost under a named bound. All
  are arithmetic over named open parameters, each with a negative tooth. Depth: honest arithmetic.
  No equilibrium, no adversary strategy space.
- Deep-GC plan (May) [R]: "garbage collection and migration are the same operation viewed from
  different economic perspectives … the cheapest migration target is the owner's own device"; decay
  score from idle time, dropped refs, balance and size; death = forced migration to sovereignty;
  resurrection by IVC proof. "Nullifier Immortality (The One Unsolved Problem)". This is a plan; the
  later Lean has leases, checkpoint-prune and cell migration, but no rent or decay mechanism that I
  found.
- **The empirical liveness result** [R, `GOAL-FEDERATION.md`]: the verified Lean finality gate
  (`tauOrderFast`) was *correct* and finalized a strict subset of what Rust `tau` finalized only
  because it never finished: `mkPastCache` was O(n³) over Lists, "28 blocks→54ms … 35→9169ms",
  recomputed every poll, so finality stalled on n=3 and n=4 meshes. Fix: `@[implemented_by]`
  HashMap runtimes with differential `#guard`s, flagged as a TCB addition. Cross-machine at 1 s
  cadence then streamed; "DIFFERENTIAL DIVERGENCE: 291 → 0". A fail-open fallback (timeout → Rust tau)
  was raised and left to ember because it weakens the guarantee. [I] This is the frame's ingredient 8
  observed directly: a verified decider that is too slow is a liveness failure, and the escape hatch
  that restores liveness is exactly where safety leaks.
- Liveness of revocation is economic in the custody design: a slash is "an ordinary move from the
  bond well" (README Court). `ProviderMarket.slash_decreases_collateral` [R].

### Ingredient 9 (meaning: specifications, intents, refinement)
- **Intent = co-receipt with a typed hole** [R]: the receipt⊣intent pairing; fulfillment plugs a
  morphism `offered ⟶ wanted` into the hole and consumes the escrow. Matching is a coend; the
  co-Yoneda collapse says a route's content is its composite. The abstract layer is thin (`locked :
  Bool` one-shot); `Intent/Lifecycle.lean` grounds publish/fulfill/refund on the real verified ledger,
  so the *meaning* of "an unfulfilled intent refunds" is a ledger theorem. Executable on the Lean
  executor; Rust intent settlement routes legs through `dregg_record_kernel_step` and refuses when the
  gate is absent (twin-deletion #10) [R].
- **"Allowed ≠ done"** [R, subsumption audit §7]: Hermes tool receipts "prove permission and intent,
  not completion"; required lifecycle `Requested → Pending → Completed(result commitment, attestation)
  | Failed | Cancelled`; "The kernel proves state transitions between these states. It does not
  prove that an arbitrary API response is truthful." [I] This is the frame's "human-legible statement
  is the last trust boundary", pushed one step out: the *world's* response is also a trust boundary,
  and each handler family must name its evidence.
- **Meaning boundaries stated as structural claims** [R]: `attested-dm` claims prompt integrity and
  slot confinement, "both **structural**, both about bytes rather than behaviour", and explicitly
  refuses "un-jailbreakable" ("a claim about CONTENTS … not establishable here or anywhere").
  `commons-arbiter` and `confined-swarm` use zkOracle attestations (authentic ∧ well-formed ∧
  injection-free) with the brain itself "MODELED".
- **Drift = two faithful implementations of two meanings** is the breadstuffs failure mode in
  practice [R]: Rust↔Lean twins (deleted 2026-07-24 in favour of Lean `@[export]`, fail-closed), two
  `LinearityClass` types, two `affineSum`s, the hybrid-id vs ed25519 keying of governance votes ("no
  membership vote had ever counted on the live path", commit `92bd3c146`), the verified tau rule that
  "never knew who was ENROLLED" (`c6f00c228`). Decidable workflow refinement
  (`Deos/FlowRefine.lean`, `decideRefines : Flow → Flow → Bool`, README) is the one place meaning
  is made decidable (not read by me).

### Ingredient 10 (trust roots and federation)
- **Trust rungs** [R]: `TrustRung = proof | optimisticWatchtower | committee | rpc` names *how* a
  foreign machine's finality is believed; only `proof` discharges `foreignFinal` to a theorem.
  `ForeignLightClient` forces `NoForgery ∧ FailClosed ∧ NonVacuous` per chain. Real external
  validation: ETH sync-committee to a WETH holding on live mainnet data, Base fault-proof anchor
  (found an alloy-trie exclusion-proof hole), Cosmos Tendermint + ICS-23, Solana Tower-BFT
  "trustless-complete modulo the weak-subjectivity anchor" (`GOAL-MULTICHAIN-SETTLEMENT.md`,
  `HORIZONLOG.md:17180`). The outbound path (STARK → BN254 Groth16 wrap for EVM/CosmWasm) uses a
  **single-party dev ceremony** (`cosmos-settlement/src/lib.rs`). Depth: rules proven in Lean, crypto
  as named leaves, real data; trust root outbound is a dev setup.
- **Translation between machines** [R]: the deployment fibration (guarantee as a fibre over
  topology × fault model × crypto strength, collapsing to the strong local property at
  single-machine/honest/ideal); the seL4/Robigalia thesis that "an seL4 capability and a dregg
  capability are the *same* abstraction at two points on a distance parameter" (README). The formal
  "cap weld" was **retracted** 2026-07-09: "`capMap c := c.rights` … `capMap_order_embedding` reduces
  to `x ≤ y ↔ x ≤ y`" (`HORIZONLOG.md:17381-17431`).
- **Federation identity** [R]: May audit F1, "`federation_id` is 16 random bytes … not a commitment
  to the committee"; F7, `FederationReceipt` unwired. At HEAD, `node/src/blocklace_sync.rs:20976`
  constructs `FederationReceipt::with_vote_signatures` and `types/src/lib.rs:239` references
  `derive_federation_id_with_epoch`, so both appear addressed since. The PQ lane moved identity to
  `Id = H(ed25519 ‖ ml_dsa)` with an `IdentityCommitment.lean` binding under hash-CR (`GOAL-PQ.md`).
- **Upgrades as morphisms between verifiers** [R]: `Upgrade.lean` is the frame's "upgrades as proved
  morphisms" in miniature, and honest about its limits. Unbrickability holds only because the owner
  can always sign. The genealogy (`genealogy_sound`, sound genesis + forward certification ⇒ every
  judge sound, "no Löb") is genuine machinery, but its upgrade instance uses the total edge
  `bumpEdge := True` and so certifies nothing about the new verifier.
- **The meta-trust root: "naming is faking"** [R]: the 2026-07-09 retraction (`GOAL-VERIFIED-SYSTEM.md`,
  `HORIZONLOG.md:17381`) found "λ = 149 bits" was `decide` on an adversary-free real expression with
  unsourced constants, `circuit_sound` was over `ZMod 5` with `|L| = 4`, and FIPS "extractions" were
  scalar caricatures nothing called. Root cause in the log: "the integrator (me) compressed those
  qualifiers out". The successor (`GOAL-HONEST-VERIFICATION.md`) targets an apex resting only on
  `{Poseidon2SpongeCR, lattice/DL floor, leanc}`, and the greens lane later found
  `CollisionResistant` itself "false-at-deployed" for compressing families (re-grounded with explicit
  `Eff`).

### Structural-rule ladder (frame §2)
| rule forbidden | breadstuffs mechanism | depth |
|---|---|---|
| contraction (no double spend) | nullifier ledgers; sorted-tree non-membership in-circuit; `WriteOnce`; escrow `locked` | deployed circuit + executor |
| weakening (no silent drop) | conservative/annihilative colors; "disclosed non-conservation"; non-omission of receipts; custody receipts | theorems + deployed |
| exchange (order matters) | blocklace tau order; `Monotonic` slots; FIFO pipeline gate | deployed, Lean-decided |
| contraction *admitted* | authority is idempotent (`TokenAutonomy`); caps copyable but attenuating | theorem (unconsumed) + dispatcher |
| weakening *admitted, timed* | leases (`lease_completes_deadness`); GC local | theorem (thin) + Rust `gc.rs` |

---

## 3. Fits and starts

**Recurring, half-built**
1. **Federation as a single object.** May: four disjoint meanings of "federation", Morpheus dead,
   `FederationReceipt` unwired, attested roots not bound to blocklace finality (F3), `committee_epoch`
   decorative (F4), no slashing (F8) (`audits/AUDIT-federation.md`). Later: receipt wired, hybrid
   identity, `LeaveDrain`/`ConfigBoundary` reconfiguration rules, enrolled-set check in tau. Each
   repair was found by a live failure: governance votes never counted (identity keying), unenrolled
   creators' blocks finalized (`c6f00c228`), a leave-straddle quorum assembling to nothing
   (`HORIZONLOG.md:1140`). [I] The federation exists as the sum of its repairs. No document states
   what a federation is, as one definition.
2. **Private governance.** Planned May (ring-signature ballots with per-proposal nullifiers,
   threshold-encrypted tallies, encrypted proposals; `plans/privacy-governance-fluidity.md` §2). What
   shipped is public: `collective-choice` (WriteOnce/Monotonic/AffineLe, nullifier dedup) and
   cross-chain proof-of-holdings voting (Solana/EVM/Cosmos owner binding). Voter privacy is not built.
3. **Trustless intents.** The 7-layer protocol (encrypt, consensus-batch, threshold-decrypt, solve,
   STARK, challenge, settle) exists as a module exercised only by tests. Verified *settlement* of a
   matched ring is real; verified *fair matching* is not.
4. **Twins.** Rust↔Lean decider pairs, duplicated `LinearityClass`, duplicated `affineSum`, ~20
   scattered 32-byte newtypes ("~3461 bare [u8;32] type-uses", `HORIZONLOG.md` 2026-07-09, deferred).
   The 2026-07-24 twin-deletion made Lean the sole live decider and made absence *refuse*. The
   subsumption audit's verdict is the general version: "these ideas do not share one initial semantic
   authority or one proof-carrying transition spine."
5. **The missing weld** [R, `HORIZONLOG.md:16048`, June]: circuit soundness "propagates up EXACTLY ONE
   RUNG (into Settlement), then stops" at `EngineSound.leaf_sound`, a sibling hypothesis that the
   multi-turn/IVC/joint/promise/distributed layers ride; 87 modules (11.5%) were orphans outside
   `lake build Dregg2`. `EngineSound` is still a hypothesis structure at
   `Circuit/RecursiveAggregation.lean:121`. Whether it has since been discharged: I did not determine.
6. **Promises.** "PROMISES = PROVEN-BUT-SEPARATE … the 'promise-hole IS a nullifier' weld NOT yet
   realized" (same census). CapTP `PipelinedMsg` was "acknowledged and discarded" in May
   (`AUDIT-protocol-composition.md` seam 3). The minidregg audit asks for committed
   pending/ready/expired/nullified reaction state in its place.
7. **The distributed inhabited world** (`GOAL-DISTRIBUTED-DEOS.md`): every pillar's (a)-bar is
   built (NodeWorldSink, distributed surface migration, speak-cap derived from the on-ledger presence
   token, card-fork envelopes over a live Matrix homeserver, confined brain through an egress door).
   The (b)-bars and the three-box capstone were "IRON-GATED". Thesis: "every cross-machine action is a
   cap-carried verified turn on the shared ledger; the network is never trusted, only the proof is."
8. **Settlement soundness / key leak**: "one named open construction — **Settlement Soundness**, a
   revoke binding into the finalized commitment before settlement" (README, `Metatheory/KeyLeak.lean`).

**Abandoned, and why**
- **Morpheus BFT** → blocklace (Cordial Miners). The federation crate keeps only primitives
  (`federation/src/lib.rs` doc).
- **Mina call forest as semantic authority** → retired in the minidregg design: "A turn is a flat
  finite family of typed incidences over one canonical pre-state"; the forest "is execution topology,
  authority topology, and receipt topology at once" and had no global depth/node budget.
- **Hand-written Rust AIRs** → Lean-emitted descriptors (`GOAL-STARK-KILL.md`, not read); e.g.
  "the LIVE DOUBLE-SPEND GATE was a hand-written Rust AIR; it is now emitted from Lean" (`HORIZONLOG.md:6399`).
- **Bridge-action binding AIR** deleted: "its enforcer never existed, Lean refuses it as a backing,
  and its consumers carried an empty proof" (`94c14004f`).
- **One-felt (31-bit) membership / non-membership trees** deleted: "forgeable in 0.44 seconds"
  (`57105f387`, `f77496b65`).
- **The "verified system" campaign** retracted (above). **The seL4 cite as a floor** dropped: "an
  informal cross-artifact cite is not a floor" (`GOAL-HONEST-VERIFICATION.md`).
- **Breadstuffs itself** → reference; minidregg/"Mini" is the construction home (2026-09-19), with a
  ten-point go/no-go list for declaring the kernel replaced (subsumption audit, last section).

**Contradictions with the frame**
- The frame treats availability as DAS. Breadstuffs never attempted sampling. It took an
  *accountability* route (custody receipts plus fraud proofs, convictable after a deadline, with no
  consensus) and an *owner-anchored* route (PoR + erasure + the owner holds its own state;
  "sovereignty = zero federation cost"). [I] For a world computer of owner-held cells this may be
  the right default, with DAS needed only where a third party must reconstruct state it does not own.
  The frame should list both.
- The frame puts consensus at common knowledge. Breadstuffs' own design claim puts consensus only at
  **revocation** ("the lone consensus seam"); GC, custody disputes and fraud proofs are bilateral.
  [I] That is a sharper statement than the frame's: consensus is needed exactly for the negative,
  non-monotone authority events.
- The frame's ingredient 9 says drift is "two faithful implementations of two meanings". Breadstuffs
  shows a sub-case the frame does not name: two *keyings* of one identity (hybrid hash versus ed25519)
  that must deliberately *not* agree ("governance is keyed by the strand, finality by a projection OF
  the strand"), where a one-way projection makes the choice forced.

---

## 4. Gaps

**Predicted by the frame, absent here**
- Data-availability sampling, or any network-scale availability argument (only retrievability of an
  owned object).
- An economic *liveness* theorem: the fee lemmas bound attacker cost; nothing proves an honest
  proposer or relay is *incentivized to act* (no equilibrium, no strategy space). Rent/decay from the
  GC plan is unbuilt.
- Upgrades as **proved morphisms between verifiers**: `Upgrade.lean` escapes through the owner
  signature, and the genealogy edge is `True`. No theorem relates verifier v to v+1's accept sets.
- Translation between *logics*: light clients formalize foreign *rules*, and adapters carry foreign
  finality as a rung-tagged hypothesis. There is no account of what a dregg fact *means* to another
  chain, or vice versa, beyond the settlement statement (25-lane public input).
- Private governance and private intent publication (MatchSpecs are public; plan §6).
- DEL proper: belongs to the other lane. Here, knowledge-at-a-time is typed (causal vs frame), but
  "who knows what after this action" is not modeled outside the epistemic modules.
- **Rejected/denied receipts**: the minidregg audit notes "Rejections generally do not produce the
  same class of receipt" and finality "is not itself a quorum certificate" in `TurnReceipt`.

**What breadstuffs has that the frame lacks**
1. **Disclosed non-conservation** as a structural-rule grade: mint and burn are allowed only when
   bound into the receipt. The ladder needs a rung between "rule holds" and "rule broken": *rule
   broken, publicly*.
2. **Idempotent vs cancellative resources** (`no_substitution_of_idempotent`): an algebraic criterion
   for when a protocol needs its own token. It belongs in the frame's ingredient 6/8 seam.
3. **Leases**: deadness is undecidable and not co-witnessable, so forgetting is *timed out*. Time is
   the price of weakening in a distributed setting. The frame has Landauer for weakening; this is the
   protocol analogue.
4. **Trust rungs** (proof / optimistic-watchtower / committee / rpc) as first-class data on every
   foreign fact: an epistemic grade on *imported* knowledge. The frame's ingredient 10 needs it.
5. **Fibration over deployment conditions**: guarantees as fibres over topology × fault model ×
   crypto strength, with the single-machine apex where bounds collapse to 0. This is a concrete
   candidate for "translation between machines" when the machines differ in physics and faults, not
   in logic.
6. **"Allowed ≠ done"**: the external-effect lifecycle (Requested/Pending/Completed/Failed/Cancelled
   with per-handler named evidence). The frame's meaning ingredient stops at the specification; this
   adds the world's reply as a further trust boundary.
7. **Accountability as an availability strategy** (custody fraud proofs) and **owner-anchored
   adjudication** ("the adjudicator reads the CELL, not the disputant").
8. **Fail-closed seams** as a design law: an absent verified gate *refuses* (CapTP handoff, intent
   settle, deploy refine). A verified decider's absence is never silently replaced by an unverified
   one.

---

## 5. The three most important things a synthesis should take from breadstuffs-substrate

1. **Authority grades are already built, at the level of effects and slots, and the algebra behind
   them has one sharp theorem.** Six linearity colors (conservative, monotonic, terminal,
   generative/annihilative as *disclosed* non-conservation, neutral), slot constraints `WriteOnce` /
   `Monotonic` / `AffineLe`, attenuation-only delegation, and
   `no_substitution_of_idempotent` (authority is idempotent, money is cancellative, so no lossless
   embedding exists) run in the deployed executor and the vote engine. Take them as the concrete
   instance of the structural-rule ladder, add the "broken publicly" rung, and fix the twins
   (`Spec/Conservation.lean:78` vs `Exec/Effect.lean:55`). Be careful with the consensus boundary:
   the claim that GC needs no consensus and revocation needs consensus is cited and correct in
   spirit, but `gc_safety_local` and `revocation_needs_consensus` are one-line restatements of their
   hypotheses.
2. **Proofs gave safety and nothing else, measurably.** The verified Lean finality gate was correct
   and stalled the federation: O(n³) List caches, 9 s per poll at 35 blocks. The fix enlarged the TCB
   (`@[implemented_by]` with differential guards), and the alternative that restored liveness
   (timeout → unverified Rust tau) was exactly a safety leak, left to ember. Alongside this:
   availability was handled by *accountability* (custody receipts, owner-held fraud proofs, slashing
   as ordinary moves) and *forgetting by lease*, never by sampling. The fee theorems are honest
   arithmetic, not mechanism design. A synthesis should treat economics and availability as the
   least-proved part of the world computer, and the federation goal's trail as the field data.
3. **Meaning drifted at every seam where two representations met, and the remedy that worked was one
   decider that fails closed.** Rust/Lean twins, the hybrid-id vs ed25519 vote keying (no membership
   vote ever counted), tau ignoring enrollment, a node API that dropped c-list edges, and a "verified
   system" whose qualifiers were compressed away by the integrator ("naming is faking"). The working
   answers: twin deletion to Lean `@[export]` with refusal on absence; trust rungs on every foreign
   fact; "allowed ≠ done" for external effects; intents as co-receipts with typed holes whose
   lifecycle (publish/fulfill/refund) is a ledger theorem. The minidregg subsumption audit
   (`/Users/ember/dev/BREADSTUFFS_MINIDREGG_SUBSUMPTION_AUDIT_2026-08-09.md`) is the distilled
   lesson: one canonical state, one request-indexed authorization judgment, flat hyperedges with
   exact footprints, receipts derived from transitions, explicit external-outcome states, and
   "determination eager, witness lazy". A synthesis should start from that list, not from
   breadstuffs' module topology.
