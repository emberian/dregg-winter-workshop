# Survey lane: minidregg

Repo `/Users/ember/dev/minidregg` (HEAD `3cfc12070`, 8816 commits). Read 2026-12-10. Every Lean
statement below is copied from the source and was **not** built or checked by me; the axiom pins
quoted are the files' own `#guard_msgs` lines. [R] = read in code/docs; [I] = my inference.

What minidregg is, in one line [R, `README.md:1-14`]: "Mini", a multi-user system whose one world
state is changed only by signed requests that one Lean admission function admits or refuses; a
single Host with a MAC-chained durable log (`docs/DURABLE-STORE.md`). It ran a public demo
(demo.dregg.online). So it has a **real executable path**, and a large Theory tier around it,
much of it ported from breadstuffs. The frame-relevant material splits cleanly into (a) a small
epistemic/adjudication theory that nothing executable consumes, and (b) an executable kernel whose
time, events, effects and privacy are real but are never phrased epistemically.

---

## 1. Inventory

### 1.1 Knowledge as realizability (the foundation)

`Theory/Knowledge.lean` (100 lines) [R]. The verify/find seam:

```lean
class Verifiable (P : Type*) (W : Type*) where
  Verify : P → W → Bool                                  -- :32
def Discharged [Verifiable P W] (p : P) (w : W) : Prop :=
  Verifiable.Verify p w = true                           -- :38
class Searchable (P : Type*) (W : Type*) where
  find : P → Option W                                    -- :52, deliberately no soundness field
structure Claim (P : Type u) where stmt : P              -- :58
def Holds {P W : Type u} [Verifiable P W] (X : Claim P) : Prop :=
  ∃ w : W, Discharged (P := P) (W := W) X.stmt w         -- :70
```

`Theory/Transferability.lean` (286 lines) [R], ported from breadstuffs
`Authority/DesignatedVerifier.lean`: the one module that indexes verification **by who checks**.

```lean
class VerifierIndexed (Verifier Statement Proof : Type*) where
  verifyFor : Verifier → Statement → Proof → Bool                       -- :49
def Transferable (Verifier : Type*) ... (s : Statement) (p : Proof) : Prop :=
  ∀ v : Verifier, DischargedFor v s p                                    -- :64
def DesignatedFor ... (v₀ : Verifier) (s) (p) : Prop :=
  DischargedFor v₀ s p ∧ ¬ Transferable Verifier s p                     -- :69
theorem knowledge_is_public_pole (Verifier : Type*) [Nonempty Verifier]
    [Verifiable Statement Proof] (s : Statement) (p : Proof) :
    Discharged s p ↔
      @Transferable Verifier Statement Proof (ofVerifiable Verifier Statement Proof) s p   -- :122
theorem blind_simulator_forges [DVKernel Verifier Statement Proof VSecret]
    (hb : VerifierBlind Verifier Statement Proof) (v : Verifier) (s : Statement) :
    Transferable Verifier s (simOf (Proof := Proof) (VSecret := VSecret) v s)              -- :198
```

`DVKernel` (`:170`) carries `simulate_verifies` as a field ("the crypto obligation of a DV-NIZK /
chameleon scheme, carried as a field"). The classification of a real object (the ML-DSA COMMIT
certificate) is in `Compiler/GenericSimplexTransferability.lean` (cited, not read).

### 1.2 The epistemic frame: `Theory/EpistemicConsensus.lean` (377 lines)

Port of breadstuffs `Metatheory/EpistemicConsensus.lean`, citing Goubault–Kniazev–Ledent–Rajsbaum,
*Simplicial Models for the Epistemic Logic of Faulty Agents* (arXiv:2311.01351) [R, `:1-9`].

```lean
structure Frame (Ω : Type u) (ι : Type v) where
  actual : Ω
  Indist : ι → Ω → Ω → Prop
  indist_refl : ∀ (i : ι) (w : Ω), Indist i w w     -- "the only S5 law used"
  Faulty : ι → Prop                                  -- :68
def Knows (i : ι) (φ : Prop' Ω) (w : Ω) : Prop := ∀ w', F.Indist i w' w → φ w'              -- :87
def DistKnows (B : ι → Prop) (φ : Prop' Ω) (w : Ω) : Prop :=
  ∀ w', (∀ i, B i → F.Indist i w' w) → φ w'                                                 -- :93
def verified {P W : Type w} [Verifiable P W] (X : Claim P) (w₀ : W) : Prop' Ω :=
  fun _ => Discharged (P := P) (W := W) X.stmt w₀                                          -- :120
theorem knows_verified_iff_discharged ... (X : Claim P) (w₀ : W) (i : ι) (w : Ω) :
    F.Knows i (verified (Ω := Ω) X w₀) w ↔ Discharged (P := P) (W := W) X.stmt w₀          -- :150
theorem knows_verified_frame_independent ... (F₁ F₂ : Frame Ω ι) (i₁ i₂ : ι) (w₁ w₂ : Ω) :
    F₁.Knows i₁ (verified (Ω := Ω) X w₀) w₁ ↔ F₂.Knows i₂ (verified (Ω := Ω) X w₀) w₂       -- :165
theorem holds_of_honest_distKnows_verified ...
    (hdk : F.DistKnows F.Honest (verified (Ω := Ω) X w₀) F.actual) : Holds (W := W) X      -- :182
theorem no_dist_knowledge_of_unrealizable ... (hnh : ¬ Holds (W := W) X) :
    ¬ F.DistKnows F.Honest (verified (Ω := Ω) X w₀) F.actual                                -- :202
theorem honest_dist_knowledge_composes ...                                                  -- :210 (static ∧ only)
```

Keystones on `Frame Bool (Fin 2)` decided by `decide` (`:228-315`), including
`faulty_alone_distKnows_verified` (the Byzantine subset alone "knows" a verified claim). Residuals,
in prose at `:44-53`: `[EPISTEMIC-common]` (common knowledge / finality floor `C_G` "not ported"),
`[EPISTEMIC-threshold]`, `[EPISTEMIC-uc]` (dynamic UC composition), `[EPISTEMIC-adjudication]`.

Consumer: `Kernel/HyperedgeKnowledge.lean` (230 lines) [R], ported from breadstuffs
`Apps/SheafHyperedge.lean`:

```lean
def obsFrame (legObs : ι → TurnId) (Faulty : ι → Prop) : Frame (ι → TurnId) ι where
  actual := legObs; Indist := fun i a b => a i = b i; ...                                    -- :52
theorem distKnows_apex_iff_honest_agree (legObs : ι → TurnId) (Faulty : ι → Prop) (tid : TurnId) :
    (obsFrame legObs Faulty).DistKnows (obsFrame legObs Faulty).Honest
        (apexKnown Faulty tid) (obsFrame legObs Faulty).actual
      ↔ ∀ i, ¬ Faulty i → legObs i = tid                                                   -- :83
theorem fork_has_no_distributed_apex ... (hfork : legObs i ≠ legObs j) :
    ¬ ∃ tid : TurnId, (obsFrame legObs Faulty).DistKnows ... (apexKnown Faulty tid) ...      -- :93
theorem agreement_is_distributed_knowledge
    (H : Hyperedge ι Carrier Turn TurnId Bal step turnId halfEdge) (Faulty : ι → Prop) : ...  -- :121
```

Residual `[HYPEREDGE-operational]` (`:30`): "that a live commit PRODUCES this hyperedge ... is not
here". No other module imports `HyperedgeKnowledge` [R, grep].

**obend's port** [R, `~/dev/obend/lean/Obend/Consensus/Epistemic.lean`, 1024 lines, first landed
`2f51298a` 2026-11-01]: "Mathlib-free port of `minidregg/Theory/EpistemicConsensus.lean`". It
**adds** full S5 (`indist_symm`, `indist_trans` fields, `:583-589`) with K/T/4/5 theorems
(`knows_neg_introspection` `:634`), an `EveryoneKnows` (mutual knowledge `E_B`, `:606`), and a
bridge to Simplex quorum intersection:

```lean
theorem epistemic_quorum_pooled_knowledge ... (h_size : committee.length = 3 * f + 1)
    (h_q1 : 2 * f + 1 ≤ (committee.filter q₁).length) ...
    (hk₁ : ∀ n ∈ committee, q₁ n = true → F.Honest n → F.Knows n φ₁ F.actual) ... :
    (∃ n ∈ committee, F.Honest n ∧ F.Knows n (fun w => φ₁ w ∧ φ₂ w) F.actual) ∧ ...  -- :723
```

obend did **not** port Disputation, OptimisticAdjudication, ResearchRegime, Transferability or
PrivateTrace (grep for those names in `obend/lean/Obend` is empty) [R]. Neither repo has common
knowledge; breadstuffs does (`Authority/Epistemic.lean:168 structure FinalityFloor`,
`:181 def CommonAt ... := ∃ w : W, floor.Finalized d w ∧ Discharged φ w`) [R, other lane's area].

### 1.3 Adjudication: Disputation → OptimisticAdjudication → ResearchRegime

All three were ported in one commit (`7d9e4aa6f`, 2026-10-03) and are imported **only** from
`ResearchWip.lean:132-135`, not from `Theory.lean` [R]. The one non-research consumer is
`Kernel/AgreementEvidenceRegime.lean` (imports ResearchRegime).

`Theory/Disputation.lean` (91 lines) [R]:

```lean
structure Dispute (P : Type u) where pro : Claim P; con : Claim P        -- :44 (never used by a theorem)
def upheld (X : Claim P) : Prop := Holds (W := W) X                      -- :53
theorem verdict_is_honest_distributed_knowledge (X : Claim P) :
    upheld (W := W) X ↔ ∃ w₀ : W, F.DistKnows F.Honest (verified (Ω := Ω) X w₀) F.actual   -- :63
theorem byzantine_majority_cannot_uphold (X : Claim P) (hno : ¬ upheld (W := W) X) (w₀ : W) :
    ¬ F.DistKnows F.Honest (verified (Ω := Ω) X w₀) F.actual                                -- :75
```

Header `:8-16`: "the `Predicate ⊣ Witness` 'agreement and adjudication are two adjoints' thesis
was refuted 4/4 and is not formalized"; "agreement is a limit"; adjudication is a reflector
"indexed by the evidence regime".

`Theory/OptimisticAdjudication.lean` (530 lines) [R], the deepest theory file in this lane:

```lean
class Refutable (P : Type u) (W : Type u) (R : Type u) [Verifiable P W] where
  Refutes : P → R → Bool
  refutes_sound : ∀ (p : P) (r : R), Refutes p r = true → ¬ ∃ w : W, Discharged (P := P) (W := W) p w  -- :88
def optimisticallyUpheld (X : Claim P) (observed : R → Prop) : Prop :=
  ¬ ∃ r : R, observed r ∧ Refuted (P := P) (W := W) X.stmt r                                 -- :114
def RefutationComplete (X : Claim P) : Prop :=
  ¬ upheld (P := P) (W := W) X → ∃ r : R, Refuted (P := P) (W := W) X.stmt r                 -- :133
def Actuated (X : Claim P) (observed : R → Prop) : Prop :=
  ∀ r : R, Refuted (P := P) (W := W) X.stmt r → observed r                                   -- :143
theorem optimistic_gives_double_negation ... (hcomplete) (hact) (hopt) :
    ¬¬ upheld (P := P) (W := W) X                         -- :153, "does not depend on any axioms"
theorem optimistic_sound ... : upheld (P := P) (W := W) X
                                          -- :189, "depends on axioms: [propext, Classical.choice, Quot.sound]"
def RefutationEffective (X : Claim P) : Type u :=
  ¬ upheld (P := P) (W := W) X → {r : R // Refuted (P := P) (W := W) X.stmt r}             -- :246
theorem Silence.optimistic_unsound_without_actuation :
    optimisticallyUpheld (P := Stmt) (W := Wit) X observedNothing
      ∧ RefutationComplete (P := Stmt) (W := Wit) (R := Cert) X
      ∧ ¬ upheld (P := Stmt) (W := Wit) X                                                    -- :335
theorem ChallengerGap.distKnows_honest_does_not_give_a_challenger :
    CF.DistKnows CF.Honest φ CF.actual ∧ ¬ ∃ i, CF.Honest i ∧ CF.Knows i φ CF.actual         -- :465
```

The header names the seam (`:57-61`): "`Actuated` is **not an epistemic fact and not a
cryptographic one.** `Frame` has no time, no scheduling, no message delivery — the gap between *'an
honest agent could refute'* and *'an honest agent will, in time'* is not expressible here at all."

`Theory/ResearchRegime.lean` (447 lines) [R]: `inductive Regime | ballot | optimistic | witness`
(`:72`), strength 0/1/2; `structure Publication` (`:244`) whose field
`honest : renderedAs.strength ≤ settledIn.strength` (`:258`) makes "a badge outranking its
evidence" unconstructible; `unanimous_ballot_upholds_a_refuted_claim` (`:181`),
`laundered_publication_can_be_false` (`:308`). Its consumer
`Kernel/AgreementEvidenceRegime.lean` [R]:

```lean
theorem commit_never_witnesses_authorization (accepted : Certificate → Bool)
    (context : Context) (block : Bytes) :
    ¬ @upheld AgreementClaim Certificate (commitEvidence accepted)
        ⟨.authorized context block⟩                                              -- :95
```

i.e. a Generic Simplex quorum COMMIT certificate witnesses **ordering**, never **authorization**.

Same idea, different place: `Assurance/TwoRegimeQueryBudget.lean` (950 lines, 2026-08-13) puts the
FRI decoding regime (UDR / JBR / withdrawn CBR) **in the type** of a soundness number (`QErr r`),
with `ir2_the_conjectured_130_is_the_withdrawn_regime` (`:375`) and two-sided bit statements
(`bits_unique` `:219`) [R].

### 1.4 Ordering, independence, finality

`Theory/Finality.lean` (393 lines) [R]: `inductive Tier | causal | ackThreshold | bft |
constitutional` (`:78`), a `LinearOrder`; `structure FinalityRule (H)` with field
`commit_canonical : ∀ h, committed h → canonical h` (`:164`);

```lean
theorem commit_at_join_of_tiers {H : Type u} {ι : Type v} [Fintype ι] (tierOf : ι → Tier)
    (rule : FinalityRule H) (hrule : rule.tier = Finset.univ.sup tierOf)
    (h : H) (hcommit : rule.committed h) :
    (∀ i, tierOf i ≤ rule.tier) ∧ rule.canonical h                                  -- :212
theorem reachable_no_downgrade {t₀ t : Tier} (hrun : Relation.ReflTransGen TierStep t₀ t) :
    t₀ ≤ t                                                                          -- :270
theorem tier1_requires_iconfluent {S : Type u} [SemilatticeSup S] {G : Type v}
    (sem : G → Confluence.Invariant S) (Γ : Set G) (g : G) (hg : g ∈ Γ)
    (rule : FinalityRule S) (hcausal : rule.tier = Tier.causal)
    (classify : G → Tier) (hmatch : rule.tier = classify g)
    (hsound : ∀ g' ∈ Γ, classify g' = Tier.causal → Confluence.IConfluent (sem g')) :
    Confluence.IConfluent (sem g)                                                    -- :301
```

`Pred/CoordinationDial.lean` (573 lines) [R] computes the CALM price of a syntactic guard:
`def dial : Pred → Verdict` (`:321`), `theorem dial_sound (p : Pred) (old : State) (h : dial p =
.free) : Confluence.IConfluent (Inv p old)` (`:410`), with the tooth `demoAny_not_confluent`
(`:487`). `docs/DISTRIBUTED-DESIGN.md` §2.1 adds `Theory/Confluence.lean` (I-confluence as the
sub-semilattice / binary-coproduct condition, with the converse refuted on a 5-point lattice) and
`Theory/ViewMerge.lean` (federation merge as colimit; `overdraft_pair_has_no_colimit`) [R, doc
only; not opened]. `Kernel/FinalityGate.lean` is a decider over a trusted vote book; "no Rust
caller links a finality symbol (an uncalled `@[export minidregg_finality_check]` was deleted
2026-10-01)" [R, DISTRIBUTED-DESIGN §2.4]. The lace (§3.1), liveness carrier wired to the
authenticated layer, and derived finalizer (§3.3) are **design**, and "no `Distributed` library
exists" (`:5-6`).

### 1.5 Privacy as observation

`Theory/PrivacyProfile.lean` (192 lines) [R]:

```lean
structure PrivacyProfile (State Observer Principal PublicObservation ExecutionObservation
    MetadataObservation : Type*) where
  publicView : Observer → State → PublicObservation
  cryptographicHidingClaim : Observer → State → State → Prop
  executionVisibility : Principal → State → ExecutionObservation
  metadataView : Observer → State → MetadataObservation                           -- :18
theorem PrivacyPortal.compose_noninterference ... (hfirst : first.PreservesObservation profileA profileB)
    (hsecond : second.PreservesObservation profileB profileC) :
    (second.comp first).PreservesObservation profileA profileC                      -- :98
theorem authorizedRelease_noninterference ... :
    leftRelease = rightRelease                                                       -- :146
theorem commitmentHidingClaim_does_not_imply_executorPrivacy : ...                   -- :168
theorem encryptionHidingClaim_does_not_imply_metadataPrivacy : ...                   -- :184
```

`Theory/DisclosureDeclaration.lean` (a declassification authority: "one authority for private-output
release", `DisclosureRequest {observer, policy, recipient, purpose}`) is consumed by
`Compiler/MinidreggV1Artifact.lean:307` at type `DisclosureDeclaration Bool Bool ... Bool` — an
inhabitant, not a deployed release [R].

`Theory/PrivateTrace.lean` (439 lines) [R], an unwinding theorem with an adaptive observer:

```lean
structure Machine (S C O : Type*) where step : S → C → S; out : S → O              -- :93
abbrev Policy (C O : Type*) := List O → C                                           -- :101
theorem trace_eq_of_preserved {S C O : Type*} (M : Machine S C O) (R : S → S → Prop)
    (hout : ∀ s t, R s t → M.out s = M.out t)
    (hstep : ∀ s t c, R s t → R (M.step s c) (M.step t c)) :
    ∀ (π : Policy C O) (n : ℕ) (s t : S), R s t → trace M π s n = trace M π t n      -- :155
theorem exists_policy_recovers :
    ∃ π : Policy (Fin 256) Bool,
      ∀ s t : Fin 256, trace offsetMachine π s 8 = trace offsetMachine π t 8 → s = t  -- :358
theorem no_policy_recovers_seven (π : Policy (Fin 256) Bool) :
    ¬ ∀ s t : Fin 256, trace offsetMachine π s 7 = trace offsetMachine π t 7 → s = t  -- :371
```

Deterministic only: "Randomized state ... would need a COUPLING version ... that is NOT done here"
(`:28-29`). Imported only by `Theory.lean`.

`Theory/Channel/*` (Cell 646, Envelope 262, Lease 459, Trace 667, Audit 164 lines) [R]: a
constant-rate broadcast domain with five **observer classes** (wire, relay, operator, witness,
non-recipient member, `Trace.lean:9-16`), each a projection of a run. Crypto enters only as named
hypotheses:

```lean
def PayloadHidden {P : Profile} {Msg Obs : Type} (S : Sealing P Msg Obs) : Prop :=
  ∀ (s : SubjectId) (h : Header) (m₁ m₂ : Option Msg),
    S.observe h (S.sealBody s h m₁) = S.observe h (S.sealBody s h m₂)                   -- Trace.lean:71
theorem observable_trace_depends_only_on_membership (hide : PayloadHidden X.S)
    (on : ConstantEmission X.em) (pol : RelayPolicy) (τ₁ τ₂ : Traffic Msg) (p : Presences) (me ticks : Nat) :
    trace (X.wireTick pol τ₁ p) ticks = trace (X.wireTick pol τ₂ p) ticks ∧
    trace (X.relayTick τ₁ p) ticks = trace (X.relayTick τ₂ p) ticks ∧
    trace (X.operatorTick τ₁ p) ticks = trace (X.operatorTick τ₂ p) ticks ∧
    trace (X.witnessTick τ₁ p) ticks = trace (X.witnessTick τ₂ p) ticks ∧
    trace (X.memberTick pol τ₁ p me) ticks = trace (X.memberTick pol τ₂ p me) ticks      -- Trace.lean:335
theorem wire_reveals_membership ... :
    ∀ ρ, ρ < X.sched.n → X.sched.holderOf (X.epochOf k) ρ = Y.sched.holderOf (Y.epochOf k) ρ  -- :382
theorem member_view_independent_of_presence (pol : RelayPolicy) (fill : RelayFills pol)
    (fan : ConstantFanout pol) (hide : FillHidden X.S X.prf) (τ : Traffic Msg) (p₁ p₂ : Presences)
    (duty : X.PresenceAgreesAtDutyTicks p₁ p₂) (me ticks : Nat) :
    trace (X.memberTick pol τ p₁ me) ticks = trace (X.memberTick pol τ p₂ me) ticks       -- :448
```

Every premise has a refuting pole (`leaky_breaks_membership_theorem`, `zeroFill_breaks_presence_theorem`,
`connected_fanout_reveals_presence`, ...). `Lease.lean` exports `minidregg_channel_assemble` /
`_fanout` (`:390`, `:407`). **But** the runtime that would link them was deleted: "The native relay
and member client ... were deleted on 2026-10-26 (874a0012c, 'traffic stack 1'). Nothing in the
demo runs a channel" [R, `docs/CHANNELS.md` §0; commit `874a0012c`: "A messaging twin of fleet
topics and chat outside Lean admission, red in every CI run"]. What survives as running code is
the cohort mix (`native/resource-client/src/{pq_mailbox,cohort_tcp}.rs`), documented in
`docs/TRAFFIC-PRIVACY-PROFILE-P1.md` as "Devnet quality. Privacy not audited ... There is no proved
observation game for it", with a **who-sees-what table** per party (anyone on the network,
endpoint, registrar, relay, member) and a trust list (honest non-colluding registrar, one honest
relay, ≥ 2 honest members, static corruption, no later key compromise) [R].

The deployed store's privacy model is narrower still: "the Host already knows the store and
blinding; the adversary is another reader, not the Host" (`docs/RATCHET-LOG-DESIGN.md:16-18`),
with per-write blinding re-keying (K-HIDE-ROTATE, the `rotate` field of every effect declaration)
and "computational transcript hiding assumed, not proved" (`:393`) [R].

### 1.6 Coercion: `Theory/WetwareSafetyAndDuress.lean` (938 lines, 2026-11-21/22)

Two parts [R]. Part A, a photosafety/stego scrubber for AR output:
`scrubber_enforces_slew_and_reversal_bound : PhotosafeTrace p (out p p0 x)` (`:236`),
`scrubber_zero_covert_capacity` (`:354`). Part B, a **deniable duress vault**:

```lean
theorem duress_adversary_cannot_distinguish_sovereign_from_chaff
    (D Sov : Finset (Fin N)) (decoy sealS : Fin N → S) (A : (Fin N → S) → Bool) :
    (univ.filter fun R => A (realImage D Sov decoy sealS R) = true).card =
      (univ.filter fun U => A (chaffImage D decoy U) = true).card                       -- :563
theorem multi_snapshot_trace_indistinguishable
    (D : Finset (Fin N)) (Sov : Fin K → Finset (Fin N))
    (hdisj : ∀ e, Disjoint D (Sov e)) (decoy sealS : Fin K → Fin N → S)
    (A : (Fin K → Fin N → S) → Bool) :
    (univ.filter fun R => A (realTrace D Sov decoy sealS R) = true).card =
      (univ.filter fun U => A (chaffTrace D decoy U) = true).card                       -- :688
```

"Ideal-XOF model": pads are a uniform matrix; the cSHAKE256 PRF reduction "is not mechanised"
(`:29-32`). Teeth: `tooth_single_slot_update_leaks_across_two_snapshots` (`:760`),
`tooth_reused_epoch_pad_leaks_across_two_snapshots`, `tooth_slot_collision_breaks_deniability`.
Imported only by `Theory.lean:147`; no Kernel/Host consumer [R].

### 1.7 Hiding of a turn's witness

`Assurance/PrivateReceipt.lean` (122) and `Assurance/PrivateTurn.lean` (124) [R]:

```lean
theorem privateTurn_witness_hidden {ι : Type} [Fintype ι] {t d : ℕ}
    (T : PrivateTurn ι F t d) (w₁ w₂ : ι → F) :
    (fun r => openSymbols T.q (mask w₁ T.γ r)) '' (reedSolomonCode T.dom d)
      = (fun r => openSymbols T.q (mask w₂ T.γ r)) '' (reedSolomonCode T.dom d)      -- PrivateTurn
theorem privateTurn_needs_mask ... : ¬ MaskedOpeningHiding (reedSolomonCode dom d) q (0 : F)
```

The file says what it is not (`PrivateTurn.lean:22-28`): "the private-witness turn EXISTS and
HIDES; it does not yet SOUNDLY CONSTRAIN" — `[PRIVATE-TURN-air]`, `[ZK-RBR-game]`,
`[PRIVATE-TURN-kernel]` unbuilt. Note the statement is **equality of images (supports)**, not of
distributions [R].

`Assurance/SensoryRoiZeroKnowledge.lean` (940, 2026-11-22) [R]: bystander-tile privacy for a
wearable camera. `unopened_bystander_tiles_hidden` (`:591`) assumes (`hsealed`) that the sealed
leaves are already equal and concludes the views are equal; the cryptographic step is the separate
assumed `TileLeafHiding` (`:611`). `ext4_hvzk_sumcheck_gap_zero` (`:761`) is a TVD-0 statement for
masked sumcheck views; composed FS/FRI soundness is "[OPEN]".

`Theory/ObjectiveBendDigest.lean` and `Pred/HashEq.lean` both prove the same negative fact about
commitment hiding [R]:

```lean
theorem hiding_at_equality_is_a_collision (H : Hash) (h : HashEqHiding H (· = ·)) : Collision H
                                                                         -- Pred/HashEq.lean:349
```

i.e. hiding cannot be stated as equality of digests; it is only computational, and is
"**ASSUMED, NOT PROVED** at `deployed`" (`ObjectiveBendDigest.lean:24-26`).

### 1.8 Effects

Two generations [R].

*`Effects/EffectSpec.lean`* (291): `structure EffectSpec where Op : Type; State : Type; sem : Op →
State → State` (`:70`); signature `sig E` with `ar (some _) := Unit` (`:88`), so programs are
**lists of ops**; `derive : (E : EffectSpec) → DerivedEffect E` (`:242`) with
`exec_unique : ∀ f, IsFoldHom E.execAlg f → f = exec` as a proof field (initiality).

*`Effects/Revival/Engine.lean`* (665) + `EngineProofs.lean` (444), on the deployed write path:

```lean
structure EffectSpec (Ctx : Type) (S : Substrate) (O R : Type) where
  opStream : StreamCodec O; refusalName : R → String; accepts : ResourceKind → Bool; version : Nat
  sem : Ctx → O → S.State → Except R (List S.Prim)
  rotate : Ctx → S.State → List S.Prim          -- the blinding ratchet
  frame : O → Finset CellField; verb : (kind : ResourceKind) → O → Verb kind
  view : Site → O → S.State → S.State → List (String × Int)
  commutes : O → Bool := fun _ => false ...                                     -- :111
structure Handler (Ctx Cell : Type) : Type 1 where S O R spec header fresh select pack   -- :202
def dispatch (R : Registry Ctx Cell) (code : Nat) (bytes : List UInt8) (ctx : Ctx) (cell : Cell)
    : Except DispatchRefusal Cell                                               -- :263
def EngineKeystone (Ctx Cell : Type) : Prop :=
  ∀ R : Registry Ctx Cell, (∀ code e, R.lookup code = some e → e.Sound) →
    Dispatches R [] (dispatch R)                                                -- :309
```

`docs/EFFECTS-REVIVAL.md` §0 (2026-11-14): `Payload` has one constructor `registered`; "the census
now reads zero hand arms"; `RegistryKeystone` and `HostKeystone` proved. A stale plan is refused
`staleTarget` "unless its operation commutes" (`Handler.admits`, `:236`).

*Objective Bend activities* — the real algebraic effects. `EVENTS-DESIGN.txt` (2026-10-04) and
`docs/OBJECTIVE-BEND-EVENTS.md` [R]: `Activity<P, R, A>`; `perform plan` yields a first-order Plan
to the kernel and is resumed with a typed response; handlers are the arms of `match perform(...)`.
Effects are a **type** (`Ty.computation P R A`), never shareable, so no effect sits in a lazy
thunk (`perform_under_update_refused`, `Theory/ObjectiveBendDemandMachine.lean:289`;
`typed_yield_quiescent`, `Theory/ObjectiveBendDemandPreservation/Cases/Activities.lean:181`;
`yields_no_step`, `Theory/ObjectiveBendOpenRecursion.lean:517`; `resume_requires_yield`, machine
`:273`). EVENTS-DESIGN §A5, verbatim: "THE TURN BOUNDARY AS THE LATER MODALITY ... Activity<P,R,A>
plays ▷: you cannot get at the A inside without a turn." Guardedness check: deferred (G3).

The kernel side (`Kernel/ObjectiveActivity.lean`, `AnswerSlot.lean`, `ObjectiveCall`,
`ObjectiveSend`, `Inbox`) [R]:

```lean
theorem resume_consumes_once ... (delivery : Delivery config snapshot height request) (sealing : Seal)
    (installed : DurableDataIntent.execute .complete snapshot (delivery.intent sealing) = .accepted next) :
    (∀ (later : DataIntent rootBytes), awaitClaim delivery.await.id ∈ later.nullifiers →
      ∀ schedule after, DurableDataIntent.execute schedule next later ≠ .accepted after) ∧
    (∀ schedule, DurableDataIntent.execute schedule next (delivery.intent sealing) =
      .replayed (delivery.intent sealing).erase)                                 -- ObjectiveActivity.lean:4088
theorem add_writes_commute ... (addsOne : AddOnly one) (addsTwo : AddOnly two) ... : b = d   -- :4611
inductive Decision | reply (value : Bytes) | refused (reason : String) | unknown
                   | broken (reason : String) | expired | cancelled                  -- AnswerSlot.lean:80
theorem decide_single_decider ... (ok : decide slot subject height decision = .ok decided) :
    slot.decider = .subject subject ∧ slot.phase = .opened ∧ height ≤ slot.deadline ∧ ...   -- :294
theorem expire_after_deadline {slot expired : Slot} {height : Nat}
    (ok : expire slot height = .ok expired) :
    slot.deadline < height ∧ slot.phase = .opened ∧
      expired = {slot with phase := .decided .expired height}                         -- :323
```

Executed on scratch native worlds by journey scripts (`objective-activity-native-acceptance.py`,
`objective-call-native-journey.py`); "No journey row of `scripts/pipeline/journey-rows` runs them"
for calls/sends [R, OBJECTIVE-BEND-EVENTS.md].

### 1.9 Pred

`Pred/Core.lean` (605) [R]: the one syntactic predicate AST (no closure leaves, by the "N3" law);
`| witnessed (vk : Vk)` (`:221`) is the third-party-claim leaf: `eval` fails closed on it and the
compiler refuses it at every depth ("Open (ZK D1): delete the constructor"). `Pred/HashEq.lean`
is commit–reveal at the kernel (`hashEq_binds_or_collides` `:195`, `hashEq_opens_every_field`,
hiding assumed). `Pred/Satisfiable{,Total}.lean`: a law's satisfiability decided by Bellman–Ford
over difference constraints, returning a re-checked witness or an `unsat` certificate
(`decide_never_unknown`). `Pred/Frame.lean`: `eval_restrict` (a law reads only its slots).
`Pred/CoordinationDial.lean`: §1.4.

### 1.10 Time

[R] Time in the executable kernel is **heights** of one Host's log plus a **clock cell**
(`Kernel/ClockLaw.lean`: `monotone clock/now`, `monotone clock/slot`, advanced only by a ticker or a
verified payment observation; the Host refuses `clockNotAdvancing`, ONE-WIRE-STATE). Deadlines:
answer-slot deadlines, activity `patience`, `abandonGrace`; light-client staleness
`hostNow ≤ attestedTime + maxStaleness` (`Assurance/LightClientAndViewLens.lean:11`). Time in the
theory tier: none (`Frame` has none; `Tier` has an order but no clock). Checkpoints every
`checkpointEvery` (64) records (`docs/DURABLE-STORE.md`).

### 1.11 Migration

`docs/WORLD-MIGRATION.md` [R]: a Store is pinned to its Host image, so a new Host means a **new
genesis**; the tool captures each member's state through their own signed reads, re-enrolls
subjects with the same keys, and **re-authors** content in height order, then `verify` diffs.
"Hashes, heights, world roots, receipts ... belong to a genesis"; "History ... does not replay";
mainnet pay claims cannot be re-credited. Rehearsed on hbox (2026-11-07, 0 carried differences).

---

## 2. Map onto the frame

| frame item | what minidregg has | depth |
|---|---|---|
| K_a (proof makes a fact transferable) | `verified` constant over worlds; `knows_verified_iff_discharged`; `Transferability` (public vs designated-verifier pole; `blind_simulator_forges`) | theorems; Transferability classifies one real certificate (ML-DSA COMMIT) [R, cited]; no runtime use of "knows" [R] |
| ZK: K φ without K w | **not** in the epistemic layer: `verified X w₀` exposes `w₀` [R]. Hiding lives elsewhere as equal images/views: `privateTurn_witness_hidden`, `ext4_hvzk_sumcheck_gap_zero`, `PayloadHidden` | separate, unconnected [I] |
| D_G | `DistKnows`; `agreement_is_distributed_knowledge` (hyperedge apex), `ChallengerGap` | theorems; consumed by nothing executable [R] |
| C φ | absent in minidregg and obend; residual `[EPISTEMIC-common]`; breadstuffs has `CommonAt` relative to `FinalityFloor` | missing [R] |
| Restricted knowledge | PrivacyProfile (four independent observations); Channel observer classes; P1 who-sees-what table; Host-trusted scoped reads; duress vault | Channel: theorems with poles, runtime deleted. P1: running code, no game. Store: deployed, hiding assumed [R] |
| Knowledge at a time | commit–reveal (`hashEq`); answer-slot deadlines; lag-one not present; no time-lock/VDF | `hashEq` deployed atom; deadlines executable [R]; nothing epistemic about them [I] |
| DEL / action models | `PrivateTrace` (adaptive observer over a trace = repeated private announcements of `out`); `DisclosureDeclaration` (declassification as a request-indexed release) | PrivateTrace: theorems on toys; Disclosure: Bool inhabitant [R]. No update modality anywhere [R] |
| Structural rules | exchange: `commutes` field → no `staleTarget` (`Handler.admits`), `add_writes_commute`, I-confluence dial (CALM); contraction: `resume_consumes_once` (await as nullifier), answer slot "decided once", `slot_rate_bounded`; weakening: activity faults return escrow, `abandon` reclaims | executable [R] |
| Ingredient 3 state/time | morphisms between commitments: none; deferred openings: none; conditional finality: optimistic regime (`¬¬`), finality tiers, answer-slot `expired` | theory + executable, unconnected [I] |
| Ingredient 6 authority | `verb` per op, capability grants, `AgreementEvidenceRegime` (ordering ≠ authorization) | executable [R] |
| Ingredient 8 economics | fees on declared envelopes (`refund_measurement_free`), purses, exhaustion as a paid turn | executable [R] |
| Ingredient 9 meaning | `Publication.honest` (badge ≤ evidence), `QErr r` (regime in the type), `firstFailingLeaf` (refusal names the clause) | theorems; refusal naming deployed [R] |
| Ingredient 10 federation/upgrade | upgrade = re-genesis + replay + diff; no upgrade turn (`OBJECTIVE-BEND-EVENTS.md` "Not built") | operational [R]; contradicts "proved morphisms between verifiers" [I] |
| Algebraic effects and handlers | Activities: `perform`/resume, typed, one-shot, turn = ▷; effect registry: handler = declaration + frame law, one dispatcher | real, deployed [R] |
| Guarded type theory (▷) | stated in EVENTS-DESIGN §A5; guardedness check deferred | design + typing theorems [R] |

The epistemic material is **definitions + small theorems + decided keystones**: research by the
frame's own scale (a theorem nothing executable uses). The effects, slots, fees, commit–reveal and
I-confluence dial are **engineering**.

---

## 3. Fits and starts

1. **"Regime in the type," four times.** `ResearchRegime.Publication.honest`,
   `TwoRegimeQueryBudget.QErr r`, `AgreementEvidenceRegime` (ordering vs authorization),
   `Transferability.TransferDial` (public vs designated). Each says: a verdict's *kind of
   confidence* must travel with it and must not be upcast. Nobody unified them [I]. This is the
   frame's "meaning is the last trust boundary" made into a typing discipline.

2. **Hiding stated as equality of views, with the crypto as a named hypothesis.** PrivacyProfile's
   `cryptographicHidingClaim`, Channel's `PayloadHidden`/`FillHidden`, Pred/Digest `Hiding`,
   SensoryRoi `TileLeafHiding`, Wetware "ideal-XOF model", PrivateTrace's relation `R`. Each time
   the reduction is "not mechanised". The same negative lemma (`hiding_at_equality_is_a_collision`)
   was proved twice (Pred/HashEq, ObjectiveBendDigest) [R]. One observer-indexed noninterference
   carrier would serve all of them [I].

3. **Observer classes without the modality.** Channel/Trace has five observers; P1 has a who-sees-
   what table; `LightClientAndViewLens` has "Fog-of-War Observer Non-Interference"; the Host's
   scoped reads are observer-indexed; `EpistemicConsensus.Frame` has `Indist` per agent. Nothing
   connects `Frame.Indist` to these observation functions (the obvious bridge is
   `Indist i w w' := view_i w = view_i w'`) [I].

4. **Time exists only where nothing epistemic is.** `OptimisticAdjudication` cannot state
   `Actuated` because `Frame` has no time (`:57-61`), while `Kernel/AnswerSlot.lean` implements
   exactly a challenge window: one decider, a deadline height, `expired` decidable by anyone after
   it, `unknown` as an honest answer [R]. The bridge was never built [I]. The "challenge windows:
   conditional finality" the brief asked about therefore exists twice, half in each tier.

5. **Ported, then parked.** Disputation/Optimistic/ResearchRegime were ported 2026-10-03 and live in
   `ResearchWip.lean`; Channel's runtime was deleted 2026-10-26 as a "twin outside Lean admission";
   traffic stack 3 deleted the same day; `FinalityGate`'s export deleted 2026-10-01 for having no
   caller; DISTRIBUTED-DESIGN §3.1/3.3 (lace, derived finalizer) never started [R]. The repo's
   pressure is "no uncalled exports, no twins", which kills research runtimes and leaves research
   theorems [I].

6. **obend took the S5 frame forward, not the adjudication.** obend adds symmetric/transitive
   `Indist`, `EveryoneKnows`, and a 3f+1 quorum bridge, but drops the one deep result
   (`optimistic_gives_double_negation`) and Transferability [R]. Neither has `C`.

7. **Wave-9/10 wearable modules** (Wetware, SensoryRoi, LightClientAndViewLens; 2026-11-21/22) are
   in a different voice (product-names in headers, "Rainbows End SHE Organ #5") and are consumed
   only by `Theory.lean`/`Assurance` roots [R]. Treat them as research sketches with real
   counting proofs [I].

**Contradictions with the frame.**
- The frame says a proof makes a fact transferable and ZK gives K φ without K w. In minidregg's
  epistemic layer the *only* proposition that is Byzantine-proof is `verified X w₀`, which is world-
  constant and names the witness; knowledge of it is trivial (`Iff.rfl`-level, `verified_world_
  independent` is `Iff.rfl`). So "fault-tolerant knowledge by verification" is a degenerate
  modality: it bypasses `Indist` entirely [R, `:127-132`]. The interesting knowledge (who learns
  what) is never stated in `Frame`.
- `Transferability` shows the frame's K_a is one pole of a dial: designated-verifier evidence is
  *non*-transferable on purpose (deniability), and `blind_simulator_forges` proves deniability and
  public verifiability cannot coexist [R]. The frame should say "a proof makes a fact transferable
  *or* deliberately not".
- The frame lists federation upgrades as proved morphisms between verifiers. minidregg's actual
  upgrade is re-genesis + re-authoring + a diff, with history and receipts *not* carried [R].
- Optimistic finality is not "approximate common knowledge"; minidregg shows it is **classical
  reasoning deployed** (`¬¬upheld` constructively; `Classical.choice` only in `optimistic_sound`),
  plus a liveness assumption (`Actuated`) that is provably load-bearing [R].

---

## 4. Gaps

What the frame predicts and minidregg lacks:
- **Common knowledge / finality as `C`.** Not ported (`[EPISTEMIC-common]`). With one Host and a
  MAC'd log, finality is single-writer; `Tier` is an order with no epistemic content [R/I].
- **A dynamic modality.** No `[a]φ` / public-announcement update; no action model. `PrivateTrace`
  is the closest (observations as announcements of `out`), with no frame [R/I].
- **ZK in the epistemic layer.** No `Knows φ ∧ ¬ Knows w` statement anywhere; `verified` carries the
  witness [R].
- **A probabilistic/coupling observer.** PrivateTrace is deterministic; hiding results are
  support-equality or counting (TVD = 0) on finite toys [R].
- **Threshold / distributed knowledge as MPC.** `[EPISTEMIC-threshold]` not ported; MPC/BFV is an
  exact-equation receipt with "no privacy, knowledge ... claim" (`BfvPrivateComputationJoin.lean`
  header) [R].
- **Availability.** Nothing in this lane; the durable store is one directory and a sibling anchor
  [R].
- **Time-locks, VDFs, lag-one.** None. The workshop's dsig-v2 "lag-one settlement" (a proof is
  final when the next proof opens its table; `dsig-v2/notes/state-across-proofs.md` §6.1) has no
  analogue here; minidregg's nearest is the activity generation chain [R/I].
- **Guardedness.** ▷ named, check deferred (G3) [R].

What minidregg has that the frame lacks:
- **The three regimes of verdict** (witness / optimistic / ballot) with the separations proved, and
  the **challenger gap** (`DistKnows` ≠ "someone can act": an obligation must be `∃ i, Honest i ∧
  Knows i`). The frame's D_G should carry this warning: distributed knowledge is not actionable [R].
- **Liveness as an epistemically unstatable premise** (`Actuated`), and the three gaps existence /
  findability / delivery (`OptimisticAdjudication.lean:205-220`) [R].
- **Deniability / coercion** as a knowledge property (duress vault: the coercer, holding the duress
  key and every snapshot, has TVD 0) — the frame has no "knowledge under duress" item [R/I].
- **Metadata as a separate observation** (`encryptionHidingClaim_does_not_imply_metadataPrivacy`),
  and presence/membership leaks as theorems (`wire_reveals_membership`) [R].
- **Effects-as-types with a turn = ▷ boundary, and consume-once resumption** as the meeting point of
  algebraic effects and linearity: a continuation is an affine resource spent by a nullifier [R/I].
- **A refusal is an observation** (named clause, `firstFailingLeaf`, `unknown` as an answer): the
  frame's epistemics has no "explained no" [R/I].
- **CALM priced on syntax** (`dial`): the frame's "consensus = no commutativity" made computable on
  a real policy AST [R].

---

## 5. The three most important things

1. **The optimistic/witness/ballot trichotomy is a proved result the synthesis should adopt
   directly.** `OptimisticAdjudication.lean` shows an optimistic verdict is `¬¬upheld`
   constructively (`optimistic_gives_double_negation`, axiom-free) and needs `Classical.choice`
   to become `upheld` (`optimistic_sound`). It needs two carried obligations, `RefutationComplete`
   and `Actuated`, and is false without `Actuated` (`Silence.optimistic_unsound_without_actuation`).
   A challenger obligation stated as `DistKnows Honest` is too weak; it must be
   `∃ i, Honest i ∧ Knows i` (`ChallengerGap`). `ResearchRegime`/`AgreementEvidenceRegime` then
   type the regime so a verdict cannot be shown at a higher regime than the one that settled it.
   That is the frame's "conditional finality" with its price stated exactly. It is research (in
   `ResearchWip`, one kernel consumer), and obend did not port it.

2. **The epistemic layer is degenerate where it matters, and the missing piece is time.**
   `verified X w₀` is world-constant and carries the witness, so "Byzantine-proof knowledge" never
   touches `Indist`. There is no ZK (`K φ ∧ ¬K w`), no common knowledge, and no dynamic modality,
   in minidregg or in obend's S5 port. The header of OptimisticAdjudication says `Frame` "has no
   time". The kernel already has the clock it needs: heights, an answer slot with one decider and a
   deadline, `expired` decidable by anyone afterwards, `unknown` as an answer, and consume-once
   resumption. Indexing `Frame` by height and defining `Indist` from the observer projections the
   code already has (Channel's five observers, Host scoped reads) would let `Actuated` be stated and
   would make DEL buildable on real objects. Nobody has built that bridge.

3. **minidregg's effects are the frame's "coprocessors as handlers", deployed, and they carry the
   structural rules.** Objective Bend `Activity<P,R,A>` yields a first-order Plan to the kernel
   and is resumed by an admitted turn. Its type keeps effects out of shared thunks, and the turn
   boundary is named as ▷ (EVENTS-DESIGN §A5). The resume is a nullifier, so the continuation is
   affine (`resume_consumes_once`). Every kernel write is a registered declaration with a frame law,
   one dispatcher and no hand arms (`EngineKeystone`, `HostKeystone`). Its `commutes` field is
   exchange made executable: a commuting op skips the freshness refusal (`add_writes_commute`), and
   `Pred/CoordinationDial.dial` gives the CALM price of a guard. For the workshop: dsig-v2's
   coprocessor/claim interface and lag-one settlement could take this declaration shape (typed
   Plan, consume-once resume, commutation flag, refusal as a named observation). The real gap is a
   proof that the yield is a sound proof boundary: the private-turn AIR (`[PRIVATE-TURN-air]`) and
   hiding-plus-soundness (`[ZK-RBR-game]`) do not exist.
