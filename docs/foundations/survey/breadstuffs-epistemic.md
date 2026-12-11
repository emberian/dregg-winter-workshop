# Survey lane `breadstuffs-epistemic`: the epistemic and sheaf-theoretic thread of breadstuffs

Repo: `/Users/ember/dev/breadstuffs` (read-only; HEAD as of 2026-12-10). All paths below are relative
to that repo unless absolute. **Every Lean statement quoted here was copied from the source, and I did
not build or check any of it.** Where I say "proved", I mean the file contains a term with no `sorry`
and an `#assert_axioms` pin, which is what the repo claims. I did not run the pins.

Files read whole: `docs/THE-FEDERATION-KNOWS.md`, `docs/deos/COMMON-SECRET-EPISTEMICS.md`,
`.docs-history-noclaude/rebuild/dregg2-design/{SHEAF-OF-VERIFIERS,SHEAF-LIT-epistemic,DREGG4-HYPERSYSTEM,FOUNDATIONS-modal-dials}.md`,
`.docs-history-noclaude/EPISTEMIC-DATALOG.md`; Lean `Dregg2/Authority/Epistemic.lean`,
`Metatheory/{ConstructiveKnowledge,CommonSecret,EpistemicConsensus}.lean`,
`Dregg2/Apps/{EpistemicSheaf,SheafHyperedge}.lean`, `Dregg2/Spec/VatBoundary.lean`,
`Dregg2/Metatheory/ProofObjectDescent.lean`. Read in large part: `Dregg2/Calculus/BiorthRelational.lean`
(§3 epistemic, §4 synthesis), `Dregg2/HandlerTransformer.lean` §5, `Dregg2/Metatheory/{RobustProofObjectDescent,FinitePatchCodeDescent,Lawvere}.lean`,
`Metatheory/{Disputation,ResharingChain,SettlementSoundness,EpistemicDial}.lean`, `Dregg2/AttestCube.lean`,
`metatheory/CONSTRUCTIVE-KNOWLEDGE.md` §§2, 3, 7–10. (All Lean paths are under `metatheory/`.)

---

## 1. Inventory

### 1.1 Two semantics of knowledge, never bridged

breadstuffs carries **two independent formal semantics of "knows"**, and no theorem relates them.

**(A) Witness-pocket semantics (constructive, ∃-shaped).** `Dregg2/Authority/Epistemic.lean` (1111 lines,
landed 2026-06-11, commit `8cb073ea8`). Built on the `Verifiable`/`Discharged` seam of `Dregg2/Laws.lean:35`:

```lean
class Verifiable (P : Type*) (W : Type*) where
  Verify : P → W → Bool
def Discharged (p : P) (w : W) : Prop := Verifiable.Verify p w = true
```

`Epistemic.lean:93–182` (definitions):

```lean
def Pocket (Agent : Type u) (W : Type w) := Agent → W → Prop
def Knows [Verifiable P W] (pocket : Pocket Agent W) (a : Agent) (φ : P) : Prop :=
  ∃ w : W, pocket a w ∧ Discharged φ w
def EveryoneKnows [Verifiable P W] (pocket : Pocket Agent W) (G : List Agent) (φ : P) : Prop :=
  ∀ a ∈ G, Knows pocket a φ
structure PoolOps (W : Type w) where
  combine : List W → W
inductive Pooled (combine : List W → W) (base : W → Prop) : W → Prop where
  | seed {w : W} : base w → Pooled combine base w
  | mix {ws : List W} : (∀ w ∈ ws, Pooled combine base w) → Pooled combine base (combine ws)
def DistributedKnows [Verifiable P W] (pool : PoolOps W) (pocket : Pocket Agent W)
    (G : List Agent) (φ : P) : Prop :=
  ∃ w : W, Pooled pool.combine (groupPocket pocket G) w ∧ Discharged φ w
def ThresholdKnows [Verifiable P W] (pool : PoolOps W) (pocket : Pocket Agent W)
    (G : List Agent) (k : Nat) (φ : P) : Prop :=
  ∃ (members : List Agent) (sel : Agent → W),
    (∀ a ∈ members, a ∈ G) ∧ members.Nodup ∧ k ≤ members.length ∧
    (∀ a ∈ members, pocket a (sel a)) ∧
    Discharged φ (pool.combine (members.map sel))
structure FinalityFloor (Agent : Type u) (W : Type w) where
  Finalized : Nat → W → Prop
  visible : Agent → W → Prop
  finalized_visible : ∀ d w, Finalized d w → ∀ a, visible a w
def CommonAt [Verifiable P W] (floor : FinalityFloor Agent W) (d : Nat) (φ : P) : Prop :=
  ∃ w : W, floor.Finalized d w ∧ Discharged φ w
```

So: K = "can exhibit a verifying witness"; E = each member can (own witnesses); D = the closure of
pooled pockets under an explicit `combine` contains a verifying witness; C = **a verifying witness
is finalized on a ledger whose delivery law makes it visible to all**. Common knowledge is not a
fixpoint here; it is one shared, agent-independent witness.

Key theorems (statements copied):

- Tower inclusions `Epistemic.lean:196–268`: `everyone_to_knows`, `knows_to_distributed`,
  `threshold_to_distributed`, `common_to_everyone`, `common_shared_witness`,
  `common_gives_mutual_witness`, and the n=1 collapse:
  ```lean
  theorem knows_to_common_single (floor : FinalityFloor Agent W) (a : Agent) {d : Nat} {φ : P}
      (hloc : ∀ w, floor.visible a w → floor.Finalized d w)
      (h : Knows floor.visible a φ) : CommonAt floor d φ
  ```
- **E ⇏ C** on a toy, `Epistemic.lean:363`:
  ```lean
  theorem no_common_for_private_pockets (floor : FinalityFloor Nat Nat)
      (hvis : ∀ a w, floor.visible a w → pock a w) (d : Nat) :
      ¬ CommonAt floor d (⟨5⟩ : Stmt)
  ```
- **E welded to the council mechanism** `Epistemic.lean:420,436,447`:
  `approval_witness_pins_sender (s : ApprovalStmt) (ctx : TurnCtx) (h : Discharged s ctx) : ctx.sender = some s.member`,
  `council_certification_is_E`, `approval_not_exhibitable_by_other (s) (b) (hb : b ≠ s.member) : ¬ Knows senderPocket b s`.
  These ride `actorBound_flip_requires_sender` in `Dregg2/Exec/Program.lean`.
- **D without K on the real Shamir/GF(256) algebra** `Epistemic.lean:565`:
  ```lean
  theorem distributed_without_individual :
      DistributedKnows lagrangePool goldenPocket [1, 2, 3] (⟨0x42⟩ : SecretStmt)
        ∧ ∀ i ∈ [1, 2, 3], ¬ Knows goldenPocket i (⟨0x42⟩ : SecretStmt)
  ```
  The positive half executes `reconstructByte` (claimed pinned byte-for-byte to the Rust) by `decide`
  (`two_shares_reconstruct`, `:535`). The negative half is structural only: `secretVerify` demands
  `w.x == 0`, and shares sit at x ≠ 0 (`share_alone_never_verifies`, `:524`). The
  information-theoretic half is re-exported from Mathlib Lagrange: `subthreshold_pool_blind` (`:596`).
- **C welded to finality** `Epistemic.lean:660`:
  `theorem finality_is_common (cert : FinalityCert) (hv : CertValid cert) : CommonAt (certFloor Agent) cert.wave (⟨cert.finalizedRoot⟩ : RootStmt)`,
  over the `CertValid` rule of `Distributed/FinalizedLightClient`. `cert_visibility_uniform` is `Iff.rfl`
  because the check takes no agent argument. `no_conflicting_common_per_wave` (`:687`).
- **DV (non-transferable) K** `Epistemic.lean:718–760`: `KnowsFor` uses the verifier-indexed
  `DischargedFor` of `Authority/DesignatedVerifier.lean:113`; `dv_forwarding_no_E` says the designated
  verifier knows, the transcript is forwarded to everyone, and still not everyone knows.
- **Adjoint structure** `Epistemic.lean:820–924`: `mem_knowsSet_iff` (Knows = ∃_a ∘ q_a*),
  `epistemic_triple` (both Galois connections via `Lawvere.PartA.lawvere_triple`),
  `knowsSet_eq_boxSet_of_functional (hfun : ∀ a : Agent, ∃! w : W, pocket a w) : KnowsSet pocket φ = BoxSet pocket φ`,
  `MixedPocket.knows_ne_box`.
- **Guard atoms: design only** `Epistemic.lean:966–997`: `inductive EpistemicAtom | knownBy | distributedAmong | commonAt | privateTo`,
  with a cost `free | quorumLatency | finalityLatency`, and the denotation
  ```lean
  | .privateTo v,           φ => Knows pocket v φ ∧ ¬ ∀ a : Int, Knows pocket a φ
  ```
  The comment says the install point belongs to "the temporal-algebra lane". It was never installed:
  `knownBy|distributedAmong|commonAt|privateTo` appear in no Rust file and in no other Lean file.
- **Partition "killer example"** `Epistemic.lean:1044,1052`:
  ```lean
  theorem commonAt_guard_partition_safe (pt : Partition) :
      ¬ (CommonAtGuardSettles pt.total pt.sideA ∧ CommonAtGuardSettles pt.total pt.sideB)
  ```
  where `CommonAtGuardSettles total visibleRatifiers := superMajority total ≤ visibleRatifiers` and
  `Partition` is three `Nat`s with `sideA + sideB = total`. The proof is `omega`. It never mentions
  witnesses or `CommonAt`.

**(B) Kripke/simplicial semantics (classical, ∀-shaped).** `Metatheory/EpistemicConsensus.lean` (405 lines,
2026-05-31), a port of Goubault–Kniazev–Ledent–Rajsbaum arXiv:2311.01351:

```lean
structure Frame (Ω : Type u) (ι : Type v) where
  actual : Ω
  Indist : ι → Ω → Ω → Prop
  indist_refl : ∀ (i : ι) (w : Ω), Indist i w w
  Alive : Ω → ι → Prop
  Faulty : ι → Prop
def Knows (i : ι) (φ : Prop' Ω) (w : Ω) : Prop := ∀ w', F.Indist i w' w → φ w'
def DistKnows (B : ι → Prop) (φ : Prop' Ω) (w : Ω) : Prop :=
  ∀ w', (∀ i, B i → F.Indist i w' w) → φ w'
def verified {P W : Type u} [Verifiable P W] (X : Claim P) (w₀ : W) : Prop' Ω :=
  fun _ => Discharged (P := P) (W := W) X.stmt w₀
```

Headline keystones: `honest_distributed_knows_discharged ... : F.DistKnows F.Honest (verified X w₀) F.actual := fun _ _ => hd`
(`:159`), `honest_dist_knowledge_iff_holds` (`:175`), `no_dist_knowledge_of_unrealizable` (`:231`),
`distKnows_mono_group`, `knows_imp_distKnows`, `honest_dist_knowledge_composes` (`:359`). There is
no E or C operator in this file, and no `Alive` is used by any theorem.
`Dregg2/Metatheory/Lawvere.lean` Part B (lines 286–440) builds `relExists ⊣ relForall` over a single
relation and proves that S4 breaks for a reflexive, non-transitive "Byzantine" relation (`S4Breaks`, Fin 3).

**The contradiction.** `docs/deos/COMMON-SECRET-EPISTEMICS.md:29` and `Lawvere.lean:11–14` say
"`K_a = ∀_a`, the right adjoint". `Epistemic.lean:41–51` says the opposite, calling it "the
constructive-knowledge correction": "Knows = ∃_a ∘ q_a* … knowledge is PRODUCTION of a witness, an ∃,
not descent, a ∀", and it proves that ∃ and ∀ coincide only on functional pockets. Both readings
are live in the tree. No module translates pockets into worlds, for example worlds = witness
assignments with `Indist a` = "same pocket". So the K, E, D, C of (A) and the K, D of (B) are
separate theories. `Disputation.lean` and `CommonSecret.lean` build on (B); the essay and the
mechanism welds build on (A).

### 1.2 Common secret (threshold distributed knowledge)

`Metatheory/CommonSecret.lean` (366 lines, 2026-06-20, `03481ecd9`) is built on semantics (B):

```lean
structure ThresholdFrame (Ω : Type u) (ι : Type v) (S : Type u) where
  base : Frame Ω ι
  committee : ι → Prop
  ReachesThreshold : (ι → Prop) → Prop
  threshold_mono : ∀ (B B' : ι → Prop), (∀ i, B i → B' i) →
    ReachesThreshold B → ReachesThreshold B'
  committee_reaches : ReachesThreshold committee
  secret : Ω → S
  subThreshold_blind : ∀ (B : ι → Prop), (∀ i, B i → committee i) → ¬ ReachesThreshold B →
    ∀ s : S, ∃ w' : Ω, (∀ i, B i → base.Indist i w' base.actual) ∧ secret w' = s
def DistKnowsGeK (B : ι → Prop) (φ : Frame.Prop' Ω) : Prop :=
  TF.ReachesThreshold B ∧ TF.base.DistKnows B φ TF.base.actual
def KnowsSecret (B : ι → Prop) : Prop :=
  TF.base.DistKnows B (fun w => TF.secret w = TF.secret TF.base.actual) TF.base.actual
```

`threshold_jump` (`:221`): `¬ TF.KnowsSecret B ∧ TF.KnowsSecret TF.committee` from sub-threshold +
non-degeneracy + a `recoverable` hypothesis. The security floor is a **structure field**
(`subThreshold_blind`) and is discharged only in the 2-of-2 XOR model `TwoOfTwo.TF` (`:269`), where
it is proved. `genuine_common_secret` (`:333`) is the non-vacuity certificate.
`Metatheory/ResharingChain.lean` (617 lines) extends this across epochs:
`structure ReshareLink` (pre/post `ThresholdFrame`s on a shared Ω, a `forward_blind` field) and
`reshareChain_forward_secret ... : ¬ L.PostKnowsPreSecret B` (`:108`), plus a prime-event-structure
reading of resharing forks (`fork_descendants_conflict`, `:248`).
The doc `COMMON-SECRET-EPISTEMICS.md` §3 gives the verdict "KEEP as a semantic noun". It names
threshold decryption of sealed cells, sealed-bid governance and time-locked secrets as the uses that
threshold signatures cannot reach, and notes the Rust `threshold_decrypt.rs` uses a **trusted dealer**.

### 1.3 Disclosure dial, ZK view, deniability

- `Metatheory/ConstructiveKnowledge.lean:190–226`: `structure Disclosure (E) [PartialOrder E]`
  has the fields `accept_le_content` and `accept_ne_content`, and
  `verifier_learns_only_acceptance (D : Disclosure E) : D.acceptancePos < D.contentPos := lt_of_le_of_ne ...`.
  The content is in the hypotheses.
- `Metatheory/EpistemicDial.lean`: `structure DiscloseAt` bundles `leaked : Dial → I`,
  `mono : Monotone leaked` and an `accepts_eq` field. `leak_mono` (`:182`) is `S.mono h`.
  `accepts_invariant_under_dial` (`:199`) is a two-step rewrite through the `accepts_eq` field.
- `Metatheory/Open/PerfectZK.lean:100`: `view_indep_of_witness (s) (w₁ w₂) : Z.view s w₁ = Z.view s w₂`
  from the field `hperf : ∀ s w, view s w = sim s`. It has teeth both ways: a one-time pad where the
  law holds, and a leaking view where it fails.
- The essay cites `Authority/SelectiveDisclosure.lean` and `Authority/PrivatePredicate.lean`
  (`presentation_hides_undisclosed`, `multishow_unlinkable`,
  `private_conservation_checks_homomorphically`). I did not open these.

### 1.4 Biorthogonality: ignorance is not a type, D needs correlated tests

`Dregg2/Calculus/BiorthRelational.lean` §3 (2026-06-11, `fc7f2cd70`):

```lean
def answerPerp [Verifiable P W] (e : W → Prop) (φ : P) : Prop := ∃ w : W, e w ∧ Discharged φ w
theorem knows_iff_mem_class ... : Knows pocket a φ ↔ pocket a ∈ KnowsClass φ
theorem common_iff_ledger_in_knows_class ... : CommonAt floor d φ ↔ floor.Finalized d ∈ KnowsClass φ
theorem knows_behaviour_monotone ... (hB : IsBehaviour answerPerp B) (hpq : ∀ w, p w → q w) (hp : p ∈ B) : q ∈ B
theorem ignorance_not_behaviour :
    ¬ IsBehaviour (answerPerp (P := Demo.Stmt) (W := Nat)) (Ignorance ⟨5⟩)
theorem distributed_knowledge_recovered_from_orthogonality :
    IsBehaviour PSurvives DClass
      ∧ DClass = biorth PSurvives (⋃ r : Int, ShareIs r ×ˢ ShareIs (66 - r))
      ∧ ∀ {R : Type} (perp : Int × Int → R → Prop), Rectangular perp → ¬ IsBehaviour perp DClass
```

The model is a 2-of-2 additive sharing of 66. `correlation_classifies_the_family` (`:999`)
packages the same two-sided shape for three families: write-once time steps, conservation (Σδ), and
D. In each, no rectangular (per-component) test family can carve the class, and one correlating
observable can. `common_iff_ledger_in_knows_class` states plainly that C is "K of the ledger", and
that the floor law (delivery, partition) is invisible to the testing relation.

### 1.5 Sheaf of verifiers

- **Design:** `SHEAF-OF-VERIFIERS.md` (2026-05-31) takes the parties as the site, gives each party
  its own verifier as the stalk (`DischargedFor V`), and reads overlap agreement as
  `a.newCommit = b.oldCommit` (intra-cell) and `Σδ = 0` (cross-cell hyperedge). It asks for gluing in
  the form of `proofForest_sound`, with H⁰ = consensus and H¹ = fork. It tags itself:
  REAL / ESTABLISHED / ANALOGY / POETRY. Its §7 audit says H⁰/H¹ are POETRY in dregg, "H¹ = fork"
  is only a *sound, not complete* detector (after Abramsky–Mansfield–Barbosa), and Mathlib's
  `Sheaf.H` (derived-functor cohomology) is the wrong tool; a hand-built 2-term Čech complex is the
  right one. The first theorem it names is `proofForest_sheaf_sound`, with a *substantive
  overlap-compatibility hypothesis on the Vᵢ* ("same verdict on the shared commitment surface",
  explicitly not `Vᵢ = Vⱼ`).
- **Literature:** `SHEAF-LIT-epistemic.md` covers Goubault et al. (simplicial complexes ≃ S5ₙ frames),
  Hansen–Ghrist (H⁰ = Γ = ker δ), Abramsky–Brandenburger and Abramsky–Mansfield–Barbosa (Ȟ¹
  obstruction), Felber–Hummes Flores–Rincon-Galeana 2025 (task sheaf: one sheaf `F_p` per process,
  colimit, Thm 20 solvable ⟺ global section) and Li–Lesani (heterogeneous quorums).
- **What was built**, `Dregg2/HandlerTransformer.lean:280` (same day, `a0ffe7f13`):
  ```lean
  theorem proofForest_sheaf_sound {Verifier Statement Proof VSecret : Type}
      [DVKernel Verifier Statement Proof VSecret]
      (sec : VerifierSection Verifier Statement Proof VSecret) (pf : ProofForest)
      (hlocal : SheafLocallyValid sec pf) (hlinked : Linked pf)
      (bridge : ∀ n ∈ pf.nodes,
        DischargedFor (VSecret := VSecret) (sec.verifierOf n) (sec.stmtOf n) (sec.proofOf n) →
          n.StepProofValid) :
      fullProofForestInv pf :=
    proofForest_sound pf (fun n hn => bridge n hn (hlocal n hn)) hlinked
  ```
  There is **no compatibility hypothesis between verifiers**. The `bridge` is per node: each node's
  verifier soundly implies that node's own validity. The verifier-agreement condition the audit asked
  for was never stated. Its "teeth" (`sheaf_rejects_disagreeing_verifier`) is only the DV fact that
  `vOther` rejects `v0`'s designated transcript.
- `Dregg2/Apps/EpistemicSheaf.lean` (orbital constellation) takes `Frame` (B) by copying it ("ported
  rather than imported"). It has `consensus_on_clearance`, and
  `def Glues (a b : LocalSection) : Prop := a.verdict = true ∧ b.verdict = true ∧ a.boundary = b.boundary`
  with `theorem glued_global_section (a b) (h : Glues a b) : a.verdict = true ∧ b.verdict = true ∧ a.boundary = b.boundary := h`.
  The non-gluing teeth is `5 ≠ 99`.
- `Dregg2/Apps/SheafHyperedge.lean` (2026-06-15) instantiates `Frame` at a hyperedge. Worlds are
  `ι → TurnId`, and `Indist i a b := a i = b i`:
  ```lean
  theorem agreement_is_distributed_knowledge ... (H : Hyperedge ι T turnId halfEdge) (Faulty : ι → Prop) :
      (obsFrame (fun i => turnId i (T.next (H.x i) H.t)) Faulty).DistKnows
        (obsFrame ...).Honest (apexKnown Faulty H.tid) (obsFrame ...).actual
  theorem fork_has_no_distributed_apex (legObs : ι → TurnId) (Faulty : ι → Prop)
      (i j : ι) (hi : ¬ Faulty i) (hj : ¬ Faulty j) (hfork : legObs i ≠ legObs j) :
      ¬ ∃ tid : TurnId, (obsFrame legObs Faulty).DistKnows (obsFrame legObs Faulty).Honest
                (apexKnown Faulty tid) (obsFrame legObs Faulty).actual
  ```

### 1.6 Descent: the actual sheaf condition, and LTC-shaped sockets (a separate cluster)

`Dregg2/Metatheory/ProofObjectDescent.lean` (2026-07-22):

```lean
structure DataCover (X : Type u) (I : Type v) (U : I → Set X) where
  locate : ∀ x : X, {i : I // x ∈ U i}
def Matching ... (s : ∀ i, LocalSection A (U i)) : Prop :=
  ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), s i x hi = s j x hj
theorem matching_iff_existsUnique_amalgamation
    {X : Type u} {I : Type v} {U : I → Set X} {A : X → Type w}
    (C : DataCover X I U) (s : ∀ i, LocalSection A (U i)) :
    Matching U A s ↔ ∃! g : ∀ x, A x, RestrictsTo U A s g
theorem verifiedEvidence_descends ... (Checks : ∀ x, Witness x → Prop) ... :
    ∃! g : ∀ x, VerifiedEvidence Witness Checks x, RestrictsTo U (VerifiedEvidence Witness Checks) s g
```

Its header draws the boundary: "exact descent under a COMPLETE cover. A randomly sampled set of patches
is generally not a cover … ordinary sheaf gluing alone does not supply IOP/FRI soundness."
`RobustProofObjectDescent.lean:176` defines the LTC/agreement-test inequality as a socket:

```lean
structure RejectLowerSoundness (M : WeightedQueryModel (SectionFamily C A) Query)
    (D : DescentDistance C A) where
  locallyValid : SectionFamily C A → Prop
  h : Nat → Nat
  h_mono : Monotone h
  sound : ∀ s, locallyValid s →
    ∃ g : ∀ x, A x, h (D.distance s g) ≤ M.rejectedWeight s
```

It also defines `DistanceUpperSoundness`, `FoldChainSoundness` and `ProximityGap`, and says "No
external code, expansion, IOPP, or proximity-gap theorem is postulated here." The only instance is
`FinitePatchCodeDescent.WeightedStar`, a three-patch code where `rejection_eq_hubDistance` holds
exactly and `no_factor_two_bound_on_oneError` shows the bound is sharp. These modules import neither
the epistemic modules nor `SheafHyperedge`, and are imported by none of them.

### 1.7 Dynamics (what changes knowledge over time)

There is no announcement, action model, product update or declassification operator anywhere. A grep
for `announce|declassif|action model|product update` over `metatheory/` and the docs turns up only
unrelated hits (Discord bots, service directories). What exists is dynamics as state-transition
invariants:

- **Evidence is monotone:** `forget_evidence_not_fpu` (`Dregg2/Substrate/FpuProbe.lean:596`, cited by
  `CONSTRUCTIVE-KNOWLEDGE.md:110`; I did not read the file). "You may construct knowledge; you may
  never quietly retract it."
- **Knowledge at a time with propagation delay:** `Metatheory/SettlementSoundness.lean:192`:
  ```lean
  theorem revoke_before_tip_unsettleable {S : SettlePred} (hbind : BindsLiveAuthority S)
      (T : Topo) (log : List RevEvent) (held : CList) (tip : Tip) (ac : AuthCap)
      (m τ : Nat) (hrev : (⟨ac.cred, m, τ⟩ : RevEvent) ∈ log)
      (hprop : τ + T.delay m tip.node ≤ tip.time) :
      ¬ S T log held tip ac
  ```
- **Agreement only rises:** `Finality.no_downgrade`, re-exported as `AttestCube.agreement_directed` (`:154`).
- **Epoch sequences of frames:** `ResharingChain`. The post-frame is given, not computed from the
  pre-frame by an event.
- **Declassification is named and excluded:** `Dregg2/Proof/Noninterference.lean:38–42`. Transfers
  branch on HIGH balance and are "declassifiers", and the noninterference slice EXCLUDES them.
- **The leak doctrine** (`THE-FEDERATION-KNOWS.md` §7): "the witnesses cannot be moved, so the system
  moves the tests". Revocation, rotation and resharing act on `Discharged`, never on pockets.

### 1.8 The attestation cube and Φ

`Dregg2/AttestCube.lean` (2026-06-15): `structure Turn.Attest (V) where disclosure : Dial; transferability : TransferDial V; agreement : Tier`.
`deniable_bft_quorum_empty` (`:211`) takes the bridge `hquorum : BftQuorumVerifiable a stmt proof`,
which is "bft ≤ agreement → transferable", as a hypothesis, and concludes `False` by
`designated_excludes_public`. `Dregg2/Spec/VatBoundary.lean:422`: `phi_functorial` is proved under
`NonDegenerate`, whose three fields are the three functor laws in disguise (`accepts`,
`comp_propagates`, `collapses`). `phi_drops_confinement` (`:205`) is a genuine small fact: with one
accepting and one rejecting supply, `∃ w, admits` holds and `∀ w, admits` fails.

### 1.9 Executable and product surface

- `dregg-query/` (Rust, 2026-06-12/14) builds stages Q1 and Q2 of `EPISTEMIC-DATALOG.md`: a CALM
  classifier and MMR non-omission certificates. **Q3, "the epistemic predicates (`knows`/`can_certify`)
  over the K/E/D/C machinery", was never built.** `grep knows` in `dregg-query/src` finds nothing.
- The guard atoms (§1.1) were never installed. No Rust file implements any of K, E, D or C as such.
  The *mechanisms* they are welded to are real: Shamir threshold decrypt in
  `federation/src/threshold_decrypt.rs`, the finality cert, and council slots.

### 1.10 Timeline (git)

| date | commit | event |
|---|---|---|
| 05-30/31 | `88408b256`, `da8ea3b3f`, `a0ffe7f13`, `0f81ec2bd` | ConstructiveKnowledge, EpistemicConsensus (Kripke port), HandlerTransformer with `proofForest_sheaf_sound`, EpistemicSheaf; SHEAF-OF-VERIFIERS + SHEAF-LIT docs |
| 06-02 | `2868cb1d7` | DREGG4-HYPERSYSTEM ground-check names "connect EpistemicSheaf to Hyperedge" as the frontier |
| 06-11 | `8cb073ea8`, `fc7f2cd70` | witness-pocket tower (Epistemic.lean); BiorthRelational; EPISTEMIC-DATALOG doc |
| 06-15 | `9a4f59838` | AttestCube + SheafHyperedge ("two now-buildable lanes") |
| 06-20/22 | `03481ecd9`, `b29d7e327`, `28748871e` | CommonSecret; PolisAuthCoord (coalition pools); CONSTRUCTIVE-KNOWLEDGE overhaul |
| 07-18 | `27c2bd855`, `5e85ef20f` | THE-FEDERATION-KNOWS essay |
| 07-22 | `3ba8bdf28`, `4ec3896a0` | descent / robust-descent / patch-code / categorical query protocol |
| 08 → 12 | `197af2739` etc. | only Lean-version churn (v4.35). **No new epistemic content for ~5 months.** |

No epistemic Lean file was deleted. The SHEAF docs were moved from `docs/rebuild/` into
`.docs-history-noclaude/` (`b480456e8`, 06-24). One direction was abandoned explicitly:
`Metatheory/Disputation.lean:4–22` records that the thesis "distributed agreement and
dispute-adjudication are the two adjoints of ONE `Predicate ⊣ Witness` adjunction" was "**refuted …
4/4**" by a four-lens review, and keeps only the "witness-regime reflector"
(`byzantine_majority_cannot_uphold`).

---

## 2. Map onto the frame

| Frame item | breadstuffs realization | depth |
|---|---|---|
| K_a, proof = transferable fact | `Knows` = exhibitable witness [R]; transferability as the DV dial: `transferable_forwarding_lifts` vs `dv_forwarding_no_E` [R] | theorems; the DV crypto is an assumed `DVKernel` law; shipped dregg sits at the transferable pole only (essay §5) |
| ZK = K φ without K w | `view_indep_of_witness` (perfect ZK only) [R]; dial order theorems whose content sits in structure fields [R] | the information-theoretic fragment is real; the "acceptance strictly below content" law is a tautology on its hypotheses |
| C manufactured, Halpern–Moses | C = one finalized, agent-uniform witness [R]; E ⇏ C on private pockets [R]; partition safety is `omega` on Nat counts [R] | **the frame's hypothesis is confirmed and sharpened**: C is *defined* by the ledger (`common_iff_ledger_in_knows_class`), so "finality manufactures C" holds by construction, and the actual Halpern–Moses content (delivery under partition) is the `finalized_visible` field, i.e. assumed |
| D_G, thresholds/MPC | D = closure under `combine` [R]; D-without-K on deployed Shamir algebra [R]; D needs correlated tests (biorthogonality) [R]; threshold-graded D^{≥K} on Kripke frames [R] | theorems with real mechanism welds; security floors are structure fields discharged only in 2-of-2 models |
| Restricted knowledge | `privateTo` denotation; DV; selective disclosure; `Noninterference` lowEq [R] | the `privateTo` atom denotes "known by v and not by all", which is restricted, not designated (it drops the verifier index of §7); design only |
| Knowledge at a time | revocation race with topological delay `τ + delay(m, tip) ≤ tip.time` [R]; `Temporal.lean` window predicate (selective dial) [R]; time-locked common secret named as a "forward lane" [R] | settlement theorem is real; **not phrased epistemically** (no K_t operator) |
| DEL | **absent as logic** [R]. Dynamic content appears as invariants: monotone evidence, no_downgrade, reshare links, revocation "moves the tests" [R] | see §3/§4 |
| Structural rules | `knowledge_no_free_copy` (cancellative count ⇒ only empty knowledge copies) [R]; `Pooled` mixing is contraction-free in the sense that a pool can only combine, not invent (`pooled_invariant`) [R]; evidence is weakening-forbidden (`forget_evidence_not_fpu`, cited) [R]; CALM grading in `dregg-query` [R] | the epistemic layer is said to be the **monotone/Datalog half** and the linear layer the other half (EPISTEMIC-DATALOG "fact or fiction") [R] |
| Ingredient 2 (checking/expansion) | exact descent theorem [R]; LTC soundness sockets `reject ≥ h(distance)` [R]; one 3-patch instance [R] | interfaces only; **no expansion or coboundary theorem**, and none connected to the verifier-sheaf |
| Ingredient 10 (federation) | per-party verifiers as stalks; `public_convinces_any_third_party` = the one restriction map; domain-separated `federation_id` replay borders (essay §6) [R/I] | sheaf of verifiers is design + thin theorem; borders are prose citing Rust |
| Sheaf semantics | `matching_iff_existsUnique_amalgamation` is a genuine sheaf condition (discrete site, dependent sections) [R]; H⁰/H¹ only as named content [R] | see §3 |

[I] The tower is a **static** modal logic over a fixed pocket/floor assignment. Every theorem quantifies
over one `Pocket` or one `Frame`, and nothing maps one model to the next.

---

## 3. Fits and starts

1. **Two K's (∃ vs ∀) is the deepest unresolved fork.** The ∃ reading (pockets, justification-logic
   flavour) is welded to mechanisms. The ∀ reading (Kripke, simplicial) carries D^{≥K}, resharing,
   the Byzantine fibre and the sheaf/hyperedge bridge. The Lawvere module even states both
   (`knowsSet_eq_boxSet_of_functional` gives when they coincide), but nobody built a functor from
   pocket models to frames. As a result the essay's "the federation knows" (pocket-D) and the common
   secret's "D^{≥K}" (Kripke-D) are not provably the same notion. The essay cites both as one tower.
2. **"Fault tolerance" in EpistemicConsensus is vacuous on its own terms.** `verified X w₀` is a
   constant proposition, so every agent "knows" it by `fun _ _ => hd`. The keystones say a
   world-independent fact is known everywhere. The discriminating model (`Discriminating.F`) makes the
   *Byzantine* agent the one whose edge sharpens group knowledge. So the model shows a faulty agent
   can be load-bearing for D, which is the opposite of the narrative. EpistemicSheaf and Disputation
   inherit this. [R for the code, I for the reading.]
3. **The sheaf of verifiers recurs as vocabulary four times and never gets its compatibility
   condition.** SHEAF-OF-VERIFIERS asked for verifier-overlap compatibility. `proofForest_sheaf_sound`
   replaced it with a per-node soundness bridge. EpistemicSheaf's `glued_global_section` is the
   identity. SheafHyperedge's "fork = H¹" is "two legs differ ⇒ no common apex". Meanwhile the
   genuine sheaf condition (`ProofObjectDescent`) was built two months later in a separate cluster,
   with honest LTC sockets, and never pointed back at verifiers or forks. The thread split into a
   **consensus-flavoured sheaf** (poetry plus small theorems) and a **proof-soundness-flavoured
   sheaf** (real descent plus sockets) that do not know about each other.
4. **Guard atoms designed, never installed** (06-11). This is the only route by which the tower would
   gate a turn. Likewise `dregg-query` Q3 epistemic predicates were never built. The tower has no
   consumer outside Lean and docs.
5. **Content in structure fields.** A recurring pattern: `Disclosure` separation, `DiscloseAt.accepts_eq`,
   `FinalityFloor.finalized_visible`, `ThresholdFrame.subThreshold_blind`, `ReshareLink.forward_blind`,
   `NonDegenerate` (Φ), `BftQuorumVerifiable` (cube) and `DVKernel.simulate_verifies` all put the
   load-bearing claim in a field and prove consequences by projection. The repo is explicit that
   this is a design choice (crypto floors as parameters, never axioms). For the survey it means the
   modal *laws* are mostly order-theoretic consequences of assumed *separations*. The exceptions are
   the 2-of-2 models and `two_shares_reconstruct`, where the separation is actually exhibited.
6. **Dynamics keeps appearing sideways.** The essay's leak section, the settlement race, resharing
   epochs, the branch-and-stitch "hypothetical knowledge" (`CONSTRUCTIVE-KNOWLEDGE.md` §10),
   "witness modes: knowledge constructed eagerly, publishable proof lazily" (§3a), and
   `designated(V) → public` as a one-way edge (HYPERSYSTEM §2.3) are each half of an
   epistemic-update story. None became an operator. FOUNDATIONS-modal-dials §4 records that "no
   publish/reveal one-way law" exists.
7. **Where the code contradicts the frame.**
   - (a) The frame treats DEL as updating *who knows*. breadstuffs' doctrine is that knowledge
     (possession) is monotone and un-revisable (`ignorance_not_behaviour`, evidence append-only), so
     every response to a leak is a change to `Discharged`: the **test** moves, not the accessibility
     relation. A DEL for this world needs updates on the *verifier*, not only on the knower.
   - (b) The frame's "C approximated by finality" is, in breadstuffs, "C *defined* as K of the ledger".
     The approximation lives entirely in the assumed delivery field, and nothing quantifies it (no
     ε-common knowledge, no probability, no Δ-time).
   - (c) The frame lists "restricted knowledge" as one modality. breadstuffs splits it into two
     orthogonal axes, disclosure (what) and transferability (to whom), and proves they come apart
     (`dial_endpoints_distinct`, `disclosure_transfer_orthogonal`, the latter by `rfl` on a product
     type).

---

## 4. Gaps

**Predicted by the frame, absent here:**
- **Any update operator.** There is no `[!φ]`, no action model, no product update, and no K_{after
  event}. The nearest compilable seed is `SettlementSoundness` (a delay topology plus an event log).
  A public announcement in pocket semantics would be "add the witness to every pocket"; a ZK proof
  would be "add an acceptance token, not the witness". Neither is defined.
- **Declassification as a first-class event.** `Noninterference.lean` names transfers as
  declassifiers and carves them out of the proved slice.
- **Approximate C.** There is no ε-, eventual or timestamped common knowledge, and no theorem that
  manufactured C degrades under a partial `finalized_visible`. Halpern–Moses is cited as context
  only (COMMON-SECRET-EPISTEMICS §4) and is not formalized.
- **Coboundary expansion / LTC as cocycle.** The robust-descent socket is exactly the form
  `rejection ≥ h(distance)` that LTCs and agreement tests satisfy, and SHEAF-OF-VERIFIERS wanted H¹ as
  a fork detector. Coboundary expansion is the theorem that unifies them: it bounds distance to the
  cocycles by rejection. [I] Nothing connects the two. No Čech complex, δ⁰ or H¹ object exists anywhere.
- **Computational knowledge.** All hiding is perfect or information-theoretic. Computational ZK and
  UC are named OPEN (`EpistemicConsensus` §6, `PerfectZK` residual).

**What this area has that the frame lacks:**
- **A price list for modalities**: K and DV-K are free, D costs one quorum round, C costs finality
  latency (`EpistemicAtom.cost`). This is a coordination-cost grading of the modal tower, the
  epistemic face of CALM. It belongs in frame §2 or §3, next to the structural-rule ladder.
- **"Correlation classifies the family"**: D, conservation and temporal write-once are all classes
  that per-component tests cannot carve and that one correlating observable can
  (`correlation_classifies_the_family`). This is a local-vs-global testability statement *inside* the
  epistemic thread. It is the qualitative shadow of the LTC/coboundary story, and the frame does not
  have it.
- **Transferability as a dial** (designated ↔ public) orthogonal to disclosure, with the
  "agreement fights deniability" impossibility corner (C requires transferable witnesses;
  `finality_is_common` relies on `cert_visibility_uniform`).
- **Monotone knowledge + mutable tests** (the leak doctrine), the D-side dual of KERI pre-rotation
  (`keri_dual_symmetry`), and the **verifier-indexed (non-constant) sheaf** as the general case, with
  the single global verifier as the constant sheaf.
- Literature the frame should cite (fetched to `~/paperbin`): Jaramillo 2021 (ILLC MSc under van
  Ditmarsch), *Epistemic Logics for Cryptographic Protocols and ZK Proofs*, a cryptographic
  probabilistic DEL modelling ZK for 3-colouring; Costa & Perini Brogi 2024, *Toward Dynamic Epistemic
  Verification of ZK Protocols*, DEL action models for ZK; Pavlova 2022, *Public Announcement and
  Intuitionistic Epistemic Logic*, PAL over IEL, where K means "it is verified that φ has a proof",
  the closest published logic to breadstuffs' pocket K. So "DEL for ZK" exists in the literature;
  "DEL as the logic of a world computer" still does not appear to. [I] Justification logic
  (Artemov), where `t : φ` means term t justifies φ, is the established logic of "knowledge =
  exhibitable witness". The pocket semantics is close to a multi-agent justification logic with a
  `combine` operation, and neither the repo nor the frame cites it.

---

## 5. The three most important things a synthesis should take from this area

1. **A worked static tower (K, E, D, C, DV-K) with knowledge = exhibitable witness, welded to real
   mechanisms, plus a coordination price per modality.** `Dregg2/Authority/Epistemic.lean` proves the
   inclusions and their failures: E ⇏ C on private pockets, D-without-K on the deployed Shamir/GF(256)
   `reconstructByte`, DV forwarding does not yield E. It welds E to actor-bound council slots, D to
   threshold decrypt and C to `CertValid` finality. C is *defined* as K of the ledger (one
   agent-uniform, transferable witness), so "finality manufactures common knowledge" holds by
   construction, and the Halpern–Moses gap is the assumed `finalized_visible` field. The atoms carry
   costs: free, quorum round, finality latency. It is a sound skeleton, but it is static, it has no
   consumer (guard atoms and `dregg-query` Q3 were never built), and it coexists with an unbridged
   ∀-Kripke semantics (`EpistemicConsensus`, `CommonSecret`, `Lawvere` Part B). The synthesis must
   choose one K, or prove the pocket→frame translation, before building dynamics on top.
2. **Dynamics should act on the tests, not on the knowers.** breadstuffs proves that possession is
   monotone (`ignorance_not_behaviour`; evidence append-only, `forget_evidence_not_fpu`). Every leak
   response (revoke, rotate, reshare) rewrites `Discharged`, and the one time-indexed theorem
   (`revoke_before_tip_unsettleable`, with propagation delay) is about when a test stops passing.
   Nobody built announcement or action-model operators, and declassification is explicitly carved out
   of `Noninterference`. A DEL for the world computer therefore needs two kinds of event: witness
   events (announce, prove ZK, i.e. add to pockets, monotone) and verifier events (revoke, rotate,
   finalize, i.e. change `Discharged` or the floor). The literature has DEL-for-ZK (Jaramillo 2021;
   Costa & Perini Brogi 2024) and PAL over intuitionistic "verified" K (Pavlova 2022). It does not
   have the verifier-event half.
3. **The sheaf thread split in two, and the missing piece is coboundary expansion.** The
   consensus-side "sheaf of verifiers" (SHEAF-OF-VERIFIERS, EpistemicSheaf, SheafHyperedge) stayed
   vocabulary plus thin theorems. `proofForest_sheaf_sound` dropped the verifier-compatibility
   hypothesis its own audit demanded, and H⁰/H¹ were never built. The proof-side descent cluster
   (`matching_iff_existsUnique_amalgamation`, `RejectLowerSoundness : h(distance) ≤ rejectedWeight`,
   one sharp 3-patch instance) is the honest sheaf condition plus LTC-shaped sockets, but no
   expansion theorem fills them. `correlation_classifies_the_family` shows qualitatively that D and
   conservation are not carvable by per-component tests. Read together, "fork = H¹ obstruction"
   (consensus) and "local rejection bounds distance to a global section" (proximity/LTC) are two
   readings of one robust-H¹ statement, coboundary expansion, over a verifier-indexed sheaf. That
   unification is where the frame's "sheaf semantics: LTCs as sheaf cocycles" would land, and
   breadstuffs has both halves on disk, unconnected, stalled since 2026-07-22.
