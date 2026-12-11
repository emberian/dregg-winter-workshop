# Survey lane `obend-epistemic`: who knows what in obend, and how it changes

Repo: `/Users/ember/dev/obend` (HEAD as of 2026-12-10). All paths below are relative to
`/Users/ember/dev/obend/lean/Obend/` unless absolute. Nothing was built or run. Statements are
copied from source; an olean exists for `Run/HyperLaw` (`lean/.lake/build/...`), and every module
named here is imported by `lean/Obend.lean`, so they are on the build umbrella. Whether each one is
green *today* is unchecked.

Short answer to the lane question: obend has **no DEL**. It has (a) a static S5 Kripke skeleton
that nothing uses and whose headline theorems are about a world-independent proposition, and (b)
scattered across `Category/`, `Vault/` and `Run/`, a well-developed **observation-fiber calculus**:
knowledge as universal quantification over the fiber of an observation map. It covers how those
answers change when worlds are added, copied or relabelled, and noninterference results for
viewer projections. Read epistemically, (b) is a single-agent *interpreted-systems* logic with a
theory of **world insertion**, which is the dual of public announcement (insertion adds worlds;
announcement deletes them). It also has an exact preservation criterion, which is the
bounded-morphism back condition. Belief revision exists as a well-founded-semantics truth-maintenance
system over a belief *base*, explicitly not AGM. Action models, common knowledge, multi-agent
dynamics and declassification are all absent.

---

## 1. Inventory

### 1.1 The static S5 skeleton: `Consensus/Epistemic.lean` (1024 lines; a port of `minidregg/Theory/EpistemicConsensus.lean`)

Most of the file (§1–4, §6–7) is a deterministic argmin race selector (`selectWinner`,
`betterCert`, `order_insensitive_perm`) plus a trust-graph cut lemma. The epistemic part is §5,
lines 578–813:

```lean
-- Consensus/Epistemic.lean:583
structure EpistemicFrame (Ω Agent : Type) where
  actual : Ω
  Indist : Agent → Ω → Ω → Prop
  indist_refl : ∀ a w, Indist a w w
  indist_symm : ∀ a {w₁ w₂}, Indist a w₁ w₂ → Indist a w₂ w₁
  indist_trans : ∀ a {w₁ w₂ w₃}, Indist a w₁ w₂ → Indist a w₂ w₃ → Indist a w₁ w₃
  Faulty : Agent → Prop

-- :592
def dischargedProp {Ω : Type} (q : Q) (c : Cert) : Ω → Prop :=
  fun _ => certValid q c = true

-- :602
def Knows (a : Agent) (φ : Ω → Prop) (w : Ω) : Prop :=
  ∀ w', F.Indist a w' w → φ w'
-- :606
def EveryoneKnows (B : Agent → Prop) (φ : Ω → Prop) (w : Ω) : Prop :=
  ∀ a, B a → F.Knows a φ w
-- :611
def DistKnows (B : Agent → Prop) (φ : Ω → Prop) (w : Ω) : Prop :=
  ∀ w', (∀ a, B a → F.Indist a w' w) → φ w'
```

Theorems: K (`knows_mp` :617), T (`knows_truth` :624), 4 (`knows_pos_introspection` :629),
5 (`knows_neg_introspection` :634), `distKnows_truth` :639, `distKnows_mono_group` :644,
`knows_imp_distKnows` :650. Then the "Byzantine-proof verification" block:

```lean
-- :663
theorem all_know_verified (q : Q) (c : Cert) (hval : certValid q c = true) (a : Agent) :
    F.Knows a (dischargedProp (Ω := Ω) q c) F.actual :=
  fun _ _ => hval
-- :674
theorem distKnows_discharged_iff (q : Q) (c : Cert) (B : Agent → Prop) (w : Ω) :
    F.DistKnows B (dischargedProp (Ω := Ω) q c) w ↔ certValid q c = true
```

The quorum bridge:

```lean
-- :723
theorem epistemic_quorum_pooled_knowledge {Ω : Type}
    (F : EpistemicFrame Ω NodeId) (committee : List NodeId) (f : Nat)
    (q₁ q₂ faulty : NodeId → Bool) (φ₁ φ₂ : Ω → Prop)
    (h_faulty_align : ∀ n, F.Faulty n ↔ faulty n = true)
    (h_size : committee.length = 3 * f + 1)
    (h_q1 : 2 * f + 1 ≤ (committee.filter q₁).length)
    (h_q2 : 2 * f + 1 ≤ (committee.filter q₂).length)
    (h_faulty : (committee.filter faulty).length ≤ f)
    (hk₁ : ∀ n ∈ committee, q₁ n = true → F.Honest n → F.Knows n φ₁ F.actual)
    (hk₂ : ∀ n ∈ committee, q₂ n = true → F.Honest n → F.Knows n φ₂ F.actual) :
    (∃ n ∈ committee, F.Honest n ∧ F.Knows n (fun w => φ₁ w ∧ φ₂ w) F.actual) ∧
    F.DistKnows F.Honest (fun w => φ₁ w ∧ φ₂ w) F.actual ∧
    (φ₁ F.actual ∧ φ₂ F.actual)
```

plus `epistemic_quorum_agreement` :755 (two such quorums cannot witness different values), and a
two-world keystone with teeth (`Keystone.agent1_not_knows` :797,
`faulty_alone_not_distKnows` :807).

Depth: **definitions plus textbook lemmas, with no consumer**. `Vault/UnifiedDeos.lean:58,80` imports
and `open`s the namespace but uses nothing from it. `EveryoneKnows` has no theorem and no use
anywhere. There is no common knowledge, no fixpoint `C`, no update operator, and `Ω` is never
instantiated by a real system state. `dischargedProp` is constant in the world, so
`all_know_verified` and `distKnows_discharged_iff` say only that a constant true proposition is
known. That is the honest content of "a proof makes a fact transferable" in this model:
verification is modelled as *world-independence*, not as an observation that shrinks an
indistinguishability class. The internal review already said so
(`review/FABLE-COUNCIL-20261101.md:442`: "a two-line modal-logic skeleton"). `tests/m4/Milestone4Axioms.lean:50`
still prints axioms of `EpistemicFrame.verified_world_independent`, a name that no longer exists
(it is now `discharged_world_independent` :658). That test file is stale.

### 1.2 Knowledge as quantification along a projection: `Category/Projection.lean` (104 lines)

```lean
-- :20
def existsAlong (p : E → B) (S : E → Prop) : B → Prop :=
  (GaloisRefinement.ofRel (fun e b => p e = b)).alpha S
-- :24
def forallAlong (p : E → B) (S : E → Prop) : B → Prop :=
  (GaloisRefinement.ofRel (fun b e => p e = b)).gamma S
-- :46  ∃ₚ ⊣ p*
theorem exists_adj (p : E → B) (S : E → Prop) (Q : B → Prop) :
    PredLe (existsAlong p S) Q ↔ PredLe S (pull p Q)
-- :53  p* ⊣ ∀ₚ
theorem forall_adj (p : E → B) (Q : B → Prop) (S : E → Prop) :
    PredLe (pull p Q) S ↔ PredLe Q (forallAlong p S)
-- :63
def FiberwiseSurjective (p : E → B) (p' : E' → B') (i : E' → E) (k : B' → B) : Prop :=
  ∀ b' e, p e = k b' → ∃ e', p' e' = b' ∧ i e' = e
-- :69
theorem exists_baseChange_iff (p : E → B) (p' : E' → B') (i : E' → E) (k : B' → B)
    (comm : ∀ x, p (i x) = k (p' x)) :
    (∀ (S : E → Prop) b', existsAlong p' (pull i S) b' ↔ pull k (existsAlong p S) b') ↔
      FiberwiseSurjective p p' i k
-- :86  forall_baseChange_iff: same, with forallAlong
```

[I] With `p : World → View` an agent's observation, `forallAlong p S (p w)` is exactly
`K S` at `w` in the interpreted-systems sense (Fagin–Halpern–Moses–Vardi: agent `i` knows φ at a
global state iff φ holds at every state with the same local state). `existsAlong` is the dual
`M`/possibility. The indistinguishability relation is `ker p`, so it is S5 for free; no frame
axioms are needed. `exists_adj`/`forall_adj` are the adjunctions `∃ ⊣ p* ⊣ ∀` (hyperdoctrine
quantifiers). `*_baseChange_iff` is Beck–Chevalley, characterized *exactly* as fiberwise
surjectivity. Epistemically, that is the **back condition of a bounded morphism**: an update map
between two observational models preserves every knowledge/possibility answer iff every world the
old view entertains has a preimage the new view entertains.

### 1.3 Changing the fiber: `Category/FiberGrowth.lean` (265 lines), `ObservationDescent.lean` (78), `Chronoport.lean` (282), `Repair/TrackedFiber.lean` (133)

All land in one commit, `abaf5873` (2026-11-27, "Prove which predicates and membrane views survive
fiber growth"), with teeth in `Teeth/{Projection,ObservationDescent,ChronoportTeeth,GroveAndRepair}.lean`.

`FiberGrowth`: adding one world over a name.

```lean
-- :21
def insert (p : E → B) (name : B) : Option E → B
  | none => name
  | some e => p e
-- :97
theorem exists_unchanged_at_iff (p : E → B) (name : B) (pre : E → Prop) (post : Option E → Prop)
    (agree : ∀ e, p e = name → (post (some e) ↔ pre e)) :
    (existsAlong (insert p name) post name ↔ existsAlong p pre name) ↔
      (post none → existsAlong p pre name)
-- :107
theorem forall_unchanged_at_iff (p : E → B) (name : B) (pre : E → Prop) (post : Option E → Prop)
    (agree : ∀ e, p e = name → (post (some e) ↔ pre e)) :
    (forallAlong (insert p name) post name ↔ forallAlong p pre name) ↔
      (forallAlong p pre name → post none)
-- :127
theorem no_joint_agreement_on_empty (p : E → B) (name : B) (empty : ∀ e, p e ≠ name)
    (pre : E → Prop) (post : Option E → Prop) :
    ¬ ((existsAlong (insert p name) post name ↔ existsAlong p pre name) ∧
       (forallAlong (insert p name) post name ↔ forallAlong p pre name))
-- :164
theorem collapse_preserves (p : E → B) (source : E) (pre : E → Prop) (b : B) :
    let post := pull (fun e : Option E => e.getD source) pre
    (existsAlong (insert p (p source)) post b ↔ existsAlong p pre b) ∧
    (forallAlong (insert p (p source)) post b ↔ forallAlong p pre b)
-- :225
theorem exists_observations_iff (p : E → B) (h : E → V) (p' : D → B) (h' : D → V) (b : B) :
    (∀ Q : V → Prop, existsAlong p (fun e => Q (h e)) b ↔
      existsAlong p' (fun d => Q (h' d)) b) ↔
    (∀ v, observes p h b v ↔ observes p' h' b v)
-- :237  forall_observations_iff: the same criterion via universal queries
```

`ObservationDescent`:

```lean
-- :16
def Descends (observe : World → View) (P : World → Prop) : Prop :=
  ∃ Q : View → Prop, ∀ w, P w ↔ Q (observe w)
-- :31
theorem descends_iff_modal_agreement (observe : World → View) (P : World → Prop) :
    Descends observe P ↔
      ∀ w, existsAlong observe P (observe w) ↔ forallAlong observe P (observe w)
-- :48
theorem forget_view (observe : World → View) (forget : View → Coarse) (P : World → Prop)
    (v : View) :
    (forallAlong (forget ∘ observe) P (forget v) → forallAlong observe P v) ∧
      (existsAlong observe P v → existsAlong (forget ∘ observe) P (forget v))
-- :61
theorem descends_insert_copy_iff (observe : World → View) (source : World)
    (pre : World → Prop) (post : Option World → Prop)
    (keep : ∀ w, post (some w) ↔ pre w) :
    Descends (insert observe (observe source)) post ↔
      Descends observe pre ∧ (post none ↔ pre source)
```

[I] `descends_iff_modal_agreement` is literally "the agent **knows whether** P at every world"
(`M P ↔ K P` on every inhabited view, i.e. `K P ∨ K ¬P`). `forget_view` is the monotonicity of
knowledge under coarsening an observation (forgetting): knowledge can only be lost, possibility
only gained.

`Chronoport` models `resequence-rs/src/timeline.rs::chronoport` at commit `7dc2c3a049a9` (header
:7–14). An entity is copied to a fresh ID with a departure marker on the source.
`all_reads_iff` (:213–224) gives the exact condition under which *every* predicate of a
time-indexed read keeps both quantifier answers at the departing name (value-image preserved:
`(U a ∨ b = a ∨ c = a) ∧ (U b ∨ a = b) ∧ (U c ∨ a = c)`). `born_witness_lost` (:266) is the
negative case: a "some entity is Born" observation disappears even though the ID survives.

`TrackedFiber` (from breadstuffs `Dregg2.Realizability.EncodedQuantifiers`, header :11–13):

```lean
-- :27
def Serves (p : E → B) (accept : E → Val → Prop) (b : B) (code : Code) (input : Val) : Prop :=
  forallAlong p (fun e => ∃ out, T.eval code input = some out ∧ accept e out) b
-- :60
theorem serves_insert_of_run_iff ... (run : T.eval code input = some out)
    (retained : forallAlong p (fun e => accept (some e) out) name) :
    Serves (insert p name) accept name code input ↔ accept none out
-- :108
theorem hidden_copy_no_uniform_output (code : CanonCode) (input : CanonVal) :
    ¬ Serves (insert (fun _ : Unit => ()) ()) (fun e out => natAssembly.Realizes out (copyTag e))
        () code input
```

[I] This is the realizability version of "acting on knowledge": a program that does not receive
the copy ID (it acts only on what the name-observer sees) must give one output that is right for
every world in the fiber. A *uniform strategy* in the sense of imperfect-information games.
`hidden_copy_no_uniform_output` shows a contract that no uniform strategy can meet when the fiber
hides a distinction, even though each world alone is realizable.

Depth of 1.2–1.3: **theorems with teeth, constructive, small, consumed by one real path**
(FrustumMembrane's allocation results reuse the same shape; Chronoport is pinned to a Rust commit).
These files use none of the words knowledge, agent or announcement.

### 1.4 Viewer projections and noninterference (the "membranes")

**`Vault/FrustumMembrane.lean` (1626 lines)**: the most epistemic module in the repo.

```lean
-- :372  the viewer's indistinguishability, stated over raw worlds
structure ViewEquiv (w w' : World) (viewer : CellId) : Prop where
  ids : w'.ids = w.ids
  facts : w'.facts = w.facts
  kept : ∀ c, Reach w viewer c → w'.pub c = w.pub c
  noBirth : ∀ c, (w'.pub c).isSome = true → (w.pub c).isSome = true
-- :421
theorem frustum_noninterference {w w' : World} {viewer : CellId} (h : ViewEquiv w w' viewer) :
    Frustum.project w' viewer = Frustum.project w viewer
-- :488
def BirthFrontier (w : World) (viewer id : CellId) : Prop :=
  viewer = id ∨ ∃ c, Reach w viewer c ∧ ∃ p cap, w.pub c = some p ∧
    cap ∈ p.caps ∧ capObserves cap = true ∧ cap.target = id
-- :588
theorem frustum_insertFresh_eq_iff {w : World} {viewer id : CellId} (r : CellRecord)
    (fresh : w.cell id = none) :
    Frustum.project (w.insertFresh id r fresh) viewer = Frustum.project w viewer ↔
      ¬ BirthFrontier w viewer id
-- :620
theorem frustum_insertFresh_eq_iff_cached ... :
    Frustum.project (w.insertFresh id r fresh) viewer = Frustum.project w viewer ↔
      (Frustum.project w viewer).wakesOnBirth id = false
-- :727  ROM salt hiding (ideal-oracle, counting, no measure theory)
theorem frustum_committed_field_hides_value (secret : List UInt8)
    (next : ROTranscript → List UInt8) (coins : Nat → BitVec 256)
    (commitment : BitVec 256) (Q : Nat) :
    (List.finRange (2 ^ 256)).length = 2 ^ 256 ∧
    (hitSalts secret ((lazyRO next coins none Q []).map Prod.fst)).length ≤ Q ∧
    ∀ salt : SaltCoin, salt ∉ hitSalts secret ((lazyRO next coins none Q []).map Prod.fst) →
      lazyRO next coins (some (saltedPreimage secret salt, commitment)) Q [] =
        lazyRO next coins none Q []
```

Also `hidden_cell_mutation_invisible` :452, `sealCommit_binds` :44, and
`frustum_equal_commitments_project_eq` :628, whose own docstring says "This algebraic lemma
asserts no secrecy." Hiding is the separate ROM theorem.
Consumers: `Doc/ReactiveNotebook.lean` (`frustumClosed` :1299), `Vault/TransclusionAndMirror.lean`,
`Polis/EpiphanyCompositor.lean`; Rust `crates/obend-gui` carries Frustum views.
[I] `Frustum.project w viewer` is the viewer's local state. `ViewEquiv` is (a one-directional
presentation of) its indistinguishability. `frustum_insertFresh_eq_iff` is the closest thing in
obend to an **action-model fact**: allocation of a cell is a *private event* for every viewer
off its birth frontier (their view is unchanged) and an observed event for those on it, and the
viewer's own cache decides which (`wakesOnBirth`).

**`Vault/Form.lean` (1223 lines)**: residual membranes as partial evaluation under partial knowledge.

```lean
-- :25-26
abbrev Known := String → Option Data
abbrev Agrees (k' k : Known) : Prop := ∀ n d, k' n = some d → k n = some d
-- :60
theorem eval_subst_peval {k' k : Known} (hk : Agrees k' k) (a : Assignment) :
    ∀ e : NExpr, ((e.peval k').subst a).eval k = (e.subst a).eval k
-- :74
theorem residual_reads_nothing_known (k : Known) : ∀ e : NExpr, (e.peval k).knownFree k = true
-- :1141
theorem pevalRedacted_zero_secret_leak (pub₁ pub₂ : Known) (isSecret : String → Bool)
    (sc : String → String → Option (BitVec 256))
    (hPubAgree : ∀ p, isSecret p = false → pub₁ p = pub₂ p) :
    (∀ e : NExpr, pevalRedacted pub₁ isSecret sc e = pevalRedacted pub₂ isSecret sc e) ∧ ...
```

plus `hidden_change_invisible_through_form` :530, `admit_no_amplification` :520,
`admit_hidden_untouched` :528, and `pevalRedacted_eval_sound` :1147.
[I] `Known` with `Agrees` is an **information order** (partial knowledge states, Scott-style).
`eval_subst_peval` says a residual computed under less knowledge stays correct under any more
informed state. That is the soundness of acting on partial knowledge, the static half of what a
"membrane as announcement" would need. `pevalRedacted_zero_secret_leak` is two-world
noninterference: the residual is constant across worlds that agree on public pages.

**`Vault/CertifiedPartialView.lean` (2718 lines)**: `peval_sound_and_confidential` :2042, multi-turn
residual soundness and confidentiality over `ValidMembraneTrace` on authenticated partial views.
Read only at the statement level.

**`Vault/Projection.lean` (714 lines)**, the older fog-of-war (absorbed from breadstuffs
`Dregg2/Deos/FogOfWar.lean`):

```lean
-- :108
def agreeOn (v : List Auth) (s₁ s₂ : List VaultCell) : Prop :=
  visibleTo v s₁ = visibleTo v s₂
-- :132
theorem fog_of_war_noninterference (v : List Auth) (s₁ s₂ : List VaultCell)
    (hagree : agreeOn v s₁ s₂) : visibleTo v s₁ = visibleTo v s₂ := hagree
```

**This theorem is vacuous**: its hypothesis is its conclusion. `cons_hidden_invisible` :136 is
the real content there. FrustumMembrane's `ViewEquiv` (stated over raw cells and reachability, not
over the projection) is the non-vacuous successor.

**`Vault/Rehydration.lean`**: `MembraneViewer` :515 (`held`, `permits`) and
`reshare_chain_attenuates` :706. A re-shared membrane sees a subset of what its parent sees.
[I] That is attenuation of observation: the delegate's knowledge is bounded by the delegator's.

### 1.5 Interactive noninterference: `Run/HyperLaw.lean` (673 lines), Part I

```lean
-- :82
def HyperLaw2NonInterference {World Obs : Type}
    (V : LowView World Obs) (trace : List (World × World)) : Prop :=
  match trace with
  | [] => True
  | hd :: rest =>
    lowEquiv V hd.1 hd.2 → ∀ p ∈ rest, lowEquiv V p.1 p.2
-- :173  yielded continuations quantify over all low-equivalent replies
  | .yielded p₁ s₁, .yielded p₂ s₂ =>
    spec.obsYield s₁ p₁ = spec.obsYield s₂ p₂ ∧
    ∀ r₁ r₂, spec.lowEquivReply r₁ r₂ → ∃ t₁ t₂,
      Machine.resume (spec.toResumeTerm r₁) s₁ = some t₁ ∧
      Machine.resume (spec.toResumeTerm r₂) s₂ = some t₂ ∧ R t₁ t₂
-- :204
def Hyper2Safe ... : Rel Machine.State := gpaco (machine2Mono spec) Rel.bot Rel.bot
-- :301
theorem hyper2Safe_multiTurn_nonInterference {Obs PlanObs Reply : Type}
    (spec : MachineLowSpec Obs PlanObs Reply)
    (turns : List (Nat × Reply × Reply))
    (hreplies : ∀ turn ∈ turns, spec.lowEquivReply turn.2.1 turn.2.2)
    {s₁ s₂ : Machine.State} (h : Hyper2Safe spec s₁ s₂) :
    HyperLaw2NonInterference ⟨id⟩ (multiTurnTrace spec turns s₁ s₂)
```

with a concrete instance `distinct_secrets_same_public_run` :348 and a `#tooth` mutating the
observer to `highCellObserver` (:352–359) so that the proof must fail. Termination-sensitive (outcome
tags are observed, :242–250). Consumer: `Trailblaze/CathedralApex.lean:1764` uses the trace-level
checker. [I] Under Askarov–Sabelfeld's knowledge-based reading, `Hyper2Safe` says the low
observer's knowledge of the high input never grows across any number of interactive turns. No
knowledge set is defined, so this is an inference, not a statement in the code.

### 1.6 Justification and its revision: `Reasons.lean` (1886 lines), `Run/HyperLaw.lean` Part II

The header (:1–86) is careful and accurate. Well-founded semantics (Van Gelder–Ross–Schlipf) via
the alternating fixpoint of the Gelfond–Lifschitz operator `gamma`; a belief base

```lean
-- :1035
structure Base where
  observations : List Observation := []
  assumptions : List String := []
  withdrawn : List String := []
  explanations : List Rule := []
  defeaters : List Defeater := []
  actions : List Action := []
-- :1064
inductive Event where
  | observe (o : Observation) | assume (a : String) | withdraw (a : String)
  | explain (r : Rule) | defeat (d : Defeater) | propose (act : Action)
```

with `Base.step` :1078. Theorems: `defeat_only_by_evidence` :1109 (status is a function of
observations, held assumptions, explanations and defeaters only), `no_conclusion_from_cycles`
:1134, `evidence_local` :1332 (an event moves status only inside its atom's dependency cone),
`from_scratch_consistent` :1560 (incremental equals recompute), `survives_one_support` :1599, and
`action_needs_support` :1669. Consumed by `Vault/Replay` (`justified_needs_support`) and
`Vault/UnifiedDeos`. The file says explicitly (:80–81): "AGM revision (Alchourrón, Gärdenfors,
Makinson 1985) is not modelled; withdrawal is of an assumption, not contraction of a theory."

HyperLaw Part II's "modal □" (`ModalRule` :372: `head ← posBody ∧ ¬□negBody`;
`IsStableEquilibrium` :413) lowers to ordinary default negation (`ModalRule.toReasonsRule` :382,
`neg := r.negBody`). The modality is a name only: no worlds, no accessibility. These are stable
models in Gelfond–Lifschitz's sense, not epistemic specifications.

### 1.7 Forgetting: `Vault/Retention.lean` (230), `Vault/Replay.lean`, `Logic/SeparationFrame.lean`, `Vault/Lsafe.lean`

- `Retention`: the log may be compacted behind a checkpoint record (`state_eq_replay_compacted`
  :96). A `forget` turn declares a `Contract` and is refused while needed:

  ```lean
  -- Vault/Replay.lean:2188
  theorem forget_refused_when_needed (w : World) (c : Retention.Contract) :
      (∀ e, needs w c = some e → (∀ n ∈ c.retire, w.forms.any (·.name == n)) →
         stepTurn w (.forget c) = .error e) ∧
      (∀ w' o, stepTurn w (.forget c) = .ok (w', o) → needs w c = none ∧
         w'.retention = w.retention ++ [c])
  ```

  The header (:8–10) cites "the epistemic reading of `RESEARCH-GPT-transport.md` §6 (a prefix may
  be forgotten only when no still-admissible future needs it)".
- `SeparationFrame` §4 "Breadstuffs's Epistemic Authoritative Camera":

  ```lean
  -- :1196
  structure AuthCamera where
    auth? : Option AuthWorld
    fragAuthority : Nat
    fragNullifiers : NullifierSet
    value : ConservedValue
    coherent : ∀ w : AuthWorld, auth? = some w →
      fragAuthority ≤ w.authority ∧ fragNullifiers.subsetB w.nullifiers = true
  -- :1445
  theorem uncoordinated_forget_nullifier_not_fpu (k : Nat) (nfs : NullifierSet) (nf : Nat)
      (val val' : ConservedValue) :
      ¬ FPUDet (mkAuth k (nfs.insert nf) val) (mkAuth k (nfs.erase nf) val')
  ```

  The proof's witness is an `observerReceipt := mkFrag 0 (.singleton nf) .zero`. [I] Fragments are
  what a party knows (a receipt). A frame-preserving update must keep every frame's knowledge
  valid, so the authority cannot unilaterally forget a fact someone holds a receipt for. This is
  the monotonicity of others' knowledge expressed as a resource-algebra law (Iris-style
  auth/fragment). It is the theorem-level counterpart of Retention's operational refusal.
- `Lsafe` §2 (header :24–31): `evalOpenWorldKgQuery` answers `refuted` only under a
  `CompletenessToken`. `openWorld_without_token_never_refutes` :508. [I] This is negative
  knowledge as an explicit certificate. You may claim to know ¬P only if you can show you know
  the whole extension (closed-world assumption as a checked token). §3 `forget_commutes_with_fork_merge`.

### 1.8 Graded types, only as they bear on secrecy

`Core/Ty.lean:8` `inductive Quantity | erased | affine | linear | unrestricted`.
`Core/GradedCoreWeld.lean:435` `core_zero_grade_erasure_bisim` (graded evaluation and its
erasure agree on observations, :439) and `observes_iff_erased` :420. [I] Grade 0 is computational
irrelevance: erased data cannot influence runtime observations. That is the one place the grade
lattice touches information flow. No grade is a *security level*. There is no DCC/sealing
modality, no `declassify`, and `grep -i declassif` over `lean/Obend` returns nothing.

---

## 2. Map onto the frame

| Frame item | obend realization | Depth |
|---|---|---|
| `K_a φ` | (1) `EpistemicFrame.Knows` [R], unused; (2) `forallAlong p` over an observation map [R def / I reading], used by Frustum, TrackedFiber, Chronoport | (1) sketch; (2) theorems, constructive, on real paths |
| "proof makes φ transferable" | `all_know_verified` [R]: modelled as world-independence of `certValid`, not as a view refinement | degenerate theorem |
| ZK: K φ without K w | not in this area. Closest: `frustum_committed_field_hides_value` (ROM salt hiding of a sealed slot) [R] | theorem (ideal-oracle) |
| `C φ` | absent. `EveryoneKnows` defined, never used; no fixpoint; no Halpern–Moses | none |
| `D_G φ` | `DistKnows` [R] + `epistemic_quorum_pooled_knowledge` (BFT quorum intersection gives one honest node who knows φ₁ ∧ φ₂) [R] | theorem, no consumer |
| Restricted knowledge | Frustum projection + `ViewEquiv` + `frustum_noninterference`; Form `peval` + `pevalRedacted_zero_secret_leak`; `reshare_chain_attenuates`; `Hyper2Safe` [R] | engineering: checked, consumed by Doc/Vault, mirrored in Rust GUI |
| Knowledge at a time | `Chronoport.readAt q` (time-slice reads; `all_reads_iff`) [R]; Retention lateness contracts [R]; no time-locks/VDF/commit–reveal in this area | theorems |
| DEL: public announcement | **absent**. Its dual exists: world *insertion* (`FiberGrowth.insert`) with exact preservation criteria [R]; coarsening (`forget_view`) [R] | theorems about the dual |
| DEL: action models / product update | **absent** as a construct. `frustum_insertFresh_eq_iff` is a private-vs-observed event fact for one event type (allocation) [R; reading I] | single theorem |
| Declassification | absent | none |
| Belief revision | `Reasons` TMS over a belief base, events observe/assume/withdraw/explain/defeat [R]; not AGM (stated) | engineering: executable, incremental, consumed by Vault replay |
| Structural rules (ingredient 2/§2) | `Quantity` 0/1/affine/ω; `uncoordinated_forget_nullifier_not_fpu` = weakening of a spent fact forbidden because others hold it [R/I]; `admit_conserves_total` | theorems |
| Ingredient 5 (availability) | `Lsafe` completeness tokens: refutation needs a checked closed-world certificate [R] | theorem |
| Ingredient 6 (authority) | membranes = capability-filtered views (`capObserves`, `Reach`); knowledge and authority coincide here: you see what your read-caps reach [R] | engineering |

[I] Overall: obend's live epistemic logic is **single-agent, observation-based (interpreted
systems), S5 by construction, with a dynamics of world-set growth and view coarsening**, plus a
separate **non-modal belief-base dynamics** (Reasons). Multi-agent structure appears only as a
family of viewers each with its own projection (one `Frustum.project w viewer` per cell). No
theorem ever relates two viewers' knowledge, and there is no nested knowledge (`K_a K_b φ`).

---

## 3. Fits and starts

1. **Noninterference proved five times in five vocabularies.** `Vault/Projection.fog_of_war_noninterference`
   (vacuous), `FrustumMembrane.frustum_noninterference` (real), `Form.hidden_change_invisible_through_form`
   and `pevalRedacted_zero_secret_leak`, `CertifiedPartialView.peval_sound_and_confidential`, and
   `HyperLaw.Hyper2Safe`. Each defines its own "low-equivalence" (`agreeOn`, `ViewEquiv`,
   `hPubAgree`, `LowView`/`lowEquiv`, `MachineLowSpec.lowEquivReply`). None is stated as "the
   projection's kernel", and none is connected to `Category/Projection`'s `forallAlong`, though
   all are instances of it. The recurring idea is "an observation map; truth is what is invariant
   on its fibers". It was never named once and reused.
2. **Two modal vocabularies that never meet.** `Consensus/Epistemic` (Kripke frames, `Indist`) and
   `Category/Projection` (quantifiers along maps). The first has the names (knows, distributed,
   honest) and no consumers. The second has the consumers and no epistemic names. A one-line
   bridge (`EpistemicFrame.ofProjection p` with `Indist := fun w w' => p w = p w'`, and
   `Knows ↔ forallAlong p · (p w)`) does not exist.
3. **"Modal □" and "epistemic" used as labels.** `HyperLaw` Design D's `¬□n` is default negation.
   `EpistemicVouchMarket` is a stake/cut-flow market with no knowledge operator.
   `epistemic_sybil_bounded_by_seed_cut` (`Epistemic.lean:1014`) is transitivity of `≤`, as
   `review/EXPERT-distributed-security-20261103.md:331–336` already notes. `SeparationFrame`'s
   "Epistemic Authoritative Camera" is the one place where the label earns its keep (the
   observer-receipt refutation).
4. **Forgetting appears three times.** Retention (operational: refuse forget while needed), the
   AuthCamera (algebraic: forgetting a receipted nullifier is not frame-preserving), and Lsafe §3
   (forget commutes with fork merge). Plus `ObservationDescent.forget_view` (epistemic: coarsening
   loses knowledge). They share one theorem shape: *you may forget exactly what no other party's
   valid knowledge depends on*. It is never stated generally.
5. **Insertion versus announcement.** The `abaf5873` cluster is a careful, complete theory of what
   happens to ∃/∀ answers when worlds are *added* (fresh allocation, copy, chronoport) or *merged*
   (`collapse_preserves`). It never treats the dual, worlds being *removed* by an observation,
   which is public announcement. The dual is mechanically easy: restriction along a subtype is
   `FiberwiseSurjective`-trivial in the other direction.
6. **Abandoned or stale.** No epistemic module was deleted (`git log --diff-filter=D` shows none).
   `tests/m4/Milestone4Axioms.lean:50` references a renamed theorem
   (`EpistemicFrame.verified_world_independent`). The SOTA review
   (`review/SOTA-metatheory-20261104.md:117–119`) lists "the epistemic atoms" among a verdict layer
   "nothing imports". Those atoms are not in obend `lean/Obend` today (grep finds no module). They
   appear to live in breadstuffs (outside this lane).
7. **Contradiction with the frame.** The frame says "a proof makes a fact transferable (the
   verifier comes to know φ)". obend's only formal attempt (`all_know_verified`) makes φ
   world-independent, so *everyone always knew it*, before and after any proof. A verifier's
   learning from a proof needs worlds where the certificate was not yet seen (or φ false) and an
   update that removes them. obend has the update machinery in the wrong direction (insertion) and
   the frame in the wrong module.

---

## 4. Gaps

Predicted by the frame, absent in obend:

- **Public announcement / restriction update** `M|φ` and its reduction axioms; "a ZK proof is an
  announcement of φ only". Nothing restricts a world set by an observed event.
- **Action models / product update** (Baltag–Moss–Solecki): no event set, no event
  indistinguishability, no preconditions, no `W × E`. `frustum_insertFresh_eq_iff` is one
  hand-proved instance (allocation as a private event) of what a product-update theorem would
  give generally.
- **Common knowledge**: no `C_G`, no fixpoint, nothing connecting the Simplex finality ladder to
  iterated `E_G`. Nothing like Halpern–Moses' impossibility, and no ε- or timestamped common
  knowledge for "finality is approximate".
- **Multi-agent nesting**: no `K_a K_b φ` anywhere. Membranes are per-viewer, but no theorem says
  what viewer A knows about what viewer B sees. That would be needed for "B knows A cannot see
  my sealed slot".
- **Declassification / gradual release**: no controlled release of a secret, no "release policy"
  bounding knowledge growth. The noninterference results only cover "nothing ever flows".
- **Knowledge-based security definitions**: no attacker-knowledge set (the preimage of
  observations), which would unify the five noninterference theorems and let "knowledge grows only
  by what was released" be stated.
- **Belief revision proper**: Reasons is base revision without AGM postulates and without
  plausibility orders (no DEL-style "soft announcement" / lexicographic upgrade). Not a defect,
  but the "justification under retraction = belief revision?" question has the answer "TMS, yes;
  AGM/DEL-belief, no".
- **Time-indexed knowledge**: no `K_a^t`, no "knows by time t". Chronoport reads are time-sliced,
  but the observer has no clock.

What obend has that the frame lacks (proposed additions to the frame):

- **The insertion dual of announcement.** In an open, allocating world, the dominant epistemic
  event is not "some worlds are ruled out" but "new possibilities are created that some viewers
  cannot see". `FiberGrowth.forall_unchanged_at_iff` gives the exact obligation for a cached
  piece of knowledge to survive (the fresh world must satisfy it). `frustum_insertFresh_eq_iff_cached`
  makes that obligation *decidable from the viewer's own cache*. That is the invalidation half of
  a knowledge cache, and it is what an incremental world computer needs. The frame's DEL item
  should include *world creation* next to announcement.
- **Beck–Chevalley = bounded-morphism back condition, as an exact iff.** This gives a
  compositional test for when an update/refinement map preserves every knowledge answer. The frame
  could use it as *the* criterion for "an upgrade (ingredient 10) or a representation change
  (ingredient 3) does not change what anyone knows".
- **Uniform strategies / realizability of knowledge-based action** (`TrackedFiber.Serves`): acting
  correctly on knowledge means one program per fiber. The frame has no "knowledge-based programs"
  (Fagin–Halpern–Moses–Vardi) entry; obend has the realizability version.
- **Negative knowledge needs completeness certificates** (`Lsafe` tokens): the frame's
  availability ingredient should say that *knowing absence* is a distinct, certificate-bearing
  modality.
- **Forgetting is constrained by others' knowledge** (AuthCamera + Retention): the frame's
  structural-rule ladder puts weakening's cost at Landauer heat. obend shows a second, social cost:
  weakening a fact someone holds a receipt for breaks their knowledge, so it is not
  frame-preserving.
- **Knowledge equals capability reach.** In FrustumMembrane, what a viewer can know is exactly the
  `Reach` closure of its read-caps (`canObserve_iff`). The frame keeps Knowledge (4) and Authority
  (6) separate; obend fuses them, and the fusion is a theorem.

---

## 5. The three most important things

1. **obend's real epistemic logic is the observation-fiber calculus, not `Consensus/Epistemic`.**
   `forallAlong p S (p w)` (`Category/Projection.lean:24`) *is* S5 knowledge for an observer `p`,
   with `∃ ⊣ p* ⊣ ∀`. Beck–Chevalley holds exactly when the update is fiberwise surjective
   (`exists_baseChange_iff` :69, `forall_baseChange_iff` :86), i.e. the bounded-morphism back
   condition. "Knows whether" is `descends_iff_modal_agreement` (`ObservationDescent.lean:31`).
   The S5 `EpistemicFrame` (`Epistemic.lean:583`) has no consumer, and its headline
   `all_know_verified` is about a world-constant proposition. A synthesis should build DEL on the
   projection calculus and treat the frame file as a naming layer to fold into it.
2. **obend has the dynamics of world *insertion*, exactly and constructively, and that is the
   missing dual of public announcement.** `FiberGrowth.forall_unchanged_at_iff` (:107) and
   `exists_unchanged_at_iff` (:97) give necessary and sufficient obligations on the fresh world.
   `no_joint_agreement_on_empty` (:127) is an impossibility. `frustum_insertFresh_eq_iff` /
   `_cached` (`FrustumMembrane.lean:588,620`) decide from the viewer's cache whether a birth is a
   private or observed event, and `Chronoport.all_reads_iff` (:213) applies the calculus to a real
   Rust operation. Adding restriction (announcement) and a product-update construct whose
   `insert` and `ViewEquiv` are special cases would turn five separate noninterference theorems
   (one of them vacuous: `Vault/Projection.lean:132`) into one DEL with world creation.
3. **Belief dynamics and forgetting exist but are non-modal, and the most epistemic theorem in the
   repo is about forgetting.** `Reasons` is an executable, incremental well-founded-semantics TMS
   over observe/assume/withdraw/explain/defeat events (`Reasons.lean:1064`,
   `defeat_only_by_evidence` :1109, `evidence_local` :1332), explicitly not AGM. The HyperLaw "□"
   is default negation. `uncoordinated_forget_nullifier_not_fpu` (`Logic/SeparationFrame.lean:1445`)
   shows that an authority cannot forget a fact an observer holds a receipt for: forgetting is
   bounded by *other agents' knowledge*. Together with Retention's `forget_refused_when_needed`
   (`Vault/Replay.lean:2188`) and Lsafe's completeness tokens for negative knowledge, this is a
   social-epistemic constraint on the structural rules (weakening) that the frame's
   physics-only ladder lacks. No declassification, common knowledge or nested knowledge exists
   anywhere in obend.
