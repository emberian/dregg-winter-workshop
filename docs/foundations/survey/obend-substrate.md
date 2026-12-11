# Survey lane `obend-substrate`: obend as a world-computer substrate

Repo: `/Users/ember/dev/obend` (HEAD `d71edbbb`, 1166 commits, 765 Lean files under `lean/Obend`).
Scope: everything except the epistemic/observation/membrane layer (`Consensus/Epistemic`,
`Category/FiberGrowth`, `ObservationDescent`, `Vault/Form*`, `Run/HyperLaw`, `Reasons`), which the
other lane has. Every Lean statement below was copied from the file. I did not build or check any of
it; "theorem" here means "a declaration the file states and proves, unchecked by me". Paths are
relative to `/Users/ember/dev/obend/lean/Obend/` unless they start with `/`.

Reading order: THESIS, METATHEORY, DESIGN, AMBITION, GROUNDING, DEOS-CONTRACTS-CONSENSUS and PHYSICAL
in full; then the Lean files named below in full (Slot, Intention, Slot/World, Category/GradedLogic,
Category/OpenSystem, Core/Ty quantity section, Core/Check capture section) or by header, theorem list
and key bodies (Refines, Genealogy, Vault/Replay, Ledger/Register, Crypto/DualSpine, Doc/Merge,
Consensus/Finality, Spec/LawDial, Core/GradedCoreWeld*, Metatheory/SponsorAndMigration, Teeth/Core/
LinearTeeth, Tactic/Tooth); then git history for deleted modules.

---

## 1. Inventory

### 1.1 Slot and Intention: late binding against a world, staleness as a named read

`Slot.lean:37` (created 2026-10-29, the oldest module in this area):

```lean
structure Slot (Fact Cand : Type) where
  supports : Cand → List Fact
  judge : Cand → Bool

inductive Reading (Fact Cand : Type)
  | empty
  | rejected (c : Cand)
  | usable (c : Cand) (evidence : List (Fact × Bool))
  | blocked (c : Cand) (dead : List Fact)
```

Key theorems (`Slot.lean:130-164`):

```lean
theorem read_usable_supports (S : Slot Fact Cand) (holds : Fact → Bool) (c : Cand) :
    (∃ ev, S.read holds (some c) = .usable c ev) ↔ S.judge c = true ∧ ∀ f ∈ S.supports c, holds f = true

theorem read_blocked_exact (S : Slot Fact Cand) (holds : Fact → Bool) (c : Cand) :
    ∀ c' d, S.read holds (some c) = .blocked c' d →
      d ≠ [] ∧ ∀ f, f ∈ d ↔ f ∈ S.supports c ∧ holds f = false

theorem permanent_blocked_forever {V : Type} (S : Slot Fact Cand) (holdsAt : V → Fact → Bool)
    (later : V → V → Prop) (v : V) (c : Cand) :
    ∀ f, f ∈ S.supports c → holdsAt v f = false → Permanent holdsAt later f →
      ∀ v', later v v' → S.judge c = true →
        ∃ d, S.read (holdsAt v') (some c) = .blocked c d ∧ f ∈ d
```

A slot also resolves a hole in an interaction tree *when the run reaches it*
(`Slot.interp`, `Slot.resolve`, `Slot.lean:210,255`): late binding is literally "fill the hole at run
time from the current view, or withdraw with the dead supports as the reason"
(`runsR_withdrawn`, `resolve_ok`, `resolve_error`).

`Intention.lean:41` lifts this to named references resolved against an evolving world (a package
`NAME@^MAJOR`, a cite, a lease):

```lean
structure Intention (W Ref Pin Fact Err : Type) where
  ref : Pin → Ref
  supports : Pin → List Fact
  holds : W → Fact → Bool
  resolve : W → Ref → Except Err Pin
  resolve_ref : ∀ w r p, resolve w r = .ok p → ref p = r
  resolve_holds : ∀ w r p, resolve w r = .ok p → ∀ f ∈ supports p, holds w f = true

theorem stale_iff_blocked {r : Ref} {p : Pin} (hr : I.ref p = r) (w : W) :
    I.current w p = false ↔
      (I.slot r).read (I.holds w) (some p) = .blocked p ((I.supports p).filter fun f => !I.holds w f)

theorem renew_repairs {w : W} {p p' : Pin} (h : I.renew w p = .ok p') :
    (I.slot (I.ref p)).read (I.holds w) (some p') =
      .usable p' ((I.slot (I.ref p)).evidence (I.holds w) p')
```

The module docstring states the design principle (citing LTUO §9.3.7): "a name is an INTENTION, a
meeting point whose meaning its owner keeps choosing; a hash is an EXTENSION, fixed forever."
`Intention.product` and `dedupSupports_append_lt_of_shared` (shared supports are checked once) add a
small compositional algebra.

`Slot/World.lean:50` gives the world an abstract **version law**: cells have version states `Ver`
under a strict order `Past`, an audited step keeps or strictly advances each, and a pin is a function
`pinOf : Cell → Ver → Option Pin` of the version (a digest in a hash-backed instance). Then:

```lean
theorem stale_behind_forever {w₀ w w' : V} (c : World.Cell V) (h₁ : Later w₀ w)
    (h₂ : Later w w') (hstale : pin w c ≠ pin w₀ c) :
    pin w' c ≠ pin w₀ c ∨ Collides c (ver w₀ c) (ver w' c)
```

with the tooth `World.Returning`: a world whose pin goes `0,1,0` makes the collision disjunct
necessary (`collision_needed`) and admits no exact version order (`no_exact_order`). Staleness is
therefore permanent only up to a hash collision on the two named version states, never "some
collision somewhere".

Satellites: `Slot/Integrity.lean` (contextual integrity of a filler; incumbent-first transition;
`churn` and `sticky` refuted on a toy world), `Slot/Selection.lean` (`SelectionSound`;
`sound_retired`: no sound policy ever selects a candidate citing a retired cell),
`Slot/SupportSheaf.lean` (a `SupportSheaf`/`RepairableSheaf` typeclass with an O(1) identity
fast-path when a delta's footprint is disjoint from the supports), `Slot/Budget.lean`,
`Slot/Core4.lean` (the typing judge as a slot judge, bounded by checker work). THESIS §2 lists five
instantiations: Leaf specialization (`moved_pin_blocks`), protocol envelopes, document cites and
cells (`stale_pin_invalidates`), capability transport, and the docs census (`#docs_census` fails on a
drifted symbol).

### 1.2 The graded/linear core type system

`Core/Ty.lean:8`:

```lean
inductive Quantity where
  | erased | affine | linear | unrestricted
inductive Reuse where
  | once | reusable
inductive Ty where
  ...
  | arrow (reuse : Reuse) (parameter : Quantity) (domain codomain : Ty)
  | custody (identity : Nat)
  | computation (plan response result : Ty)
```

(DESIGN.md §1.2 prints `custody (content : Ty)`; the code has `custody (identity : Nat)`. Doc drift.)

The quantity rules (`Core/Ty.lean`, second half):

```lean
@[expose] def Quantity.fits : Quantity → Nat → Bool
  | .erased, count => count == 0
  | .affine, count => count <= 1
  | .linear, count => count == 1
  | .unrestricted, _ => true

@[expose] def Quantity.agrees : Quantity → Nat → Nat → Bool
  | .linear, first, second => first == second
  | _, _, _ => true

abbrev linearFree (context : Context) (uses : Uses) : Bool :=
  (context.zip uses).all (fun pair => pair.2 == 0 || pair.1.quantity != .linear)

@[simp] abbrev mustBeLinear (binding : Binding) : Bool :=
  !binding.type.bearsCustody || binding.quantity == .linear
```

Shareability (`Ty.shareable`) refuses `custody`, `variable`, `computation` under every wrapper, and a
canonical row forgets a shadowed member only when it is shareable (`Ty.shareableUnder_canonical`).
Theorems (`Core/Check.lean:776-851`, `Core/Proofs/SubjectReduction.lean:1049`):

```lean
theorem computation_not_shareable (plan response result : Ty) (variables : List Nat) :
    (Ty.computation plan response result).shareableUnder variables = false := rfl

theorem reusable_lambda_capture_rule ... (reusable : annotation.reuse = .reusable) :
    reusableCaptures assumptions.shareableVariables context uses.tail = true ∧
      (annotation.parameter.fits (uses.headD 0) = true →
        PartialTyping assumptions context (.lam body)
          (.arrow .reusable annotation.parameter annotation.domain annotation.codomain) uses.tail)

public theorem custody_conserved {a : Assumptions} {k : Nat} {t t' : Term} {T : Ty} {u : Uses}
    (typed : PartialTyping a (custodyContext k) t T u) (safe : safeUses (custodyContext k) u = true)
    (steps : Steps t t') {j : Nat} (hj : j < k) :
    (occurrences k t').getD j 0 = u.getD j 0
```

`custody_conserved` is the important one: along any reduction, each of `k` custody handles keeps its
occurrence count; no step drops or copies a handle. `computation_not_shareable` is `rfl` (a
definitional fact, its content is in the definition of `shareable`).

A second, parallel graded layer (`Core/GradedCoreWeldDefs.lean`, added 2026-11-21) defines a QTT
`ResourceRig` (McBride 2016, Atkey 2018) and a 4-element rig `CoreQuantityGrade = zero | one | affine
| omega` with a bridge to `Quantity` (`toQuantity_ofQuantity`, `fits_iff_le`). `Core/GradedCoreWeld.lean`
proves zero-grade erasure is a bisimulation (`qtt_zero_grade_erasure_sound`/`_complete`,
`core_zero_grade_erasure_bisim`) and states

```lean
theorem qtt_zero_grade_noninterference {Γ : List Ty} {reuse : Reuse} {q : Quantity}
    {A : Ty} {f a a' fₑ aₑ : Term} {U V : Usage R} {v : Bool}
    (hZero : CoreGradeBridge.gradeOf (R := R) q = 𝟘)
    (hf : CoreGradedHasTy R Γ f (.arrow reuse q A .boolean) U fₑ)
    (ha : CoreGradedHasTy R Γ a A V aₑ)
    (s : Steps (.app f a) (.boolean v)) :
    Steps (.app fₑ (.record [])) (.boolean v)
```

Note that `a'` is bound and unused (`let _ := a'`): this is a one-run "the result is the erased
program's" statement, from which two-run noninterference follows, not itself a two-run statement.

Mutation gates for this layer (`Teeth/Core/LinearTeeth.lean`), e.g.

```lean
theorem linear_fits_iff (uses : Nat) : Quantity.linear.fits uses = true ↔ uses = 1
#tooth linear_fits_iff by mutation Quantity.fits := safeQuantity
#tooth Obend.Core.Ty.validContext_custody_linear by mutation Obend.Core.Ty.mustBeLinear := fun _ => true
#tooth linear_join_agrees by mutation branchesAgree := fun _ _ _ => true
```

i.e. replacing "exactly once" with "at most once" (re-admitting weakening) must break the stored proof.

### 1.3 `Category/GradedLogic`: the five-axis grade, including exergy

`Category/GradedLogic.lean:37` (added 2026-11-12):

```lean
structure CompositeGrade where
  uses : Nat := 0
  errorNum : Nat := 0
  noise : Nat := 0
  cycles : Nat := 0
  exergy : Int := 0
```

with componentwise `+`, componentwise `≤`, and an instance of `GradeMonoid` (`Category/Refines.lean:35`,
an ordered commutative monoid that deliberately does *not* assume `0 ≤ a` "so signed quantities (such
as `Int` exergy) are admitted"). `GradedM G σ α := σ → α × σ × G`, and

```lean
@[expose] def GradedTriple {G : Type u} [GradeMonoid G] {σ : Type v} {α : Type w}
    (P : σ → Prop) (cmd : GradedM G σ α) (g : G) (Q : α → σ → Prop) : Prop :=
  ∀ s : σ, P s →
    let (a, s', cost) := cmd.run s
    Q a s' ∧ cost ≤ g
```

with `pure_triple`, `bind_triple` (grades add), `conseq_triple`, `frame_triple` (along a `StateLens
Ω σ Frame` with `view_build`/`build_view`) and `loop_triple` (`N • g`). That is the whole file.

**Exergy is an uninterpreted signed integer axis.** Nothing in the file, or anywhere in obend, ties it
to erasure, to the `affine`/`erased` quantities, to the `uses` axis, or to Landauer. `grep -ri
landauer` over the whole repo returns nothing. The axis is used by: `Metatheory/SponsorAndMigration`
(an `ImplementationRegime` meters execution in `CompositeGrade`; a `SponsorTower` of nested budgets,
`sponsorTower_global_confinement_and_budget`), `Geometry/DiracDoubleCat.lean:1445` (a literal
`exergy := -1` on a multiscale square), `Core/Cubical2LTT.lean:1092` (exergy 0), and test fixtures. The
one place exergy *means* something is a guard against its sign:

```lean
theorem sponsorTower_global_confinement_and_budget (tower : SponsorTower) (hWf : tower.wf = true) :
    0 ≤ tower.totalSpent.exergy ∧ 0 ≤ tower.quotaOf.exergy ∧
    tower.totalSpent ≤ tower.quotaOf ∧
    ∀ cs ∈ tower.allCapSets, subsetCaps cs tower.capsOf = true
```

whose docstring says the nonnegativity premises are there "preventing negative-exergy sibling
inflation", and `ImplementationRegime.spent_le_budget` requires `0 ≤ budget.exergy`.

### 1.4 `Category/OpenSystem`: dissipative and port-Hamiltonian composition

`Category/OpenSystem.lean:30`:

```lean
structure OpenDissipativeSys (State PortIn PortOut : Type) where
  energy : State → Int
  energy_nonneg : ∀ s : State, 0 ≤ energy s
  supply : PortIn → PortOut → Int
  step : State → PortIn → State × PortOut
  dissipative : ∀ (s : State) (u : PortIn),
    energy (step s u).1 - energy s ≤ supply u (step s u).2

theorem energy_bounded_along_trajectory ... :
    0 ≤ sys.energy (sys.runTrajectory s₀ us) ∧
      sys.energy (sys.runTrajectory s₀ us) ≤ sys.energy s₀ + sys.trajectorySupply s₀ us

theorem skew_gyrator_power_cancels (k e₁ e₂ y₁ y₂ : Int) :
    (e₁ - k * y₂) * y₁ + (e₂ + k * y₁) * y₂ = e₁ * y₁ + e₂ * y₂
```

plus `parallelCompose`, `feedbackInterconnect` along a `PassiveJunction` (`power_conserving` field),
and `StatePortHamiltonianSys.toOpenSys`. Integer-valued, discrete-time, 205 lines. The richer
continuum version lives in `Geometry/DiracDoubleCat.lean` (Dirac structures, `dirac_power_conservation`,
`horizComp_preserves_power_balance`, `doubleCat_interchange_law`; PHYSICAL.md §6). `OpenDissipativeSys.energy`
is **not** the `CompositeGrade.exergy` axis: the two never meet.

### 1.5 `Category/Refines`: graded simulation and Galois refinement

`Category/Refines.lean:385`:

```lean
structure Simulates (C : StepSystem S₁ Act V) (A : StepSystem S₂ Act V)
    (R : S₁ → S₂ → Prop) (δ : ε) : Prop where
  obs_bound : ∀ {s₁ : S₁} {s₂ : S₂}, R s₁ s₂ → ObsMetric.dist (C.observe s₁) (A.observe s₂) ≤ δ
  step_sim : ∀ {s₁ s₁' : S₁} {s₂ : S₂} {a : Act},
    R s₁ s₂ → C.step s₁ a s₁' → ∃ s₂' : S₂, A.step s₂ a s₂' ∧ R s₁' s₂'

structure GaloisRefinement (S₁ : Type u₁) (S₂ : Type u₂) where
  alpha : (S₁ → Prop) → (S₂ → Prop)
  gamma : (S₂ → Prop) → (S₁ → Prop)
  adj : ∀ (P : S₁ → Prop) (Q : S₂ → Prop), PredLe (alpha P) Q ↔ PredLe P (gamma Q)
```

`ObsMetric` is a `GradeMonoid`-valued Lawvere hemimetric. Composition: `Simulates.trans` (defects add),
`prod`, `indepProd`, `trace_safety`, bounded `StutterSimulates` (`K₁ * K₂` horizon), `GaloisRefinement.ofRel`
(∃-image ⊣ ∀-preimage of a relation), `sim_preserves_galois`. Used by `Crypto/GameSoundness`,
`Hardware/DprStutter`, `Category/Projection` (quantification along a projection; other lane's
neighbourhood) and many tests.

### 1.6 `Judge/Genealogy`: judge succession and the Löb cost

`Judge/Genealogy.lean` (added 2026-11-05, from svenvs's `genealogy_sound`). A `Habitat` has states,
actions, floors as syntax with fixed meaning, `proved : String → Floor → Bool` with `proved_sound`, an
operator `revert` every floor survives, and `bedrock` (corrigibility) floors. A judge is a value:

```lean
structure Gate (H : Habitat) where
  name : String
  formats : List String
  floors : List H.Floor
  methods : List (String × H.Floor × Method)
  basis : List TrustBase          -- TrustBase = kernel | compiled | external _

def Exec.Holds (X : Exec) (t : TrustBase) : Prop := ∀ b, X.runs t b = true → b = true
abbrev LobCost (X : Exec) (labels : List TrustBase) : Prop := ∀ t ∈ labels, X.Holds t

theorem succession_sound (X : Exec) (G₀ : Gate H) (steps : List (Succession H))
    (genesis : wellFormed G₀ = .ok ()) (trusted : ∀ t ∈ G₀.basis, X.Holds t)
    (chain : Admitted G₀ steps) (lob : LobCost X (labels steps)) :
    ∀ G ∈ judges G₀ steps, ∀ φ ∈ G₀.floors, φ ∈ G.floors ∧
      ∀ s a, admits X G s a = true → H.holds φ s → H.holds φ (H.step a s)

theorem lob_cost_necessary (X : Exec) (hk : X.Holds .kernel) (lies : X.runs .compiled false = true) :
    ∃ (G₀ G₁ : Gate record) (s : Rec) (a : RecAct),
      wellFormed G₀ = .ok () ∧ (∀ t ∈ G₀.basis, X.Holds t) ∧ succeed G₀ s G₁ [.compiled] = .ok () ∧
      admits X G₁ s a = true ∧ ∃ φ ∈ G₀.floors, record.holds φ s ∧ ¬ record.holds φ (record.step a s)
```

and `lob_labelled` (each step's labels are exactly the trust bases the successor adds),
`stronger_iff_labelled`, `run_floors`, `run_noninterference`/`cage_not_inhabitant` (admission
depends on the move, not on who proposes it), `revert_admitted`. Registered as `judge-succession@1`
and reachable from the CLI (`Main.lean:1383` → `Judge.GenealogyCli`). One `#tooth`
(`succeed_currentFloorFails`).

### 1.7 Vault replay, the ledger, and the linearity of value

`Vault/Replay.lean` (4040 lines) is the deployed `obend open` world. Selected statements:

```lean
theorem state_eq_replay_log {S : Session} (h : Reachable S) : S.world = replay deployed genesis S.log

theorem judge_refuses_duplicate (w : World) (name digest : String) (hops : List Grant) (a : Assignment)
    {i : String} {l : Landing} (h : Transport.duplicateOf w.landed i = some l) :
    stepTurn w (.judged name digest hops a (some i)) = .error (dupText w name l)

structure Conserves (w w' : World) : Prop where
  journal : w'.journal = w.journal
  grants : w'.grants = w.grants
  outstanding : w'.outstanding = w.outstanding
  landed : w'.landed = w.landed
  minted : w'.minted = w.minted
```

Every registered turn extension (`LawfulTurnExt`) carries `conserves` and `frame` as proof fields;
`dropping_obligations_not_conserving` and `#tooth stepExt_conserves by mutation stepExt := ...
outstanding := []` show a step that drops an obligation is rejected. Obligations persist across turns
and crashes (`outstanding_kept`, `landed_kept`, `obligations_survive_crash`); a forget is refused while
an obligation needs the prefix (`forget_refused_when_needed`). Value moves only through `rows` under
ledger laws.

`Ledger/Register.lean`: postings are rows of an audited fold; `closed_forever`, `register_append_only`
("correction is not an edit"), `conserved` (total debits = total credits given a balanced law),
`net_conserved`, `reversal_cancels`, `reach_once`/`twice_refused` (a reachable register has at most
one live posting per document; posting a document twice is refused `postedTwice`). One `#tooth`
(`step_once`, mutating `Reg.liveOf`).

### 1.8 `Consensus/Finality` and `Spec/LawDial`: the coordination rung, explicit

This is where the structural-rule ladder is most explicit in obend, though never under that name.
`Consensus/Finality.lean:262-458` (the "D5 two-mode coordination" section):

```lean
structure JoinSemilattice (S : Type) where
  join : S → S → S
  comm : ∀ a b, join a b = join b a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  idem : ∀ a, join a a = a

def IConfluent {S : Type} (L : JoinSemilattice S) (I : S → Prop) : Prop :=
  ∀ a b, I a → I b → I (L.join a b)

structure PushoutWitness {S : Type} (L : JoinSemilattice S) (I : S → Prop) (apply : S → S) where
  delta : S
  apply_eq : ∀ s, apply s = L.join s delta
  delta_inv : I delta
  iconf : IConfluent L I

theorem admitAtTier_sound {t : FinalityTier} {op : TurnOp L I} (h : admitAtTier t op = true)
    (ht : t < .quorum_final) : ∃ w, op.pushout = some w

theorem applyWitnessed_perm {ops ops' : List ((f : S → S) × PushoutWitness L I f)}
    (h : ops.Perm ops') (s : S) : applyWitnessed ops s = applyWitnessed ops' s

theorem balanceDebit_no_pushout {L : JoinSemilattice Nat} {I : Nat → Prop} {k : Nat} (hk : 0 < k)
    (w : PushoutWitness L I (balanceDebit k)) : False

theorem nonconfluent_debit_refused_below_byzantine {L : JoinSemilattice Nat} {I : Nat → Prop} {k : Nat}
    (hk : 0 < k) (op : TurnOp L I) (hop : op.apply = balanceDebit k) :
    admitAtTier .speculative op = false ∧ admitAtTier .attested op = false
```

The proof of `balanceDebit_no_pushout` is `PushoutWitness.idempotent` (`f (f s) = f s`) applied at
`2k`: a debit is not idempotent, so no semilattice witnesses it, so it needs BFT. The finality tiers
are `speculative < attested < quorum_final < collapsed` with `reachable_no_downgrade`;
`docMerge_tombstones_join` ties `Doc.Merge`'s pushout to `pointwiseOr`. Citation in the file:
Bailis et al., VLDB 2014 (I-confluence). `PushoutWitness`/`admitAtTier` are used nowhere outside this
file (research).

`Spec/LawDial.lean:136` is the same idea as a static classifier on surface `.obend` laws (ported from
minidregg's `Pred.CoordinationDial`):

```lean
inductive DialVerdict where
  | free        -- join-semilattice confluent under `joinData` (`max`)
  | stepShaped  -- history/sentinel-shaped (`writeOnce`)
  | ordering    -- requires ordering or coordination across concurrent writers

theorem dial_free_confluent :
    ∀ {e : LawExpr}, dial e = .free →
      ∀ {facts : Facts} {old : Option Data} {n₁ n₂ : Data},
        e.denote facts old n₁ = true →
        e.denote facts old n₂ = true →
        e.denote facts old (joinData n₁ n₂) = true
```

with `demoOr_not_confluent` / `demoEqSlots_not_confluent` as refutations. The dial runs in
`FFI/Bridge.lean:521` and is reported per law as `"confluenceRegime"` in the elaboration JSON; it
does not choose the commit tier. The two encodings (`dial` and `PushoutWitness`) are not connected.

Simplex BFT (`Consensus/SimplexProtocol.lean`, `SimplexTrace.lean`, `SimplexLiveness.lean`):
`honest_quorum_intersection`, `finalized_consistent` (`c₁ <+: c₂ ∨ c₂ <+: c₁`), and

```lean
theorem accountable (committee : List NodeId) (f : Nat) (sent : Sent) (v : Nat) (a b : Target)
    (hsize : committee.length ≤ 3 * f + 1) (hne : a ≠ b)
    (ha : 2 * f + 1 ≤ (committee.filter fun n => voted sent n v a).length)
    (hb : 2 * f + 1 ≤ (committee.filter fun n => voted sent n v b).length) :
    let r := extractReceipt committee sent v a b
    r.checks sent = true ∧ f + 1 ≤ r.signers.length ∧
      ∀ n ∈ r.signers, n ∈ committee ∧ ¬ VoteOnce sent n v
```

`SimplexLiveness` adds one-time slot keys (a key per `(view, kind)`, a forgery reduces to a hash
collision, `forgedSignature_reduces_to_hashCollision`) and a timed adversarial network.
`simplex-trace@1` is a registered format exercised from Rust (`crates/obend-ffi/tests/simplex_trace_kernel.rs`).

### 1.9 `Doc` patch graphs: commutative merge

`Doc/Merge.lean` (2026-10-30), after Mimram–Di Giusto, *A Categorical Theory of Patches* (2013):
pages with stable atom identities form a thin category (`Le`: atoms, tombstones and edges only grow);
`merge_isPushout`, `pushout_unique`, `merge_comm`, `merge_self`, `empty_le`; `no_cocone` for
incompatible pages, `compatible_of_addressed` (content addressing gives compatibility);
`Teeth.files_no_pushout` (plain line files lack the pushout) vs `merge_antichain` (the page pushout
carries the conflict as an antichain object). Keyed cells: `mergeKeyedCells3_commutative`,
`mergeKeyedCells3_idempotent`, `mergeKeyedCells3_disjoint_edits_no_conflicts`. Deletion is a
tombstone: nothing is ever removed from a page.

### 1.10 `Crypto/DualSpine`: hash + Module-SIS dual PCS

`Crypto/DualSpine.lean` (2026-11-12):

```lean
theorem dualPCS_sound_of_either {R : Type} [CommRingOps R] (P₁ P₂ : MultilinearPCS R)
    (hEither : BindingSound P₁ ∨ BindingSound P₂) : BindingSound (DualPCS P₁ P₂)

theorem canopyAjtaiDualPCS_sound_of_hash_or_sis (H : Hash32) (pp : AjtaiParams)
    {R : Nat → Prop} [CanopyNonPigeonholeOrLazyRORefuter H R]
    (hOr : (∀ v : Nat, pp.cols = 4 * (2 ^ v) → R v) ∨ ModuleSISHard pp 131070) :
    BindingSound (canopyAjtaiDualPCS H pp)
```

The verifier is the conjunction of both tracks (`dualVerdictJoin`), so binding needs either
assumption: a hedge across two hardness assumptions. Also `cleartextAjtaiOpen_breaks_dual_zk` (an
unmasked lattice opening forces ZK error ≥ 1/2) and `compressingMSISParams_unbroken_false` (an unkeyed
"unbroken" assumption is false for compressing parameters, so the CRS game is the meaningful one).

Depth caveat, read from the code: the parameters inhabiting the SIS branch, `inhabitedAjtaiParams`,
use `blockBasisMatrix`, whose rows are `[1, b, b², b³]` blocks with `b = 262141`, and
`inhabitedAjtaiParams_sisHard` holds because that matrix has trivial short kernel (`cols ≤ 4 * rows`,
non-compressing). The vault's sharded snapshot (`Vault/WorldTree.lean:373`, `defaultChunkAjtaiParams :=
inhabitedAjtaiParams 4`) commits chunks with these parameters. On the deployed path the lattice track is
therefore an injective positional encoding: it binds unconditionally and neither compresses nor hides.
It is a non-vacuity witness, not a lattice commitment.

### 1.11 `#tooth` mutation gates

`Tactic/Tooth.lean`: `#tooth T by mutation f := value` re-kernel-checks the *stored* proof of `T`
with `f` replaced, in a scratch environment, and succeeds only if the kernel rejects it. It refuses
closed statements as proving nothing about the definition. 1929 `#tooth` commands across 220 files.
In this area: LinearTeeth (above), `stepExt_conserves`, `step_once`, `succeed_currentFloorFails`,
`nonconfluent_debit_refused_below_byzantine` (mutating `TurnOp.floor`), `admitAtGate_unwitnessed_sound`.
None on `GradedLogic`, `OpenSystem`, `Refines`, `DualSpine`, `Doc/Merge`, `Slot.lean` or `Intention.lean`
directly.

---

## 2. Map onto the frame

### 2.1 The structural-rule ladder: where obend has each rung

| Rung (frame §2) | Where obend has it | Depth |
|---|---|---|
| Exchange forbidden / bought with order | Turn log `log_wellLinked` (hash-chained, order is data); Simplex `finalized_consistent`; finality ladder `reachable_no_downgrade` | [R] theorems on the deployed path |
| Exchange granted for independent work | `applyWitnessed_perm` (any permutation of witnessed ops converges); canonical rows `finite_field_commute`; deleted `vaultTurn_disjoint_commutes` survives in `Vault/Hyperedge` | [R] theorems; research |
| Contraction forbidden (no copying) | `Quantity.linear`/`affine`, `Ty.shareable` refuses custody and activities, `reusable_lambda_capture_rule`, `custody_conserved`; `judge_refuses_duplicate` (an intent lands once); ledger `twice_refused`/`reach_once`; Simplex `VoteOnce` + `accountable` (equivocation = contracting a vote, slashing receipt = evidence); one-time slot keys; nullifiers in `Polis/ZkCapFold` | [R] kernel-checked, on deployed paths, with teeth |
| Weakening forbidden (no dropping) | `Quantity.linear` with `linearFree`, `branchesAgree`, `mustBeLinear`; `Conserves.outstanding` on every turn extension; `forget_refused_when_needed`; ledger `register_append_only`, `reversal_cancels` (undo is a new reversing entry, never deletion); doc tombstones | [R] theorems with teeth |
| Commutative/idempotent (E∞, CALM rung) | `JoinSemilattice` + `IConfluent` + `PushoutWitness`; `Doc.Merge` pushouts; `LawDial.free` | [R] theorems; the dial is executed and reported, the witness gate is research |
| Coordination price of breaking the top rung | `balanceDebit_no_pushout` ⇒ `nonconfluent_debit_refused_below_byzantine` | [R] theorem, research (not on the commit path) |
| Physical bottom (Landauer) | Absent. `exergy : Int` is a budget axis with no semantics | [R] absence |

[I] Read together, these are the frame's ladder from E∞ down to linear, with the coordination
price attached at the right rung: a write that is a semilattice join commits at tier 0, a write that
is not idempotent (a debit; contraction would double-spend) is forced to `quorum_final`. That is
"double-spending is contraction; a blockchain makes classical bits behave linearly" as a Lean theorem,
with idempotence (`f ∘ f = f`, i.e. contraction is harmless) as the dividing property. The frame
locates the rung by commutativity (CALM); obend's proof locates it by **idempotence**. Both are in the
`JoinSemilattice` record; only idempotence is used to refute the debit. That is a sharper statement
than the frame's.

[I] The `LawDial` adds a middle rung the frame lacks: `stepShaped` (`writeOnce`), between `free`
(semilattice) and `ordering`. A write-once cell is affine state: it can be used at most once, and
the dial classifies it apart from both.

### 2.2 Ingredients realized

- **1 Representation.** Merkle (`Receipt/Merkle`, `opens256_binds_or_collides`), the dual PCS (fold
  kind via Ajtai homomorphism `ajtaiCommit_add`; dual kind via sum-check), content addressing
  everywhere. Depth: theorems; deployed vault uses Merkle and the non-compressing Ajtai track. [R]
- **2 Checking.** Judges dispose: every registered `Format` has a soundness theorem and a planted
  refusal (AMBITION §1). Late randomness appears only inside the crypto transcripts (`BoundTranscript`,
  instance-bound Fiat–Shamir). The structural-rule → argument choice is not made explicit. [R]
- **3 State and time.** Strongest area. `state_eq_replay_log`, `checkpoint_is_cache`,
  `recover_eq_replay_prefix`; `Slot/World` version law; four-tier conditional finality with
  `reachable_no_downgrade`. Slots are *deferred openings in the time direction*: a pin is a promise
  whose validity is re-read at each view. [R] engineering.
- **6 Authority.** Custody is linear in the type system; capabilities attenuate (`SponsorTower`
  `subsetCaps`, ZkCapFold `foldChainEpochFree_attenuation_monotone`); one-shot intents; revocation wins
  on merge (`merge_revocation_wins`). This is the frame's "capabilities with their own grades" in
  concrete form: copyable (`unrestricted` shareable), linear (`custody`), attenuating (caps subset),
  affine one-shot (intent identity, nullifiers, slot keys). [R]
- **7 Physics.** Only nominal: `exergy` axis, `OpenDissipativeSys`, Dirac double category, PDE
  conservation. None is connected to the cost of forbidding a structural rule. [R]
- **8 Economics.** Simplex liveness under a timed adversarial network; `accountable` slashing receipts;
  ledger conservation, netting (`settleNetting_agrees_with_gross`). No incentive theory. [R]
- **9 Meaning.** `Intention` is literally "the human-legible name is a promise its owner keeps
  choosing"; `#docs_census` fails the build when documentation drifts from the code
  (`docSlot_stale_iff_blocked`); Galois refinement; flatten/emit soundness to `≈b`. [R]
- **10 Trust roots.** `Judge/Genealogy` is the frame's "upgrades as proved morphisms between
  verifiers": a succession is a morphism of judges that preserves floors, and any increase in proof
  strength is a labelled, priced hypothesis (`LobCost`) that `lob_cost_necessary` shows cannot be
  dropped. `AssertAxioms`/`AssertCompiled` census which theorems rest on `native_decide`
  (compiler trust). `DualPCS` is a trust-root hedge across assumptions. [R] executable (CLI format).

### 2.3 Modalities (outside the epistemic lane's modules)

- Restricted knowledge: zero-grade erasure (`qtt_zero_grade_noninterference`) makes the `erased`
  quantity an information-flow statement: what a program holds at grade 0 it cannot reveal. [R]
  So the structural-rule ladder and the "who may know" modality share a bottom element in obend: the
  zero grade. [I]
- Knowledge at a time: finality tiers are knowledge tiers (speculative = I believe, quorum_final =
  the committee will not contradict, collapsed = committed to a digest). [I]
- `cleartextAjtaiOpen_breaks_dual_zk` is a negative knowledge theorem (an unmasked opening leaks). [R]

---

## 3. Fits and starts

1. **Rich grades, collapsed, then re-grown.** On 2026-10-31 "Parsimony (2)" (`0b6f44f4`) deleted
   `Core/Graded.lean` and set "grades are Nat" because the graded judge had one instance. Two weeks
   later `Category/GradedLogic` (5 axes, 2026-11-12) and `Core/GradedCoreWeldDefs` (a QTT rig,
   2026-11-21) arrived as independent new layers. There are now three grade languages: `Quantity`
   (the checker's, on the real path), `CoreQuantityGrade` (a rig bridged to `Quantity`, a parallel
   metatheory), and `CompositeGrade` (the Hoare-logic budget). `CompositeGrade.uses` is a `Nat` with no
   connection to `Quantity`: the "linear uses" axis is a counter, not the linear discipline.
2. **Linear was affine until 2026-11-01.** The recovered lane report (`git show
   9d75d59c:lean/docs/REPORT-LINEAR-20261101.md`) records that before it, a `linear` binder could be
   passed to an `affine` callee and dropped (`λ(h : linear). (λ(z : affine). 0) h`), and the coercion
   table allowed "laundering" `linear` to `affine`. The fix added `fits` at the binder and `linearFree`
   at the argument. This is the frame's weakening rung being bought, with its price recorded: two
   coercion-table cells flipped, preservation re-proved.
3. **The coordination rung, encoded twice.** `Spec/LawDial` (static classifier, executed, from
   minidregg) and `Consensus/Finality`'s `PushoutWitness` (dynamic witness, research) are the same idea
   and do not reference each other. The deleted `Consensus/SovereignFinality.lean` (removed 2026-11-11
   in `8974344f`, "excise certificate theater") had welded them as tiers 0/1 (`dial_free_confluent`
   for tier 0, `vaultTurn_disjoint_commutes` Bernstein-disjoint commutation for tier 1). The weld was
   cut; the parts survived separately.
4. **Provenance polynomials, abandoned.** `Slot/PolySlot.lean` (deleted 2026-10-31, `f1e14063`,
   "consumed by nothing but the census") made a slot's eligibility the Boolean evaluation of a
   monomial of support tokens, with a dual evaluation giving the dead supports (`missing_eq`). That is
   a why-provenance semiring for slot justifications, the natural bridge from `Slot` supports to the
   graded/semiring view (and to the frame's Poly language). Deleted for lack of a consumer, not
   refuted.
5. **Support tracking, re-implemented and then unified.** `Slot`, `Intention`, `Logic.Obligation`,
   `SuperRefines`, ecosystem pins and book pins each tracked footprints; `Slot/SupportSheaf.lean`
   unifies them under a typeclass with a disjoint-delta fast path. The word "sheaf" is aspirational:
   the class has a locality law (`holds_frame`) but no gluing.
6. **Exergy without physics.** The axis exists in `CompositeGrade`, is signed on purpose
   (`GradeMonoid` docstring), and is then guarded nonnegative where it is used for budgets
   (`SponsorTower.wf`). No module charges it for erasure, for an `affine` drop, or for anything.
   `OpenSystem`'s energy is a separate `Int`.
7. **Doc drift.** DESIGN.md says `custody (content : Ty)`; code says `custody (identity : Nat)`.
   METATHEORY's account of `qtt_zero_grade_noninterference` reads as two-run; the statement is one-run.

**Contradictions with the frame.**
- The frame says CALM puts the consensus price at *commutativity*. Obend's refutation of the debit
  uses *idempotence* (the semilattice is commutative too, but non-idempotence is what kills the
  witness). A commutative non-idempotent operation (a counter increment) is CRDT-able as a G-counter
  only by changing state to a semilattice of per-replica maxima; obend's proof tells you which
  property you must manufacture. The frame should say both.
- The frame puts Landauer at the bottom of the ladder as "weakening costs kT ln 2". In obend the
  bottom of the ladder is the **zero grade**, and it is an information-flow fact (erasure is
  noninterference), not a heat fact. Dropping (`affine`) is free in obend; erasure (`erased`) is a
  confidentiality guarantee. These are two different things the frame currently conflates under
  "weakening".

---

## 4. Gaps

**Predicted by the frame, absent in obend.**
- **A physical grade with meaning.** Nothing charges `exergy` (or anything) when an `affine` value is
  dropped, a tombstone is compacted (`Retention.forget`), or a checkpoint discards a log prefix.
  The rule "an `affine` drop or a `forget` turn costs `≥ bits · kT ln 2` of exergy" would be a
  one-line `GradedTriple` premise and the first theorem linking the type ladder to the physical
  one. Reversible steps (`reversal_cancels`) would be the zero-cost case. Pointer (not read in full):
  "Key Agreement and Oblivious Transfer from Free-Energy Limitations" (arXiv 2206.01501) builds
  cryptography from exactly this resource.
- **The ladder as one object.** Obend has every rung and never names the ladder. No module states
  "these three classes of write correspond to these three structural-rule sets and these three
  finality tiers", which is what `SovereignFinality` tried.
- **Commit-path enforcement of the dial.** `LawDial` is reported, not enforced; `PushoutWitness` is
  enforced only in a module nothing calls.
- **Late randomness as a first-class grade.** Fiat–Shamir transcripts are bound, but no type or grade
  says "this value was drawn after that commitment" (the frame's ▷/later). The Slot version law is the
  closest: it orders views but says nothing about when a challenge was sampled.
- **Availability (ingredient 5).** Nothing in this area separates validity from availability; replay
  assumes the log is present. `forget_refused_when_needed` is the nearest: it refuses to lose data a
  live obligation needs.
- **A real compressing lattice commitment on the deployed path** (see §1.10).

**What obend has that the frame lacks.**
- **Late binding as a modality.** `Slot`/`Intention` is a precise account of *names vs. hashes*: a
  reference whose meaning the owner keeps choosing, its validity a four-valued read with exact blame,
  repair by one action (`renew`), and staleness permanent up to a named collision
  (`stale_behind_forever`, `collision_needed`). The frame has commitments (extensions) but no notion of
  an intention. Every world computer upgrade, DNS name, package version and governance pointer is one.
- **Collision-explicit statements.** Obend states binding as "equal or an explicit collision among
  *these* preimages" (`digest256_binds_or_collides`, `Collides c a b`), never as an assumption. The
  frame's representation ingredient should adopt that form.
- **Priced trust extension.** `LobCost` turns the frame's ingredient 10 slogan into an accounting
  discipline: every theorem that uses a stronger judge carries the stronger principle as a named
  hypothesis, and `lob_cost_necessary` proves the label cannot be dropped. Also `revert`/`bedrock`:
  a succession must keep an operator's path back (corrigibility as a floor).
- **Idempotence as the coordination boundary** (see §3) and the `writeOnce` middle rung.
- **`#tooth`**: a falsification discipline for proofs (mutate the definition, the stored proof must
  break) at scale (1929 gates). The frame asks for adversarial audits; obend mechanized one kind.
- **Conservation as a typeclass field.** `LawfulTurnExt.conserves`/`frame`: the extension point of
  the world computer cannot be registered without a proof that it moves no value and no obligation.

---

## 5. The three most important things a synthesis should take from this area

1. **The coordination price sits at idempotence, and obend proves it.**
   `balanceDebit_no_pushout` / `nonconfluent_debit_refused_below_byzantine` (`Consensus/Finality.lean:440-458`)
   show a write is admissible below BFT finality only if it is a join with an I-confluent delta, and
   that a debit has no such witness *because it is not idempotent*. Together with `custody_conserved`,
   `judge_refuses_duplicate`, ledger `twice_refused` and Simplex `accountable` (equivocation as a
   contracted vote), this is the structural-rule ladder with its consensus price attached, as
   theorems. Missing: the ladder named as one object, and `LawDial` (static, executed) joined to
   `PushoutWitness` (dynamic, unused) on the real commit path. The deleted `SovereignFinality` was
   that weld.
2. **Intentions are a missing ingredient: late binding with exact staleness.** `Slot`/`Intention`/
   `Slot.World` (`read_blocked_exact`, `stale_iff_blocked`, `renew_repairs`,
   `stale_behind_forever ... ∨ Collides`) give a world computer's *names* (upgradable references,
   package ranges, governance pointers) a semantics next to its *hashes*: a four-valued read that
   names the dead supports, one repair, and permanence up to a collision on named preimages. The
   frame's commitments are extensions only. Add intentions as the dual notion. Its abandoned semiring
   form (`PolySlot`) is the bridge to graded and Poly semantics.
3. **Trust upgrades as priced morphisms, and a physical grade that is still a placeholder.**
   `Judge/Genealogy` realizes ingredient 10 as executable checks: floors preserved by every
   succession, `revert` always admitted, and any gain in proof strength carried as a named `LobCost`
   hypothesis that `lob_cost_necessary` shows is load-bearing. Its opposite in this area is
   `CompositeGrade.exergy`: a signed `Int` that no module gives meaning to. Obend's own floor of the
   ladder is the zero grade, read as noninterference (`qtt_zero_grade_noninterference`), not as heat.
   A synthesis should keep these separate: dropping (affine), erasing (grade 0, an information-flow
   guarantee) and the Landauer cost of either. It should also state the gap plainly: no theorem
   anywhere connects a structural rule to a physical cost.
