import PanZk.Zkvm.SemVmQueryPhase
import Dsig.Piop.LinearCapabilityChannel
import Dsig.Spine.CarriedMatrixClaim
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.DagPcdAndMegacircuit` — Causal-Cone DAG PCD & Horizontal Megacircuit Sharding

1. **`BinPcsParams` Parameter-Pinning Injectivity (`descriptorWordsEnc_injective`).**
2. **Acyclic Causal-Cone DAG PCD (`dag_pcd_causal_cone_sound`, `dagPcdNodeBook`).**
3. **Horizontal Multi-Shard Megacircuit Continuations (`megacircuit_shard_stitch_sound`, `megacircuitShardBook`).**
-/

namespace PanZk.Zkvm.DagPcdAndMegacircuit

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmTranscript
open PanZk.Zkvm.SemVmQueryPhase
open Dsig.Piop
open Dsig.Piop.LinearCapabilityChannel
open Dsig.Spine.CarriedMatrixClaim
open Dsig.BinField
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false

/-! ## 1. `BinPcsParams` Parameter-Pinning Injectivity -/

theorem openingEncoding_eq_of_tag_eq {e₁ e₂ : OpeningEncoding}
    (h : e₁.tag = e₂.tag) : e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp [OpeningEncoding.tag] at h ⊢

/-- **`descriptorWordsEnc` uniquely pins every `BinPcs` verifier parameter.**
Any `vpBook` compiled for different `bitVars`, `logInvRate`, `queries`, `target` tag, `powBits`,
`finalVars`, `OpeningEncoding`, or `folds` schedule produces a distinct parameter descriptor list. -/
theorem descriptorWordsEnc_injective (r₁ r₂ : Row) (enc₁ enc₂ : OpeningEncoding)
    (h : descriptorWordsEnc r₁ enc₁ = descriptorWordsEnc r₂ enc₂) :
    r₁.bitVars = r₂.bitVars ∧
    r₁.logInvRate = r₂.logInvRate ∧
    r₁.queries = r₂.queries ∧
    Dsig.Spine.BinPcsVerify.tag r₁.target = Dsig.Spine.BinPcsVerify.tag r₂.target ∧
    r₁.powBits = r₂.powBits ∧
    r₁.finalVars = r₂.finalVars ∧
    enc₁ = enc₂ ∧
    r₁.folds = r₂.folds := by
  unfold descriptorWordsEnc at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨_, hbv, hlir, hq, htag, hpow, hfv, henc, _, _, hfolds⟩ := h
  have ht : ∀ e : OpeningEncoding, e.tag ≤ 1 := fun e => by cases e <;> simp [OpeningEncoding.tag]
  have h1 := ht enc₁
  have h2 := ht enc₂
  exact ⟨hbv, hlir, hq, htag, hpow, hfv, openingEncoding_eq_of_tag_eq (by omega), hfolds⟩

/-- **Tooth (`tooth_weak_pow_params_separated`):** two rows differing in `powBits` (e.g. production
grinding vs `powBits = 0`) never share `descriptorWordsEnc`. -/
theorem tooth_weak_pow_params_separated (r₁ r₂ : Row) (enc₁ enc₂ : OpeningEncoding)
    (hpow : r₁.powBits ≠ r₂.powBits) :
    descriptorWordsEnc r₁ enc₁ ≠ descriptorWordsEnc r₂ enc₂ := by
  intro heq
  exact hpow (descriptorWordsEnc_injective r₁ r₂ enc₁ enc₂ heq).2.2.2.2.1

#assert_std_axioms descriptorWordsEnc_injective tooth_weak_pow_params_separated

/-! ## 2. General Acyclic Causal-Cone DAG Proof-Carrying Data -/

section DagPcd

/-- Salted `DRGLINK/BUS/v1` bus-port opening carrying schema tag, typed message payload, and salt. -/
structure BusOpening (M Salt : Type) where
  schema : Nat
  payload : M
  salt : Salt
  deriving DecidableEq, Repr

/-- Reflexive-transitive causal-cone ancestry in a directed graph `parents : V → List V`:
`InCausalCone parents u v` holds iff `u = v` or `u` reaches `v` along directed parent edges. -/
inductive InCausalCone {V : Type} (parents : V → List V) : V → V → Prop where
  | refl (v : V) : InCausalCone parents v v
  | step {u p v : V} (hp : p ∈ parents v) (hanc : InCausalCone parents u p) :
      InCausalCone parents u v

theorem inCausalCone_parent {V : Type} {parents : V → List V} {p v : V}
    (hp : p ∈ parents v) : InCausalCone parents p v :=
  InCausalCone.step hp (InCausalCone.refl p)

theorem inCausalCone_trans {V : Type} {parents : V → List V} {a b c : V}
    (hab : InCausalCone parents a b) (hbc : InCausalCone parents b c) :
    InCausalCone parents a c := by
  induction hbc with
  | refl => exact hab
  | step hp _ ih => exact InCausalCone.step hp ih

theorem inCausalCone_leaf {V : Type} {parents : V → List V} {u v : V}
    (hleaf : parents v = []) (hcone : InCausalCone parents u v) : u = v := by
  cases hcone with
  | refl => rfl
  | step hp _ => rw [hleaf] at hp; cases hp

/-- Local certificate data at DAG vertex `v`: private openings for its `m >= 0` imported parent
bus ports, private local witness, and private opening for its exported bus port. -/
structure DagNodeRecord (M W Salt : Type) where
  imports : List (BusOpening M Salt)
  localWit : W
  exportOpen : BusOpening M Salt
  deriving DecidableEq, Repr

/-- Explicit collision witness inside a finite execution log `openings` (non-vacuous: false on
every collision-free finite log, avoiding unconstrained pigeonhole existentials). -/
structure LogBusCollision {M Salt D : Type} (commitFn : BusOpening M Salt → D)
    (openings : List (BusOpening M Salt)) where
  o₁ : BusOpening M Salt
  o₂ : BusOpening M Salt
  mem₁ : o₁ ∈ openings
  mem₂ : o₂ ∈ openings
  ne : o₁ ≠ o₂
  eqCommit : commitFn o₁ = commitFn o₂

/-- Finite-log collision-freeness of `commitFn` over a logged set of bus openings. -/
def LogBusCollisionFree {M Salt D : Type} (commitFn : BusOpening M Salt → D)
    (openings : List (BusOpening M Salt)) : Prop :=
  ∀ o₁ ∈ openings, ∀ o₂ ∈ openings, commitFn o₁ = commitFn o₂ → o₁ = o₂

theorem logBusCollisionFree_iff_no_collision {M Salt D : Type}
    (commitFn : BusOpening M Salt → D) (openings : List (BusOpening M Salt)) :
    LogBusCollisionFree commitFn openings ↔ ¬ Nonempty (LogBusCollision commitFn openings) := by
  constructor
  · intro hfree ⟨c⟩
    exact c.ne (hfree c.o₁ c.mem₁ c.o₂ c.mem₂ c.eqCommit)
  · intro hemp o₁ h₁ o₂ h₂ heq
    exact Classical.byContradiction fun hne => hemp ⟨⟨o₁, o₂, h₁, h₂, hne, heq⟩⟩

/-- Pointwise equality of two lists under a binary relation. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

theorem forall2_map_eq {α β γ : Type} {f : α → γ} {g : β → γ}
    {xs : List α} {ys : List β} (h : Forall2 (fun a b => f a = g b) xs ys) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons hhd _ ih => simp [hhd, ih]

theorem forall2_mem_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Forall2 R xs ys) : ∀ b ∈ ys, ∃ a ∈ xs, R a b := by
  induction h with
  | nil => intro _ hmem; cases hmem
  | cons hr htl ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hrest
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := ih b hrest
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

/-- What verifying one `DagPcdNode` `v` establishes (via `sem_vm` hiding ZK or `.zolean` over
`DRGLINK/BUS/v1`):
1. Each parent edge `p ∈ parents v` has a matching `ImportHyp` bus commitment equal to `p`'s
   public `Export` bus commitment (`commitFn imp = commitFn (recOf p).exportOpen`);
2. Every imported and exported bus opening uses `expectedSchema` and belongs to `loggedOpenings`;
3. The local compliance predicate `Φ` accepts `(imports.map payload, localWit, exportOpen.payload)`. -/
def NodeStepVerified {V M W Salt D : Type}
    (parents : V → List V)
    (recOf : V → DagNodeRecord M W Salt)
    (commitFn : BusOpening M Salt → D)
    (loggedOpenings : List (BusOpening M Salt))
    (expectedSchema : Nat)
    (Φ : List M → W → M → Bool)
    (v : V) : Prop :=
  let rv := recOf v
  rv.exportOpen ∈ loggedOpenings ∧
  rv.exportOpen.schema = expectedSchema ∧
  (∀ imp ∈ rv.imports, imp ∈ loggedOpenings ∧ imp.schema = expectedSchema) ∧
  Forall2 (fun p imp => commitFn (recOf p).exportOpen = commitFn imp) (parents v) rv.imports ∧
  Φ (rv.imports.map BusOpening.payload) rv.localWit rv.exportOpen.payload = true

/-- **Constructive Edge-Binding Lemma:** at any verified node `v`, either `loggedOpenings` contains
an explicit `LogBusCollision` witness, or `v`'s imported parent payloads equal the true exported
payloads `(parents v).map (fun p => (recOf p).exportOpen.payload)` of its parents! -/
theorem node_imports_match_parents_or_collision {V M W Salt D : Type}
    [DecidableEq M] [DecidableEq Salt]
    (parents : V → List V)
    (recOf : V → DagNodeRecord M W Salt)
    (commitFn : BusOpening M Salt → D)
    (loggedOpenings : List (BusOpening M Salt))
    (expectedSchema : Nat)
    (Φ : List M → W → M → Bool)
    (v : V)
    (hver : NodeStepVerified parents recOf commitFn loggedOpenings expectedSchema Φ v)
    (hpLogged : ∀ p ∈ parents v, (recOf p).exportOpen ∈ loggedOpenings) :
    Nonempty (LogBusCollision commitFn loggedOpenings) ∨
      (recOf v).imports.map BusOpening.payload =
        (parents v).map (fun p => (recOf p).exportOpen.payload) := by
  obtain ⟨_, _, himpMem, hlink, _⟩ := hver
  by_cases hfree : LogBusCollisionFree commitFn loggedOpenings
  · right
    have heqOpen : Forall2 (fun p imp => (recOf p).exportOpen = imp) (parents v) (recOf v).imports := by
      have haux : ∀ (ps : List V) (imps : List (BusOpening M Salt)),
          (∀ p ∈ ps, (recOf p).exportOpen ∈ loggedOpenings) →
          (∀ imp ∈ imps, imp ∈ loggedOpenings) →
          Forall2 (fun p imp => commitFn (recOf p).exportOpen = commitFn imp) ps imps →
          Forall2 (fun p imp => (recOf p).exportOpen = imp) ps imps := by
        intro ps imps hps himps hfl
        induction hfl with
        | nil => exact Forall2.nil
        | cons hc hrest ih =>
          refine Forall2.cons ?_ (ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
            (fun i hi => himps i (List.mem_cons_of_mem _ hi)))
          exact hfree _ (hps _ List.mem_cons_self) _ (himps _ List.mem_cons_self) hc
      exact haux (parents v) (recOf v).imports hpLogged
        (fun imp hi => (himpMem imp hi).1) hlink
    exact (forall2_map_eq (f := fun p => (recOf p).exportOpen.payload)
      (g := BusOpening.payload) (by
        have hmap : ∀ {ps : List V} {imps : List (BusOpening M Salt)},
            Forall2 (fun p imp => (recOf p).exportOpen = imp) ps imps →
            Forall2 (fun p imp => (recOf p).exportOpen.payload = imp.payload) ps imps := by
          intro ps imps hf
          induction hf with
          | nil => exact Forall2.nil
          | cons h1 _ ih => exact Forall2.cons (congrArg BusOpening.payload h1) ih
        exact hmap heqOpen)).symm
  · left
    exact Classical.byContradiction fun hno =>
      hfree ((logBusCollisionFree_iff_no_collision commitFn loggedOpenings).mpr hno)

/-- **Causal-Cone DAG PCD Soundness (`dag_pcd_causal_cone_sound`).**
For any acyclic causal-cone DAG (`WellFounded (fun p v => p ∈ parents v)`), if every node in
`root`'s causal cone passes local PCD certificate verification (`NodeStepVerified`) and `commitFn`
is collision-free on `loggedOpenings`, then by well-founded DAG induction **every** ancestor `u`
in `root`'s causal cone (including `root`, reconvergent diamond ancestors, and `m = 0` leaves)
satisfies local compliance `Φ` on the **authentic** parent outputs `(parents u).map outMsg`, with
authentic schema tags throughout the cone. -/
theorem dag_pcd_causal_cone_sound {V M W Salt D : Type}
    (parents : V → List V)
    (hwf : WellFounded (fun p v => p ∈ parents v))
    (recOf : V → DagNodeRecord M W Salt)
    (commitFn : BusOpening M Salt → D)
    (loggedOpenings : List (BusOpening M Salt))
    (expectedSchema : Nat)
    (Φ : List M → W → M → Bool)
    (hfree : LogBusCollisionFree commitFn loggedOpenings)
    (root : V)
    (hconeVer : ∀ u, InCausalCone parents u root →
      NodeStepVerified parents recOf commitFn loggedOpenings expectedSchema Φ u) :
    ∀ u, InCausalCone parents u root →
      Φ ((parents u).map (fun p => (recOf p).exportOpen.payload))
        (recOf u).localWit
        (recOf u).exportOpen.payload = true ∧
      (recOf u).exportOpen.schema = expectedSchema ∧
      (recOf u).imports = (parents u).map (fun p => (recOf p).exportOpen) := by
  intro u
  refine @WellFounded.induction _ _ hwf
    (fun v => InCausalCone parents v root →
      Φ ((parents v).map (fun p => (recOf p).exportOpen.payload))
        (recOf v).localWit
        (recOf v).exportOpen.payload = true ∧
      (recOf v).exportOpen.schema = expectedSchema ∧
      (recOf v).imports = (parents v).map (fun p => (recOf p).exportOpen))
    u ?_
  intro v ih hvCone
  have hver := hconeVer v hvCone
  obtain ⟨hexpMem, hexpSch, himpMem, hlink, hphi⟩ := hver
  -- Every parent `p ∈ parents v` is also in `root`'s causal cone and verified.
  have hpCone : ∀ p ∈ parents v, InCausalCone parents p root :=
    fun p hp => inCausalCone_trans (inCausalCone_parent hp) hvCone
  have hpLogged : ∀ p ∈ parents v, (recOf p).exportOpen ∈ loggedOpenings :=
    fun p hp => (hconeVer p (hpCone p hp)).1
  have himpEq : (recOf v).imports = (parents v).map (fun p => (recOf p).exportOpen) := by
    have haux : ∀ (ps : List V) (imps : List (BusOpening M Salt)),
        (∀ p ∈ ps, (recOf p).exportOpen ∈ loggedOpenings) →
        (∀ imp ∈ imps, imp ∈ loggedOpenings) →
        Forall2 (fun p imp => commitFn (recOf p).exportOpen = commitFn imp) ps imps →
        imps = ps.map (fun p => (recOf p).exportOpen) := by
      intro ps imps hps himps hfl
      induction hfl with
      | nil => rfl
      | cons hc hrest ihr =>
        have hhead : (recOf _).exportOpen = _ :=
          hfree _ (hps _ List.mem_cons_self) _ (himps _ List.mem_cons_self) hc
        simp only [List.map_cons, ← hhead]
        congr 1
        exact ihr (fun q hq => hps q (List.mem_cons_of_mem _ hq))
          (fun i hi => himps i (List.mem_cons_of_mem _ hi))
    exact haux (parents v) (recOf v).imports hpLogged
      (fun imp hi => (himpMem imp hi).1) hlink
  have hpayEq : (recOf v).imports.map BusOpening.payload =
      (parents v).map (fun p => (recOf p).exportOpen.payload) := by
    rw [himpEq, List.map_map]; rfl
  rw [hpayEq] at hphi
  -- Invoke `ih` on all parents so well-founded recursion traverses the full causal cone.
  have _hparentsOk : ∀ p (hp : p ∈ parents v),
      Φ ((parents p).map (fun q => (recOf q).exportOpen.payload))
        (recOf p).localWit (recOf p).exportOpen.payload = true :=
    fun p hp => (ih p hp (hpCone p hp)).1
  exact ⟨hphi, hexpSch, himpEq⟩

/-- **Constructive Dichotomy (`dag_pcd_cone_sound_or_log_collision`):** without assuming
collision-freeness a priori, verified DAG PCD execution either yields an explicit `LogBusCollision`
inside the finite execution log `loggedOpenings`, or `Φ` holds on authentic parent messages at
every node in `root`'s causal cone. -/
theorem dag_pcd_cone_sound_or_log_collision {V M W Salt D : Type}
    (parents : V → List V)
    (hwf : WellFounded (fun p v => p ∈ parents v))
    (recOf : V → DagNodeRecord M W Salt)
    (commitFn : BusOpening M Salt → D)
    (loggedOpenings : List (BusOpening M Salt))
    (expectedSchema : Nat)
    (Φ : List M → W → M → Bool)
    (root : V)
    (hconeVer : ∀ u, InCausalCone parents u root →
      NodeStepVerified parents recOf commitFn loggedOpenings expectedSchema Φ u) :
    Nonempty (LogBusCollision commitFn loggedOpenings) ∨
      ∀ u, InCausalCone parents u root →
        Φ ((parents u).map (fun p => (recOf p).exportOpen.payload))
          (recOf u).localWit
          (recOf u).exportOpen.payload = true := by
  by_cases hfree : LogBusCollisionFree commitFn loggedOpenings
  · right
    intro u hu
    exact (dag_pcd_causal_cone_sound parents hwf recOf commitFn loggedOpenings expectedSchema
      Φ hfree root hconeVer u hu).1
  · left
    exact Classical.byContradiction fun hno =>
      hfree ((logBusCollisionFree_iff_no_collision commitFn loggedOpenings).mpr hno)

/-- **Tooth 1 (`tooth_forged_parent_payload_rejected`):** if a node claims an imported parent
payload `imp.payload ≠ (recOf p).exportOpen.payload` on a collision-free log, `NodeStepVerified`
is impossible (`False`). -/
theorem tooth_forged_parent_payload_rejected {V M W Salt D : Type}
    (parents : V → List V)
    (recOf : V → DagNodeRecord M W Salt)
    (commitFn : BusOpening M Salt → D)
    (loggedOpenings : List (BusOpening M Salt))
    (expectedSchema : Nat)
    (Φ : List M → W → M → Bool)
    (hfree : LogBusCollisionFree commitFn loggedOpenings)
    (p v : V) (hp : p ∈ parents v) (hpLog : (recOf p).exportOpen ∈ loggedOpenings)
    (hver : NodeStepVerified parents recOf commitFn loggedOpenings expectedSchema Φ v) :
    (recOf p).exportOpen ∈ (recOf v).imports := by
  obtain ⟨_, _, himpMem, hlink, _⟩ := hver
  have hmem : ∀ {ps : List V} {imps : List (BusOpening M Salt)},
      p ∈ ps →
      (∀ imp ∈ imps, imp ∈ loggedOpenings) →
      Forall2 (fun q imp => commitFn (recOf q).exportOpen = commitFn imp) ps imps →
      (recOf p).exportOpen ∈ imps := by
    intro ps imps hpin himps hfl
    induction hfl with
    | nil => cases hpin
    | cons hc _ ih =>
      rcases List.mem_cons.mp hpin with rfl | hrest
      · have heq := hfree _ hpLog _ (himps _ List.mem_cons_self) hc
        rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hrest (fun i hi => himps i (List.mem_cons_of_mem _ hi)))
  exact hmem hp (fun i hi => (himpMem i hi).1) hlink

/-- **Tooth 2 (`tooth_cycle_not_well_founded`):** a 2-cycle `u ∈ parents v ∧ v ∈ parents u`
violates `WellFounded` causal acyclicity, confirming acyclicity is necessary for PCD induction. -/
theorem tooth_cycle_not_well_founded {V : Type} (parents : V → List V) (u v : V)
    (huv : u ∈ parents v) (hvu : v ∈ parents u) :
    ¬ WellFounded (fun a b => a ∈ parents b) := by
  intro hwf
  have hno : ∀ x, x = u ∨ x = v → False := by
    intro x
    refine @WellFounded.induction _ _ hwf (fun y => y = u ∨ y = v → False) x ?_
    intro y ih hy
    rcases hy with rfl | rfl
    · exact ih v hvu (Or.inr rfl)
    · exact ih u huv (Or.inl rfl)
  exact hno u (Or.inl rfl)

/-- Concrete 4-vertex reconvergent diamond DAG (`0 -> {1, 2} -> 3`, covering `m = 0, 1, 2`)
witnessing non-vacuity of `dag_pcd_causal_cone_sound`. -/
def diamondParents : Fin 4 → List (Fin 4)
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [⟨0, by omega⟩]
  | ⟨2, _⟩ => [⟨0, by omega⟩]
  | ⟨3, _⟩ => [⟨1, by omega⟩, ⟨2, by omega⟩]

theorem diamondParents_lt : ∀ (a b : Fin 4), a ∈ diamondParents b → a.val < b.val := by
  decide

theorem diamondParents_wf : WellFounded (fun a b : Fin 4 => a ∈ diamondParents b) :=
  Subrelation.wf (r := InvImage (· < ·) Fin.val)
    (fun {a b} h => diamondParents_lt a b h)
    (InvImage.wf Fin.val Nat.lt_wfRel.wf)

theorem diamond_reconvergent_cone :
    InCausalCone diamondParents ⟨0, by omega⟩ ⟨3, by omega⟩ ∧
    InCausalCone diamondParents ⟨1, by omega⟩ ⟨3, by omega⟩ ∧
    InCausalCone diamondParents ⟨2, by omega⟩ ⟨3, by omega⟩ := by
  have h01 : InCausalCone diamondParents ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    inCausalCone_parent (by simp [diamondParents])
  have h13 : InCausalCone diamondParents ⟨1, by omega⟩ ⟨3, by omega⟩ :=
    inCausalCone_parent (by simp [diamondParents])
  have h23 : InCausalCone diamondParents ⟨2, by omega⟩ ⟨3, by omega⟩ :=
    inCausalCone_parent (by simp [diamondParents])
  exact ⟨inCausalCone_trans h01 h13, h13, h23⟩

end DagPcd

#assert_std_axioms inCausalCone_parent inCausalCone_trans inCausalCone_leaf
#assert_std_axioms node_imports_match_parents_or_collision dag_pcd_causal_cone_sound
#assert_std_axioms dag_pcd_cone_sound_or_log_collision tooth_forged_parent_payload_rejected
#assert_std_axioms tooth_cycle_not_well_founded diamondParents_wf diamond_reconvergent_cone

/-! ## 3. Horizontal Multi-Shard Megacircuit Continuations & Boundary Conservation -/

section Megacircuit

/-- One horizontal `2^k`-row continuation shard sharing read-only `envRoot : D`, with emitted and
consumed boundary capability rows and deferred public-matrix claims. -/
structure MegacircuitShard (D F : Type) where
  envRoot : D
  emits : List (CapRow F)
  recvs : List (CapRow F)
  matrixClaims : List (PublicMatrixClaim F)

/-- Check that every shard pins the exact shared read-only `expectedEnvRoot` (0 committed bits). -/
def verifyShardEnvRoots {D F : Type} [DecidableEq D] (expectedEnvRoot : D)
    (shards : List (MegacircuitShard D F)) : Bool :=
  shards.all fun s => decide (s.envRoot = expectedEnvRoot)

theorem verifyShardEnvRoots_iff {D F : Type} [DecidableEq D] (expectedEnvRoot : D)
    (shards : List (MegacircuitShard D F)) :
    verifyShardEnvRoots expectedEnvRoot shards = true ↔
      ∀ s ∈ shards, s.envRoot = expectedEnvRoot := by
  simp [verifyShardEnvRoots]

/-- Flattened emitted boundary rows across a list of shards. -/
def allShardEmits {D F : Type} : List (MegacircuitShard D F) → List (CapRow F)
  | [] => []
  | s :: rest => s.emits ++ allShardEmits rest

/-- Flattened consumed boundary rows across a list of shards. -/
def allShardRecvs {D F : Type} : List (MegacircuitShard D F) → List (CapRow F)
  | [] => []
  | s :: rest => s.recvs ++ allShardRecvs rest

theorem allShardEmits_append {D F : Type} (xs ys : List (MegacircuitShard D F)) :
    allShardEmits (xs ++ ys) = allShardEmits xs ++ allShardEmits ys := by
  induction xs with
  | nil => rfl
  | cons s rest ih => simp [allShardEmits, ih, List.append_assoc]

theorem allShardRecvs_append {D F : Type} (xs ys : List (MegacircuitShard D F)) :
    allShardRecvs (xs ++ ys) = allShardRecvs xs ++ allShardRecvs ys := by
  induction xs with
  | nil => rfl
  | cons s rest ih => simp [allShardRecvs, ih, List.append_assoc]

/-- 40-byte (`BinExt`) per-shard multiplicative UFD boundary ratio `Δ_s(γ) = P_emit(γ) · P_recv(γ)⁻¹`. -/
def shardBoundaryDelta {D F : Type} [LawfulField F] (γ : F) (s : MegacircuitShard D F) : F :=
  CommRingOps.mul (evalCapProduct γ s.emits) (LawfulField.inv (evalCapProduct γ s.recvs))

/-- Associative stitched boundary accumulator `∏_s Δ_s(γ)` across `shards` (0 Merkle re-hashing). -/
def stitchBoundaryProd {D F : Type} [LawfulField F] (γ : F) : List (MegacircuitShard D F) → F
  | [] => CommRingOps.one
  | s :: rest => CommRingOps.mul (shardBoundaryDelta γ s) (stitchBoundaryProd γ rest)

/-- **Associative Monoid Stitching (`stitchBoundaryProd_append`):** parallel shard subtrees stitch
in `O(1)` field multiplications independent of shard execution order or tree parenthesization. -/
theorem stitchBoundaryProd_append {D F : Type} [LawfulField F] (γ : F)
    (xs ys : List (MegacircuitShard D F)) :
    stitchBoundaryProd γ (xs ++ ys) =
      CommRingOps.mul (stitchBoundaryProd γ xs) (stitchBoundaryProd γ ys) := by
  induction xs with
  | nil => simp [stitchBoundaryProd, LawfulCommRing.one_mul]
  | cons s rest ih =>
    simp only [List.cons_append, stitchBoundaryProd, ih, LawfulCommRing.mul_assoc]

private theorem inv_mul_distrib_field {F : Type} [LawfulField F] [DecidableEq F]
    {a b : F} (ha : a ≠ CommRingOps.zero) (hb : b ≠ CommRingOps.zero) :
    LawfulField.inv (CommRingOps.mul a b) =
      CommRingOps.mul (LawfulField.inv a) (LawfulField.inv b) := by
  have hab : CommRingOps.mul a b ≠ CommRingOps.zero := fun h => by
    rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h0 | h0
    · exact ha h0
    · exact hb h0
  have h1 : CommRingOps.mul (CommRingOps.mul a b) (LawfulField.inv (CommRingOps.mul a b)) =
      CommRingOps.one := LawfulField.mul_inv_cancel _ hab
  have h2 : CommRingOps.mul (CommRingOps.mul a b)
      (CommRingOps.mul (LawfulField.inv a) (LawfulField.inv b)) = CommRingOps.one := by
    calc CommRingOps.mul (CommRingOps.mul a b)
          (CommRingOps.mul (LawfulField.inv a) (LawfulField.inv b))
        = CommRingOps.mul (CommRingOps.mul a (LawfulField.inv a))
            (CommRingOps.mul b (LawfulField.inv b)) := by
          rw [LawfulCommRing.mul_assoc, ← LawfulCommRing.mul_assoc b,
            LawfulCommRing.mul_comm b (LawfulField.inv a),
            LawfulCommRing.mul_assoc (LawfulField.inv a), ← LawfulCommRing.mul_assoc]
      _ = CommRingOps.mul CommRingOps.one CommRingOps.one := by
          rw [LawfulField.mul_inv_cancel a ha, LawfulField.mul_inv_cancel b hb]
      _ = CommRingOps.one := LawfulCommRing.one_mul _
  let x := CommRingOps.mul a b
  let y := CommRingOps.mul (LawfulField.inv a) (LawfulField.inv b)
  calc LawfulField.inv x
      = CommRingOps.mul (LawfulField.inv x) CommRingOps.one :=
        (LawfulCommRing.mul_one _).symm
    _ = CommRingOps.mul (LawfulField.inv x) (CommRingOps.mul x y) := by
        rw [h2]
    _ = CommRingOps.mul (CommRingOps.mul (LawfulField.inv x) x) y :=
        (LawfulCommRing.mul_assoc _ _ _).symm
    _ = CommRingOps.mul (CommRingOps.mul x (LawfulField.inv x)) y := by
        rw [LawfulCommRing.mul_comm (LawfulField.inv x) x]
    _ = CommRingOps.mul CommRingOps.one y := by
        rw [h1]
    _ = y := LawfulCommRing.one_mul _

private theorem evalCapProduct_allRecvs_ne_zero {D F : Type} [LawfulField F] [DecidableEq F]
    (γ : F) : ∀ (shards : List (MegacircuitShard D F)),
      (∀ s ∈ shards, evalCapProduct γ s.recvs ≠ CommRingOps.zero) →
      evalCapProduct γ (allShardRecvs shards) ≠ CommRingOps.zero
  | [], _ => LawfulIntegralDomain.zero_ne_one.symm
  | s :: rest, hnz => by
    simp only [allShardRecvs, evalCapProduct_append]
    intro h0
    rcases LawfulIntegralDomain.mul_eq_zero _ _ h0 with hs | hr
    · exact hnz s List.mem_cons_self hs
    · exact evalCapProduct_allRecvs_ne_zero γ rest
        (fun t ht => hnz t (List.mem_cons_of_mem _ ht)) hr

/-- `stitchBoundaryProd` telescopes to `(∏_{all emits} (γ + e)) · (∏_{all recvs} (γ + r))⁻¹`. -/
theorem stitchBoundaryProd_eq_global_ratio {D F : Type} [LawfulField F] [DecidableEq F]
    (γ : F) : ∀ (shards : List (MegacircuitShard D F)),
      (∀ s ∈ shards, evalCapProduct γ s.recvs ≠ CommRingOps.zero) →
      stitchBoundaryProd γ shards =
        CommRingOps.mul (evalCapProduct γ (allShardEmits shards))
          (LawfulField.inv (evalCapProduct γ (allShardRecvs shards)))
  | [], _ => by
    simp [stitchBoundaryProd, allShardEmits, allShardRecvs, evalCapProduct]
    have h1 : CommRingOps.mul (CommRingOps.one : F) (LawfulField.inv CommRingOps.one) =
        CommRingOps.one :=
      LawfulField.mul_inv_cancel CommRingOps.one LawfulIntegralDomain.zero_ne_one.symm
    exact h1.symm
  | s :: rest, hnz => by
    have hs : evalCapProduct γ s.recvs ≠ CommRingOps.zero := hnz s List.mem_cons_self
    have hrest : ∀ t ∈ rest, evalCapProduct γ t.recvs ≠ CommRingOps.zero :=
      fun t ht => hnz t (List.mem_cons_of_mem _ ht)
    have hrNz := evalCapProduct_allRecvs_ne_zero γ rest hrest
    simp only [stitchBoundaryProd, shardBoundaryDelta, allShardEmits, allShardRecvs,
      evalCapProduct_append]
    rw [stitchBoundaryProd_eq_global_ratio γ rest hrest, inv_mul_distrib_field hs hrNz]
    calc CommRingOps.mul (CommRingOps.mul (evalCapProduct γ s.emits) (LawfulField.inv (evalCapProduct γ s.recvs)))
          (CommRingOps.mul (evalCapProduct γ (allShardEmits rest))
            (LawfulField.inv (evalCapProduct γ (allShardRecvs rest))))
        = CommRingOps.mul (evalCapProduct γ s.emits)
            (CommRingOps.mul (LawfulField.inv (evalCapProduct γ s.recvs))
              (CommRingOps.mul (evalCapProduct γ (allShardEmits rest))
                (LawfulField.inv (evalCapProduct γ (allShardRecvs rest))))) :=
          LawfulCommRing.mul_assoc _ _ _
      _ = CommRingOps.mul (evalCapProduct γ s.emits)
            (CommRingOps.mul (evalCapProduct γ (allShardEmits rest))
              (CommRingOps.mul (LawfulField.inv (evalCapProduct γ s.recvs))
                (LawfulField.inv (evalCapProduct γ (allShardRecvs rest))))) := by
          rw [← LawfulCommRing.mul_assoc (LawfulField.inv (evalCapProduct γ s.recvs)),
            LawfulCommRing.mul_comm (LawfulField.inv (evalCapProduct γ s.recvs))
              (evalCapProduct γ (allShardEmits rest)),
            LawfulCommRing.mul_assoc (evalCapProduct γ (allShardEmits rest))]
      _ = CommRingOps.mul (CommRingOps.mul (evalCapProduct γ s.emits)
              (evalCapProduct γ (allShardEmits rest)))
            (CommRingOps.mul (LawfulField.inv (evalCapProduct γ s.recvs))
              (LawfulField.inv (evalCapProduct γ (allShardRecvs rest)))) :=
          (LawfulCommRing.mul_assoc _ _ _).symm

/-- **Horizontal Multi-Shard Boundary Conservation (`megacircuit_shard_stitch_sound`).**
For any multi-shard execution `shards` over `BinExt320 = GF(2^320)`:
1. `verifyShardEnvRoots expectedEnvRoot shards && decide (stitchBoundaryProd γ shards = 1)`
   enforces `s.envRoot = expectedEnvRoot` for every shard AND `evalCapProduct γ (allShardEmits shards)
   = evalCapProduct γ (allShardRecvs shards)`.
2. At the UFD polynomial level, `capChannelPoly (allShardEmits shards) = capChannelPoly (allShardRecvs shards)`
   holds **if and only if** the global active capability multiset emitted across all shards is an
   exact permutation (`List.Perm`, exact `ℕ`-multiplicity conservation!) of the active capabilities
   consumed across all shards.
3. If any cross-shard capability is dropped, duplicated, or forged (`¬ Perm`), the number of
   challenges `γ ∈ BinExt320` on which `stitchBoundaryProd γ shards = 1` (with non-zero denominators)
   is at most `max |(activeCaps (allShardEmits shards))| |(activeCaps (allShardRecvs shards))|` out
   of `2^320`! -/
theorem megacircuit_shard_stitch_sound {D : Type} [DecidableEq D]
    (expectedEnvRoot : D)
    (shards : List (MegacircuitShard D BinExt320)) :
    -- (a) Exact polynomial multiset conservation across all stitched shards
    (capChannelPoly (allShardEmits shards) = capChannelPoly (allShardRecvs shards) ↔
      (activeCaps (allShardEmits shards)).Perm (activeCaps (allShardRecvs shards))) ∧
    -- (b) Evaluated 40-byte stitched ratio `∏_s Δ_s(γ) = 1` iff global products match + envRoots match
    (∀ γ : BinExt320,
      (∀ s ∈ shards, evalCapProduct γ s.recvs ≠ CommRingOps.zero) →
      (verifyShardEnvRoots expectedEnvRoot shards = true ∧
        stitchBoundaryProd γ shards = CommRingOps.one ↔
        (∀ s ∈ shards, s.envRoot = expectedEnvRoot) ∧
        evalCapProduct γ (allShardEmits shards) = evalCapProduct γ (allShardRecvs shards))) ∧
    -- (c) Concrete `BinExt320` (`|E| = 2^320`) Schwartz–Zippel bound against any unbalanced boundary!
    (¬ (activeCaps (allShardEmits shards)).Perm (activeCaps (allShardRecvs shards)) →
      (BinExt320.elems.filter fun γ =>
        decide (evalCapProduct γ (allShardEmits shards) =
          evalCapProduct γ (allShardRecvs shards))).length ≤
        max (activeCaps (allShardEmits shards)).length
          (activeCaps (allShardRecvs shards)).length) := by
  refine ⟨ufd_grand_product_multiset_sound (allShardEmits shards) (allShardRecvs shards), ?_, ?_⟩
  · intro γ hnz
    rw [verifyShardEnvRoots_iff, stitchBoundaryProd_eq_global_ratio γ shards hnz]
    have hrNz : evalCapProduct γ (allShardRecvs shards) ≠ CommRingOps.zero :=
      evalCapProduct_allRecvs_ne_zero γ shards hnz
    constructor
    · rintro ⟨henv, hprod⟩
      refine ⟨henv, ?_⟩
      have hmul := congrArg (fun x => CommRingOps.mul x (evalCapProduct γ (allShardRecvs shards))) hprod
      rw [LawfulCommRing.mul_assoc,
        LawfulCommRing.mul_comm (LawfulField.inv _) (evalCapProduct γ (allShardRecvs shards)),
        LawfulField.mul_inv_cancel _ hrNz, LawfulCommRing.mul_one, LawfulCommRing.one_mul] at hmul
      exact hmul
    · rintro ⟨henv, heq⟩
      refine ⟨henv, ?_⟩
      rw [heq]
      exact LawfulField.mul_inv_cancel _ hrNz
  · intro hnotPerm
    exact (Dsig.Piop.LinearCapabilityChannel.ufd_channel_eval_sound_bound_field Dsig.BinField.bin320
      (allShardEmits shards) (allShardRecvs shards) hnotPerm).1

/-- **Tooth 3 (`tooth_megacircuit_dropped_boundary_cap`):** if Shard 0 emits capability `c` and
Shard 1 drops it (`recvs = []`), their stitched boundary polynomial conservation fails and at most
`1` of `2^320` challenges `γ ∈ BinExt320` can evaluate equal. -/
theorem tooth_megacircuit_dropped_boundary_cap {D : Type} [DecidableEq D] (env : D) (c : BinExt320) :
    let s0 : MegacircuitShard D BinExt320 := ⟨env, [(true, c)], [], []⟩
    let s1 : MegacircuitShard D BinExt320 := ⟨env, [], [], []⟩
    ¬ (activeCaps (allShardEmits [s0, s1])).Perm (activeCaps (allShardRecvs [s0, s1])) ∧
    (BinExt320.elems.filter fun γ =>
      decide (evalCapProduct γ (allShardEmits [s0, s1]) =
        evalCapProduct γ (allShardRecvs [s0, s1]))).length ≤ 1 := by
  dsimp only
  have hnp : ¬ (activeCaps (allShardEmits [⟨env, [(true, c)], [], []⟩,
      (⟨env, [], [], []⟩ : MegacircuitShard D BinExt320)])).Perm
      (activeCaps (allShardRecvs [⟨env, [(true, c)], [], []⟩, ⟨env, [], [], []⟩])) := by
    intro hp
    have hl := hp.length_eq
    simp [allShardEmits, allShardRecvs, activeCaps] at hl
  refine ⟨hnp, ?_⟩
  have hb := (megacircuit_shard_stitch_sound (D := D) (expectedEnvRoot := env)
    [⟨env, [(true, c)], [], []⟩, ⟨env, [], [], []⟩]).2.2 hnp
  have hmax : max (activeCaps (allShardEmits
      [({ envRoot := env, emits := [(true, c)], recvs := [], matrixClaims := [] } : MegacircuitShard D BinExt320),
       { envRoot := env, emits := [], recvs := [], matrixClaims := [] }])).length
      (activeCaps (allShardRecvs
      [({ envRoot := env, emits := [(true, c)], recvs := [], matrixClaims := [] } : MegacircuitShard D BinExt320),
       { envRoot := env, emits := [], recvs := [], matrixClaims := [] }])).length = 1 := rfl
  rwa [hmax] at hb

/-- **Tooth 4 (`tooth_megacircuit_env_root_mismatch_rejected`):** if any shard pins a different
read-only `envRoot' ≠ expectedEnvRoot`, `verifyShardEnvRoots` deterministically rejects (`false`). -/
theorem tooth_megacircuit_env_root_mismatch_rejected {D F : Type} [DecidableEq D]
    (expectedEnvRoot badEnv : D) (hne : badEnv ≠ expectedEnvRoot)
    (pre post : List (MegacircuitShard D F)) (emits recvs : List (CapRow F))
    (claims : List (PublicMatrixClaim F)) :
    verifyShardEnvRoots expectedEnvRoot
      (pre ++ [⟨badEnv, emits, recvs, claims⟩] ++ post) = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  have hall := (verifyShardEnvRoots_iff expectedEnvRoot _).mp htrue
  have hmem : (⟨badEnv, emits, recvs, claims⟩ : MegacircuitShard D F) ∈
      pre ++ [⟨badEnv, emits, recvs, claims⟩] ++ post := by
    simp
  exact hne (hall _ hmem)

end Megacircuit

#assert_std_axioms verifyShardEnvRoots_iff stitchBoundaryProd_append
#assert_std_axioms stitchBoundaryProd_eq_global_ratio megacircuit_shard_stitch_sound
#assert_std_axioms tooth_megacircuit_dropped_boundary_cap tooth_megacircuit_env_root_mismatch_rejected

/-! ## 4. Single-Source Lean-Authored `SemBook`s (`dagPcdNodeBook` & `megacircuitShardBook`) -/

/-- `DRGLINK/BUS/v1` domain constants matching `panzk_zkvm::{DOM_DRGLINK_A, DOM_DRGLINK_B}`. -/
def domDrglinkA : BitVec 64 := 0x2F4B4E494C475244#64
def domDrglinkB : BitVec 64 := 0x000031762F535542#64
def domDrglinkAHi : BitVec 64 := 0x2F4B4E494C475245#64 -- `DOM_DRGLINK_A ^^^ 1`

/-- In-circuit 1-block 64-byte `TurboSHAKE12` (`domain = 0x1F`) returning 4 output words,
executed via an aligned 25-word `SP.perm` (`KeccakInPlaceCo`, proved hiding in `Standard128` ZK!). -/
def ts12Perm (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : SP (List Nat) := do
  let dom1F ← SP.const 0x1F#64
  let hi80 ← SP.const 0x8000000000000000#64
  let z ← SP.const 0#64
  let out ← SP.perm ([w0, w1, w2, w3, w4, w5, w6, w7, dom1F] ++ List.replicate 7 z ++ [hi80] ++ List.replicate 8 z)
  return out.take 4

/-- In-circuit 48-byte (`6`-word) salted `DRGLINK/BUS/v1` commitment matching
`ZoleanBusWitness::commit48()` in `panzk-zkvm/src/zolean.rs` bit-for-bit! -/
def drglinkCommit48SP (schema : Nat) (payload : List Nat) (salt : List Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let domA ← SP.const domDrglinkA
  let domB ← SP.const domDrglinkB
  let domA1 ← SP.const domDrglinkAHi
  let six ← SP.const 6#64
  let p0 := payload.getD 0 z
  let p1 := payload.getD 1 z
  let p2 := payload.getD 2 z
  let p3 := payload.getD 3 z
  let s0 := salt.getD 0 z
  let s1 := salt.getD 1 z
  let s2 := salt.getD 2 z
  let s3 := salt.getD 3 z
  let sh ← ts12Perm domA domB schema s0 s1 s2 s3 six
  let cLo ← ts12Perm (sh.getD 0 z) (sh.getD 1 z) (sh.getD 2 z) (sh.getD 3 z) p0 p1 p2 p3
  let x0 ← SP.xor p0 s0
  let x1 ← SP.xor p1 s1
  let x2 ← SP.xor p2 s2
  let x3 ← SP.xor p3 s3
  let cHi ← ts12Perm domA1 schema x0 x1 x2 x3 (cLo.getD 0 z) (cLo.getD 1 z)
  return cLo ++ (cHi.take 2)

/-- Region 1 of `dagPcdNodeBook` (`dag_pcd_parent_row`, `ncarry = 11`):
verifies `m >= 1` imported parent `DRGLINK/BUS/v1` 48-byte commitments in-circuit, checks strict
causal-epoch monotonicity (`parent_epoch < out_epoch`), accumulates parent balances with overflow
traps, and folds both public parent bus commitments and private parent payloads!
Per parent `i` (`7` cells = 14 words at `pParents + 7 * i`):
`[pay0_epoch, pay1_bal, pay2_state, pay3_cone, salt0, salt1, salt2, salt3, com0, com1, com2, com3, com4, com5]`. -/
def dagPcdParentRowSrc : SemSrc := SP.regionC 1 "dag_pcd_parent_row" 1 11 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const 1#64
  let idx ← SP.arg0
  let mParents ← SP.arg1
  let busAcc ← (List.range 4).mapM SP.carryIn
  let payAcc ← (List.range 4).mapM fun k => SP.carryIn (4 + k)
  let sumBal ← SP.carryIn 8
  let maxEpoch ← SP.carryIn 9
  let curParentCell ← SP.carryIn 10
  -- Note: `schema` is pinned globally in Region 0 and passed as `pay3_cone` check or fixed schema `0x445043445F5631` ("DPCD_V1").
  let schemaC ← SP.const 0x0044435044474144#64 -- "DAGPCD\x00"

  let pw ← readCells one curParentCell 7
  let pay := pw.take 4
  let salt := (pw.drop 4).take 4
  let claimedCom := (pw.drop 8).take 6

  let computedCom ← drglinkCommit48SP schemaC pay salt
  let badCom ← neqWords claimedCom computedCom

  let pEpoch := pay.getD 0 z
  let pBal := pay.getD 1 z
  let nextBal ← SP.add sumBal pBal
  let overflow ← SP.ltu nextBal sumBal
  SP.trapIf (← SP.or badCom overflow)

  let gtEpoch ← SP.ltu maxEpoch pEpoch
  let nextMaxEpoch ← SP.mux gtEpoch pEpoch maxEpoch

  let nextBusAcc ← ts12Perm (busAcc.getD 0 z) (busAcc.getD 1 z) (busAcc.getD 2 z) (busAcc.getD 3 z)
    (claimedCom.getD 0 z) (claimedCom.getD 1 z) (claimedCom.getD 2 z) (claimedCom.getD 3 z)
  let nextBusAcc2 ← ts12Perm (nextBusAcc.getD 0 z) (nextBusAcc.getD 1 z) (nextBusAcc.getD 2 z) (nextBusAcc.getD 3 z)
    (claimedCom.getD 4 z) (claimedCom.getD 5 z) idx schemaC
  let nextPayAcc ← ts12Perm (payAcc.getD 0 z) (payAcc.getD 1 z) (payAcc.getD 2 z) (payAcc.getD 3 z)
    (pay.getD 0 z) (pay.getD 1 z) (pay.getD 2 z) (pay.getD 3 z)

  let nextCell ← SP.addK curParentCell 7#64
  let idx1 ← SP.addK idx 1#64
  let more ← SP.ltu idx1 mParents
  let fin ← SP.isZero more
  let r ← SP.callNext more selfId idx1 mParents
    (nextBusAcc2 ++ nextPayAcc ++ [nextBal, nextMaxEpoch, nextCell])

  let pBus ← SP.hashAlloc fin (nextBusAcc2.getD 0 z) (nextBusAcc2.getD 1 z) (nextBusAcc2.getD 2 z) (nextBusAcc2.getD 3 z)
  let pPay ← SP.hashAlloc fin (nextPayAcc.getD 0 z) (nextPayAcc.getD 1 z) (nextPayAcc.getD 2 z) (nextPayAcc.getD 3 z)
  let pMeta ← SP.consAlloc fin nextBal nextMaxEpoch
  let pPair ← SP.consAlloc fin pBus pPay
  let pTop ← SP.consAlloc fin pPair pMeta
  SP.mux more r pTop

/-- Region 0 of `dagPcdNodeBook` (`dag_pcd_entry`):
Arena header:
* Cell `0..1` (`4` words): `[vkDomain, mParents, pParents, localDelta]`
* Cell `2..3` (`4` words): `localSecret[0..4]`
* Cell `4..5` (`4` words): `outPayload[0..4]` (`[outEpoch, outBal, outStateTag, outConeAcc]`)
* Cell `6..7` (`4` words): `exportSalt[0..4]`
* Cell `8..10` (`6` words): `claimedOutCommit48[0..6]`
* Cell `12..13` (`4` words, even cell `12`): `settled_root[0..4]` -/
def dagPcdEntrySrc : SemSrc := SP.region 0 "dag_pcd_entry" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let parentId ← SP.const 1#64
  let schemaC ← SP.const 0x0044435044474144#64
  let rootCell ← SP.const 12#64

  let h0 ← readCells one z 2
  let vkDomain := h0.getD 0 z
  let mParents := h0.getD 1 z
  let pParents := h0.getD 2 z
  let localDelta := h0.getD 3 z

  let localSecret ← readCells one (← SP.const 2#64) 2
  let outPay ← readCells one (← SP.const 4#64) 2
  let exportSalt ← readCells one (← SP.const 6#64) 2
  let claimedOutCom ← readCells one (← SP.const 8#64) 3

  let hasParents ← SP.neZero mParents
  let topPtr ← SP.callC hasParents parentId z mParents
    ([z, z, z, z, z, z, z, z, z, z, pParents])
  let (pairPtr, metaPtr) ← SP.consRead hasParents topPtr
  let (pBus, pPay) ← SP.consRead hasParents pairPtr
  let (b0, b1, b2, b3) ← SP.hashRead hasParents pBus
  let (pa0, pa1, pa2, pa3) ← SP.hashRead hasParents pPay
  let (sumBal, maxEpoch) ← SP.consRead hasParents metaPtr

  -- Local compliance predicate `Φ`:
  -- 1. `outEpoch == (if m == 0 then 0 else maxEpoch + 1)` (with 64-bit unsigned overflow trap!)
  let incEpoch ← SP.addK maxEpoch 1#64
  let epochOverflow ← SP.and hasParents (← SP.isZero incEpoch)
  let wantEpoch ← SP.mux hasParents incEpoch z
  -- 2. `outBal == sumBal + localDelta` (no 64-bit unsigned overflow)
  let wantBal ← SP.add sumBal localDelta
  let balOverflow ← SP.ltu wantBal sumBal
  -- 3. `outStateTag` folds all 4 `localSecret[0..4]` words before binding `pa0..pa3`
  let secFold ← ts12Perm vkDomain
    (localSecret.getD 0 z) (localSecret.getD 1 z) (localSecret.getD 2 z) (localSecret.getD 3 z) z z z
  let stDig ← ts12Perm vkDomain pa0 pa1 pa2 pa3
    (secFold.getD 0 z) (secFold.getD 1 z) (secFold.getD 2 z)
  let wantStateTag := stDig.getD 0 z
  -- 4. `outConeAcc == ts12Perm(vkDomain, mParents, b0..b3, wantEpoch, wantStateTag)[0]`
  let coneDig ← ts12Perm vkDomain mParents b0 b1 b2 b3 wantEpoch wantStateTag
  let wantConeAcc := coneDig.getD 0 z

  let badPhi ← neqWords outPay [wantEpoch, wantBal, wantStateTag, wantConeAcc]

  -- Salted 48-byte `DRGLINK/BUS/v1` `Export` commitment check
  let outCom ← drglinkCommit48SP schemaC outPay exportSalt
  let badOutCom ← neqWords claimedOutCom outCom

  -- Public `settled_root` binding `(vkDomain, mParents, parentBusFold[0..4], outCom[0..6])`
  let rLo ← ts12Perm vkDomain mParents b0 b1 b2 b3 (outCom.getD 0 z) (outCom.getD 1 z)
  let expectedRoot ← ts12Perm (rLo.getD 0 z) (rLo.getD 1 z) (rLo.getD 2 z) (rLo.getD 3 z)
    (outCom.getD 2 z) (outCom.getD 3 z) (outCom.getD 4 z) (outCom.getD 5 z)
  let claimedRoot ← readCells one rootCell 2
  let badRoot ← neqWords claimedRoot expectedRoot

  SP.trapIf (← orAll [epochOverflow, balOverflow, badPhi, badOutCom, badRoot])
  return rootCell

/-- Universal causal-cone DAG PCD compliance & `DRGLINK/BUS/v1` commitment book. -/
def dagPcdNodeBook : SemBook :=
  { name := "dag_pcd_node"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [dagPcdEntrySrc, dagPcdParentRowSrc] }

/-- Horizontal Megacircuit continuation shard book (`megacircuit_shard`):
Hashes ordered `ingress` and `egress` capability sequences into `settled_root` alongside `envRoot`,
and connects `shard_ingress_row -> shard_step_row -> shard_egress_row` via two zero-column `ChannelCo`s. -/
def shardIngressRowSrc : SemSrc := SP.regionC 1 "shard_ingress_row" 1 6 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let selfId ← SP.const 1#64
  let capId ← SP.arg0; let stateVal ← SP.arg1
  let ingAcc ← (List.range 4).mapM SP.carryIn
  let idx ← SP.carryIn 4; let nextCell ← SP.carryIn 5
  let nextAcc ← ts12Perm (ingAcc.getD 0 z) (ingAcc.getD 1 z) (ingAcc.getD 2 z) (ingAcc.getD 3 z)
    capId stateVal idx (← SP.const 0x11#64)
  let (rem, ptr) ← SP.consRead one nextCell
  let more ← SP.neZero rem; let fin ← SP.isZero more
  let (nextCap, nextVal) ← SP.consRead more ptr
  let nextMeta ← SP.addK ptr 1#64; let idx1 ← SP.addK idx 1#64
  let r ← SP.callNext more selfId nextCap nextVal (nextAcc ++ [idx1, nextMeta])
  let hPtr ← SP.hashAlloc fin (nextAcc.getD 0 z) (nextAcc.getD 1 z) (nextAcc.getD 2 z) (nextAcc.getD 3 z)
  let pOut ← SP.consAlloc fin hPtr idx1
  SP.mux more r pOut

def shardStepRowSrc : SemSrc := SP.regionC 2 "shard_step_row" 1 11 do
  let one ← SP.const 1#64; let z ← SP.const 0#64
  let selfId ← SP.const 2#64; let egressId ← SP.const 3#64; let ingSinkId ← SP.const 4#64
  let capId ← SP.arg0; let stateVal ← SP.arg1
  let env ← (List.range 4).mapM SP.carryIn
  let egrAcc ← (List.range 4).mapM fun k => SP.carryIn (4 + k)
  let egrIdx ← SP.carryIn 8; let isIngStart ← SP.carryIn 9; let nextCell ← SP.carryIn 10

  let _ ← SP.call isIngStart ingSinkId capId stateVal
  let dig ← ts12Perm (env.getD 0 z) (env.getD 1 z) (env.getD 2 z) (env.getD 3 z) capId stateVal one z
  let outVal := dig.getD 0 z

  let (flags, ptr) ← SP.consRead one nextCell
  let isEgress ← SP.bit0 flags
  let hasNext ← SP.neZero (← SP.shr flags 1)
  let contHere ← SP.isZero isEgress

  let _ ← SP.call isEgress egressId capId outVal
  let egrDig ← ts12Perm (egrAcc.getD 0 z) (egrAcc.getD 1 z) (egrAcc.getD 2 z) (egrAcc.getD 3 z)
    capId outVal egrIdx (← SP.const 0x22#64)
  let nextEgrAcc ← (List.range 4).mapM fun k => SP.mux isEgress (egrDig.getD k z) (egrAcc.getD k z)
  let nextEgrIdx ← SP.mux isEgress (← SP.addK egrIdx 1#64) egrIdx

  let (nextCap, nextVal) ← SP.consRead hasNext ptr
  let badHandoff ← SP.and (← SP.and contHere hasNext) (← neqWords [capId, outVal] [nextCap, nextVal])
  let badTerminal ← SP.and contHere (← SP.isZero hasNext)
  SP.trapIf (← SP.or badHandoff badTerminal)

  let nextIngStart ← SP.mux isEgress one z
  let nextMeta ← SP.addK ptr 1#64; let fin ← SP.isZero hasNext
  let r ← SP.callNext hasNext selfId nextCap nextVal
    (env ++ nextEgrAcc ++ [nextEgrIdx, nextIngStart, nextMeta])
  let ePtr ← SP.hashAlloc fin (nextEgrAcc.getD 0 z) (nextEgrAcc.getD 1 z) (nextEgrAcc.getD 2 z) (nextEgrAcc.getD 3 z)
  SP.mux hasNext r ePtr

def shardEgressRowSrc : SemSrc := SP.region 3 "shard_egress_row" 1 do
  let _ ← SP.arg0; SP.arg1

def shardIngressSinkSrc : SemSrc := SP.region 4 "shard_ingress_sink" 1 do
  let _ ← SP.arg0; SP.arg1

def shardEntrySrc : SemSrc := SP.region 0 "shard_entry" 1 do
  let one ← SP.const 1#64; let z ← SP.const 0#64
  let ingId ← SP.const 1#64; let stepId ← SP.const 2#64; let rootCell ← SP.const 6#64
  let h0 ← readCells one z 2
  let shardIdx := h0.getD 0 z; let pIngress := h0.getD 1 z
  let pStep := h0.getD 2 z; let nIngress := h0.getD 3 z
  let envRoot ← readCells one (← SP.const 2#64) 3

  let hasIng ← SP.neZero nIngress
  let (ingCap0, ingVal0) ← SP.consRead one pIngress
  let ingOut ← SP.callC one ingId ingCap0 ingVal0 [z, z, z, z, z, ← SP.addK pIngress 1#64]
  let (ingDigPtr, ingCount) ← SP.consRead one ingOut
  let (id0, id1, id2, id3) ← SP.hashRead one ingDigPtr

  let (stepCap0, stepVal0) ← SP.consRead one pStep
  let egrDigPtr ← SP.callC one stepId stepCap0 stepVal0
    [envRoot.getD 0 z, envRoot.getD 1 z, envRoot.getD 2 z, envRoot.getD 3 z,
     z, z, z, z, z, one, ← SP.addK pStep 1#64]
  let (ed0, ed1, ed2, ed3) ← SP.hashRead one egrDigPtr

  let envDig ← ts12Perm shardIdx nIngress
    (envRoot.getD 0 z) (envRoot.getD 1 z) (envRoot.getD 2 z) (envRoot.getD 3 z)
    (envRoot.getD 4 z) (envRoot.getD 5 z)
  let ioDig ← ts12Perm id0 id1 id2 id3 ed0 ed1 ed2 ed3
  let expectedRoot ← ts12Perm (envDig.getD 0 z) (envDig.getD 1 z) (envDig.getD 2 z) (envDig.getD 3 z)
    (ioDig.getD 0 z) (ioDig.getD 1 z) (ioDig.getD 2 z) (ioDig.getD 3 z)
  let claimedRoot ← readCells one rootCell 2
  SP.trapIf (← orAll [← SP.isZero hasIng, ← neqWords [ingCount] [nIngress], ← neqWords claimedRoot expectedRoot])
  return rootCell

/-- Horizontal Megacircuit continuation shard book (`megacircuit_shard`). -/
def megacircuitShardBook : SemBook :=
  { name := "megacircuit_shard"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [shardEntrySrc, shardIngressRowSrc, shardStepRowSrc, shardEgressRowSrc, shardIngressSinkSrc] }

/-- Emit `dag_pcd_node.sembook` and `megacircuit_shard.sembook` to `outDir`. -/
def emitDagPcdAndMegacircuitArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for (fname, book) in [("dag_pcd_node.sembook", dagPcdNodeBook),
      ("megacircuit_shard.sembook", megacircuitShardBook)] do
    IO.FS.writeBinFile s!"{outDir}/{fname}" (encodeSemBook book)
    IO.println s!"EMIT {fname}: regions={book.regions.length}"
    for rg in book.regions do
      IO.println s!"  region {rg.src.name}: words={rg.circuit.numWords}, andRows={rg.circuit.andRows.length}, effects={rg.effects.length}"

end PanZk.Zkvm.DagPcdAndMegacircuit
