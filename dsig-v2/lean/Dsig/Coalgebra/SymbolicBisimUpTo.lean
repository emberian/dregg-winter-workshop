import Dsig.Coalgebra.BisimUpTo

/-!
# `Dsig.Coalgebra.SymbolicBisimUpTo` — Symbolic 64-Bit `BisimUpTo` Upgrade Gate

Lifts `Dsig.Coalgebra.BisimUpTo` from finite explicit edge lists (`edges : List (E × S)`) to
symbolic (potentially infinite-state) 64-bit word transition systems (`WordMachine`), enabling
stateful `Bushel` self-upgrades (`new_vk ≤ᶠ floor_spec`) even when the upgraded machine refactors
its internal state representation (`S_new ≠ S_old`, e.g. splitting a single 64-bit balance word
into `(hot, cold)` sub-balances).

## Main constructions and theorems

1. **Symbolic transition systems (`SymMachine`, `DetSymMachine`, `WordMachine`)**:
   - `Word64 := BitVec 64`, `WordState := Array Word64`, `WordOp := Array Word64`,
     `WordObs := Array Word64`.
   - Supports both deterministic `step : S → Op → Option (S × Obs)` and relational
     `stepRel : S → Op → S → Obs → Prop` semantics.
2. **Symbolic simulation-up-to-preorder (`SymbolicSimCert`)**:
   - Generalizes `BisimUpTo.simulation_up_to_preorder` from finite generator lists to arbitrary
     symbolic generating relations `gen : U → U → Prop` on `U = Sum S_new S_old`, equipped with
     symbolic transitivity cuts (`SymbolicCut`) whose soundness discharges into `ReflTransGen gen`.
   - `SymbolicSimCert.ofDetCoupling`: direct constructor from a coupling invariant
     `R : S_new → S_old → Prop` with proof obligation
     `∀ s_new s_old op s_new' obs, R s_new s_old → Step_new s_new op = some (s_new', obs) → ∃ s_old', Step_old s_old op = some (s_old', obs) ∧ SymClosure (liftCoupling R) (.inl s_new') (.inr s_old')`.
   - `SymbolicSimCert.trans`: upgrades compose transitively (`v2 ≤ᶠ v1 ≤ᶠ floor ⟹ v2 ≤ᶠ floor`).
3. **Non-regressive safety floor preservation (`symbolicSim_preserves_safety_floor`,
   `new_refines_old_nonregressive`)**:
   - For ANY trace safety floor `Φ : ObsTrace Op Obs → Prop`, if `old` satisfies `Φ` across all
     adversarial operation sequences `ops`, then `new` satisfies `Φ` across all `ops`.
   - Also transports ANY state invariant / floor `F_old : S_old → Prop` along the coupling closure
     to every reachable `new` state (`symbolicSim_transports_state_floor`).
4. **64-bit stateful vault upgrade + escalating falsifiers**:
   - `splitVault_refines_oldVault`: proves that refactoring a 1-word 64-bit vault `#[bal]` into a
     2-word split vault `#[hot, cold]` with overflow guard `hot.toNat + cold.toNat < 2^64`,
     `hot + cold = bal`, spend cap `spend ≤ limit`, and internal `cold → hot` rebalance refines
     `oldVaultMachine` and preserves the Polis safety floor across all adversarial action sequences.
   - `splitVault_refines_oldVault_with_cut`: constructs an up-to-cuts certificate whose cross-side
     generators contain ONLY canonical `#[bal, 0] ~ #[bal]` pairs, discharging non-canonical
     post-deposit states `#[bal, amt]` through the symbolic transitivity cut `vaultRebalanceCut`.
   - `escalating_64bit_vault_upgrade_refused`: proves that BOTH raising `limit` by `+1` AND
     dropping the 64-bit deposit overflow guard (allowing `u64` wraparound) admit NO valid
     `SymbolicSimCert` (`SymbolicSimCert ... → False`).
-/

namespace Dsig.Coalgebra

open Dsig.Piop
set_option autoImplicit false

/-! ## 1. Symbolic Transition Systems & 64-Bit `WordMachine` -/

abbrev Word64 := BitVec 64
abbrev WordState := Array Word64
abbrev WordOp := Array Word64
abbrev WordObs := Array Word64

/-- Observable execution trace: sequence of `(operation, observation)` pairs. -/
abbrev ObsTrace (Op Obs : Type) := List (Op × Obs)

/-- Relational symbolic transition system with carrier `S`, action space `Op`, and observations `Obs`. -/
structure SymMachine (S Op Obs : Type) where
  initial : S
  stepRel : S → Op → S → Obs → Prop

/-- Deterministic symbolic transition system (`step : S → Op → Option (S × Obs)`). -/
structure DetSymMachine (S Op Obs : Type) where
  initial : S
  step : S → Op → Option (S × Obs)

/-- Lift a deterministic symbolic transition system into a relational `SymMachine`. -/
def DetSymMachine.toSymMachine {S Op Obs : Type} (m : DetSymMachine S Op Obs) :
    SymMachine S Op Obs where
  initial := m.initial
  stepRel s op s' obs := m.step s op = some (s', obs)

/-- Canonical symbolic 64-bit word transition system over `Array Word64` states and operations.
    Distinct `WordMachine` versions may use different state arities (e.g. `1` word vs `2` words). -/
structure WordMachine (Obs : Type := WordObs) where
  stateArity : Nat
  opArity : Nat
  initial : WordState
  step : WordState → WordOp → Option (WordState × Obs)

/-- View a `WordMachine` as a deterministic symbolic transition system. -/
def WordMachine.toDet {Obs : Type} (m : WordMachine Obs) : DetSymMachine WordState WordOp Obs where
  initial := m.initial
  step := m.step

/-- View a `WordMachine` as a relational symbolic transition system. -/
def WordMachine.toSym {Obs : Type} (m : WordMachine Obs) : SymMachine WordState WordOp Obs :=
  m.toDet.toSymMachine

/-- Deterministic multi-step execution over an adversarial sequence of operations. -/
def DetSymMachine.exec {S Op Obs : Type} (m : DetSymMachine S Op Obs) :
    S → List Op → Option (S × ObsTrace Op Obs)
  | s, [] => some (s, [])
  | s, op :: ops =>
    match m.step s op with
    | none => none
    | some (s', obs) =>
      match m.exec s' ops with
      | none => none
      | some (sFinal, tr) => some (sFinal, (op, obs) :: tr)

/-- Deterministic multi-step execution for a `WordMachine`. -/
def WordMachine.exec {Obs : Type} (m : WordMachine Obs) :
    WordState → List WordOp → Option (WordState × ObsTrace WordOp Obs) :=
  m.toDet.exec

/-- Relational multi-step trace admissibility for `SymMachine`. -/
inductive SymMachine.AdmitsTrace {S Op Obs : Type} (m : SymMachine S Op Obs) :
    S → ObsTrace Op Obs → S → Prop where
  | nil (s : S) : m.AdmitsTrace s [] s
  | cons {s s' sFinal : S} {op : Op} {obs : Obs} {tr : ObsTrace Op Obs} :
      m.stepRel s op s' obs → m.AdmitsTrace s' tr sFinal →
      m.AdmitsTrace s ((op, obs) :: tr) sFinal

/-- Action sequence underlying an observable trace. -/
def traceOps {Op Obs : Type} (tr : ObsTrace Op Obs) : List Op :=
  tr.map Prod.fst

/-- Exact bridge between deterministic `exec` and relational `AdmitsTrace`. -/
theorem DetSymMachine.exec_eq_some_iff_admitsTrace {S Op Obs : Type}
    (m : DetSymMachine S Op Obs) (s sFinal : S) (ops : List Op) (tr : ObsTrace Op Obs) :
    m.exec s ops = some (sFinal, tr) ↔ m.toSymMachine.AdmitsTrace s tr sFinal ∧ traceOps tr = ops := by
  induction ops generalizing s tr with
  | nil =>
    constructor
    · intro h
      simp only [DetSymMachine.exec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨.nil s, rfl⟩
    · rintro ⟨hadm, hops⟩
      cases hadm with
      | nil => rfl
      | cons _ _ => simp [traceOps] at hops
  | cons op ops ih =>
    constructor
    · intro h
      unfold DetSymMachine.exec at h
      cases hs : m.step s op with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨s', obs⟩
        simp only [hs] at h
        cases he : m.exec s' ops with
        | none => simp [he] at h
        | some finalPair =>
          rcases finalPair with ⟨sf, tr'⟩
          simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hadm', hops'⟩ := (ih s' tr').mp he
          exact ⟨.cons hs hadm', by unfold traceOps at hops' ⊢; simp [hops']⟩
    · rintro ⟨hadm, hops⟩
      cases hadm with
      | nil => simp [traceOps] at hops
      | @cons _ s' _ op' obs tr' hstep htail =>
        simp only [traceOps, List.map_cons, List.cons.injEq] at hops
        rcases hops with ⟨hopEq, hops'⟩
        subst hopEq
        have he := (ih s' tr').mpr ⟨htail, hops'⟩
        unfold DetSymMachine.exec
        change (match m.step s op' with
          | none => none
          | some (s', obs) =>
            match m.exec s' ops with
            | none => none
            | some (sFinal, tr) => some (sFinal, (op', obs) :: tr)) = some (sFinal, (op', obs) :: tr')
        rw [hstep]
        dsimp only
        rw [he]

/-! ## 2. Symbolic Preorder Lifting & Up-To-Cuts Machinery -/

/-- Symbolic observation functor: a relation from operations to successor states and observations. -/
abbrev SymView (Op Obs U : Type) := Op → U → Obs → Prop

/-- Disjoint union transition relation for two symbolic machines with independent state carriers. -/
def unionSymStep {S T Op Obs : Type} (newM : SymMachine S Op Obs) (oldM : SymMachine T Op Obs) :
    Sum S T → SymView Op Obs (Sum S T)
  | .inl s, op, .inl s', obs => newM.stepRel s op s' obs
  | .inr t, op, .inr t', obs => oldM.stepRel t op t' obs
  | .inl _, _, .inr _, _ => False
  | .inr _, _, .inl _, _ => False

/-- Preorder lifting for the symbolic transition functor `SymView Op Obs`. -/
def symStepLifting (Op Obs : Type) : PreorderLifting (SymView Op Obs) where
  lift r v₁ v₂ := ∀ op x' obs, v₁ op x' obs → ∃ y', v₂ op y' obs ∧ r x' y'
  refl hr _ _ x' _ hx' := ⟨x', hx', hr x'⟩
  trans hr _ _ _ h₁ h₂ op x' obs hx' := by
    obtain ⟨y', hy', hxy⟩ := h₁ op x' obs hx'
    obtain ⟨z', hz', hyz⟩ := h₂ op y' obs hy'
    exact ⟨z', hz', hr x' y' z' hxy hyz⟩

/-- Symbolic reflexive-transitive closure of a generating relation `gen : U → U → Prop`. -/
abbrev SymClosure {U : Type} (gen : U → U → Prop) : U → U → Prop :=
  ReflTransGen gen

/-- General symbolic simulation-up-to-preorder theorem: lifts `BisimUpTo.simulation_up_to_preorder`
    from finite generator lists to arbitrary symbolic relations `gen : U → U → Prop`. -/
theorem symbolic_simulation_up_to_preorder {F : Type → Type} {U : Type}
    (L : PreorderLifting F) (out : U → F U) (gen : U → U → Prop)
    (hGen : ∀ x y, gen x y → L.lift (SymClosure gen) (out x) (out y)) :
    ∀ x y, SymClosure gen x y → L.lift (SymClosure gen) (out x) (out y) := by
  intro x y path
  induction path with
  | refl x => exact L.refl ReflTransGen.refl _
  | head edge _ ih =>
    exact L.trans (fun _ _ _ => ReflTransGen.trans) _ _ _ (hGen _ _ edge) ih

/-- A symbolic transitivity cut over carrier `U`: a derived symbolic relation `rel` justified by
    embedding into `SymClosure gen` (for instance by composing two already-derived relations). -/
structure SymbolicCut (U : Type) (gen : U → U → Prop) where
  rel : U → U → Prop
  sound : ∀ x z, rel x z → SymClosure gen x z

/-- Construct a symbolic transitivity cut directly from two relations already in `SymClosure gen`. -/
def SymbolicCut.ofCompose {U : Type} {gen : U → U → Prop}
    (r₁ r₂ : U → U → Prop)
    (h₁ : ∀ x y, r₁ x y → SymClosure gen x y)
    (h₂ : ∀ y z, r₂ y z → SymClosure gen y z) :
    SymbolicCut U gen where
  rel x z := ∃ y, r₁ x y ∧ r₂ y z
  sound := fun _ _ ⟨_, hxy, hyz⟩ => (h₁ _ _ hxy).trans (h₂ _ _ hyz)

/-- Relations directly available to a symbolic up-to-cuts proof obligation:
    identity, a generator in `gen`, or any verified cut in `cuts`. -/
def KnownSymRel {U : Type} (gen : U → U → Prop) (cuts : List (SymbolicCut U gen))
    (x y : U) : Prop :=
  x = y ∨ gen x y ∨ ∃ c ∈ cuts, c.rel x y

theorem knownSymRel_sound {U : Type} {gen : U → U → Prop} {cuts : List (SymbolicCut U gen)}
    {x y : U} (h : KnownSymRel gen cuts x y) : SymClosure gen x y := by
  rcases h with rfl | hgen | ⟨c, _, hc⟩
  · exact .refl _
  · exact .head hgen (.refl _)
  · exact c.sound _ _ hc

/-! ## 3. `SymbolicSimCert` & Non-Regressive Safety Floor Preservation -/

/-- **Symbolic Simulation-Up-To Preorder Certificate** (`newM ≤ᶠ oldM`):
    certifies that every step of `newM` is matched by an observation-equivalent step of `oldM`
    modulo the reflexive-transitive closure `SymClosure gen` (discharged via `gen` and symbolic
    transitivity `cuts`), even when `S_new` and `S_old` have completely different representations. -/
structure SymbolicSimCert {S_new S_old Op Obs : Type}
    (newM : SymMachine S_new Op Obs) (oldM : SymMachine S_old Op Obs) where
  /-- Generating preorder relation on the disjoint union `Sum S_new S_old` (carries the cross-side
      coupling invariant `R(s_new, s_old)` and optional intra-carrier normalization generators). -/
  gen : Sum S_new S_old → Sum S_new S_old → Prop
  /-- Optional verified symbolic transitivity cuts derived from `gen`. -/
  cuts : List (SymbolicCut (Sum S_new S_old) gen) := []
  /-- The initial state pair `(newM.initial, oldM.initial)` lies in `KnownSymRel gen cuts`. -/
  init_related : KnownSymRel gen cuts (.inl newM.initial) (.inr oldM.initial)
  /-- One-step symbolic progress obligation at every generator pair `(u, v) ∈ gen`, allowing the
      successor pair to be discharged up to `SymClosure gen`. -/
  step_obligation :
    ∀ u v, gen u v →
      ∀ op u' obs, unionSymStep newM oldM u op u' obs →
        ∃ v', unionSymStep newM oldM v op v' obs ∧ SymClosure gen u' v'

/-- Convenience constructor when `step_obligation` lands in `KnownSymRel gen cuts` directly
    (mirroring finite `BisimUpTo.checkUpTo` where every obligation is discharged by identity,
    a generator, or a declared transitivity cut). -/
def SymbolicSimCert.ofCuts {S_new S_old Op Obs : Type}
    {newM : SymMachine S_new Op Obs} {oldM : SymMachine S_old Op Obs}
    (gen : Sum S_new S_old → Sum S_new S_old → Prop)
    (cuts : List (SymbolicCut (Sum S_new S_old) gen))
    (init_related : KnownSymRel gen cuts (.inl newM.initial) (.inr oldM.initial))
    (step_known :
      ∀ u v, gen u v →
        ∀ op u' obs, unionSymStep newM oldM u op u' obs →
          ∃ v', unionSymStep newM oldM v op v' obs ∧ KnownSymRel gen cuts u' v') :
    SymbolicSimCert newM oldM where
  gen := gen
  cuts := cuts
  init_related := init_related
  step_obligation := fun u v huv op u' obs hu' => by
    obtain ⟨v', hv', hk⟩ := step_known u v huv op u' obs hu'
    exact ⟨v', hv', knownSymRel_sound hk⟩

/-- Lift a cross-carrier coupling relation `R : S_new → S_old → Prop` into `Sum S_new S_old`. -/
def liftCoupling {S_new S_old : Type} (R : S_new → S_old → Prop) :
    Sum S_new S_old → Sum S_new S_old → Prop
  | .inl s, .inr t => R s t
  | _, _ => False

/-- A single cross-carrier coupling edge embeds into `SymClosure (liftCoupling R)`. -/
theorem liftCoupling_step {S_new S_old : Type} {R : S_new → S_old → Prop}
    {s : S_new} {t : S_old} (h : R s t) :
    SymClosure (liftCoupling R) (.inl s) (.inr t) :=
  ReflTransGen.head (b := Sum.inr t) (show liftCoupling R (.inl s) (.inr t) from h)
    (ReflTransGen.refl (Sum.inr t))

/-- Any path in `SymClosure (liftCoupling R)` from `.inl s` to `.inr t` collapses to a single
    coupling witness `R s t`. -/
theorem liftCoupling_closure_elim {S_new S_old : Type} {R : S_new → S_old → Prop}
    {s : S_new} {t : S_old} (h : SymClosure (liftCoupling R) (.inl s) (.inr t)) :
    R s t := by
  cases h with
  | @head _ mid _ hEdge hRest =>
    cases mid with
    | inl _ => cases hEdge
    | inr t' =>
      cases hRest with
      | refl => exact hEdge
      | @head _ mid2 _ hBad _ => cases mid2 <;> cases hBad

/-- Direct deterministic constructor from a coupling invariant `R : S_new → S_old → Prop` with
    proof obligation
    `∀ s_new s_old op s_new' obs, R s_new s_old → Step_new s_new op = some (s_new', obs) → ∃ s_old', Step_old s_old op = some (s_old', obs) ∧ SymClosure (liftCoupling R) (.inl s_new') (.inr s_old')`. -/
def SymbolicSimCert.ofDetCoupling {S_new S_old Op Obs : Type}
    (newM : DetSymMachine S_new Op Obs) (oldM : DetSymMachine S_old Op Obs)
    (R : S_new → S_old → Prop)
    (hInit : R newM.initial oldM.initial)
    (hStep :
      ∀ s_new s_old op s_new' obs,
        R s_new s_old →
        newM.step s_new op = some (s_new', obs) →
        ∃ s_old', oldM.step s_old op = some (s_old', obs) ∧
          SymClosure (liftCoupling R) (.inl s_new') (.inr s_old')) :
    SymbolicSimCert newM.toSymMachine oldM.toSymMachine where
  gen := liftCoupling R
  cuts := []
  init_related := Or.inr (Or.inl hInit)
  step_obligation := by
    intro u v huv op u' obs hu'
    cases u with
    | inr _ => cases huv
    | inl s_new =>
      cases v with
      | inl _ => cases huv
      | inr s_old =>
        cases u' with
        | inr _ => cases hu'
        | inl s_new' =>
          obtain ⟨s_old', hOld, hClos⟩ := hStep s_new s_old op s_new' obs huv hu'
          exact ⟨.inr s_old', hOld, hClos⟩

/-- Every pair in `SymClosure cert.gen` satisfies symbolic one-step progress. -/
theorem SymbolicSimCert.closure_progress {S_new S_old Op Obs : Type}
    {newM : SymMachine S_new Op Obs} {oldM : SymMachine S_old Op Obs}
    (cert : SymbolicSimCert newM oldM) :
    ∀ u v, SymClosure cert.gen u v →
      (symStepLifting Op Obs).lift (SymClosure cert.gen)
        (unionSymStep newM oldM u) (unionSymStep newM oldM v) :=
  symbolic_simulation_up_to_preorder (symStepLifting Op Obs)
    (unionSymStep newM oldM) cert.gen cert.step_obligation

/-- Extract a two-carrier simulation relation `R_clos s_new s_old := SymClosure cert.gen (.inl s_new) (.inr s_old)`. -/
theorem SymbolicSimCert.implies_simulation {S_new S_old Op Obs : Type}
    {newM : SymMachine S_new Op Obs} {oldM : SymMachine S_old Op Obs}
    (cert : SymbolicSimCert newM oldM) :
    let R : S_new → S_old → Prop := fun s t => SymClosure cert.gen (.inl s) (.inr t)
    R newM.initial oldM.initial ∧
    ∀ s t, R s t → ∀ op s' obs, newM.stepRel s op s' obs →
      ∃ t', oldM.stepRel t op t' obs ∧ R s' t' := by
  refine ⟨knownSymRel_sound cert.init_related, ?_⟩
  intro s t hst op s' obs hstep
  obtain ⟨v', hv', hrel⟩ := cert.closure_progress (.inl s) (.inr t) hst op (.inl s') obs hstep
  cases v' with
  | inl _ => cases hv'
  | inr t' => exact ⟨t', hv', hrel⟩

/-- Multi-step relational simulation: every finite observable trace admitted by `newM` from `s`
    is matched by `oldM` from `t` with final states still coupled in `SymClosure cert.gen`. -/
theorem SymbolicSimCert.simulates_trace {S_new S_old Op Obs : Type}
    {newM : SymMachine S_new Op Obs} {oldM : SymMachine S_old Op Obs}
    (cert : SymbolicSimCert newM oldM) :
    ∀ {s sFinal : S_new} {t : S_old} {tr : ObsTrace Op Obs},
      SymClosure cert.gen (.inl s) (.inr t) →
      newM.AdmitsTrace s tr sFinal →
      ∃ tFinal, oldM.AdmitsTrace t tr tFinal ∧ SymClosure cert.gen (.inl sFinal) (.inr tFinal) := by
  intro s sFinal t tr hst hadm
  obtain ⟨_, hStep⟩ := cert.implies_simulation
  induction hadm generalizing t with
  | nil s => exact ⟨t, .nil t, hst⟩
  | @cons s s' sFinal op obs tr' h1 _ ih =>
    obtain ⟨t', ht', hrel'⟩ := hStep s t hst op s' obs h1
    obtain ⟨tFinal, htail, hfin⟩ := ih hrel'
    exact ⟨tFinal, .cons ht' htail, hfin⟩

/-- **Trace Safety Floor Preservation (`symbolicSim_preserves_safety_floor`)**:
    For ANY Polis observable-trace safety floor `Φ : ObsTrace Op Obs → Prop`, if `oldM`
    satisfies `Φ` on every trace it admits (across all adversarial action sequences), then `newM`
    satisfies `Φ` on every trace it admits. -/
theorem symbolicSim_preserves_safety_floor {S_new S_old Op Obs : Type}
    {newM : SymMachine S_new Op Obs} {oldM : SymMachine S_old Op Obs}
    (cert : SymbolicSimCert newM oldM)
    (Φ : ObsTrace Op Obs → Prop)
    (hOldFloor : ∀ tr s_old, oldM.AdmitsTrace oldM.initial tr s_old → Φ tr) :
    ∀ tr s_new, newM.AdmitsTrace newM.initial tr s_new → Φ tr := by
  intro tr s_new hNew
  obtain ⟨s_old, hOld, _⟩ := cert.simulates_trace (knownSymRel_sound cert.init_related) hNew
  exact hOldFloor tr s_old hOld

/-- **Deterministic Non-Regressive Refinement (`new_refines_old_nonregressive`)**:
    For deterministic symbolic machines (including `WordMachine`) and ANY Polis safety floor
    `Φ : ObsTrace Op Obs → Prop` + state floor `F_old : S_old → Prop`, if `oldM` satisfies `Φ`
    and `F_old` for ALL adversarial action sequences `ops : List Op`, then for ALL adversarial
    action sequences `ops : List Op`, any accepting run of `newM`:
    1. produces an observable trace `tr` admitted by `oldM` on the exact same `ops`,
    2. satisfies `Φ tr`, AND
    3. reaches a final state `s_new` coupled via `SymClosure cert.gen` to an `oldM`-reachable state
       satisfying `F_old`. -/
theorem new_refines_old_nonregressive {S_new S_old Op Obs : Type}
    {newM : DetSymMachine S_new Op Obs} {oldM : DetSymMachine S_old Op Obs}
    (cert : SymbolicSimCert newM.toSymMachine oldM.toSymMachine)
    (Φ : ObsTrace Op Obs → Prop)
    (F_old : S_old → Prop)
    (hOldFloor :
      ∀ ops s_old tr, oldM.exec oldM.initial ops = some (s_old, tr) → Φ tr ∧ F_old s_old) :
    ∀ ops s_new tr, newM.exec newM.initial ops = some (s_new, tr) →
      Φ tr ∧
      ∃ s_old, oldM.exec oldM.initial ops = some (s_old, tr) ∧
        SymClosure cert.gen (.inl s_new) (.inr s_old) ∧ F_old s_old := by
  intro ops s_new tr hExecNew
  obtain ⟨hAdmNew, hOps⟩ :=
    (DetSymMachine.exec_eq_some_iff_admitsTrace newM newM.initial s_new ops tr).mp hExecNew
  obtain ⟨s_old, hAdmOld, hCoupled⟩ :=
    cert.simulates_trace (knownSymRel_sound cert.init_related) hAdmNew
  have hExecOld : oldM.exec oldM.initial ops = some (s_old, tr) :=
    (DetSymMachine.exec_eq_some_iff_admitsTrace oldM oldM.initial s_old ops tr).mpr ⟨hAdmOld, hOps⟩
  obtain ⟨hPhi, hF⟩ := hOldFloor ops s_old tr hExecOld
  exact ⟨hPhi, s_old, hExecOld, hCoupled, hF⟩

/-- Transported state floor on `S_new`: a new state satisfies `TransportedFloor cert F_old`
    when it is coupled in `SymClosure cert.gen` to an old state satisfying `F_old`. -/
def TransportedFloor {S_new S_old Op Obs : Type}
    {newM : SymMachine S_new Op Obs} {oldM : SymMachine S_old Op Obs}
    (cert : SymbolicSimCert newM oldM) (F_old : S_old → Prop) (s_new : S_new) : Prop :=
  ∃ s_old, SymClosure cert.gen (.inl s_new) (.inr s_old) ∧ F_old s_old

/-- State-floor transport theorem for relational symbolic transition systems. -/
theorem symbolicSim_transports_state_floor {S_new S_old Op Obs : Type}
    {newM : SymMachine S_new Op Obs} {oldM : SymMachine S_old Op Obs}
    (cert : SymbolicSimCert newM oldM)
    (F_old : S_old → Prop)
    (hOldInv : ∀ tr s_old, oldM.AdmitsTrace oldM.initial tr s_old → F_old s_old) :
    ∀ tr s_new, newM.AdmitsTrace newM.initial tr s_new → TransportedFloor cert F_old s_new := by
  intro tr s_new hNew
  obtain ⟨s_old, hOld, hCoupled⟩ := cert.simulates_trace (knownSymRel_sound cert.init_related) hNew
  exact ⟨s_old, hCoupled, hOldInv tr s_old hOld⟩

/-- Transitivity of symbolic upgrade certificates (`v2 ≤ᶠ v1` and `v1 ≤ᶠ floor ⟹ v2 ≤ᶠ floor`):
    shows `≤ᶠ` is a genuine preorder across multi-version `Bushel` self-upgrades. -/
def SymbolicSimCert.trans {S₂ S₁ S₀ Op Obs : Type}
    {m₂ : SymMachine S₂ Op Obs} {m₁ : SymMachine S₁ Op Obs} {m₀ : SymMachine S₀ Op Obs}
    (c₂₁ : SymbolicSimCert m₂ m₁) (c₁₀ : SymbolicSimCert m₁ m₀) :
    SymbolicSimCert m₂ m₀ where
  gen := liftCoupling fun s₂ s₀ =>
    ∃ s₁, SymClosure c₂₁.gen (.inl s₂) (.inr s₁) ∧ SymClosure c₁₀.gen (.inl s₁) (.inr s₀)
  cuts := []
  init_related := Or.inr (Or.inl ⟨m₁.initial, knownSymRel_sound c₂₁.init_related,
    knownSymRel_sound c₁₀.init_related⟩)
  step_obligation := by
    intro u v huv op u' obs hu'
    cases u with
    | inr _ => cases huv
    | inl s₂ =>
      cases v with
      | inl _ => cases huv
      | inr s₀ =>
        cases u' with
        | inr _ => cases hu'
        | inl s₂' =>
          rcases huv with ⟨s₁, h₂₁, h₁₀⟩
          obtain ⟨_, hStep₂₁⟩ := c₂₁.implies_simulation
          obtain ⟨_, hStep₁₀⟩ := c₁₀.implies_simulation
          obtain ⟨s₁', hm₁, h₂₁'⟩ := hStep₂₁ s₂ s₁ h₂₁ op s₂' obs hu'
          obtain ⟨s₀', hm₀, h₁₀'⟩ := hStep₁₀ s₁ s₀ h₁₀ op s₁' obs hm₁
          exact ⟨.inr s₀', hm₀, liftCoupling_step ⟨s₁', h₂₁', h₁₀'⟩⟩

/-! ## 4. Stateful 64-Bit Vault Upgrade Example & Escalating Falsifiers -/

/-- Operation tags for the 64-bit vault `WordMachine`. -/
def opTagDeposit : Word64 := BitVec.ofNat 64 0
def opTagSpend : Word64 := BitVec.ofNat 64 1
def opTagRebalance : Word64 := BitVec.ofNat 64 2
def opTagExit : Word64 := BitVec.ofNat 64 3

/-- Ready-Exit Liveness predicate for the 64-bit vault: any `#[opTagExit, _]` emergency exit op. -/
def isVaultExitOp (op : WordOp) : Prop :=
  ∃ amt : Word64, op = #[opTagExit, amt]

/-- **Live Symbolic Simulation-Up-To Preorder Certificate (`LiveSymbolicSimCert`, `VC_Exit_Live`)**:
    Strengthens forward `SymbolicSimCert` with a **ready-exit liveness obligation**: whenever
    `(s_new, s_old)` are coupled and an exit operation `op` (`isExitOp op`) is enabled in `oldM`,
    `newM` MUST also enable `op` with the exact same observable output and coupled post-state.
    This strictly excludes dead `step = none` upgrades that vacuously satisfy safety by freezing
    user funds forever. -/
structure LiveSymbolicSimCert {S_new S_old Op Obs : Type}
    (newM : SymMachine S_new Op Obs) (oldM : SymMachine S_old Op Obs)
    (isExitOp : Op → Prop) where
  sim : SymbolicSimCert newM oldM
  vc_exit_live :
    ∀ s_new s_old, SymClosure sim.gen (.inl s_new) (.inr s_old) →
      ∀ op t' obs, isExitOp op → oldM.stepRel s_old op t' obs →
        ∃ s_new', newM.stepRel s_new op s_new' obs ∧
          SymClosure sim.gen (.inl s_new') (.inr t')

/-- **Ready-Exit Liveness Preservation (`liveSymbolicSim_preserves_exit_liveness`)**:
    After ANY adversarial action sequence `ops` admitted by `newM` reaching `s_new`, there exists
    an `oldM`-reachable state `s_old` on the same trace such that EVERY exit op enabled in `oldM`
    at `s_old` is ALSO enabled in `newM` at `s_new` (never freezing funds). -/
theorem liveSymbolicSim_preserves_exit_liveness {S_new S_old Op Obs : Type}
    {newM : SymMachine S_new Op Obs} {oldM : SymMachine S_old Op Obs}
    {isExitOp : Op → Prop}
    (cert : LiveSymbolicSimCert newM oldM isExitOp) :
    ∀ tr s_new, newM.AdmitsTrace newM.initial tr s_new →
      ∃ s_old, oldM.AdmitsTrace oldM.initial tr s_old ∧
        ∀ op t' obs, isExitOp op → oldM.stepRel s_old op t' obs →
          ∃ s_new', newM.stepRel s_new op s_new' obs := by
  intro tr s_new hNew
  obtain ⟨s_old, hOld, hCoupled⟩ :=
    cert.sim.simulates_trace (knownSymRel_sound cert.sim.init_related) hNew
  refine ⟨s_old, hOld, fun op t' obs hExit hOldStep => ?_⟩
  obtain ⟨s_new', hNewStep, _⟩ := cert.vc_exit_live s_new s_old hCoupled op t' obs hExit hOldStep
  exact ⟨s_new', hNewStep⟩

/-- Transitivity of `LiveSymbolicSimCert`: both safety refinement AND ready-exit liveness compose
    across multi-version `Bushel` self-upgrades (`v2 ≤ᶠ_live v1 ≤ᶠ_live floor`). -/
def LiveSymbolicSimCert.trans {S₂ S₁ S₀ Op Obs : Type}
    {m₂ : SymMachine S₂ Op Obs} {m₁ : SymMachine S₁ Op Obs} {m₀ : SymMachine S₀ Op Obs}
    {isExitOp : Op → Prop}
    (c₂₁ : LiveSymbolicSimCert m₂ m₁ isExitOp) (c₁₀ : LiveSymbolicSimCert m₁ m₀ isExitOp) :
    LiveSymbolicSimCert m₂ m₀ isExitOp where
  sim := c₂₁.sim.trans c₁₀.sim
  vc_exit_live := by
    intro s₂ s₀ hClos op t' obs hExit hStep₀
    obtain ⟨s₁, h₂₁, h₁₀⟩ := liftCoupling_closure_elim hClos
    obtain ⟨s₁', hStep₁, h₁₀'⟩ := c₁₀.vc_exit_live s₁ s₀ h₁₀ op t' obs hExit hStep₀
    obtain ⟨s₂', hStep₂, h₂₁'⟩ := c₂₁.vc_exit_live s₂ s₁ h₂₁ op s₁' obs hExit hStep₁
    exact ⟨s₂', hStep₂, liftCoupling_step ⟨s₁', h₂₁', h₁₀'⟩⟩

/-- Original 1-word 64-bit floor vault (`state = #[bal]`, `op = #[tag, amt]`,
    `obs = #[tag, reportedAmt, postBal]`):
    - `deposit amt`: requires no 64-bit overflow (`bal.toNat + amt.toNat < 2^64`).
    - `spend amt`: requires `amt.toNat ≤ limit.toNat` and `amt.toNat ≤ bal.toNat`.
    - `rebalance _`: external no-op preserving `bal` (emits `#[2, 0, bal]`).
    - `exit _`: unconditional full withdrawal draining `bal` to `0` (emits `#[3, bal, 0]`). -/
def oldVaultStep (limit : Word64) (s op : WordState) : Option (WordState × WordObs) :=
  match s.toList, op.toList with
  | [bal], [tag, amt] =>
    if tag = opTagDeposit then
      if bal.toNat + amt.toNat < 2 ^ 64 then
        let bal' := bal + amt
        some (#[bal'], #[opTagDeposit, amt, bal'])
      else none
    else if tag = opTagSpend then
      if amt.toNat ≤ limit.toNat ∧ amt.toNat ≤ bal.toNat then
        let bal' := bal - amt
        some (#[bal'], #[opTagSpend, amt, bal'])
      else none
    else if tag = opTagRebalance then
      some (#[bal], #[opTagRebalance, BitVec.ofNat 64 0, bal])
    else if tag = opTagExit then
      some (#[BitVec.ofNat 64 0], #[opTagExit, bal, BitVec.ofNat 64 0])
    else none
  | _, _ => none

def oldVaultMachine (initBal limit : Word64) : WordMachine where
  stateArity := 1
  opArity := 2
  initial := #[initBal]
  step := oldVaultStep limit

/-- Upgraded 2-word 64-bit split vault (`state = #[hot, cold]`, refactoring `bal` into hot + cold
    sub-balances!):
    - `deposit amt`: adds `amt` to `cold`, guarding `hot.toNat + cold.toNat + amt.toNat < 2^64`
      (strictly preventing 64-bit wraparound!).
    - `spend amt`: spends from `hot` only, guarding `amt.toNat ≤ limit.toNat`, `amt.toNat ≤ hot.toNat`,
      and `hot.toNat + cold.toNat < 2^64`.
    - `rebalance amt`: sweeps `delta = min amt cold` from `cold` into `hot` (changing internal
      representation while preserving `hot + cold`), guarding `hot.toNat + cold.toNat < 2^64`.
    - `exit _`: unconditional full withdrawal draining BOTH `hot` and `cold` to `#[0, 0]`
      (emits `#[3, hot + cold, 0]`), discharging `VC_Exit_Live`. -/
def splitVaultStep (limit : Word64) (s op : WordState) : Option (WordState × WordObs) :=
  match s.toList, op.toList with
  | [hot, cold], [tag, amt] =>
    if tag = opTagDeposit then
      if hot.toNat + cold.toNat + amt.toNat < 2 ^ 64 then
        let cold' := cold + amt
        some (#[hot, cold'], #[opTagDeposit, amt, hot + cold'])
      else none
    else if tag = opTagSpend then
      if amt.toNat ≤ limit.toNat ∧ amt.toNat ≤ hot.toNat ∧ hot.toNat + cold.toNat < 2 ^ 64 then
        let hot' := hot - amt
        some (#[hot', cold], #[opTagSpend, amt, hot' + cold])
      else none
    else if tag = opTagRebalance then
      if hot.toNat + cold.toNat < 2 ^ 64 then
        let delta := if amt.toNat ≤ cold.toNat then amt else cold
        let hot' := hot + delta
        let cold' := cold - delta
        some (#[hot', cold'], #[opTagRebalance, BitVec.ofNat 64 0, hot' + cold'])
      else none
    else if tag = opTagExit then
      if hot.toNat + cold.toNat < 2 ^ 64 then
        some (#[BitVec.ofNat 64 0, BitVec.ofNat 64 0], #[opTagExit, hot + cold, BitVec.ofNat 64 0])
      else none
    else none
  | _, _ => none

def splitVaultMachine (initHot initCold limit : Word64) : WordMachine where
  stateArity := 2
  opArity := 2
  initial := #[initHot, initCold]
  step := splitVaultStep limit

/-- Cross-representation coupling invariant relating 2-word `#[hot, cold]` to 1-word `#[bal]`:
    no 64-bit overflow in `hot + cold`, and `hot + cold = bal`. -/
def vaultCoupling (s_new s_old : WordState) : Prop :=
  ∃ hot cold bal : Word64,
    s_new = #[hot, cold] ∧ s_old = #[bal] ∧
    hot.toNat + cold.toNat < 2 ^ 64 ∧ hot + cold = bal

private theorem bv64_add_toNat_no_overflow {a b : Word64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_sub_toNat_of_le {a b : Word64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  rw [BitVec.toNat_sub]
  have h1 : 2 ^ 64 - b.toNat + a.toNat = 2 ^ 64 + (a.toNat - b.toNat) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_eq_of_toNat {a b : Word64} (h : a.toNat = b.toNat) : a = b :=
  BitVec.eq_of_toNat_eq h

/-- **Positive 64-bit stateful upgrade certificate (`splitVault_refines_oldVault`)**:
    Splitting `bal : BitVec 64` into `#[hot, cold]` with overflow guard `hot + cold < 2^64` and
    spend cap `newLimit ≤ oldLimit` refines `oldVaultMachine (initHot + initCold) oldLimit`
    across ALL 64-bit states and operations. -/
def splitVault_refines_oldVault (initHot initCold oldLimit newLimit : Word64)
    (hInitNoOv : initHot.toNat + initCold.toNat < 2 ^ 64)
    (hLimitLe : newLimit.toNat ≤ oldLimit.toNat) :
    SymbolicSimCert
      (splitVaultMachine initHot initCold newLimit).toSym
      (oldVaultMachine (initHot + initCold) oldLimit).toSym :=
  SymbolicSimCert.ofDetCoupling
    (splitVaultMachine initHot initCold newLimit).toDet
    (oldVaultMachine (initHot + initCold) oldLimit).toDet
    vaultCoupling
    ⟨initHot, initCold, initHot + initCold, rfl, rfl, hInitNoOv, rfl⟩
    (by
      intro s_new s_old op s_new' obs hR hStepNew
      rcases hR with ⟨hot, cold, bal, rfl, rfl, hNoOv, hSum⟩
      have hBalNat : bal.toNat = hot.toNat + cold.toNat := by
        rw [← hSum, bv64_add_toNat_no_overflow hNoOv]
      unfold WordMachine.toDet splitVaultMachine splitVaultStep at hStepNew
      dsimp only at hStepNew
      cases hOp : op.toList with
      | nil => simp [hOp] at hStepNew
      | cons tag rest =>
        cases rest with
        | nil => simp [hOp] at hStepNew
        | cons amt rest2 =>
          cases rest2 with
          | cons _ _ => simp [hOp] at hStepNew
          | nil =>
            simp only [hOp] at hStepNew
            by_cases hDep : tag = opTagDeposit
            · simp only [hDep, ↓reduceIte] at hStepNew
              split at hStepNew
              · rename_i hDepNoOv
                simp only [Option.some.injEq, Prod.mk.injEq] at hStepNew
                rcases hStepNew with ⟨rfl, rfl⟩
                have hColdAdd : (cold + amt).toNat = cold.toNat + amt.toNat :=
                  bv64_add_toNat_no_overflow (by omega)
                have hPostNoOv : hot.toNat + (cold + amt).toNat < 2 ^ 64 := by omega
                have hOldNoOv : bal.toNat + amt.toNat < 2 ^ 64 := by omega
                have hBalEq : hot + (cold + amt) = bal + amt := by
                  apply bv64_eq_of_toNat
                  rw [bv64_add_toNat_no_overflow hPostNoOv, hColdAdd,
                      bv64_add_toNat_no_overflow hOldNoOv, hBalNat]
                  omega
                refine ⟨#[bal + amt], ?_,
                  liftCoupling_step ⟨hot, cold + amt, bal + amt, rfl, rfl, hPostNoOv, hBalEq⟩⟩
                unfold WordMachine.toDet oldVaultMachine oldVaultStep
                simp only [hOp, hDep, hOldNoOv, hBalEq, ↓reduceIte]
              · contradiction
            · simp only [hDep, ↓reduceIte] at hStepNew
              by_cases hSp : tag = opTagSpend
              · simp only [hSp, ↓reduceIte] at hStepNew
                split at hStepNew
                · rename_i hSpCond
                  rcases hSpCond with ⟨hAmtLim, hAmtHot, _⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hStepNew
                  rcases hStepNew with ⟨rfl, rfl⟩
                  have hHotSub : (hot - amt).toNat = hot.toNat - amt.toNat :=
                    bv64_sub_toNat_of_le hAmtHot
                  have hPostNoOv : (hot - amt).toNat + cold.toNat < 2 ^ 64 := by omega
                  have hOldLim : amt.toNat ≤ oldLimit.toNat := Nat.le_trans hAmtLim hLimitLe
                  have hOldBal : amt.toNat ≤ bal.toNat := by omega
                  have hBalEq : (hot - amt) + cold = bal - amt := by
                    apply bv64_eq_of_toNat
                    rw [bv64_add_toNat_no_overflow hPostNoOv, hHotSub,
                        bv64_sub_toNat_of_le hOldBal, hBalNat]
                    omega
                  refine ⟨#[bal - amt], ?_,
                    liftCoupling_step ⟨hot - amt, cold, bal - amt, rfl, rfl, hPostNoOv, hBalEq⟩⟩
                  unfold WordMachine.toDet oldVaultMachine oldVaultStep
                  simp only [hOp, hDep, ↓reduceIte]
                  simp only [hSp, hOldLim, hOldBal, and_self, hBalEq, ↓reduceIte]
                · contradiction
              · simp only [hSp, ↓reduceIte] at hStepNew
                by_cases hReb : tag = opTagRebalance
                · simp only [hReb, ↓reduceIte] at hStepNew
                  split at hStepNew
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hStepNew
                    rcases hStepNew with ⟨rfl, rfl⟩
                    let delta := if amt.toNat ≤ cold.toNat then amt else cold
                    have hDeltaLe : delta.toNat ≤ cold.toNat := by
                      dsimp only [delta]
                      split <;> omega
                    have hHotAdd : (hot + delta).toNat = hot.toNat + delta.toNat :=
                      bv64_add_toNat_no_overflow (by omega)
                    have hColdSub : (cold - delta).toNat = cold.toNat - delta.toNat :=
                      bv64_sub_toNat_of_le hDeltaLe
                    have hPostNoOv : (hot + delta).toNat + (cold - delta).toNat < 2 ^ 64 := by omega
                    have hBalEq : (hot + delta) + (cold - delta) = bal := by
                      apply bv64_eq_of_toNat
                      rw [bv64_add_toNat_no_overflow hPostNoOv, hHotAdd, hColdSub, hBalNat]
                      omega
                    refine ⟨#[bal], ?_,
                      liftCoupling_step ⟨hot + delta, cold - delta, bal, rfl, rfl, hPostNoOv, hBalEq⟩⟩
                    unfold WordMachine.toDet oldVaultMachine oldVaultStep
                    simp only [hOp, hDep, ↓reduceIte]
                    simp only [hSp, ↓reduceIte]
                    simp only [hReb, ↓reduceIte]
                    exact congrArg (fun b => some (#[bal], #[opTagRebalance, BitVec.ofNat 64 0, b])) hBalEq.symm
                  · contradiction
                · simp only [hReb, ↓reduceIte] at hStepNew
                  by_cases hEx : tag = opTagExit
                  · simp only [hEx, ↓reduceIte] at hStepNew
                    split at hStepNew
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hStepNew
                      rcases hStepNew with ⟨rfl, rfl⟩
                      have hZeroAdd : BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = BitVec.ofNat 64 0 := by decide
                      refine ⟨#[BitVec.ofNat 64 0], ?_,
                        liftCoupling_step ⟨BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0,
                          rfl, rfl, by decide, hZeroAdd⟩⟩
                      unfold WordMachine.toDet oldVaultMachine oldVaultStep
                      simp only [hOp, hDep, ↓reduceIte]
                      simp only [hSp, ↓reduceIte]
                      simp only [hReb, ↓reduceIte]
                      simp only [hEx, hSum, ↓reduceIte]
                    · contradiction
                  · simp only [hEx, ↓reduceIte] at hStepNew
                    contradiction)

/-! ### 4.1 Explicit Symbolic Transitivity-Cut Certificate for Split-Vault Refinement -/

/-- Intra-carrier preorder on `splitVault` states: `(hot₁, cold₁) ≤_rebal (hot₂, cold₂)` whenever
    both states represent the same overflow-free total balance and `hot₁ ≤ hot₂` (so every spend
    admitted by `s₁` is also admitted by `s₂`). Every valid `#[hot, cold]` normalizes to the
    canonical all-hot state `#[hot + cold, 0]`. -/
def splitHotMonotone (s₁ s₂ : WordState) : Prop :=
  ∃ h₁ c₁ h₂ c₂ : Word64,
    s₁ = #[h₁, c₁] ∧ s₂ = #[h₂, c₂] ∧
    h₁.toNat + c₁.toNat < 2 ^ 64 ∧ h₂.toNat + c₂.toNat < 2 ^ 64 ∧
    h₁ + c₁ = h₂ + c₂ ∧ h₁.toNat ≤ h₂.toNat

/-- Canonical-only cross-carrier generator: couples ONLY canonical all-hot states `#[bal, 0]` to
    `oldVault` state `#[bal]`. Non-canonical states `#[hot, cold]` (such as post-deposit
    `#[bal, amt]`) are absent from the cross-carrier generator and are discharged solely via the
    symbolic transitivity cut `vaultRebalanceCut`. -/
def splitCutGen : Sum WordState WordState → Sum WordState WordState → Prop
  | .inl s₁, .inl s₂ => splitHotMonotone s₁ s₂
  | .inl s, .inr t => ∃ bal : Word64, s = #[bal, BitVec.ofNat 64 0] ∧ t = #[bal]
  | _, _ => False

/-- Symbolic transitivity cut deriving the full coupling `#[hot, cold] ~ #[bal]` by composing
    `splitHotMonotone #[hot, cold] #[bal, 0]` with the canonical cross-generator `#[bal, 0] ~ #[bal]`. -/
def vaultRebalanceCut : SymbolicCut (Sum WordState WordState) splitCutGen :=
  SymbolicCut.ofCompose
    (fun u v => match u, v with | .inl s₁, .inl s₂ => splitHotMonotone s₁ s₂ | _, _ => False)
    (fun u v => match u, v with
      | .inl s, .inr t => ∃ bal : Word64, s = #[bal, BitVec.ofNat 64 0] ∧ t = #[bal]
      | _, _ => False)
    (fun u v h => by
      cases u with
      | inr _ => exact False.elim h
      | inl s₁ =>
        cases v with
        | inr _ => exact False.elim h
        | inl s₂ =>
          exact ReflTransGen.head (b := Sum.inl s₂)
            (show splitCutGen (.inl s₁) (.inl s₂) from h) (ReflTransGen.refl (Sum.inl s₂)))
    (fun u v h => by
      cases u with
      | inr _ => exact False.elim h
      | inl s =>
        cases v with
        | inl _ => exact False.elim h
        | inr t =>
          exact ReflTransGen.head (b := Sum.inr t)
            (show splitCutGen (.inl s) (.inr t) from h) (ReflTransGen.refl (Sum.inr t)))

private theorem vaultCoupling_in_rebalanceCut {hot cold bal : Word64}
    (hNoOv : hot.toNat + cold.toNat < 2 ^ 64) (hSum : hot + cold = bal) :
    KnownSymRel splitCutGen [vaultRebalanceCut] (.inl #[hot, cold]) (.inr #[bal]) := by
  refine Or.inr (Or.inr ⟨vaultRebalanceCut, List.mem_cons_self, .inl #[bal, BitVec.ofNat 64 0], ?_, ?_⟩)
  · have hBalNat : bal.toNat = hot.toNat + cold.toNat := by
      rw [← hSum, bv64_add_toNat_no_overflow hNoOv]
    have hZeroNat : (BitVec.ofNat 64 0).toNat = 0 := rfl
    have hBalZero : bal + BitVec.ofNat 64 0 = bal := by
      apply bv64_eq_of_toNat
      rw [bv64_add_toNat_no_overflow (by omega), hZeroNat, Nat.add_zero]
    exact ⟨hot, cold, bal, BitVec.ofNat 64 0, rfl, rfl, hNoOv, by omega, hSum.trans hBalZero.symm, by omega⟩
  · exact ⟨bal, rfl, rfl⟩

/-- **Up-to-cuts symbolic certificate (`splitVault_refines_oldVault_with_cut`)**:
    discharges the 2-word split-vault upgrade using ONLY canonical `#[bal, 0] ~ #[bal]` cross-side
    generators plus `splitHotMonotone` and the symbolic transitivity cut `vaultRebalanceCut`. -/
def splitVault_refines_oldVault_with_cut (initHot initCold oldLimit newLimit : Word64)
    (hInitNoOv : initHot.toNat + initCold.toNat < 2 ^ 64)
    (hLimitLe : newLimit.toNat ≤ oldLimit.toNat) :
    SymbolicSimCert
      (splitVaultMachine initHot initCold newLimit).toSym
      (oldVaultMachine (initHot + initCold) oldLimit).toSym :=
  SymbolicSimCert.ofCuts
    splitCutGen
    [vaultRebalanceCut]
    (vaultCoupling_in_rebalanceCut hInitNoOv rfl)
    (by
      intro u v huv op u' obs hu'
      cases u with
      | inr _ => cases huv
      | inl s₁ =>
        cases u' with
        | inr _ => cases hu'
        | inl s₁' =>
          cases v with
          | inl s₂ =>
            rcases huv with ⟨h₁, c₁, h₂, c₂, rfl, rfl, hNoOv₁, hNoOv₂, hEqTot, hHotLe⟩
            have hTotNat : h₁.toNat + c₁.toNat = h₂.toNat + c₂.toNat := by
              have h1 := bv64_add_toNat_no_overflow hNoOv₁
              have h2 := bv64_add_toNat_no_overflow hNoOv₂
              have := congrArg BitVec.toNat hEqTot
              omega
            unfold unionSymStep WordMachine.toSym WordMachine.toDet DetSymMachine.toSymMachine
              splitVaultMachine splitVaultStep at hu' ⊢
            dsimp only at hu' ⊢
            cases hOp : op.toList with
            | nil => simp [hOp] at hu'
            | cons tag rest =>
              cases rest with
              | nil => simp [hOp] at hu'
              | cons amt rest2 =>
                cases rest2 with
                | cons _ _ => simp [hOp] at hu'
                | nil =>
                  simp only [hOp] at hu'
                  by_cases hDep : tag = opTagDeposit
                  · simp only [hDep, ↓reduceIte] at hu'
                    split at hu'
                    · rename_i hDepNoOv₁
                      simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                      rcases hu' with ⟨rfl, rfl⟩
                      have hDepNoOv₂ : h₂.toNat + c₂.toNat + amt.toNat < 2 ^ 64 := by omega
                      have hc₁ : (c₁ + amt).toNat = c₁.toNat + amt.toNat :=
                        bv64_add_toNat_no_overflow (by omega)
                      have hc₂ : (c₂ + amt).toNat = c₂.toNat + amt.toNat :=
                        bv64_add_toNat_no_overflow (by omega)
                      have hPost₁ : h₁.toNat + (c₁ + amt).toNat < 2 ^ 64 := by omega
                      have hPost₂ : h₂.toNat + (c₂ + amt).toNat < 2 ^ 64 := by omega
                      have hObsEq : h₁ + (c₁ + amt) = h₂ + (c₂ + amt) := by
                        apply bv64_eq_of_toNat
                        rw [bv64_add_toNat_no_overflow hPost₁, bv64_add_toNat_no_overflow hPost₂,
                            hc₁, hc₂]
                        omega
                      refine ⟨.inl #[h₂, c₂ + amt], ?_,
                        Or.inr (Or.inl ⟨h₁, c₁ + amt, h₂, c₂ + amt, rfl, rfl, hPost₁, hPost₂, hObsEq, hHotLe⟩)⟩
                      simp only [hOp, hDep, hDepNoOv₂, hObsEq, ↓reduceIte]
                    · contradiction
                  · simp only [hDep, ↓reduceIte] at hu'
                    by_cases hSp : tag = opTagSpend
                    · simp only [hSp, ↓reduceIte] at hu'
                      split at hu'
                      · rename_i hSpCond
                        rcases hSpCond with ⟨hAmtLim, hAmtH₁, _⟩
                        simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                        rcases hu' with ⟨rfl, rfl⟩
                        have hAmtH₂ : amt.toNat ≤ h₂.toNat := Nat.le_trans hAmtH₁ hHotLe
                        have hh₁ : (h₁ - amt).toNat = h₁.toNat - amt.toNat := bv64_sub_toNat_of_le hAmtH₁
                        have hh₂ : (h₂ - amt).toNat = h₂.toNat - amt.toNat := bv64_sub_toNat_of_le hAmtH₂
                        have hPost₁ : (h₁ - amt).toNat + c₁.toNat < 2 ^ 64 := by omega
                        have hPost₂ : (h₂ - amt).toNat + c₂.toNat < 2 ^ 64 := by omega
                        have hObsEq : (h₁ - amt) + c₁ = (h₂ - amt) + c₂ := by
                          apply bv64_eq_of_toNat
                          rw [bv64_add_toNat_no_overflow hPost₁, bv64_add_toNat_no_overflow hPost₂,
                              hh₁, hh₂]
                          omega
                        refine ⟨.inl #[h₂ - amt, c₂], ?_,
                          Or.inr (Or.inl ⟨h₁ - amt, c₁, h₂ - amt, c₂, rfl, rfl, hPost₁, hPost₂, hObsEq, by omega⟩)⟩
                        simp only [hOp, hDep, ↓reduceIte]
                        simp only [hSp, hAmtLim, hAmtH₂, hNoOv₂, and_self, hObsEq, ↓reduceIte]
                      · contradiction
                    · simp only [hSp, ↓reduceIte] at hu'
                      by_cases hReb : tag = opTagRebalance
                      · simp only [hReb, ↓reduceIte] at hu'
                        split at hu'
                        · simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                          rcases hu' with ⟨rfl, rfl⟩
                          let d₁ := if amt.toNat ≤ c₁.toNat then amt else c₁
                          let d₂ := if amt.toNat ≤ c₂.toNat then amt else c₂
                          have hd₁ : d₁.toNat ≤ c₁.toNat := by dsimp only [d₁]; split <;> omega
                          have hd₂ : d₂.toNat ≤ c₂.toNat := by dsimp only [d₂]; split <;> omega
                          have hh₁ : (h₁ + d₁).toNat = h₁.toNat + d₁.toNat :=
                            bv64_add_toNat_no_overflow (by omega)
                          have hc₁ : (c₁ - d₁).toNat = c₁.toNat - d₁.toNat :=
                            bv64_sub_toNat_of_le hd₁
                          have hh₂ : (h₂ + d₂).toNat = h₂.toNat + d₂.toNat :=
                            bv64_add_toNat_no_overflow (by omega)
                          have hc₂ : (c₂ - d₂).toNat = c₂.toNat - d₂.toNat :=
                            bv64_sub_toNat_of_le hd₂
                          have hPost₁ : (h₁ + d₁).toNat + (c₁ - d₁).toNat < 2 ^ 64 := by omega
                          have hPost₂ : (h₂ + d₂).toNat + (c₂ - d₂).toNat < 2 ^ 64 := by omega
                          have hObsEq : (h₁ + d₁) + (c₁ - d₁) = (h₂ + d₂) + (c₂ - d₂) := by
                            apply bv64_eq_of_toNat
                            rw [bv64_add_toNat_no_overflow hPost₁, bv64_add_toNat_no_overflow hPost₂,
                                hh₁, hc₁, hh₂, hc₂]
                            omega
                          have hHotPostLe : (h₁ + d₁).toNat ≤ (h₂ + d₂).toNat := by
                            rw [hh₁, hh₂]
                            dsimp only [d₁, d₂]
                            split <;> split <;> omega
                          refine ⟨.inl #[h₂ + d₂, c₂ - d₂], ?_,
                            Or.inr (Or.inl ⟨h₁ + d₁, c₁ - d₁, h₂ + d₂, c₂ - d₂, rfl, rfl,
                              hPost₁, hPost₂, hObsEq, hHotPostLe⟩)⟩
                          simp only [hOp, hDep, ↓reduceIte]
                          simp only [hSp, ↓reduceIte]
                          simp only [hReb, hNoOv₂, ↓reduceIte]
                          exact congrArg (fun b => some (#[h₂ + d₂, c₂ - d₂], #[opTagRebalance, BitVec.ofNat 64 0, b])) hObsEq.symm
                        · contradiction
                      · simp only [hReb, ↓reduceIte] at hu'
                        by_cases hEx : tag = opTagExit
                        · simp only [hEx, ↓reduceIte] at hu'
                          split at hu'
                          · simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                            rcases hu' with ⟨rfl, rfl⟩
                            refine ⟨.inl #[BitVec.ofNat 64 0, BitVec.ofNat 64 0], ?_, Or.inl rfl⟩
                            simp only [hOp, hDep, ↓reduceIte]
                            simp only [hSp, ↓reduceIte]
                            simp only [hReb, ↓reduceIte]
                            simp only [hEx, hNoOv₂, hEqTot, ↓reduceIte]
                          · contradiction
                        · simp only [hEx, ↓reduceIte] at hu'
                          contradiction
          | inr t =>
            rcases huv with ⟨bal, rfl, rfl⟩
            have hZeroNat : (BitVec.ofNat 64 0).toNat = 0 := rfl
            have hBalLt : bal.toNat < 2 ^ 64 := bal.isLt
            unfold unionSymStep WordMachine.toSym WordMachine.toDet DetSymMachine.toSymMachine
              splitVaultMachine splitVaultStep oldVaultMachine oldVaultStep at hu' ⊢
            dsimp only at hu' ⊢
            cases hOp : op.toList with
            | nil => simp [hOp] at hu'
            | cons tag rest =>
              cases rest with
              | nil => simp [hOp] at hu'
              | cons amt rest2 =>
                cases rest2 with
                | cons _ _ => simp [hOp] at hu'
                | nil =>
                  simp only [hOp] at hu'
                  by_cases hDep : tag = opTagDeposit
                  · simp only [hDep, ↓reduceIte] at hu'
                    split at hu'
                    · rename_i hDepNoOv
                      simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                      rcases hu' with ⟨rfl, rfl⟩
                      have hZeroAdd : BitVec.ofNat 64 0 + amt = amt := by
                        apply bv64_eq_of_toNat
                        rw [bv64_add_toNat_no_overflow (by omega), hZeroNat, Nat.zero_add]
                      have hOldNoOv : bal.toNat + amt.toNat < 2 ^ 64 := by omega
                      have hPostNoOv : bal.toNat + (BitVec.ofNat 64 0 + amt).toNat < 2 ^ 64 := by
                        rw [hZeroAdd]; exact hOldNoOv
                      have hSumEq : bal + (BitVec.ofNat 64 0 + amt) = bal + amt := by rw [hZeroAdd]
                      -- Post-state `#[bal, amt]` is NOT in `splitCutGen`! Discharged by `vaultRebalanceCut`!
                      refine ⟨.inr #[bal + amt], ?_,
                        vaultCoupling_in_rebalanceCut hPostNoOv hSumEq⟩
                      simp only [hOp, hDep, hOldNoOv, hSumEq, ↓reduceIte]
                    · contradiction
                  · simp only [hDep, ↓reduceIte] at hu'
                    by_cases hSp : tag = opTagSpend
                    · simp only [hSp, ↓reduceIte] at hu'
                      split at hu'
                      · rename_i hSpCond
                        rcases hSpCond with ⟨hAmtLim, hAmtBal, _⟩
                        simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                        rcases hu' with ⟨rfl, rfl⟩
                        have hOldLim : amt.toNat ≤ oldLimit.toNat := Nat.le_trans hAmtLim hLimitLe
                        have hSubAddZero : (bal - amt) + BitVec.ofNat 64 0 = bal - amt := by
                          apply bv64_eq_of_toNat
                          have hSubLt : (bal - amt).toNat < 2 ^ 64 := (bal - amt).isLt
                          rw [bv64_add_toNat_no_overflow (by omega), hZeroNat, Nat.add_zero]
                        refine ⟨.inr #[bal - amt], ?_, Or.inr (Or.inl ⟨bal - amt, rfl, rfl⟩)⟩
                        simp only [hOp, hDep, ↓reduceIte]
                        simp only [hSp, hOldLim, hAmtBal, and_self, hSubAddZero, ↓reduceIte]
                      · contradiction
                    · simp only [hSp, ↓reduceIte] at hu'
                      by_cases hReb : tag = opTagRebalance
                      · simp only [hReb, ↓reduceIte] at hu'
                        split at hu'
                        · simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                          rcases hu' with ⟨rfl, rfl⟩
                          have hDelta0 : (if amt.toNat ≤ (BitVec.ofNat 64 0).toNat then amt else BitVec.ofNat 64 0) =
                              BitVec.ofNat 64 0 := by
                            split
                            · rename_i hle; apply bv64_eq_of_toNat; omega
                            · rfl
                          have hBalAdd0 : bal + BitVec.ofNat 64 0 = bal := by
                            apply bv64_eq_of_toNat
                            rw [bv64_add_toNat_no_overflow (by omega), hZeroNat, Nat.add_zero]
                          have hZeroSub0 : BitVec.ofNat 64 0 - BitVec.ofNat 64 0 = BitVec.ofNat 64 0 := by
                            apply bv64_eq_of_toNat
                            rw [bv64_sub_toNat_of_le (Nat.le_refl _), Nat.sub_self]; rfl
                          refine ⟨.inr #[bal], ?_, ?_⟩
                          · simp only [hOp, hDep, ↓reduceIte]
                            simp only [hSp, ↓reduceIte]
                            simp only [hReb, hDelta0, hBalAdd0, hZeroSub0, ↓reduceIte]
                          · simp only [hDelta0, hBalAdd0, hZeroSub0]
                            exact Or.inr (Or.inl ⟨bal, rfl, rfl⟩)
                        · contradiction
                      · simp only [hReb, ↓reduceIte] at hu'
                        by_cases hEx : tag = opTagExit
                        · simp only [hEx, ↓reduceIte] at hu'
                          split at hu'
                          · simp only [Option.some.injEq, Prod.mk.injEq] at hu'
                            rcases hu' with ⟨rfl, rfl⟩
                            have hBalAdd0 : bal + BitVec.ofNat 64 0 = bal := by
                              apply bv64_eq_of_toNat
                              rw [bv64_add_toNat_no_overflow (by omega), hZeroNat, Nat.add_zero]
                            refine ⟨.inr #[BitVec.ofNat 64 0], ?_,
                              Or.inr (Or.inl ⟨BitVec.ofNat 64 0, rfl, rfl⟩)⟩
                            simp only [hOp, hDep, ↓reduceIte]
                            simp only [hSp, ↓reduceIte]
                            simp only [hReb, ↓reduceIte]
                            simp only [hEx, hBalAdd0, ↓reduceIte]
                          · contradiction
                        · simp only [hEx, ↓reduceIte] at hu'
                          contradiction)

/-! ### 4.2 Polis Vault Safety Floor Preservation -/

/-- Polis trace safety floor for a 64-bit vault:
    every observed spend step obeys `amt.toNat ≤ limit.toNat`, and every step preserves exact
    non-wrapping 64-bit balance accounting starting from `initBal`. -/
def vaultTraceSafetyFloor (limit : Word64) : Word64 → ObsTrace WordOp WordObs → Prop
  | _, [] => True
  | bal, (op, obs) :: rest =>
    match op.toList, obs.toList with
    | [tag, amt], [obsTag, repAmt, postBal] =>
      tag = obsTag ∧
      ((tag = opTagDeposit ∧ repAmt = amt ∧ bal.toNat + amt.toNat < 2 ^ 64 ∧ postBal = bal + amt) ∨
       (tag = opTagSpend ∧ repAmt = amt ∧ amt.toNat ≤ limit.toNat ∧ amt.toNat ≤ bal.toNat ∧ postBal = bal - amt) ∨
       (tag = opTagRebalance ∧ repAmt = BitVec.ofNat 64 0 ∧ postBal = bal) ∨
       (tag = opTagExit ∧ repAmt = bal ∧ postBal = BitVec.ofNat 64 0)) ∧
      vaultTraceSafetyFloor limit postBal rest
    | _, _ => False

theorem oldVault_satisfies_safety_floor (initBal limit : Word64) :
    ∀ ops bal sFinal tr,
      (oldVaultMachine initBal limit).exec #[bal] ops = some (sFinal, tr) →
      vaultTraceSafetyFloor limit bal tr ∧ ∃ bFinal : Word64, sFinal = #[bFinal] := by
  intro ops
  induction ops with
  | nil =>
    intro bal sFinal tr h
    simp only [WordMachine.exec, DetSymMachine.exec, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨trivial, bal, rfl⟩
  | cons op ops ih =>
    intro bal sFinal tr h
    unfold WordMachine.exec at h
    unfold DetSymMachine.exec at h
    have hstep_def : (oldVaultMachine initBal limit).toDet.step #[bal] op = oldVaultStep limit #[bal] op := rfl
    rw [hstep_def] at h
    cases hs : oldVaultStep limit #[bal] op with
    | none => simp [hs] at h
    | some pair =>
      rcases pair with ⟨s', obs⟩
      simp only [hs] at h
      cases he : (oldVaultMachine initBal limit).toDet.exec s' ops with
      | none => simp [he] at h
      | some fpair =>
        rcases fpair with ⟨sf, tr'⟩
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        unfold oldVaultStep at hs
        cases hOp : op.toList with
        | nil => simp [hOp] at hs
        | cons tag rest =>
          cases rest with
          | nil => simp [hOp] at hs
          | cons amt rest2 =>
            cases rest2 with
            | cons _ _ => simp [hOp] at hs
            | nil =>
              simp only [hOp] at hs
              by_cases hDep : tag = opTagDeposit
              · simp only [hDep, ↓reduceIte] at hs
                split at hs
                · rename_i hNoOv
                  simp only [Option.some.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl⟩
                  have hrec := ih (bal + amt) sf tr' he
                  refine ⟨?_, hrec.2⟩
                  unfold vaultTraceSafetyFloor
                  rw [hOp]
                  exact ⟨hDep, Or.inl ⟨hDep, rfl, hNoOv, rfl⟩, hrec.1⟩
                · contradiction
              · simp only [hDep, ↓reduceIte] at hs
                by_cases hSp : tag = opTagSpend
                · simp only [hSp, ↓reduceIte] at hs
                  split at hs
                  · rename_i hCond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl⟩
                    have hrec := ih (bal - amt) sf tr' he
                    refine ⟨?_, hrec.2⟩
                    unfold vaultTraceSafetyFloor
                    rw [hOp]
                    exact ⟨hSp, Or.inr (Or.inl ⟨hSp, rfl, hCond.1, hCond.2, rfl⟩), hrec.1⟩
                  · contradiction
                · simp only [hSp, ↓reduceIte] at hs
                  by_cases hReb : tag = opTagRebalance
                  · simp only [hReb, ↓reduceIte] at hs
                    simp only [Option.some.injEq, Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl⟩
                    have hrec := ih bal sf tr' he
                    refine ⟨?_, hrec.2⟩
                    unfold vaultTraceSafetyFloor
                    rw [hOp]
                    exact ⟨hReb, Or.inr (Or.inr (Or.inl ⟨hReb, rfl, rfl⟩)), hrec.1⟩
                  · simp only [hReb, ↓reduceIte] at hs
                    by_cases hEx : tag = opTagExit
                    · simp only [hEx, ↓reduceIte] at hs
                      simp only [Option.some.injEq, Prod.mk.injEq] at hs
                      rcases hs with ⟨rfl, rfl⟩
                      have hrec := ih (BitVec.ofNat 64 0) sf tr' he
                      refine ⟨?_, hrec.2⟩
                      unfold vaultTraceSafetyFloor
                      rw [hOp]
                      exact ⟨hEx, Or.inr (Or.inr (Or.inr ⟨hEx, rfl, rfl⟩)), hrec.1⟩
                    · simp only [hEx, ↓reduceIte] at hs
                      contradiction

/-- End-to-end safety floor theorem for the refactored 2-word `splitVaultMachine`:
    transported directly from `oldVault_satisfies_safety_floor` via `new_refines_old_nonregressive`
    and `splitVault_refines_oldVault`. -/
theorem splitVault_satisfies_safety_floor (initHot initCold oldLimit newLimit : Word64)
    (hInitNoOv : initHot.toNat + initCold.toNat < 2 ^ 64)
    (hLimitLe : newLimit.toNat ≤ oldLimit.toNat) :
    ∀ ops s_new tr,
      (splitVaultMachine initHot initCold newLimit).exec #[initHot, initCold] ops = some (s_new, tr) →
      vaultTraceSafetyFloor oldLimit (initHot + initCold) tr := by
  intro ops s_new tr hExec
  have cert := splitVault_refines_oldVault initHot initCold oldLimit newLimit hInitNoOv hLimitLe
  have hRef := new_refines_old_nonregressive cert
    (vaultTraceSafetyFloor oldLimit (initHot + initCold))
    (fun s_old => ∃ bFinal : Word64, s_old = #[bFinal])
    (fun ops' s_old tr' hOld =>
      oldVault_satisfies_safety_floor (initHot + initCold) oldLimit ops' (initHot + initCold) s_old tr' hOld)
    ops s_new tr hExec
  exact hRef.1

/-! ### 4.3 Escalating 64-Bit Vault Upgrade Falsifiers -/

/-- Buggy upgraded 2-word vault that drops the 64-bit deposit overflow guard, allowing `u64`
    wraparound on `cold + amt`. -/
def wrappingDepositVaultStep (limit : Word64) (s op : WordState) : Option (WordState × WordObs) :=
  match s.toList, op.toList with
  | [hot, cold], [tag, amt] =>
    if tag = opTagDeposit then
      let cold' := cold + amt
      some (#[hot, cold'], #[opTagDeposit, amt, hot + cold'])
    else splitVaultStep limit s op
  | _, _ => none

def wrappingDepositVaultMachine (initHot initCold limit : Word64) : WordMachine where
  stateArity := 2
  opArity := 2
  initial := #[initHot, initCold]
  step := wrappingDepositVaultStep limit

/-- **Falsifier 1 (Limit Escalation by `+1`)**:
    Raising the spend cap from `limit` to `limit + 1` (whenever `limit + 1` does not overflow and
    is funded by `initHot`) admits NO valid `SymbolicSimCert` against `oldVaultMachine`. -/
theorem escalating_limit_upgrade_refused (initHot initCold limit : Word64)
    (hLimNoOv : limit.toNat + 1 < 2 ^ 64)
    (hHotEnough : limit.toNat + 1 ≤ initHot.toNat)
    (hInitNoOv : initHot.toNat + initCold.toNat < 2 ^ 64)
    (cert : SymbolicSimCert
      (splitVaultMachine initHot initCold (limit + BitVec.ofNat 64 1)).toSym
      (oldVaultMachine (initHot + initCold) limit).toSym) : False := by
  let amt : Word64 := limit + BitVec.ofNat 64 1
  have hAmtNat : amt.toNat = limit.toNat + 1 := bv64_add_toNat_no_overflow hLimNoOv
  let op : WordOp := #[opTagSpend, amt]
  have hNewStep :
      (splitVaultMachine initHot initCold amt).toSym.stepRel
        #[initHot, initCold] op #[initHot - amt, initCold]
        #[opTagSpend, amt, (initHot - amt) + initCold] := by
    unfold WordMachine.toSym WordMachine.toDet DetSymMachine.toSymMachine
      splitVaultMachine splitVaultStep
    have hNe : opTagSpend ≠ opTagDeposit := by decide
    simp only [op, hNe, ↓reduceIte, hAmtNat, Nat.le_refl, hHotEnough, hInitNoOv, and_self]
  obtain ⟨hInit, hSim⟩ := cert.implies_simulation
  obtain ⟨t', hOldStep, _⟩ := hSim _ _ hInit op _ _ hNewStep
  unfold WordMachine.toSym WordMachine.toDet DetSymMachine.toSymMachine
    oldVaultMachine oldVaultStep at hOldStep
  have hNe : opTagSpend ≠ opTagDeposit := by decide
  have hNotLe : ¬ (amt.toNat ≤ limit.toNat) := by omega
  simp only [op, hNe, ↓reduceIte, hNotLe, false_and] at hOldStep
  contradiction

/-- **Falsifier 2 (`u64` Wraparound Escalation)**:
    Dropping the 64-bit overflow guard on `deposit` allows a wrapping deposit when
    `initHot + initCold + amt ≥ 2^64`, admitting NO valid `SymbolicSimCert` against `oldVaultMachine`. -/
theorem wrapping_64bit_vault_upgrade_refused (initHot initCold limit amt : Word64)
    (hInitNoOv : initHot.toNat + initCold.toNat < 2 ^ 64)
    (hWraps : 2 ^ 64 ≤ initHot.toNat + initCold.toNat + amt.toNat)
    (cert : SymbolicSimCert
      (wrappingDepositVaultMachine initHot initCold limit).toSym
      (oldVaultMachine (initHot + initCold) limit).toSym) : False := by
  let op : WordOp := #[opTagDeposit, amt]
  have hNewStep :
      (wrappingDepositVaultMachine initHot initCold limit).toSym.stepRel
        #[initHot, initCold] op #[initHot, initCold + amt]
        #[opTagDeposit, amt, initHot + (initCold + amt)] := by
    unfold WordMachine.toSym WordMachine.toDet DetSymMachine.toSymMachine
      wrappingDepositVaultMachine wrappingDepositVaultStep
    simp only [op, ↓reduceIte]
  obtain ⟨hInit, hSim⟩ := cert.implies_simulation
  obtain ⟨t', hOldStep, _⟩ := hSim _ _ hInit op _ _ hNewStep
  unfold WordMachine.toSym WordMachine.toDet DetSymMachine.toSymMachine
    oldVaultMachine oldVaultStep at hOldStep
  have hBalNat : (initHot + initCold).toNat = initHot.toNat + initCold.toNat :=
    bv64_add_toNat_no_overflow hInitNoOv
  have hNotNoOv : ¬ ((initHot + initCold).toNat + amt.toNat < 2 ^ 64) := by omega
  simp only [op, ↓reduceIte, hNotNoOv] at hOldStep
  contradiction

/-- **Flagship Escalating 64-Bit Vault Upgrade Falsifier (`escalating_64bit_vault_upgrade_refused`)**:
    On concrete 64-bit vault instances, BOTH:
    1. Raising `limit = 1000` by `+1` to `1001`, AND
    2. Allowing `u64` deposit wraparound at `cold = 2^64 - 10`, `amt = 20`
    have NO valid `SymbolicSimCert` refining the original 64-bit floor vault. -/
theorem escalating_64bit_vault_upgrade_refused :
    (SymbolicSimCert
        (splitVaultMachine (BitVec.ofNat 64 5000) (BitVec.ofNat 64 5000)
          (BitVec.ofNat 64 1000 + BitVec.ofNat 64 1)).toSym
        (oldVaultMachine (BitVec.ofNat 64 5000 + BitVec.ofNat 64 5000)
          (BitVec.ofNat 64 1000)).toSym → False) ∧
    (SymbolicSimCert
        (wrappingDepositVaultMachine (BitVec.ofNat 64 0) (BitVec.ofNat 64 (2 ^ 64 - 10))
          (BitVec.ofNat 64 1000)).toSym
        (oldVaultMachine (BitVec.ofNat 64 0 + BitVec.ofNat 64 (2 ^ 64 - 10))
          (BitVec.ofNat 64 1000)).toSym → False) := by
  refine ⟨?_, ?_⟩
  · intro cert
    exact escalating_limit_upgrade_refused
      (BitVec.ofNat 64 5000) (BitVec.ofNat 64 5000) (BitVec.ofNat 64 1000)
      (by decide) (by decide) (by decide) cert
  · intro cert
    exact wrapping_64bit_vault_upgrade_refused
      (BitVec.ofNat 64 0) (BitVec.ofNat 64 (2 ^ 64 - 10))
      (BitVec.ofNat 64 1000) (BitVec.ofNat 64 20)
      (by decide) (by decide) cert

/-- **Positive Live 64-Bit Split-Vault Upgrade (`splitVault_live_refines_oldVault`)**:
    Proves BOTH non-regressive safety refinement AND ready-exit liveness (`VC_Exit_Live`):
    at every reachable split state `#[hot, cold]`, emergency exit `#[opTagExit, _]` remains
    unconditionally enabled and drains `hot + cold` without freezing funds. -/
def splitVault_live_refines_oldVault (initHot initCold oldLimit newLimit : Word64)
    (hInitNoOv : initHot.toNat + initCold.toNat < 2 ^ 64)
    (hLimitLe : newLimit.toNat ≤ oldLimit.toNat) :
    LiveSymbolicSimCert
      (splitVaultMachine initHot initCold newLimit).toSym
      (oldVaultMachine (initHot + initCold) oldLimit).toSym
      isVaultExitOp where
  sim := splitVault_refines_oldVault initHot initCold oldLimit newLimit hInitNoOv hLimitLe
  vc_exit_live := by
    intro s_new s_old hClos op t' obs hExit hOldStep
    obtain ⟨hot, cold, bal, rfl, rfl, hNoOv, hSum⟩ := liftCoupling_closure_elim hClos
    rcases hExit with ⟨amt, rfl⟩
    unfold WordMachine.toSym WordMachine.toDet DetSymMachine.toSymMachine
      oldVaultMachine oldVaultStep at hOldStep
    have hNeDep : opTagExit ≠ opTagDeposit := by decide
    have hNeSp : opTagExit ≠ opTagSpend := by decide
    have hNeReb : opTagExit ≠ opTagRebalance := by decide
    simp only [hNeDep, hNeSp, hNeReb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOldStep
    rcases hOldStep with ⟨rfl, rfl⟩
    have hZeroAdd : BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = BitVec.ofNat 64 0 := by decide
    refine ⟨#[BitVec.ofNat 64 0, BitVec.ofNat 64 0], ?_,
      liftCoupling_step ⟨BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0,
        rfl, rfl, by decide, hZeroAdd⟩⟩
    unfold WordMachine.toSym WordMachine.toDet DetSymMachine.toSymMachine
      splitVaultMachine splitVaultStep
    simp only [hNeDep, hNeSp, hNeReb, hNoOv, hSum, ↓reduceIte]

/-- Dead fund-freezing upgrade (`step _ _ = none`): vacuously simulates every floor machine under
    forward simulation alone, yet freezes 100% of user funds! -/
def deadVaultMachine (initHot initCold : Word64) : WordMachine where
  stateArity := 2
  opArity := 2
  initial := #[initHot, initCold]
  step _ _ := none

/-- Forward-only simulation certificate accepted for `deadVaultMachine`, demonstrating why
    `VC_Exit_Live` is strictly necessary alongside forward simulation. -/
def deadVault_vacuously_forward_simulates (initHot initCold limit : Word64)
    (hInitNoOv : initHot.toNat + initCold.toNat < 2 ^ 64) :
    SymbolicSimCert
      (deadVaultMachine initHot initCold).toSym
      (oldVaultMachine (initHot + initCold) limit).toSym :=
  SymbolicSimCert.ofDetCoupling
    (deadVaultMachine initHot initCold).toDet
    (oldVaultMachine (initHot + initCold) limit).toDet
    vaultCoupling
    ⟨initHot, initCold, initHot + initCold, rfl, rfl, hInitNoOv, rfl⟩
    (by
      intro _ _ _ _ _ _ hStep
      unfold WordMachine.toDet deadVaultMachine at hStep
      contradiction)

/-- **Falsifier 3 (Dead Fund-Freezing Upgrade Refused by `VC_Exit_Live`)**:
    Even though `deadVaultMachine` admits a forward-only `SymbolicSimCert`, it admits NO
    `LiveSymbolicSimCert` with `isVaultExitOp` because `oldVaultMachine` enables `opTagExit`
    at the initial state while `deadVaultMachine` freezes it (`step = none`). -/
theorem dead_upgrade_refused_by_ready_exit_liveness (initHot initCold limit : Word64)
    (cert : LiveSymbolicSimCert
      (deadVaultMachine initHot initCold).toSym
      (oldVaultMachine (initHot + initCold) limit).toSym
      isVaultExitOp) : False := by
  let op : WordOp := #[opTagExit, BitVec.ofNat 64 0]
  have hExit : isVaultExitOp op := ⟨BitVec.ofNat 64 0, rfl⟩
  have hOldStep :
      (oldVaultMachine (initHot + initCold) limit).toSym.stepRel
        #[initHot + initCold] op #[BitVec.ofNat 64 0]
        #[opTagExit, initHot + initCold, BitVec.ofNat 64 0] := by
    unfold WordMachine.toSym WordMachine.toDet DetSymMachine.toSymMachine
      oldVaultMachine oldVaultStep
    have hNeDep : opTagExit ≠ opTagDeposit := by decide
    have hNeSp : opTagExit ≠ opTagSpend := by decide
    have hNeReb : opTagExit ≠ opTagRebalance := by decide
    simp only [op, hNeDep, hNeSp, hNeReb, ↓reduceIte]
  obtain ⟨_, hDeadStep, _⟩ :=
    cert.vc_exit_live #[initHot, initCold] #[initHot + initCold]
      (knownSymRel_sound cert.sim.init_related) op _ _ hExit hOldStep
  unfold WordMachine.toSym WordMachine.toDet DetSymMachine.toSymMachine
    deadVaultMachine at hDeadStep
  contradiction

end Dsig.Coalgebra
