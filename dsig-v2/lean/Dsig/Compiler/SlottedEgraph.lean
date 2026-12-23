import Dsig.Compiler.Rvsdg
import Dsig.Emit.Pass
import Dsig.Emit.Dcbor
import Dsig.Tactics.StdAxioms

/-! # `Dsig.Compiler.SlottedEgraph` — Translation-Validated Slotted E-Graphs, First Futamura Region Specialization & `Pass.validated`

Replaces the removed 5-constructor `PartialEval.lean` (`OpenExpr`) completely with:
1. **Slotted E-Graph Expressions & Equivalence Certificates (`SlottedExpr`, `AppliedClass`, `EqSatCert`)**:
   - E-classes carry explicit parameter slot arities `arity : Nat`; every reference is an
     `AppliedClass` `(classId, slotMap)` mapping canonical class slots to caller wire slots so
     distinct binders and `γ`-arms share equivalence classes without de Bruijn shifting blowup!
   - `checkEqSatCert` validates every algebraic rewrite step, `SparseMvIntPoly` ring identity,
     `γ`-mux reduction, and slot-map bounds/injections, rejecting unsound slot permutations
     (`falsifier theorem falsifier_slot_mismatch_unsound`) and rejecting hoisting partial/guarded `lutQuery`
     operations out of dead `γ`-arms (`falsifier theorem falsifier_dead_gamma_hoist_unsound`).
   - `slottedEgraphValidatedPass` plugs `checkEqSatCert_sound` directly into `Dsig.Emit.Pass.validated`!
2. **First Futamura Projection on Structured `RvsdgRegion`s (`specializeRegion`)**:
   - Specializes an `RvsdgRegion R` to static public inputs `staticInputs : List R`, folding
     constants, shifting dynamic input ports, eliminating untaken `γ`-arms (and their disabled
     LUT queries!) when `pred` becomes constant, and proving `specializeRegion_eval_eq` +
     `checkEqSatCert_preserves_futamura`!
-/
namespace Dsig.Compiler

open Dsig.Piop
open Dsig.Emit
open CommRingOps LawfulCommRing

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Slotted E-Class Templates, Slot Renamings & Certified Equational Steps -/

/-- Explicit wire-slot mapping `slotMap[j]` instantiating canonical parameter slot `j` of an e-class
    with a caller slot index. -/
abbrev SlotMap := List Nat

/-- Pure / guarded slotted expression template over canonical parameter slots `0 .. arity - 1`. -/
inductive SlottedTemplate (R : Type) where
  | slot (idx : Nat)
  | const (val : R)
  | add (lhs rhs : SlottedTemplate R)
  | sub (lhs rhs : SlottedTemplate R)
  | mul (lhs rhs : SlottedTemplate R)
  | scale (coeff : R) (src : SlottedTemplate R)
  | gammaMux (sel whenFalse whenTrue : SlottedTemplate R)
  | lutQuery (tableId : Nat) (idx : SlottedTemplate R)
  deriving DecidableEq, Repr

/-- Evaluate a `SlottedTemplate` under slot valuation `slots : List R` and environment `env`. -/
def evalSlottedTemplate {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (slots : List R) : SlottedTemplate R → R
  | .slot idx => slots[idx]?.getD zero
  | .const v => v
  | .add a b => add (evalSlottedTemplate env slots a) (evalSlottedTemplate env slots b)
  | .sub a b => sub (evalSlottedTemplate env slots a) (evalSlottedTemplate env slots b)
  | .mul a b => mul (evalSlottedTemplate env slots a) (evalSlottedTemplate env slots b)
  | .scale c a => mul c (evalSlottedTemplate env slots a)
  | .gammaMux sel wf wt =>
    if env.valToIndex (evalSlottedTemplate env slots sel) == 0 then
      evalSlottedTemplate env slots wf
    else
      evalSlottedTemplate env slots wt
  | .lutQuery tid idx =>
    env.lutLookup tid (evalSlottedTemplate env slots idx)

/-- Guarded lookup domain validity predicate: every `lutQuery tid idx` executed on active control
    paths must satisfy `lutDomainOk tid idxVal = true` (e.g. `idxVal ∈ tableDomain`).
    Notice that inside `gammaMux sel wf wt`, ONLY the active arm (`sel == 0` -> `wf`, `sel ≠ 0` -> `wt`)
    is required to be in-domain — hoisting a partial `lutQuery` out of a dead `γ` arm is UNSOUND! -/
def slottedLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (slots : List R) : SlottedTemplate R → Bool
  | .slot _ | .const _ => true
  | .scale _ a => slottedLutSafe env lutOk slots a
  | .add a b | .sub a b | .mul a b =>
    slottedLutSafe env lutOk slots a && slottedLutSafe env lutOk slots b
  | .gammaMux sel wf wt =>
    slottedLutSafe env lutOk slots sel &&
    (if env.valToIndex (evalSlottedTemplate env slots sel) == 0 then
      slottedLutSafe env lutOk slots wf
     else
      slottedLutSafe env lutOk slots wt)
  | .lutQuery tid idx =>
    slottedLutSafe env lutOk slots idx && lutOk tid (evalSlottedTemplate env slots idx)

/-- Check whether a `SlottedTemplate` is unconditionally pure (`0` partial/side-effecting LUT pulls). -/
def isPureNoLut {R : Type} : SlottedTemplate R → Bool
  | .slot _ | .const _ => true
  | .scale _ a => isPureNoLut a
  | .add a b | .sub a b | .mul a b => isPureNoLut a && isPureNoLut b
  | .gammaMux s f t => isPureNoLut s && isPureNoLut f && isPureNoLut t
  | .lutQuery _ _ => false

theorem pureNoLut_implies_lutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (slots : List R) :
    ∀ t : SlottedTemplate R, isPureNoLut t = true → slottedLutSafe env lutOk slots t = true
  | .slot _, _ | .const _, _ => rfl
  | .scale _ a, h => pureNoLut_implies_lutSafe env lutOk slots a h
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [isPureNoLut, Bool.and_eq_true] at h
    simp [slottedLutSafe, pureNoLut_implies_lutSafe env lutOk slots a h.1,
      pureNoLut_implies_lutSafe env lutOk slots b h.2]
  | .gammaMux s f t, h => by
    simp only [isPureNoLut, Bool.and_eq_true] at h
    simp only [slottedLutSafe, pureNoLut_implies_lutSafe env lutOk slots s h.1.1, Bool.true_and]
    split
    · exact pureNoLut_implies_lutSafe env lutOk slots f h.1.2
    · exact pureNoLut_implies_lutSafe env lutOk slots t h.2
  | .lutQuery _ _, h => Bool.noConfusion h

/-- Apply a slot-renaming map `smap : SlotMap` to a `SlottedTemplate`
    (out-of-bounds slots map to `.const zero`, matching `(smap.map ...)[idx]?.getD zero`). -/
def renameSlots {R : Type} [CommRingOps R] (smap : SlotMap) : SlottedTemplate R → SlottedTemplate R
  | .slot idx =>
    match smap[idx]? with
    | some s => .slot s
    | none => .const zero
  | .const v => .const v
  | .add a b => .add (renameSlots smap a) (renameSlots smap b)
  | .sub a b => .sub (renameSlots smap a) (renameSlots smap b)
  | .mul a b => .mul (renameSlots smap a) (renameSlots smap b)
  | .scale c a => .scale c (renameSlots smap a)
  | .gammaMux s f t => .gammaMux (renameSlots smap s) (renameSlots smap f) (renameSlots smap t)
  | .lutQuery tid i => .lutQuery tid (renameSlots smap i)

theorem evalSlottedTemplate_renameSlots {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (callerSlots : List R) (smap : SlotMap) :
    ∀ t : SlottedTemplate R,
      evalSlottedTemplate env callerSlots (renameSlots smap t) =
        evalSlottedTemplate env (smap.map (fun s => callerSlots[s]?.getD zero)) t
  | .slot idx => by
    simp only [renameSlots, evalSlottedTemplate]
    by_cases h : idx < smap.length
    · simp [h, evalSlottedTemplate]
    · have hNone1 : smap[idx]? = none := List.getElem?_eq_none (by omega)
      have hNone2 : (smap.map (fun s => callerSlots[s]?.getD zero))[idx]? = none :=
        List.getElem?_eq_none (by simp; omega)
      rw [hNone1, hNone2]
      rfl
  | .const _ => rfl
  | .add a b => by
    simp [renameSlots, evalSlottedTemplate,
      evalSlottedTemplate_renameSlots env callerSlots smap a,
      evalSlottedTemplate_renameSlots env callerSlots smap b]
  | .sub a b => by
    simp [renameSlots, evalSlottedTemplate,
      evalSlottedTemplate_renameSlots env callerSlots smap a,
      evalSlottedTemplate_renameSlots env callerSlots smap b]
  | .mul a b => by
    simp [renameSlots, evalSlottedTemplate,
      evalSlottedTemplate_renameSlots env callerSlots smap a,
      evalSlottedTemplate_renameSlots env callerSlots smap b]
  | .scale c a => by
    simp [renameSlots, evalSlottedTemplate,
      evalSlottedTemplate_renameSlots env callerSlots smap a]
  | .gammaMux s f t => by
    simp [renameSlots, evalSlottedTemplate,
      evalSlottedTemplate_renameSlots env callerSlots smap s,
      evalSlottedTemplate_renameSlots env callerSlots smap f,
      evalSlottedTemplate_renameSlots env callerSlots smap t]
  | .lutQuery tid i => by
    simp [renameSlots, evalSlottedTemplate,
      evalSlottedTemplate_renameSlots env callerSlots smap i]

/-! ## 2. Certified Slotted E-Graph Rewrite & Congruence Checker (`checkEqSatCert`) + `Pass.validated` -/

/-- Check whether every `.slot idx` inside `t` satisfies `idx < arity`. -/
def checkSlotsInBounds {R : Type} (arity : Nat) : SlottedTemplate R → Bool
  | .slot idx => decide (idx < arity)
  | .const _ => true
  | .scale _ a => checkSlotsInBounds arity a
  | .add a b | .sub a b | .mul a b => checkSlotsInBounds arity a && checkSlotsInBounds arity b
  | .gammaMux s f t =>
    checkSlotsInBounds arity s && checkSlotsInBounds arity f && checkSlotsInBounds arity t
  | .lutQuery _ i => checkSlotsInBounds arity i

/-- Verified single-step slotted equivalence rules (`SlottedStepRule R`):
    Every rule preserves `evalSlottedTemplate` AND `slottedLutSafe` (never hoisting `lutQuery`
    out of an un-taken `gammaMux` arm!). -/
inductive SlottedStepRule (R : Type) where
  | refl
  | symm (inner : SlottedStepRule R)
  | addZeroRight
  | addZeroLeft
  | subZero
  | subSelfPure
  | mulZeroRightPure
  | mulZeroLeftPure
  | mulOneRight
  | mulOneLeft
  | addComm
  | mulComm
  | constFoldAdd
  | constFoldSub
  | constFoldMul
  | scaleOne
  | scaleZeroPure
  | scaleFuse
  | mulConstToScale
  | factorAddScale
  | gammaConstFalsePure
  | gammaConstTruePure
  | gammaSameArms
  | slotAlphaEq (arity : Nat) (smapL smapR : SlotMap) (base : SlottedTemplate R)
  | congrAdd (rL rR : SlottedStepRule R)
  | congrSub (rL rR : SlottedStepRule R)
  | congrMul (rL rR : SlottedStepRule R)
  | congrScale (rA : SlottedStepRule R)
  | congrGamma (rS rF rT : SlottedStepRule R)
  | congrLut (rIdx : SlottedStepRule R)
  deriving Repr

/-- Decidable validator checking that `lhs` and `rhs` are related by `rule` with valid slot alignments
    and guarded-LUT safety (forbidding dead-arm LUT hoisting!). -/
def checkSlottedStep {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) : SlottedStepRule R → SlottedTemplate R → SlottedTemplate R → Bool
  | .refl, lhs, rhs => decide (lhs = rhs)
  | .symm inner, lhs, rhs => checkSlottedStep env inner rhs lhs
  | .addZeroRight, .add a (.const z), rhs => decide (z = zero ∧ a = rhs)
  | .addZeroLeft, .add (.const z) b, rhs => decide (z = zero ∧ b = rhs)
  | .subZero, .sub a (.const z), rhs => decide (z = zero ∧ a = rhs)
  | .subSelfPure, .sub a b, .const z => isPureNoLut a && decide (a = b ∧ z = zero)
  | .mulZeroRightPure, .mul a (.const z), .const z' => isPureNoLut a && decide (z = zero ∧ z' = zero)
  | .mulZeroLeftPure, .mul (.const z) b, .const z' => isPureNoLut b && decide (z = zero ∧ z' = zero)
  | .mulOneRight, .mul a (.const o), rhs => decide (o = one ∧ a = rhs)
  | .mulOneLeft, .mul (.const o) b, rhs => decide (o = one ∧ b = rhs)
  | .addComm, .add a b, .add b' a' => decide (a = a' ∧ b = b')
  | .mulComm, .mul a b, .mul b' a' => decide (a = a' ∧ b = b')
  | .constFoldAdd, .add (.const a) (.const b), .const c => decide (add a b = c)
  | .constFoldSub, .sub (.const a) (.const b), .const c => decide (sub a b = c)
  | .constFoldMul, .mul (.const a) (.const b), .const c => decide (mul a b = c)
  | .scaleOne, .scale o a, rhs => decide (o = one ∧ a = rhs)
  | .scaleZeroPure, .scale z a, .const z' => isPureNoLut a && decide (z = zero ∧ z' = zero)
  | .scaleFuse, .scale c₁ (.scale c₂ a), .scale c₃ a' => decide (mul c₁ c₂ = c₃ ∧ a = a')
  | .mulConstToScale, .mul lhsM rhsM, .scale c' a' =>
    (match lhsM with | .const c => decide (c = c' ∧ rhsM = a') | _ => false) ||
    (match rhsM with | .const c => decide (c = c' ∧ lhsM = a') | _ => false)
  | .factorAddScale, .add (.scale c₁ a) (.scale c₂ b), .scale c₃ d =>
    decide (add c₁ c₂ = c₃ ∧ a = b ∧ a = d)
  | .gammaConstFalsePure, .gammaMux (.const s) wf wt, rhs =>
    isPureNoLut wt && decide (env.valToIndex s = 0 ∧ wf = rhs)
  | .gammaConstTruePure, .gammaMux (.const s) wf wt, rhs =>
    isPureNoLut wf && decide (env.valToIndex s ≠ 0 ∧ wt = rhs)
  | .gammaSameArms, .gammaMux s wf wt, rhs =>
    isPureNoLut s && decide (wf = wt ∧ wf = rhs)
  | .slotAlphaEq arity smapL smapR base, lhs, rhs =>
    checkSlotsInBounds arity base &&
    decide (smapL.length = arity ∧ smapR.length = arity ∧ smapL = smapR ∧
            lhs = renameSlots smapL base ∧ rhs = renameSlots smapR base)
  | .congrAdd rL rR, .add a₁ b₁, .add a₂ b₂ =>
    checkSlottedStep env rL a₁ a₂ && checkSlottedStep env rR b₁ b₂
  | .congrSub rL rR, .sub a₁ b₁, .sub a₂ b₂ =>
    checkSlottedStep env rL a₁ a₂ && checkSlottedStep env rR b₁ b₂
  | .congrMul rL rR, .mul a₁ b₁, .mul a₂ b₂ =>
    checkSlottedStep env rL a₁ a₂ && checkSlottedStep env rR b₁ b₂
  | .congrScale rA, .scale c₁ a₁, .scale c₂ a₂ =>
    decide (c₁ = c₂) && checkSlottedStep env rA a₁ a₂
  | .congrGamma rS rF rT, .gammaMux s₁ f₁ t₁, .gammaMux s₂ f₂ t₂ =>
    checkSlottedStep env rS s₁ s₂ && checkSlottedStep env rF f₁ f₂ && checkSlottedStep env rT t₁ t₂
  | .congrLut rIdx, .lutQuery tid₁ i₁, .lutQuery tid₂ i₂ =>
    decide (tid₁ = tid₂) && checkSlottedStep env rIdx i₁ i₂
  | _, _, _ => false

/-- **Soundness of Certified Slotted Rewrite & Congruence Steps (`checkSlottedStep_sound`)**:
    Every accepted `SlottedStepRule` preserves BOTH exact denotational evaluation (`evalSlottedTemplate`)
    AND active-path LUT domain safety (`slottedLutSafe`)! -/
theorem checkSlottedStep_sound {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) :
    ∀ (rule : SlottedStepRule R) (lhs rhs : SlottedTemplate R),
      checkSlottedStep env rule lhs rhs = true →
      ∀ slots : List R,
        evalSlottedTemplate env slots rhs = evalSlottedTemplate env slots lhs ∧
        slottedLutSafe env lutOk slots rhs = slottedLutSafe env lutOk slots lhs := by
  intro rule
  induction rule with
  | refl =>
    intro lhs rhs h slots
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    subst h; exact ⟨rfl, rfl⟩
  | symm inner ih =>
    intro lhs rhs h slots
    have ⟨he, hs⟩ := ih rhs lhs h slots
    exact ⟨he.symm, hs.symm⟩
  | addZeroRight =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i a b
    cases b <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, add_zero]
  | addZeroLeft =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i a b
    cases a <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, zero_add]
  | subZero =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i a b
    cases b <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, sub_zero]
  | subSelfPure =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hp, rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, sub_self,
      pureNoLut_implies_lutSafe env lutOk slots _ hp]
  | mulZeroRightPure =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i a b; cases b <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hp, rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, mul_zero,
      pureNoLut_implies_lutSafe env lutOk slots _ hp]
  | mulZeroLeftPure =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i a b; cases a <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hp, rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, zero_mul,
      pureNoLut_implies_lutSafe env lutOk slots _ hp]
  | mulOneRight =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i a b; cases b <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, mul_one]
  | mulOneLeft =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i a b; cases a <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, one_mul]
  | addComm =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, add_comm, Bool.and_comm]
  | mulComm =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, mul_comm, Bool.and_comm]
  | constFoldAdd =>
    intro lhs rhs h slots
    cases lhs <;> try (simp [checkSlottedStep] at h)
    rename_i a b
    cases a <;> cases b <;> cases rhs <;>
      simp only [checkSlottedStep, decide_eq_true_eq, Bool.false_eq_true] at h
    subst h; exact ⟨rfl, rfl⟩
  | constFoldSub =>
    intro lhs rhs h slots
    cases lhs <;> try (simp [checkSlottedStep] at h)
    rename_i a b
    cases a <;> cases b <;> cases rhs <;>
      simp only [checkSlottedStep, decide_eq_true_eq, Bool.false_eq_true] at h
    subst h; exact ⟨rfl, rfl⟩
  | constFoldMul =>
    intro lhs rhs h slots
    cases lhs <;> try (simp [checkSlottedStep] at h)
    rename_i a b
    cases a <;> cases b <;> cases rhs <;>
      simp only [checkSlottedStep, decide_eq_true_eq, Bool.false_eq_true] at h
    subst h; exact ⟨rfl, rfl⟩
  | scaleOne =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, one_mul]
  | scaleZeroPure =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hp, rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, zero_mul,
      pureNoLut_implies_lutSafe env lutOk slots _ hp]
  | scaleFuse =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i c₁ inner; cases inner <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨mul_assoc _ _ _, rfl⟩
  | mulConstToScale =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    rename_i lhsM rhsM c' a'
    simp only [checkSlottedStep, Bool.or_eq_true] at h
    rcases h with hL | hR
    · cases lhsM <;> try cases hL
      simp only [decide_eq_true_eq] at hL
      rcases hL with ⟨rfl, rfl⟩
      simp [evalSlottedTemplate, slottedLutSafe]
    · cases rhsM <;> try cases hR
      simp only [decide_eq_true_eq] at hR
      rcases hR with ⟨rfl, rfl⟩
      simp [evalSlottedTemplate, slottedLutSafe, mul_comm]
  | factorAddScale =>
    intro lhs rhs h slots
    cases lhs <;> try (simp [checkSlottedStep] at h)
    rename_i la lb
    cases la <;> cases lb <;> cases rhs <;>
      simp only [checkSlottedStep, decide_eq_true_eq, Bool.false_eq_true] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨right_distrib _ _ _, (Bool.and_self _).symm⟩
  | gammaConstFalsePure =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i s wf wt; cases s <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨_, hs0, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, hs0]
  | gammaConstTruePure =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i s wf wt; cases s <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨_, hsNe, rfl⟩
    have hb : (env.valToIndex _ == 0) = false := beq_eq_false_iff_ne.mpr hsNe
    simp [evalSlottedTemplate, slottedLutSafe, hb]
  | gammaSameArms =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hp, rfl, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, pureNoLut_implies_lutSafe env lutOk slots _ hp]
  | slotAlphaEq arity smapL smapR base =>
    intro lhs rhs h slots
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨_, _, _, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | congrAdd rL rR ihL ihR =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true] at h
    obtain ⟨he1, hs1⟩ := ihL _ _ h.1 slots
    obtain ⟨he2, hs2⟩ := ihR _ _ h.2 slots
    simp [evalSlottedTemplate, slottedLutSafe, he1, he2, hs1, hs2]
  | congrSub rL rR ihL ihR =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true] at h
    obtain ⟨he1, hs1⟩ := ihL _ _ h.1 slots
    obtain ⟨he2, hs2⟩ := ihR _ _ h.2 slots
    simp [evalSlottedTemplate, slottedLutSafe, he1, he2, hs1, hs2]
  | congrMul rL rR ihL ihR =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true] at h
    obtain ⟨he1, hs1⟩ := ihL _ _ h.1 slots
    obtain ⟨he2, hs2⟩ := ihR _ _ h.2 slots
    simp [evalSlottedTemplate, slottedLutSafe, he1, he2, hs1, hs2]
  | congrScale rA ihA =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hA⟩
    obtain ⟨heA, hsA⟩ := ihA _ _ hA slots
    simp [evalSlottedTemplate, slottedLutSafe, heA, hsA]
  | congrGamma rS rF rT ihS ihF ihT =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true] at h
    obtain ⟨heS, hsS⟩ := ihS _ _ h.1.1 slots
    obtain ⟨heF, hsF⟩ := ihF _ _ h.1.2 slots
    obtain ⟨heT, hsT⟩ := ihT _ _ h.2 slots
    simp [evalSlottedTemplate, slottedLutSafe, heS, heF, heT, hsS, hsF, hsT]
  | congrLut rIdx ihIdx =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hIdx⟩
    obtain ⟨heI, hsI⟩ := ihIdx _ _ hIdx slots
    simp [evalSlottedTemplate, slottedLutSafe, heI, hsI]

/-! ## 3. Multi-Step `EqSatCert` over `RvsdgRegion`, `Pass.validated` & Soundness Falsifiers -/

def substSlottedTemplate {R : Type} [CommRingOps R] (args : List (SlottedTemplate R)) :
    SlottedTemplate R → SlottedTemplate R
  | .slot idx => args[idx]?.getD (.const zero)
  | .const v => .const v
  | .add a b => .add (substSlottedTemplate args a) (substSlottedTemplate args b)
  | .sub a b => .sub (substSlottedTemplate args a) (substSlottedTemplate args b)
  | .mul a b => .mul (substSlottedTemplate args a) (substSlottedTemplate args b)
  | .scale c a => .scale c (substSlottedTemplate args a)
  | .gammaMux s f t =>
    .gammaMux (substSlottedTemplate args s) (substSlottedTemplate args f) (substSlottedTemplate args t)
  | .lutQuery tid i => .lutQuery tid (substSlottedTemplate args i)

theorem eval_substSlottedTemplate {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) (args : List (SlottedTemplate R)) :
    ∀ t : SlottedTemplate R,
      evalSlottedTemplate env inVals (substSlottedTemplate args t) =
        evalSlottedTemplate env (args.map (evalSlottedTemplate env inVals)) t
  | .slot idx => by
    simp only [substSlottedTemplate, evalSlottedTemplate]
    by_cases h : idx < args.length
    · simp [h]
    · have h1 : args[idx]? = none := List.getElem?_eq_none (by omega)
      have h2 : (args.map (evalSlottedTemplate env inVals))[idx]? = none :=
        List.getElem?_eq_none (by simp; omega)
      rw [h1, h2]; rfl
  | .const _ => rfl
  | .add a b => by
    simp [substSlottedTemplate, evalSlottedTemplate,
      eval_substSlottedTemplate env inVals args a, eval_substSlottedTemplate env inVals args b]
  | .sub a b => by
    simp [substSlottedTemplate, evalSlottedTemplate,
      eval_substSlottedTemplate env inVals args a, eval_substSlottedTemplate env inVals args b]
  | .mul a b => by
    simp [substSlottedTemplate, evalSlottedTemplate,
      eval_substSlottedTemplate env inVals args a, eval_substSlottedTemplate env inVals args b]
  | .scale c a => by
    simp [substSlottedTemplate, evalSlottedTemplate, eval_substSlottedTemplate env inVals args a]
  | .gammaMux s f t => by
    simp [substSlottedTemplate, evalSlottedTemplate,
      eval_substSlottedTemplate env inVals args s,
      eval_substSlottedTemplate env inVals args f,
      eval_substSlottedTemplate env inVals args t]
  | .lutQuery tid i => by
    simp [substSlottedTemplate, evalSlottedTemplate, eval_substSlottedTemplate env inVals args i]

def portToSlotted {R : Type} [CommRingOps R] (nodeTs : List (SlottedTemplate R)) :
    PortRef R → Option (SlottedTemplate R)
  | .input idx => some (.slot idx)
  | .node idx => nodeTs[idx]?
  | .const v => some (.const v)
  | .erased => some (.const zero)

mutual
/-- Lift a stateless acyclic `RvsdgRegion` (with simple dataflow, LUTs, and 2-arm `γ`-regions)
    into output `SlottedTemplate`s over the region's input slots. -/
def regionToSlotted {R : Type} [CommRingOps R] :
    RvsdgRegion R → Option (List (SlottedTemplate R))
  | .mk _ (some _) _ _ _ => none
  | .mk _ _ _ _ (some _) => none
  | .mk _ none ns outs none => do
    let nodeTs ← nodesToSlotted ns []
    outs.mapM (portToSlotted nodeTs)
termination_by r => (sizeOf r, 0)
decreasing_by simp_wf; omega

def nodesToSlotted {R : Type} [CommRingOps R] :
    List (RvsdgNode R) → List (SlottedTemplate R) → Option (List (SlottedTemplate R))
  | [], acc => some acc
  | n :: ns, acc => do
    let t ← nodeToSlotted acc n
    nodesToSlotted ns (acc ++ [t])
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

def nodeToSlotted {R : Type} [CommRingOps R] (acc : List (SlottedTemplate R)) :
    RvsdgNode R → Option (SlottedTemplate R)
  | .simple (.const v) none => some (.const v)
  | .simple (.add a b) none => do
    return .add (← portToSlotted acc a) (← portToSlotted acc b)
  | .simple (.sub a b) none => do
    return .sub (← portToSlotted acc a) (← portToSlotted acc b)
  | .simple (.mul a b) none => do
    return .mul (← portToSlotted acc a) (← portToSlotted acc b)
  | .simple (.scale c a) none => do
    return .scale c (← portToSlotted acc a)
  | .simple (.lutQuery tid i) none => do
    return .lutQuery tid (← portToSlotted acc i)
  | .gamma pred inputs none (armF :: armT :: []) outIdx none => do
    let sp ← portToSlotted acc pred
    let inTs ← inputs.mapM (portToSlotted acc)
    let fOuts ← regionToSlotted armF
    let tOuts ← regionToSlotted armT
    let ft ← fOuts[outIdx]?
    let tt ← tOuts[outIdx]?
    return .gammaMux sp (substSlottedTemplate inTs ft) (substSlottedTemplate inTs tt)
  | _ => none
termination_by n => (sizeOf n, 0)
decreasing_by
  all_goals simp_wf; omega
end

private theorem portToSlotted_eval {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) (nodeTs : List (SlottedTemplate R))
    (p : PortRef R) (t : SlottedTemplate R) (hp : portToSlotted nodeTs p = some t) :
    evalSlottedTemplate env inVals t =
      evalPortRef inVals (nodeTs.map (evalSlottedTemplate env inVals)) p := by
  cases p with
  | input idx =>
    simp only [portToSlotted, Option.some.injEq] at hp; subst hp; rfl
  | const v =>
    simp only [portToSlotted, Option.some.injEq] at hp; subst hp; rfl
  | erased =>
    simp only [portToSlotted, Option.some.injEq] at hp; subst hp; rfl
  | node idx =>
    simp only [portToSlotted] at hp
    have hlt : idx < nodeTs.length :=
      Decidable.byContradiction fun hge => by
        rw [List.getElem?_eq_none (by omega)] at hp; cases hp
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hp
    subst hp
    simp [evalPortRef, hlt]

private theorem mapM_portToSlotted_eval {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) (nodeTs : List (SlottedTemplate R)) :
    ∀ (ps : List (PortRef R)) (ts : List (SlottedTemplate R)),
      ps.mapM (portToSlotted nodeTs) = some ts →
      ts.map (evalSlottedTemplate env inVals) =
        ps.map (evalPortRef inVals (nodeTs.map (evalSlottedTemplate env inVals)))
  | [], ts, h => by simp at h; subst h; rfl
  | p :: ps, ts, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hp : portToSlotted nodeTs p with
    | none => rw [hp] at h; cases h
    | some tp =>
      rw [hp] at h; dsimp only at h
      cases hps : ps.mapM (portToSlotted nodeTs) with
      | none => rw [hps] at h; cases h
      | some tps =>
        rw [hps] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        simp [portToSlotted_eval env inVals nodeTs p tp hp,
          mapM_portToSlotted_eval env inVals nodeTs ps tps hps]

mutual
private theorem regionToSlotted_eval {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) :
    ∀ (reg : RvsdgRegion R) (ts : List (SlottedTemplate R)),
      regionToSlotted reg = some ts →
      ∀ (inVals : List R) (st : LinStore R),
        evalRegion env reg inVals st = (ts.map (evalSlottedTemplate env inVals), st)
  | .mk _ (some _) _ _ _, _, h, _, _ => by simp [regionToSlotted] at h
  | .mk _ none _ _ (some _), _, h, _, _ => by simp [regionToSlotted] at h
  | .mk numIn none ns outs none, ts, h, inVals, st => by
    simp only [regionToSlotted, bind, Option.bind] at h
    cases hns : nodesToSlotted ns [] with
    | none => rw [hns] at h; cases h
    | some nodeTs =>
      rw [hns] at h; dsimp only at h
      have hNodes := nodesToSlotted_eval env ns [] nodeTs hns inVals st
      simp only [List.map_nil] at hNodes
      simp only [evalRegion, hNodes]
      exact Prod.ext (mapM_portToSlotted_eval env inVals nodeTs outs ts h).symm rfl
termination_by reg => (sizeOf reg, 0)
decreasing_by simp_wf; omega

private theorem nodesToSlotted_eval {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) :
    ∀ (ns : List (RvsdgNode R)) (acc nodeTs : List (SlottedTemplate R)),
      nodesToSlotted ns acc = some nodeTs →
      ∀ (inVals : List R) (st : LinStore R),
        evalNodes env inVals ns (acc.map (evalSlottedTemplate env inVals)) st =
          (nodeTs.map (evalSlottedTemplate env inVals), st)
  | [], acc, nodeTs, h, _, _ => by
    simp only [nodesToSlotted, Option.some.injEq] at h
    subst h; simp [evalNodes]
  | n :: ns, acc, nodeTs, h, inVals, st => by
    simp only [nodesToSlotted, bind, Option.bind] at h
    cases hn : nodeToSlotted acc n with
    | none => rw [hn] at h; cases h
    | some tn =>
      rw [hn] at h; dsimp only at h
      have h1 := nodeToSlotted_eval env acc n tn hn inVals st
      have h2 := nodesToSlotted_eval env ns (acc ++ [tn]) nodeTs h inVals st
      simp only [evalNodes, h1, List.map_append, List.map_cons, List.map_nil] at h2 ⊢
      exact h2
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

private theorem nodeToSlotted_eval {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) :
    ∀ (acc : List (SlottedTemplate R)) (n : RvsdgNode R) (tn : SlottedTemplate R),
      nodeToSlotted acc n = some tn →
      ∀ (inVals : List R) (st : LinStore R),
        evalNode env inVals (acc.map (evalSlottedTemplate env inVals)) st n =
          (evalSlottedTemplate env inVals tn, st)
  | acc, .simple (.const v) none, tn, h, _, _ => by
    simp only [nodeToSlotted, Option.some.injEq] at h
    subst h; simp [evalNode, evalSimpleOp, evalSlottedTemplate]
  | acc, .simple (.add a b) none, tn, h, inVals, st => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; dsimp only at h
      cases hb : portToSlotted acc b with
      | none => rw [hb] at h; cases h
      | some tb =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp [evalNode, evalSimpleOp, evalSlottedTemplate,
          portToSlotted_eval env inVals acc a ta ha,
          portToSlotted_eval env inVals acc b tb hb]
  | acc, .simple (.sub a b) none, tn, h, inVals, st => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; dsimp only at h
      cases hb : portToSlotted acc b with
      | none => rw [hb] at h; cases h
      | some tb =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp [evalNode, evalSimpleOp, evalSlottedTemplate,
          portToSlotted_eval env inVals acc a ta ha,
          portToSlotted_eval env inVals acc b tb hb]
  | acc, .simple (.mul a b) none, tn, h, inVals, st => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; dsimp only at h
      cases hb : portToSlotted acc b with
      | none => rw [hb] at h; cases h
      | some tb =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp [evalNode, evalSimpleOp, evalSlottedTemplate,
          portToSlotted_eval env inVals acc a ta ha,
          portToSlotted_eval env inVals acc b tb hb]
  | acc, .simple (.scale c a) none, tn, h, inVals, st => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp [evalNode, evalSimpleOp, evalSlottedTemplate,
        portToSlotted_eval env inVals acc a ta ha]
  | acc, .simple (.lutQuery tid i) none, tn, h, inVals, st => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases hi : portToSlotted acc i with
    | none => rw [hi] at h; cases h
    | some ti =>
      rw [hi] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp [evalNode, evalSimpleOp, evalSlottedTemplate,
        portToSlotted_eval env inVals acc i ti hi]
  | acc, .gamma pred inputs none (armF :: armT :: []) outIdx none, tn, h, inVals, st => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases hp : portToSlotted acc pred with
    | none => rw [hp] at h; cases h
    | some sp =>
      rw [hp] at h; dsimp only at h
      cases hin : inputs.mapM (portToSlotted acc) with
      | none => rw [hin] at h; cases h
      | some inTs =>
        rw [hin] at h; dsimp only at h
        cases hf : regionToSlotted armF with
        | none => rw [hf] at h; cases h
        | some fOuts =>
          rw [hf] at h; dsimp only at h
          cases ht : regionToSlotted armT with
          | none => rw [ht] at h; cases h
          | some tOuts =>
            rw [ht] at h; dsimp only at h
            cases hfo : fOuts[outIdx]? with
            | none => rw [hfo] at h; cases h
            | some ft =>
              rw [hfo] at h; dsimp only at h
              cases hto : tOuts[outIdx]? with
              | none => rw [hto] at h; cases h
              | some tt =>
                rw [hto] at h; simp only [pure, Option.some.injEq] at h; subst h
                have hPred := portToSlotted_eval env inVals acc pred sp hp
                have hArgs := mapM_portToSlotted_eval env inVals acc inputs inTs hin
                let armVals := inTs.map (evalSlottedTemplate env inVals)
                have hEf := regionToSlotted_eval env armF fOuts hf armVals st
                have hEt := regionToSlotted_eval env armT tOuts ht armVals st
                have hGetF : (fOuts.map (evalSlottedTemplate env armVals))[outIdx]?.getD zero =
                    evalSlottedTemplate env armVals ft := by
                  have hlt : outIdx < fOuts.length :=
                    Decidable.byContradiction fun hg => by rw [List.getElem?_eq_none (by omega)] at hfo; cases hfo
                  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hfo; subst hfo
                  simp [hlt]
                have hGetT : (tOuts.map (evalSlottedTemplate env armVals))[outIdx]?.getD zero =
                    evalSlottedTemplate env armVals tt := by
                  have hlt : outIdx < tOuts.length :=
                    Decidable.byContradiction fun hg => by rw [List.getElem?_eq_none (by omega)] at hto; cases hto
                  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hto; subst hto
                  simp [hlt]
                simp only [evalNode, ← hPred, ← hArgs, evalSlottedTemplate,
                  eval_substSlottedTemplate]
                cases hSel : env.valToIndex (evalSlottedTemplate env inVals sp) with
                | zero =>
                  simp only [beq_self_eq_true, ↓reduceIte, evalGammaArm]
                  change (let res := evalRegion env armF armVals st; (res.1[outIdx]?.getD zero, res.2)) = _
                  rw [hEf]; dsimp only; rw [hGetF]
                | succ k =>
                  have hNe0 : (k + 1 == 0) = false := rfl
                  simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
                  cases k with
                  | zero =>
                    simp only [evalGammaArm]
                    change (let res := evalRegion env armT armVals st; (res.1[outIdx]?.getD zero, res.2)) = _
                    rw [hEt]; dsimp only; rw [hGetT]
                  | succ m =>
                    simp only [evalGammaArm]
                    change (let res := evalRegion env armT armVals st; (res.1[outIdx]?.getD zero, res.2)) = _
                    rw [hEt]; dsimp only; rw [hGetT]
  | _, .simple _ (some _), _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.eqZero _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.bitAnd _ _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.bitXor _ _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.coprocCall _ _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.stateRead _ _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.stateWrite _ _ _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .gamma _ _ (some _) _ _ _, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .gamma _ _ none _ _ (some _), _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .gamma _ _ none [] _ none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .gamma _ _ none [_] _ none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .gamma _ _ none (_ :: _ :: _ :: _) _ none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .theta _ _ _ _ _ _, _, h, _, _ => by simp [nodeToSlotted] at h
termination_by _ n => (sizeOf n, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- Evaluate wire lookup-safety along a `PortRef` given entry-port safeties `inSafes` and SSA node safeties `nodeSafes`. -/
def evalPortLutSafe {R : Type} (inSafes nodeSafes : List Bool) : PortRef R → Bool
  | .input idx => inSafes[idx]?.getD true
  | .node idx => nodeSafes[idx]?.getD true
  | .const _ | .erased => true

mutual
/-- Semantic active-path lookup-safety of an `RvsdgRegion`'s outputs (`evalRegionWithLutSafe`):
    tracks `(value, lutSafe)` on every wire, demanding `lutOk tid idxVal` at active `lutQuery`s
    and propagating only the active arm's `lutSafe` across 2-arm `γ`-regions! -/
def evalRegionWithLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) :
    RvsdgRegion R → List R → List Bool → List (R × Bool)
  | .mk _ _ ns outs _, inVals, inSafes =>
    let (nodeVals, nodeSafes) := evalNodesWithLutSafe env lutOk inVals inSafes ns [] []
    outs.map (fun p => (evalPortRef inVals nodeVals p, evalPortLutSafe inSafes nodeSafes p))
termination_by r => (sizeOf r, 0)
decreasing_by simp_wf; omega

def evalNodesWithLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (inVals : List R) (inSafes : List Bool) :
    List (RvsdgNode R) → List R → List Bool → List R × List Bool
  | [], nodeVals, nodeSafes => (nodeVals, nodeSafes)
  | n :: ns, nodeVals, nodeSafes =>
    let (v, s) := evalNodeWithLutSafe env lutOk inVals inSafes nodeVals nodeSafes n
    evalNodesWithLutSafe env lutOk inVals inSafes ns (nodeVals ++ [v]) (nodeSafes ++ [s])
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

def evalNodeWithLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool)
    (inVals : List R) (inSafes : List Bool) (nodeVals : List R) (nodeSafes : List Bool) :
    RvsdgNode R → R × Bool
  | .simple (.const v) _ => (v, true)
  | .simple (.add a b) _ =>
    (add (evalPortRef inVals nodeVals a) (evalPortRef inVals nodeVals b),
     evalPortLutSafe inSafes nodeSafes a && evalPortLutSafe inSafes nodeSafes b)
  | .simple (.sub a b) _ =>
    (sub (evalPortRef inVals nodeVals a) (evalPortRef inVals nodeVals b),
     evalPortLutSafe inSafes nodeSafes a && evalPortLutSafe inSafes nodeSafes b)
  | .simple (.mul a b) _ =>
    (mul (evalPortRef inVals nodeVals a) (evalPortRef inVals nodeVals b),
     evalPortLutSafe inSafes nodeSafes a && evalPortLutSafe inSafes nodeSafes b)
  | .simple (.scale c a) _ =>
    (mul c (evalPortRef inVals nodeVals a), evalPortLutSafe inSafes nodeSafes a)
  | .simple (.lutQuery tid i) _ =>
    let vi := evalPortRef inVals nodeVals i
    (env.lutLookup tid vi, evalPortLutSafe inSafes nodeSafes i && lutOk tid vi)
  | .gamma pred inputs _ (armF :: armT :: []) outIdx _ =>
    let vp := evalPortRef inVals nodeVals pred
    let sp := evalPortLutSafe inSafes nodeSafes pred
    let armVals := inputs.map (evalPortRef inVals nodeVals)
    let armSafes := inputs.map (evalPortLutSafe inSafes nodeSafes)
    let armRes :=
      if env.valToIndex vp == 0 then
        evalRegionWithLutSafe env lutOk armF armVals armSafes
      else
        evalRegionWithLutSafe env lutOk armT armVals armSafes
    let (vo, so) := armRes[outIdx]?.getD (zero, true)
    (vo, sp && so)
  | n =>
    ((evalNode env inVals nodeVals [] n).1, true)
termination_by n => (sizeOf n, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- Per-output active-path lookup-safety vector of `reg` on `inVals` under `lutOk`. -/
def evalRegionLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (reg : RvsdgRegion R) (inVals : List R) : List Bool :=
  (evalRegionWithLutSafe env lutOk reg inVals []).map Prod.snd

def slottedLutSafeWith {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (slots : List R) (slotSafes : List Bool) :
    SlottedTemplate R → Bool
  | .slot idx => slotSafes[idx]?.getD true
  | .const _ => true
  | .scale _ a => slottedLutSafeWith env lutOk slots slotSafes a
  | .add a b | .sub a b | .mul a b =>
    slottedLutSafeWith env lutOk slots slotSafes a && slottedLutSafeWith env lutOk slots slotSafes b
  | .gammaMux sel wf wt =>
    slottedLutSafeWith env lutOk slots slotSafes sel &&
    (if env.valToIndex (evalSlottedTemplate env slots sel) == 0 then
      slottedLutSafeWith env lutOk slots slotSafes wf
     else
      slottedLutSafeWith env lutOk slots slotSafes wt)
  | .lutQuery tid idx =>
    slottedLutSafeWith env lutOk slots slotSafes idx && lutOk tid (evalSlottedTemplate env slots idx)

private theorem slottedLutSafeWith_nil {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (slots : List R) :
    ∀ t : SlottedTemplate R,
      slottedLutSafeWith env lutOk slots [] t = slottedLutSafe env lutOk slots t
  | .slot _ => by simp [slottedLutSafeWith, slottedLutSafe]
  | .const _ => rfl
  | .scale _ a => slottedLutSafeWith_nil env lutOk slots a
  | .add a b | .sub a b | .mul a b => by
    simp [slottedLutSafeWith, slottedLutSafe,
      slottedLutSafeWith_nil env lutOk slots a, slottedLutSafeWith_nil env lutOk slots b]
  | .gammaMux s f t => by
    simp [slottedLutSafeWith, slottedLutSafe,
      slottedLutSafeWith_nil env lutOk slots s,
      slottedLutSafeWith_nil env lutOk slots f,
      slottedLutSafeWith_nil env lutOk slots t]
  | .lutQuery _ i => by
    simp [slottedLutSafeWith, slottedLutSafe, slottedLutSafeWith_nil env lutOk slots i]

private theorem slottedLutSafeWith_subst {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool)
    (inVals : List R) (inSafes : List Bool) (args : List (SlottedTemplate R)) :
    ∀ t : SlottedTemplate R,
      slottedLutSafeWith env lutOk inVals inSafes (substSlottedTemplate args t) =
        slottedLutSafeWith env lutOk
          (args.map (evalSlottedTemplate env inVals))
          (args.map (slottedLutSafeWith env lutOk inVals inSafes)) t
  | .slot idx => by
    simp only [substSlottedTemplate, slottedLutSafeWith]
    by_cases h : idx < args.length
    · simp [h]
    · have h1 : args[idx]? = none := List.getElem?_eq_none (by omega)
      have h2 : (args.map (slottedLutSafeWith env lutOk inVals inSafes))[idx]? = none :=
        List.getElem?_eq_none (by simp; omega)
      rw [h1, h2]; rfl
  | .const _ => rfl
  | .scale _ a => slottedLutSafeWith_subst env lutOk inVals inSafes args a
  | .add a b | .sub a b | .mul a b => by
    simp [substSlottedTemplate, slottedLutSafeWith,
      slottedLutSafeWith_subst env lutOk inVals inSafes args a,
      slottedLutSafeWith_subst env lutOk inVals inSafes args b]
  | .gammaMux s f t => by
    simp [substSlottedTemplate, slottedLutSafeWith, eval_substSlottedTemplate,
      slottedLutSafeWith_subst env lutOk inVals inSafes args s,
      slottedLutSafeWith_subst env lutOk inVals inSafes args f,
      slottedLutSafeWith_subst env lutOk inVals inSafes args t]
  | .lutQuery _ i => by
    simp [substSlottedTemplate, slottedLutSafeWith, eval_substSlottedTemplate,
      slottedLutSafeWith_subst env lutOk inVals inSafes args i]

private theorem portToSlotted_lutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool)
    (inVals : List R) (inSafes : List Bool) (nodeTs : List (SlottedTemplate R))
    (p : PortRef R) (t : SlottedTemplate R) (hp : portToSlotted nodeTs p = some t) :
    slottedLutSafeWith env lutOk inVals inSafes t =
      evalPortLutSafe inSafes (nodeTs.map (slottedLutSafeWith env lutOk inVals inSafes)) p := by
  cases p with
  | input idx =>
    simp only [portToSlotted, Option.some.injEq] at hp; subst hp; rfl
  | const v =>
    simp only [portToSlotted, Option.some.injEq] at hp; subst hp; rfl
  | erased =>
    simp only [portToSlotted, Option.some.injEq] at hp; subst hp; rfl
  | node idx =>
    simp only [portToSlotted] at hp
    have hlt : idx < nodeTs.length :=
      Decidable.byContradiction fun hge => by
        rw [List.getElem?_eq_none (by omega)] at hp; cases hp
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hp
    subst hp
    simp [evalPortLutSafe, hlt]

private theorem mapM_portToSlotted_lutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool)
    (inVals : List R) (inSafes : List Bool) (nodeTs : List (SlottedTemplate R)) :
    ∀ (ps : List (PortRef R)) (ts : List (SlottedTemplate R)),
      ps.mapM (portToSlotted nodeTs) = some ts →
      ts.map (slottedLutSafeWith env lutOk inVals inSafes) =
        ps.map (evalPortLutSafe inSafes (nodeTs.map (slottedLutSafeWith env lutOk inVals inSafes)))
  | [], ts, h => by simp at h; subst h; rfl
  | p :: ps, ts, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hp : portToSlotted nodeTs p with
    | none => rw [hp] at h; cases h
    | some tp =>
      rw [hp] at h; dsimp only at h
      cases hps : ps.mapM (portToSlotted nodeTs) with
      | none => rw [hps] at h; cases h
      | some tps =>
        rw [hps] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        simp [portToSlotted_lutSafe env lutOk inVals inSafes nodeTs p tp hp,
          mapM_portToSlotted_lutSafe env lutOk inVals inSafes nodeTs ps tps hps]

mutual
private theorem regionToSlotted_withLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) :
    ∀ (reg : RvsdgRegion R) (ts : List (SlottedTemplate R)),
      regionToSlotted reg = some ts →
      ∀ (inVals : List R) (inSafes : List Bool),
        evalRegionWithLutSafe env lutOk reg inVals inSafes =
          ts.map (fun t => (evalSlottedTemplate env inVals t, slottedLutSafeWith env lutOk inVals inSafes t))
  | .mk _ (some _) _ _ _, _, h, _, _ => by simp [regionToSlotted] at h
  | .mk _ none _ _ (some _), _, h, _, _ => by simp [regionToSlotted] at h
  | .mk numIn none ns outs none, ts, h, inVals, inSafes => by
    simp only [regionToSlotted, bind, Option.bind] at h
    cases hns : nodesToSlotted ns [] with
    | none => rw [hns] at h; cases h
    | some nodeTs =>
      rw [hns] at h; dsimp only at h
      have hNodes := nodesToSlotted_withLutSafe env lutOk ns [] nodeTs hns inVals inSafes
      simp only [List.map_nil] at hNodes
      simp only [evalRegionWithLutSafe, hNodes]
      clear hns hNodes
      induction outs generalizing ts with
      | nil => simp at h; subst h; rfl
      | cons p ps ih =>
        simp only [List.mapM_cons, bind, Option.bind] at h
        cases hp : portToSlotted nodeTs p with
        | none => rw [hp] at h; cases h
        | some tp =>
          rw [hp] at h; dsimp only at h
          cases hps : ps.mapM (portToSlotted nodeTs) with
          | none => rw [hps] at h; cases h
          | some tps =>
            rw [hps] at h; simp only [pure, Option.some.injEq] at h; subst h
            simp [portToSlotted_eval env inVals nodeTs p tp hp,
              portToSlotted_lutSafe env lutOk inVals inSafes nodeTs p tp hp,
              ih tps hps]
termination_by reg => (sizeOf reg, 0)
decreasing_by simp_wf; omega

private theorem nodesToSlotted_withLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) :
    ∀ (ns : List (RvsdgNode R)) (acc nodeTs : List (SlottedTemplate R)),
      nodesToSlotted ns acc = some nodeTs →
      ∀ (inVals : List R) (inSafes : List Bool),
        evalNodesWithLutSafe env lutOk inVals inSafes ns
          (acc.map (evalSlottedTemplate env inVals))
          (acc.map (slottedLutSafeWith env lutOk inVals inSafes)) =
          (nodeTs.map (evalSlottedTemplate env inVals),
           nodeTs.map (slottedLutSafeWith env lutOk inVals inSafes))
  | [], acc, nodeTs, h, _, _ => by
    simp only [nodesToSlotted, Option.some.injEq] at h; subst h; simp [evalNodesWithLutSafe]
  | n :: ns, acc, nodeTs, h, inVals, inSafes => by
    simp only [nodesToSlotted, bind, Option.bind] at h
    cases hn : nodeToSlotted acc n with
    | none => rw [hn] at h; cases h
    | some tn =>
      rw [hn] at h; dsimp only at h
      have h1 := nodeToSlotted_withLutSafe env lutOk acc n tn hn inVals inSafes
      have h2 := nodesToSlotted_withLutSafe env lutOk ns (acc ++ [tn]) nodeTs h inVals inSafes
      simp only [evalNodesWithLutSafe, h1, List.map_append, List.map_cons, List.map_nil] at h2 ⊢
      exact h2
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

private theorem nodeToSlotted_withLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) :
    ∀ (acc : List (SlottedTemplate R)) (n : RvsdgNode R) (tn : SlottedTemplate R),
      nodeToSlotted acc n = some tn →
      ∀ (inVals : List R) (inSafes : List Bool),
        evalNodeWithLutSafe env lutOk inVals inSafes
          (acc.map (evalSlottedTemplate env inVals))
          (acc.map (slottedLutSafeWith env lutOk inVals inSafes)) n =
          (evalSlottedTemplate env inVals tn, slottedLutSafeWith env lutOk inVals inSafes tn)
  | acc, .simple (.const v) none, tn, h, _, _ => by
    simp only [nodeToSlotted, Option.some.injEq] at h
    subst h; simp [evalNodeWithLutSafe, evalSlottedTemplate, slottedLutSafeWith]
  | acc, .simple (.add a b) none, tn, h, inVals, inSafes => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; dsimp only at h
      cases hb : portToSlotted acc b with
      | none => rw [hb] at h; cases h
      | some tb =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp [evalNodeWithLutSafe, evalSlottedTemplate, slottedLutSafeWith,
          portToSlotted_eval env inVals acc a ta ha,
          portToSlotted_eval env inVals acc b tb hb,
          portToSlotted_lutSafe env lutOk inVals inSafes acc a ta ha,
          portToSlotted_lutSafe env lutOk inVals inSafes acc b tb hb]
  | acc, .simple (.sub a b) none, tn, h, inVals, inSafes => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; dsimp only at h
      cases hb : portToSlotted acc b with
      | none => rw [hb] at h; cases h
      | some tb =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp [evalNodeWithLutSafe, evalSlottedTemplate, slottedLutSafeWith,
          portToSlotted_eval env inVals acc a ta ha,
          portToSlotted_eval env inVals acc b tb hb,
          portToSlotted_lutSafe env lutOk inVals inSafes acc a ta ha,
          portToSlotted_lutSafe env lutOk inVals inSafes acc b tb hb]
  | acc, .simple (.mul a b) none, tn, h, inVals, inSafes => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; dsimp only at h
      cases hb : portToSlotted acc b with
      | none => rw [hb] at h; cases h
      | some tb =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp [evalNodeWithLutSafe, evalSlottedTemplate, slottedLutSafeWith,
          portToSlotted_eval env inVals acc a ta ha,
          portToSlotted_eval env inVals acc b tb hb,
          portToSlotted_lutSafe env lutOk inVals inSafes acc a ta ha,
          portToSlotted_lutSafe env lutOk inVals inSafes acc b tb hb]
  | acc, .simple (.scale c a) none, tn, h, inVals, inSafes => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp [evalNodeWithLutSafe, evalSlottedTemplate, slottedLutSafeWith,
        portToSlotted_eval env inVals acc a ta ha,
        portToSlotted_lutSafe env lutOk inVals inSafes acc a ta ha]
  | acc, .simple (.lutQuery tid i) none, tn, h, inVals, inSafes => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases hi : portToSlotted acc i with
    | none => rw [hi] at h; cases h
    | some ti =>
      rw [hi] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp [evalNodeWithLutSafe, evalSlottedTemplate, slottedLutSafeWith,
        portToSlotted_eval env inVals acc i ti hi,
        portToSlotted_lutSafe env lutOk inVals inSafes acc i ti hi]
  | acc, .gamma pred inputs none (armF :: armT :: []) outIdx none, tn, h, inVals, inSafes => by
    simp only [nodeToSlotted, bind, Option.bind] at h
    cases hp : portToSlotted acc pred with
    | none => rw [hp] at h; cases h
    | some sp =>
      rw [hp] at h; dsimp only at h
      cases hin : inputs.mapM (portToSlotted acc) with
      | none => rw [hin] at h; cases h
      | some inTs =>
        rw [hin] at h; dsimp only at h
        cases hf : regionToSlotted armF with
        | none => rw [hf] at h; cases h
        | some fOuts =>
          rw [hf] at h; dsimp only at h
          cases ht : regionToSlotted armT with
          | none => rw [ht] at h; cases h
          | some tOuts =>
            rw [ht] at h; dsimp only at h
            cases hfo : fOuts[outIdx]? with
            | none => rw [hfo] at h; cases h
            | some ft =>
              rw [hfo] at h; dsimp only at h
              cases hto : tOuts[outIdx]? with
              | none => rw [hto] at h; cases h
              | some tt =>
                rw [hto] at h; simp only [pure, Option.some.injEq] at h; subst h
                have hPredV := portToSlotted_eval env inVals acc pred sp hp
                have hPredS := portToSlotted_lutSafe env lutOk inVals inSafes acc pred sp hp
                have hArgsV := mapM_portToSlotted_eval env inVals acc inputs inTs hin
                have hArgsS := mapM_portToSlotted_lutSafe env lutOk inVals inSafes acc inputs inTs hin
                let armVals := inTs.map (evalSlottedTemplate env inVals)
                let armSafes := inTs.map (slottedLutSafeWith env lutOk inVals inSafes)
                have hEf := regionToSlotted_withLutSafe env lutOk armF fOuts hf armVals armSafes
                have hEt := regionToSlotted_withLutSafe env lutOk armT tOuts ht armVals armSafes
                simp only [evalNodeWithLutSafe, ← hPredV, ← hPredS, ← hArgsV, ← hArgsS,
                  evalSlottedTemplate, slottedLutSafeWith,
                  eval_substSlottedTemplate, slottedLutSafeWith_subst]
                by_cases hZero : (env.valToIndex (evalSlottedTemplate env inVals sp) == 0) = true
                · simp [hZero, armVals, armSafes, hEf, List.getElem?_map, hfo]
                · simp [hZero, armVals, armSafes, hEt, List.getElem?_map, hto]
  | _, .simple _ (some _), _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.eqZero _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.bitAnd _ _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.bitXor _ _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.coprocCall _ _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.stateRead _ _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .simple (.stateWrite _ _ _) none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .gamma _ _ (some _) _ _ _, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .gamma _ _ none _ _ (some _), _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .gamma _ _ none [] _ none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .gamma _ _ none [_] _ none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .gamma _ _ none (_ :: _ :: _ :: _) _ none, _, h, _, _ => by simp [nodeToSlotted] at h
  | _, .theta _ _ _ _ _ _, _, h, _, _ => by simp [nodeToSlotted] at h
termination_by _ n => (sizeOf n, 0)
decreasing_by
  all_goals simp_wf; omega
end

private theorem regionToSlotted_lutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool)
    (reg : RvsdgRegion R) (ts : List (SlottedTemplate R))
    (h : regionToSlotted reg = some ts) (inVals : List R) :
    evalRegionLutSafe env lutOk reg inVals = ts.map (slottedLutSafe env lutOk inVals) := by
  simp only [evalRegionLutSafe, regionToSlotted_withLutSafe env lutOk reg ts h inVals [],
    List.map_map]
  exact List.map_congr_left fun t _ => slottedLutSafeWith_nil env lutOk inVals t

/-- Check a chain of slotted equivalence steps from `cur` to `goal`. -/
def checkSlottedChain {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (cur goal : SlottedTemplate R) :
    List (SlottedStepRule R × SlottedTemplate R) → Bool
  | [] => decide (cur = goal)
  | (rule, nxt) :: rest =>
    checkSlottedStep env rule cur nxt && checkSlottedChain env nxt goal rest

theorem checkSlottedChain_sound {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) :
    ∀ (chain : List (SlottedStepRule R × SlottedTemplate R)) (cur goal : SlottedTemplate R),
      checkSlottedChain env cur goal chain = true →
      ∀ slots : List R,
        evalSlottedTemplate env slots goal = evalSlottedTemplate env slots cur ∧
        slottedLutSafe env lutOk slots goal = slottedLutSafe env lutOk slots cur
  | [], cur, goal, h, _ => by
    simp only [checkSlottedChain, decide_eq_true_eq] at h
    subst h; exact ⟨rfl, rfl⟩
  | (rule, nxt) :: rest, cur, goal, h, slots => by
    simp only [checkSlottedChain, Bool.and_eq_true] at h
    obtain ⟨he1, hs1⟩ := checkSlottedStep_sound env lutOk rule cur nxt h.1 slots
    obtain ⟨he2, hs2⟩ := checkSlottedChain_sound env lutOk rest nxt goal h.2 slots
    exact ⟨he2.trans he1, hs2.trans hs1⟩

/-- Multi-output slotted equality-saturation certificate between two `RvsdgRegion`s. -/
structure EqSatCert (R : Type) where
  chains : List (List (SlottedStepRule R × SlottedTemplate R))
  deriving Repr

def checkAllOutputChains {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) :
    List (SlottedTemplate R) → List (SlottedTemplate R) →
    List (List (SlottedStepRule R × SlottedTemplate R)) → Bool
  | [], [], [] => true
  | s :: ss, d :: ds, c :: cs =>
    checkSlottedChain env s d c && checkAllOutputChains env ss ds cs
  | _, _, _ => false

private theorem checkAllOutputChains_sound {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) :
    ∀ (ss ds : List (SlottedTemplate R)) (cs : List (List (SlottedStepRule R × SlottedTemplate R))),
      checkAllOutputChains env ss ds cs = true →
      ∀ slots : List R,
        ds.map (evalSlottedTemplate env slots) = ss.map (evalSlottedTemplate env slots) ∧
        ds.map (slottedLutSafe env lutOk slots) = ss.map (slottedLutSafe env lutOk slots)
  | [], [], [], _, _ => ⟨rfl, rfl⟩
  | s :: ss, d :: ds, c :: cs, h, slots => by
    simp only [checkAllOutputChains, Bool.and_eq_true] at h
    obtain ⟨he, hs⟩ := checkSlottedChain_sound env lutOk c s d h.1 slots
    obtain ⟨hes, hss⟩ := checkAllOutputChains_sound env lutOk ss ds cs h.2 slots
    exact ⟨by simp [he, hes], by simp [hs, hss]⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ => by
    simp [checkAllOutputChains] at h

/-- **Verified Certificate Checker (`checkEqSatCert`)**:
    Checks matching input arities, re-verifies `checkRegionLinearity` on BOTH `src` and extracted `dst`,
    lifts to slotted output templates, and checks every output `SlottedStepRule` chain. -/
def checkEqSatCert {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (src dst : RvsdgRegion R) (cert : EqSatCert R) : Bool :=
  decide (src.numInputs = dst.numInputs) &&
  checkRegionLinearity src &&
  checkRegionLinearity dst &&
  match regionToSlotted src, regionToSlotted dst with
  | some srcTs, some dstTs => checkAllOutputChains env srcTs dstTs cert.chains
  | _, _ => false

/-- **Master Translation-Validation Soundness (`checkEqSatCert_sound`)**:
    For ANY untrusted slotted-egraph / aegraph optimization pass, if `checkEqSatCert env src dst cert = true`:
    1. `checkRegionLinearity dst = true` (linear `StatePort` invariants re-verified after extraction),
    2. `evalRegion env dst inVals st = evalRegion env src inVals st` (exact value & store equivalence), AND
    3. `evalRegionLutSafe env lutOk dst inVals = evalRegionLutSafe env lutOk src inVals` for EVERY
       `lutOk : Nat → R → Bool` (never dropping `lutQuery` range constraints or hoisting dead-arm lookups!). -/
theorem checkEqSatCert_sound {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (src dst : RvsdgRegion R) (cert : EqSatCert R)
    (hCert : checkEqSatCert env src dst cert = true) :
    checkRegionLinearity dst = true ∧
    (∀ (inVals : List R) (st : LinStore R),
      evalRegion env dst inVals st = evalRegion env src inVals st) ∧
    (∀ (lutOk : Nat → R → Bool) (inVals : List R),
      evalRegionLutSafe env lutOk dst inVals = evalRegionLutSafe env lutOk src inVals) := by
  simp only [checkEqSatCert, Bool.and_eq_true] at hCert
  rcases hCert with ⟨⟨⟨_, _⟩, hLinDst⟩, hBody⟩
  cases hs : regionToSlotted src with
  | none => rw [hs] at hBody; cases hBody
  | some srcTs =>
    rw [hs] at hBody
    cases hd : regionToSlotted dst with
    | none => rw [hd] at hBody; cases hBody
    | some dstTs =>
      rw [hd] at hBody
      refine ⟨hLinDst, fun inVals st => ?_, fun lutOk inVals => ?_⟩
      · rw [regionToSlotted_eval env dst dstTs hd inVals st,
            regionToSlotted_eval env src srcTs hs inVals st,
            (checkAllOutputChains_sound env (fun _ _ => true) srcTs dstTs cert.chains hBody inVals).1]
      · rw [regionToSlotted_lutSafe env lutOk dst dstTs hd inVals,
            regionToSlotted_lutSafe env lutOk src srcTs hs inVals,
            (checkAllOutputChains_sound env lutOk srcTs dstTs cert.chains hBody inVals).2]

/-- **Plugged Directly into `Dsig.Emit.Pass.validated` (`slottedEgraphValidatedPass`)**:
    Wraps any untrusted `(opt : RvsdgRegion R → RvsdgRegion R × EqSatCert R)` into a zero-error
    bidirectional verified compiler `Pass` preserving BOTH `(evalRegion, evalRegionLutSafe)`! -/
def slottedEgraphValidatedPass {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool)
    (ok : ((List R × LinStore R) × List Bool) → Prop)
    (opt : RvsdgRegion R → RvsdgRegion R × EqSatCert R) :
    Pass
      ⟨RvsdgRegion R, List R × LinStore R,
        fun reg w => ok (evalRegion env reg w.1 w.2, evalRegionLutSafe env lutOk reg w.1)⟩
      ⟨RvsdgRegion R, List R × LinStore R,
        fun reg w => ok (evalRegion env reg w.1 w.2, evalRegionLutSafe env lutOk reg w.1)⟩ :=
  Pass.validated
    (fun reg (w : List R × LinStore R) => (evalRegion env reg w.1 w.2, evalRegionLutSafe env lutOk reg w.1))
    ok
    (fun reg => (opt reg).1)
    (fun src dst => checkEqSatCert env src dst (opt src).2)
    (fun src dst hCk ⟨inVals, st⟩ => by
      have ⟨_, hEv, hSafe⟩ := checkEqSatCert_sound env src dst (opt src).2 hCk
      exact Prod.ext (hEv inVals st) (hSafe lutOk inVals))

/-- `theorem` (`falsifier_slot_mismatch_unsound`):
    Merging two non-commutative slotted templates (`s₀ - s₁` under `smapL = [0, 1]` vs `smapR = [1, 0]`)
    with a mismatched slot permutation is caught and rejected by `checkSlottedStep` (`= false`),
    whereas accepting it equates `x - y` (`5 - 2 = 3`) with `y - x` (`2 - 5 ≠ 3` in `Fp61`)! -/
theorem falsifier_slot_mismatch_unsound :
    let env : RvsdgEnv Fp61 := {}
    let subBase : SlottedTemplate Fp61 := .sub (.slot 0) (.slot 1)
    let lhs : SlottedTemplate Fp61 := renameSlots [0, 1] subBase
    let rhsBad : SlottedTemplate Fp61 := renameSlots [1, 0] subBase
    let badRule : SlottedStepRule Fp61 := .slotAlphaEq 2 [0, 1] [1, 0] subBase
    let goodRule : SlottedStepRule Fp61 := .slotAlphaEq 2 [0, 1] [0, 1] subBase
    let slots : List Fp61 := [Fp61.ofNat 5, Fp61.ofNat 2]
    checkSlottedStep env badRule lhs rhsBad = false ∧
    checkSlottedStep env goodRule lhs lhs = true ∧
    evalSlottedTemplate env slots lhs ≠ evalSlottedTemplate env slots rhsBad := by
  dsimp only
  decide

/-- `theorem` (`falsifier_dead_gamma_hoist_unsound`):
    Suppose `lutOk 0 x := (x ≠ 0)` (partial reciprocal LUT undefined at `x = 0`).
    Inside `gammaMux (slot 0) (const 0) (lutQuery 0 (slot 0))`, at `x = 0` (`sel = 0`), the `lutQuery`
    sits in the untaken `whenTrue` arm so `slottedLutSafe = true`!
    Hoisting `lutQuery 0 (slot 0)` unconditionally out of `gammaMux` (e.g. `0 * lutQuery 0 x`) makes
    `slottedLutSafe = false` at `x = 0`, and `checkSlottedStep` rejects erasing/hoisting `0 * lutQuery`! -/
theorem falsifier_dead_gamma_hoist_unsound :
    let env : RvsdgEnv Fp61 := { valToIndex := Fp61.val }
    let lutOk : Nat → Fp61 → Bool := fun _ x => decide (x ≠ Fp61.zero)
    let guardedGamma : SlottedTemplate Fp61 :=
      .gammaMux (.slot 0) (.const Fp61.zero) (.lutQuery 0 (.slot 0))
    let unguardedHoist : SlottedTemplate Fp61 :=
      .mul (.const Fp61.zero) (.lutQuery 0 (.slot 0))
    slottedLutSafe env lutOk [Fp61.zero] guardedGamma = true ∧
    slottedLutSafe env lutOk [Fp61.zero] unguardedHoist = false ∧
    checkSlottedStep env .mulZeroLeftPure unguardedHoist (.const Fp61.zero) = false := by
  dsimp only
  decide

/-! ## 4. First Futamura Projection on Structured `RvsdgRegion`s (`specializeRegion`) -/

def specializePort {R : Type} (staticInputs : List R) : PortRef R → PortRef R
  | .input idx =>
    if h : idx < staticInputs.length then .const staticInputs[idx]
    else .input (idx - staticInputs.length)
  | .node idx => .node idx
  | .const v => .const v
  | .erased => .erased

private theorem getElem_append_port {R : Type} [CommRingOps R]
    (staticInputs dynInputs : List R) (idx : Nat) :
    (if h : idx < staticInputs.length then staticInputs[idx]
     else (dynInputs[idx - staticInputs.length]?).getD (zero : R)) =
      ((staticInputs ++ dynInputs)[idx]?).getD (zero : R) := by
  induction staticInputs generalizing idx with
  | nil => simp
  | cons c cs ih =>
    cases idx with
    | zero => simp
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff, List.cons_append,
        List.getElem_cons_succ, List.getElem?_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact ih k

theorem eval_specializePort {R : Type} [CommRingOps R]
    (staticInputs dynInputs nodeVals : List R) (p : PortRef R) :
    evalPortRef dynInputs nodeVals (specializePort staticInputs p) =
      evalPortRef (staticInputs ++ dynInputs) nodeVals p := by
  cases p with
  | node _ | const _ | erased => rfl
  | input idx =>
    simp only [specializePort, evalPortRef]
    by_cases h : idx < staticInputs.length
    · simp only [h, ↓reduceDIte, ← getElem_append_port staticInputs dynInputs idx]
    · simp only [h, ↓reduceDIte, ← getElem_append_port staticInputs dynInputs idx]

def foldSpecializedOp {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) : RvsdgOp R → RvsdgOp R
  | .add (.const a) (.const b) => .const (add a b)
  | .add (.const a) b => if a = zero then .scale one b else .add (.const a) b
  | .add a (.const b) => if b = zero then .scale one a else .add a (.const b)
  | .sub (.const a) (.const b) => .const (sub a b)
  | .sub a (.const b) => if b = zero then .scale one a else .sub a (.const b)
  | .mul (.const a) (.const b) => .const (mul a b)
  | .mul (.const a) b =>
    if a = zero then .const zero else if a = one then .scale one b else .mul (.const a) b
  | .mul a (.const b) =>
    if b = zero then .const zero else if b = one then .scale one a else .mul a (.const b)
  | .lutQuery tid (.const idx) => .const (env.lutLookup tid idx)
  | op => op

def mapPortsOp {R : Type} (f : PortRef R → PortRef R) : RvsdgOp R → RvsdgOp R
  | .const v => .const v
  | .add a b => .add (f a) (f b)
  | .sub a b => .sub (f a) (f b)
  | .mul a b => .mul (f a) (f b)
  | .scale c a => .scale c (f a)
  | .eqZero a => .eqZero (f a)
  | .bitAnd a b => .bitAnd (f a) (f b)
  | .bitXor a b => .bitXor (f a) (f b)
  | .lutQuery tid i => .lutQuery tid (f i)
  | .coprocCall cid args => .coprocCall cid (args.map f)
  | .stateRead tok a => .stateRead tok (f a)
  | .stateWrite tok a v => .stateWrite tok (f a) (f v)

private theorem eval_foldSpecializedOp {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals nodeVals : List R) (st : LinStore R) (op : RvsdgOp R) :
    evalSimpleOp env inVals nodeVals st (foldSpecializedOp env op) =
      evalSimpleOp env inVals nodeVals st op := by
  cases op with
  | add a b =>
    cases a with
    | const ca =>
      cases b with
      | const cb => rfl
      | input _ | node _ | erased =>
        simp only [foldSpecializedOp]
        by_cases hz : ca = zero
        · subst hz; simp [evalSimpleOp, evalPortRef, zero_add, one_mul]
        · simp [hz]
    | input _ | node _ | erased =>
      cases b with
      | const cb =>
        simp only [foldSpecializedOp]
        by_cases hz : cb = zero
        · subst hz; simp [evalSimpleOp, evalPortRef, add_zero, one_mul]
        · simp [hz]
      | input _ | node _ | erased => rfl
  | sub a b =>
    cases a with
    | const ca =>
      cases b with
      | const cb => rfl
      | input _ | node _ | erased => rfl
    | input _ | node _ | erased =>
      cases b with
      | const cb =>
        simp only [foldSpecializedOp]
        by_cases hz : cb = zero
        · subst hz; simp [evalSimpleOp, evalPortRef, sub_zero, one_mul]
        · simp [hz]
      | input _ | node _ | erased => rfl
  | mul a b =>
    cases a with
    | const ca =>
      cases b with
      | const cb => rfl
      | input _ | node _ | erased =>
        simp only [foldSpecializedOp]
        by_cases hz : ca = zero
        · subst hz; simp [evalSimpleOp, evalPortRef, zero_mul]
        · by_cases ho : ca = one
          · subst ho; simp [hz, evalSimpleOp, evalPortRef, one_mul]
          · simp [hz, ho, evalSimpleOp]
    | input _ | node _ | erased =>
      cases b with
      | const cb =>
        simp only [foldSpecializedOp]
        by_cases hz : cb = zero
        · subst hz; simp [evalSimpleOp, evalPortRef, mul_zero]
        · by_cases ho : cb = one
          · subst ho; simp [hz, evalSimpleOp, evalPortRef, mul_one, one_mul]
          · simp [hz, ho, evalSimpleOp]
      | input _ | node _ | erased => rfl
  | lutQuery tid i =>
    cases i <;> rfl
  | const _ | scale _ _ | eqZero _ | bitAnd _ _ | bitXor _ _ | coprocCall _ _
  | stateRead _ _ | stateWrite _ _ _ => rfl

def selectArmStatic {R : Type} : Nat → List (RvsdgRegion R) → List (RvsdgRegion R)
  | _, [] => []
  | 0, r :: _ => [r]
  | _ + 1, r :: [] => [r]
  | k + 1, _ :: rs => selectArmStatic k rs

private theorem selectArmStatic_ne_nil {R : Type} :
    ∀ (sel : Nat) (r : RvsdgRegion R) (rs : List (RvsdgRegion R)),
      selectArmStatic sel (r :: rs) ≠ []
  | 0, _, _ => by simp [selectArmStatic]
  | _ + 1, _, [] => by simp [selectArmStatic]
  | k + 1, _, r₂ :: rs => selectArmStatic_ne_nil k r₂ rs

private theorem evalGammaArm_selectArmStatic {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) :
    ∀ (sel : Nat) (armIn : List R) (st : LinStore R) (arms : List (RvsdgRegion R)),
      evalGammaArm env sel armIn st (selectArmStatic sel arms) =
        evalGammaArm env sel armIn st arms
  | _, _, _, [] => by simp [selectArmStatic, evalGammaArm]
  | 0, _, _, _ :: _ => by simp [selectArmStatic, evalGammaArm]
  | _ + 1, _, _, _ :: [] => by simp [selectArmStatic, evalGammaArm]
  | k + 1, armIn, st, _ :: r₂ :: rs => by
    have ih := evalGammaArm_selectArmStatic env k armIn st (r₂ :: rs)
    cases hs : selectArmStatic k (r₂ :: rs) with
    | nil => exact False.elim (selectArmStatic_ne_nil k r₂ rs hs)
    | cons chosen rest =>
      have hSingle : rest = [] := by
        clear ih
        induction k generalizing r₂ rs with
        | zero => simp [selectArmStatic] at hs; exact hs.2
        | succ m ihm =>
          cases rs with
          | nil => simp [selectArmStatic] at hs; exact hs.2
          | cons r₃ rs' => exact ihm r₃ rs' hs
      subst hSingle
      rw [hs] at ih
      cases k with
      | zero => simp [selectArmStatic, evalGammaArm]
      | succ m => simp [selectArmStatic, hs, evalGammaArm] at ih ⊢; exact ih

/-- **Structured First-Futamura Region Specializer (`specializeRegion`)**:
    Substitutes `staticInputs` for the first `staticInputs.length` entry ports, shifts remaining
    dynamic entry ports down, folds algebraic constants & static LUT reads, and **prunes dead `γ`
    region arms** whenever the branch predicate specializes to a constant! -/
def specializeNode {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (staticInputs : List R) : RvsdgNode R → RvsdgNode R
  | .simple op stOut =>
    .simple (foldSpecializedOp env (mapPortsOp (specializePort staticInputs) op)) stOut
  | .gamma pred inputs stIn arms outIdx stOut =>
    let pred' := specializePort staticInputs pred
    let inputs' := inputs.map (specializePort staticInputs)
    let arms' := match pred' with
      | .const pv => selectArmStatic (env.valToIndex pv) arms
      | _ => arms
    .gamma pred' inputs' stIn arms' outIdx stOut
  | .theta initInputs stIn maxIter body outIdx stOut =>
    .theta (initInputs.map (specializePort staticInputs)) stIn maxIter body outIdx stOut

def specializeRegion {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (staticInputs : List R) : RvsdgRegion R :=
  match reg with
  | .mk numIn stIn ns outs stOut =>
    .mk (numIn - staticInputs.length) stIn
      (ns.map (specializeNode env staticInputs))
      (outs.map (specializePort staticInputs))
      stOut

private theorem evalSimpleOp_mapSpecialize {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (staticInputs dynInputs nodeVals : List R) (st : LinStore R) (op : RvsdgOp R) :
    evalSimpleOp env dynInputs nodeVals st (mapPortsOp (specializePort staticInputs) op) =
      evalSimpleOp env (staticInputs ++ dynInputs) nodeVals st op := by
  cases op with
  | const _ => rfl
  | add a b | sub a b | mul a b | bitAnd a b | bitXor a b | stateWrite _ a b =>
    simp [mapPortsOp, evalSimpleOp, eval_specializePort]
  | scale _ a | eqZero a | lutQuery _ a | stateRead _ a =>
    simp [mapPortsOp, evalSimpleOp, eval_specializePort]
  | coprocCall cid args =>
    have hMap : (args.map (specializePort staticInputs)).map (evalPortRef dynInputs nodeVals) =
        args.map (evalPortRef (staticInputs ++ dynInputs) nodeVals) := by
      induction args with
      | nil => rfl
      | cons p ps ih => simp [eval_specializePort, ih]
    simp [mapPortsOp, evalSimpleOp, hMap]

private theorem evalNode_specialize {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (staticInputs dynInputs nodeVals : List R) (st : LinStore R) (n : RvsdgNode R) :
    evalNode env dynInputs nodeVals st (specializeNode env staticInputs n) =
      evalNode env (staticInputs ++ dynInputs) nodeVals st n := by
  cases n with
  | simple op stOut =>
    simp [specializeNode, evalNode, eval_foldSpecializedOp, evalSimpleOp_mapSpecialize]
  | gamma pred inputs stIn arms outIdx stOut =>
    have hMap : (inputs.map (specializePort staticInputs)).map (evalPortRef dynInputs nodeVals) =
        inputs.map (evalPortRef (staticInputs ++ dynInputs) nodeVals) := by
      induction inputs with
      | nil => rfl
      | cons p ps ih => simp [eval_specializePort, ih]
    simp only [specializeNode, evalNode]
    cases hp : specializePort staticInputs pred with
    | const pv =>
      have hPred := eval_specializePort staticInputs dynInputs nodeVals pred
      rw [hp] at hPred
      simp only [evalPortRef] at hPred
      simp [hMap, ← hPred, evalPortRef, evalGammaArm_selectArmStatic]
    | input idx =>
      have hPred := eval_specializePort staticInputs dynInputs nodeVals pred
      rw [hp] at hPred
      simp [hMap, ← hPred]
    | node idx =>
      have hPred := eval_specializePort staticInputs dynInputs nodeVals pred
      rw [hp] at hPred
      simp [hMap, ← hPred]
    | erased =>
      have hPred := eval_specializePort staticInputs dynInputs nodeVals pred
      rw [hp] at hPred
      simp [hMap, ← hPred]
  | theta initInputs stIn maxIter body outIdx stOut =>
    have hMap : (initInputs.map (specializePort staticInputs)).map (evalPortRef dynInputs nodeVals) =
        initInputs.map (evalPortRef (staticInputs ++ dynInputs) nodeVals) := by
      induction initInputs with
      | nil => rfl
      | cons p ps ih => simp [eval_specializePort, ih]
    simp [specializeNode, evalNode, hMap]

private theorem evalNodes_specialize {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (staticInputs dynInputs : List R) :
    ∀ (ns : List (RvsdgNode R)) (nodeVals : List R) (st : LinStore R),
      evalNodes env dynInputs (ns.map (specializeNode env staticInputs)) nodeVals st =
        evalNodes env (staticInputs ++ dynInputs) ns nodeVals st
  | [], _, _ => by simp [evalNodes]
  | n :: ns, nodeVals, st => by
    simp only [List.map_cons, evalNodes, evalNode_specialize]
    exact evalNodes_specialize env staticInputs dynInputs ns _ _

/-- **First Futamura Projection on `RvsdgRegion` (`specializeRegion_eval_eq`)**:
    Specializing ANY structured `RvsdgRegion` (with simple dataflow, LUTs, coprocessors, `γ`-muxes,
    `θ`-loops, and linear `StatePort`s!) to `staticInputs` preserves exact evaluation and linear
    store transitions on all dynamic inputs `dynInputs`! -/
theorem specializeRegion_eval_eq {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (staticInputs dynInputs : List R) (st : LinStore R) :
    evalRegion env (specializeRegion env reg staticInputs) dynInputs st =
      evalRegion env reg (staticInputs ++ dynInputs) st := by
  cases reg with
  | mk numIn stIn ns outs stOut =>
    simp only [specializeRegion, evalRegion, evalNodes_specialize]
    let res := evalNodes env (staticInputs ++ dynInputs) ns [] st
    have hOuts : (outs.map (specializePort staticInputs)).map (evalPortRef dynInputs res.1) =
        outs.map (evalPortRef (staticInputs ++ dynInputs) res.1) := by
      induction outs with
      | nil => rfl
      | cons p ps ih => simp [eval_specializePort, ih]
    exact Prod.ext hOuts rfl

/-- **Certified Slotted Optimization Commutes with First Futamura Specialization (`checkEqSatCert_preserves_futamura`)**:
    Running an untrusted slotted-egglog / aegraph pass verified by `checkEqSatCert` on `specializeRegion`
    is denotationally identical to evaluating the unspecialized interpreter on `staticInputs ++ dynInputs`! -/
theorem checkEqSatCert_preserves_futamura {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (interp optSpec : RvsdgRegion R)
    (staticInputs dynInputs : List R) (st : LinStore R) (cert : EqSatCert R)
    (hCert : checkEqSatCert env (specializeRegion env interp staticInputs) optSpec cert = true) :
    evalRegion env optSpec dynInputs st =
      evalRegion env interp (staticInputs ++ dynInputs) st :=
  ((checkEqSatCert_sound env _ optSpec cert hCert).2.1 dynInputs st).trans
    (specializeRegion_eval_eq env interp staticInputs dynInputs st)

/-! ## 5. Coherent `θ`-Loop Slot Conjugation (`conjugateThetaNode` & `falsifier_theta_input_slot_permutation`) -/

/-- Validate a two-sided slot bijection `(perm, invPerm)` on `0 .. k - 1`. -/
def checkSlotBijection (k : Nat) (perm invPerm : List Nat) : Bool :=
  decide (perm.length = k ∧ invPerm.length = k) &&
  (List.range k).all fun i =>
    match perm[i]?, invPerm[i]? with
    | some pi, some qi =>
      decide (pi < k ∧ qi < k ∧ invPerm[pi]? = some i ∧ perm[qi]? = some i)
    | _, _ => false

def topPortBounded {R : Type} (k : Nat) : PortRef R → Bool
  | .input idx => decide (idx < k)
  | _ => true

def checkOpInputsBounded {R : Type} (k : Nat) : RvsdgOp R → Bool
  | .const _ => true
  | .add a b | .sub a b | .mul a b | .bitAnd a b | .bitXor a b | .stateWrite _ a b =>
    topPortBounded k a && topPortBounded k b
  | .scale _ a | .eqZero a | .lutQuery _ a | .stateRead _ a =>
    topPortBounded k a
  | .coprocCall _ args => args.all (topPortBounded k)

def checkNodeInputsBounded {R : Type} (k : Nat) : RvsdgNode R → Bool
  | .simple op _ => checkOpInputsBounded k op
  | .gamma pred inputs _ _ _ _ => topPortBounded k pred && inputs.all (topPortBounded k)
  | .theta initInputs _ _ _ _ _ => initInputs.all (topPortBounded k)

def remapTopInput {R : Type} (invPerm : List Nat) : PortRef R → PortRef R
  | .input idx => .input (invPerm[idx]?.getD idx)
  | p => p

def remapTopInputNode {R : Type} (invPerm : List Nat) : RvsdgNode R → RvsdgNode R
  | .simple op stOut => .simple (mapPortsOp (remapTopInput invPerm) op) stOut
  | .gamma pred inputs stIn arms outIdx stOut =>
    .gamma (remapTopInput invPerm pred) (inputs.map (remapTopInput invPerm)) stIn arms outIdx stOut
  | .theta initInputs stIn maxIter body outIdx stOut =>
    .theta (initInputs.map (remapTopInput invPerm)) stIn maxIter body outIdx stOut

def permuteVals {R : Type} [CommRingOps R] (perm : List Nat) (vals : List R) : List R :=
  perm.map (fun j => vals[j]?.getD zero)

/-- Conjugate a `θ`-loop node by slot permutation `(perm, invPerm)`: permutes `initInputs`,
    `body` top-level input ports, `body` `nextLoopVars` outputs, and `outPortIdx` together! -/
def conjugateThetaNode {R : Type} (perm invPerm : List Nat) : RvsdgNode R → Option (RvsdgNode R)
  | .theta initInputs stIn maxIter (.mk numIn bStIn ns (contPort :: nextPorts) bStOut) outIdx stOut =>
    let k := perm.length
    if checkSlotBijection k perm invPerm &&
       decide (initInputs.length = k ∧ numIn = k ∧ nextPorts.length = k ∧ outIdx < k) &&
       ns.all (checkNodeInputsBounded k) &&
       topPortBounded k contPort &&
       nextPorts.all (topPortBounded k) then
      let initInputs' := perm.map (fun j => initInputs[j]?.getD .erased)
      let ns' := ns.map (remapTopInputNode invPerm)
      let contPort' := remapTopInput invPerm contPort
      let remappedNexts := nextPorts.map (remapTopInput invPerm)
      let nextPorts' := perm.map (fun j => remappedNexts[j]?.getD .erased)
      let outIdx' := invPerm[outIdx]?.getD outIdx
      some (.theta initInputs' stIn maxIter (.mk numIn bStIn ns' (contPort' :: nextPorts') bStOut) outIdx' stOut)
    else
      none
  | _ => none

private theorem evalPortRef_getD_erased {R : Type} [CommRingOps R]
    (uVals nv : List R) (ps : List (PortRef R)) (j : Nat) :
    evalPortRef uVals nv (ps[j]?.getD .erased) =
      ((ps.map (evalPortRef uVals nv))[j]?).getD zero := by
  by_cases hj : j < ps.length
  · simp [hj]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    rfl

private theorem evalPortRef_remapTopInput {R : Type} [CommRingOps R]
    {k : Nat} {perm invPerm : List Nat} (hBij : checkSlotBijection k perm invPerm = true)
    (vals nv : List R) {p : PortRef R} (hp : topPortBounded k p = true) :
    evalPortRef (permuteVals perm vals) nv (remapTopInput invPerm p) =
      evalPortRef vals nv p := by
  cases p with
  | node _ | const _ | erased => rfl
  | input idx =>
    simp only [topPortBounded, decide_eq_true_eq] at hp
    simp only [checkSlotBijection, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hBij
    have hIdx := hBij.2 idx (List.mem_range.mpr hp)
    cases hP : perm[idx]? <;> cases hQ : invPerm[idx]? <;> rw [hP, hQ] at hIdx <;> try cases hIdx
    simp only [decide_eq_true_eq] at hIdx
    simp only [remapTopInput, hQ, Option.getD_some, evalPortRef, permuteVals, List.getElem?_map, hIdx.2.2.2]
    rfl

private theorem evalNodes_remapTopInput {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) {k : Nat} {perm invPerm : List Nat}
    (hBij : checkSlotBijection k perm invPerm = true) (vals : List R) :
    ∀ (ns : List (RvsdgNode R)) (nv : List R) (st : LinStore R),
      ns.all (checkNodeInputsBounded k) = true →
      evalNodes env (permuteVals perm vals) (ns.map (remapTopInputNode invPerm)) nv st =
        evalNodes env vals ns nv st
  | [], _, _, _ => by simp [evalNodes]
  | n :: ns, nv, st, hAll => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    have hn : evalNode env (permuteVals perm vals) nv st (remapTopInputNode invPerm n) =
        evalNode env vals nv st n := by
      rcases hAll with ⟨hN, _⟩
      cases n with
      | simple op stOut =>
        cases op with
        | const _ => simp [remapTopInputNode, mapPortsOp, evalNode, evalSimpleOp]
        | add a b | sub a b | mul a b | bitAnd a b | bitXor a b | stateWrite _ a b =>
          simp only [checkNodeInputsBounded, checkOpInputsBounded, Bool.and_eq_true] at hN
          simp [remapTopInputNode, mapPortsOp, evalNode, evalSimpleOp,
            evalPortRef_remapTopInput hBij vals nv hN.1, evalPortRef_remapTopInput hBij vals nv hN.2]
        | scale _ a | eqZero a | lutQuery _ a | stateRead _ a =>
          simp only [checkNodeInputsBounded, checkOpInputsBounded] at hN
          simp [remapTopInputNode, mapPortsOp, evalNode, evalSimpleOp,
            evalPortRef_remapTopInput hBij vals nv hN]
        | coprocCall cid args =>
          simp only [checkNodeInputsBounded, checkOpInputsBounded, List.all_eq_true] at hN
          have hMap : (args.map (remapTopInput invPerm)).map (evalPortRef (permuteVals perm vals) nv) =
              args.map (evalPortRef vals nv) := by
            rw [List.map_map]
            exact List.map_congr_left fun p hp => evalPortRef_remapTopInput hBij vals nv (hN p hp)
          simp [remapTopInputNode, mapPortsOp, evalNode, evalSimpleOp, hMap]
      | gamma pred inputs stIn arms outIdx stOut =>
        simp only [checkNodeInputsBounded, Bool.and_eq_true, List.all_eq_true] at hN
        have hMap : (inputs.map (remapTopInput invPerm)).map (evalPortRef (permuteVals perm vals) nv) =
            inputs.map (evalPortRef vals nv) := by
          rw [List.map_map]
          exact List.map_congr_left fun p hp => evalPortRef_remapTopInput hBij vals nv (hN.2 p hp)
        simp [remapTopInputNode, evalNode, evalPortRef_remapTopInput hBij vals nv hN.1, hMap]
      | theta initInputs stIn maxIter body outIdx stOut =>
        simp only [checkNodeInputsBounded, List.all_eq_true] at hN
        have hMap : (initInputs.map (remapTopInput invPerm)).map (evalPortRef (permuteVals perm vals) nv) =
            initInputs.map (evalPortRef vals nv) := by
          rw [List.map_map]
          exact List.map_congr_left fun p hp => evalPortRef_remapTopInput hBij vals nv (hN p hp)
        simp [remapTopInputNode, evalNode, hMap]
    simp only [List.map_cons, evalNodes, hn]
    exact evalNodes_remapTopInput env hBij vals ns _ _ hAll.2

/-- **Soundness of Coherent `θ`-Loop Slot Conjugation (`conjugateThetaNode_sound`)**:
    Permuting `initInputs`, `body` inputs, `body` `nextLoopVars` outputs, and `outPortIdx` together
    via a validated bijection `(perm, invPerm)` preserves `evalNode` identically across all iterations! -/
theorem conjugateThetaNode_sound {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (perm invPerm : List Nat) (n n' : RvsdgNode R)
    (hConj : conjugateThetaNode perm invPerm n = some n')
    (inVals nodeVals : List R) (st : LinStore R) :
    evalNode env inVals nodeVals st n' = evalNode env inVals nodeVals st n := by
  cases n with
  | simple _ _ | gamma _ _ _ _ _ _ => simp [conjugateThetaNode] at hConj
  | theta initInputs stIn maxIter body outIdx stOut =>
    cases body with
    | mk numIn bStIn ns outs bStOut =>
      cases outs with
      | nil => simp [conjugateThetaNode] at hConj
      | cons contPort nextPorts =>
        simp only [conjugateThetaNode] at hConj
        split at hConj <;> cases hConj
        rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨hBij, _, _, _, hOutLt⟩, hNsBnd⟩, hContBnd⟩, hNextBnd⟩
        let bodyOrig : RvsdgRegion R := .mk numIn bStIn ns (contPort :: nextPorts) bStOut
        let bodyConj : RvsdgRegion R :=
          .mk numIn bStIn (ns.map (remapTopInputNode invPerm))
            (remapTopInput invPerm contPort ::
              perm.map (fun j => ((nextPorts.map (remapTopInput invPerm))[j]?).getD .erased)) bStOut
        have hStep : ∀ (rem : Nat) (curVals : List R) (curSt : LinStore R),
            evalThetaSteps env bodyConj rem (permuteVals perm curVals) curSt =
              (permuteVals perm (evalThetaSteps env bodyOrig rem curVals curSt).1,
               (evalThetaSteps env bodyOrig rem curVals curSt).2) := by
          intro rem
          induction rem with
          | zero => intros; simp [evalThetaSteps]
          | succ m ih =>
            intro curVals curSt
            have hNsEq := evalNodes_remapTopInput env hBij curVals ns [] curSt hNsBnd
            rcases hEv : evalNodes env curVals ns [] curSt with ⟨nv, st₁⟩
            have hContEq := evalPortRef_remapTopInput hBij curVals nv hContBnd
            have hRemapMap : (nextPorts.map (remapTopInput invPerm)).map (evalPortRef (permuteVals perm curVals) nv) =
                nextPorts.map (evalPortRef curVals nv) := by
              rw [List.all_eq_true] at hNextBnd
              rw [List.map_map]
              exact List.map_congr_left fun p hp => evalPortRef_remapTopInput hBij curVals nv (hNextBnd p hp)
            have hNextPerm : (perm.map (fun j => ((nextPorts.map (remapTopInput invPerm))[j]?).getD .erased)).map
                (evalPortRef (permuteVals perm curVals) nv) =
                permuteVals perm (nextPorts.map (evalPortRef curVals nv)) := by
              rw [List.map_map]
              refine List.map_congr_left fun j _ => ?_
              dsimp only [Function.comp]
              rw [evalPortRef_getD_erased, hRemapMap]
            simp only [evalThetaSteps, bodyConj, bodyOrig, evalRegion, hNsEq, hEv, List.map_cons,
              hContEq, hNextPerm, List.getElem?_cons_zero, Option.getD_some,
              List.drop_succ_cons, List.drop_zero]
            by_cases hc : env.valToIndex (evalPortRef curVals nv contPort) = 0
            · simp [hc]
            · have hb : (env.valToIndex (evalPortRef curVals nv contPort) == 0) = false :=
                beq_eq_false_iff_ne.mpr hc
              simp only [hb, Bool.false_eq_true, ↓reduceIte]
              exact ih (nextPorts.map (evalPortRef curVals nv)) st₁
        have hInit : (perm.map (fun j => initInputs[j]?.getD .erased)).map (evalPortRef inVals nodeVals) =
            permuteVals perm (initInputs.map (evalPortRef inVals nodeVals)) := by
          rw [List.map_map]
          exact List.map_congr_left fun j _ => evalPortRef_getD_erased inVals nodeVals initInputs j
        simp only [evalNode, hInit]
        rw [hStep]
        simp only [checkSlotBijection, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hBij
        have hOutProps := hBij.2 outIdx (List.mem_range.mpr hOutLt)
        cases hP : perm[outIdx]? <;> cases hQ : invPerm[outIdx]? <;> rw [hP, hQ] at hOutProps <;> try cases hOutProps
        simp only [decide_eq_true_eq] at hOutProps
        simp only [Option.getD_some, permuteVals, List.getElem?_map, hOutProps.2.2.2]
        rfl

/-- `theorem` (`falsifier_theta_input_slot_permutation`):
    In a 2-slot `θ`-loop `(a, b) ↦ a - b` on `(5, 2)`:
    1. Coherent conjugation `conjugateThetaNode [1, 0] [1, 0]` (permuting `initInputs`, `body` inputs,
       `nextLoopVars`, and `outPortIdx` together) succeeds and evaluates to `5 - 2 = 3`!
    2. Permuting ONLY `body`'s input slots (`[1, 0]`) WITHOUT permuting `initInputs` / `nextLoopVars`
       corrupts the loop semantics (`2 - 5 ≠ 3` in `Fp61`)! -/
theorem falsifier_theta_input_slot_permutation :
    let env : RvsdgEnv Fp61 := { valToIndex := Fp61.val }
    let bodyOrig : RvsdgRegion Fp61 :=
      .mk 2 none [.simple (.sub (.input 0) (.input 1)) none] [.const Fp61.zero, .node 0, .input 1] none
    let thetaOrig : RvsdgNode Fp61 :=
      .theta [.const (Fp61.ofNat 5), .const (Fp61.ofNat 2)] none 4 bodyOrig 0 none
    let bodyUnsoundPerm : RvsdgRegion Fp61 :=
      .mk 2 none [.simple (.sub (.input 1) (.input 0)) none] [.const Fp61.zero, .node 0, .input 1] none
    let thetaUnsound : RvsdgNode Fp61 :=
      .theta [.const (Fp61.ofNat 5), .const (Fp61.ofNat 2)] none 4 bodyUnsoundPerm 0 none
    (conjugateThetaNode [1, 0] [1, 0] thetaOrig).isSome = true ∧
    (match conjugateThetaNode [1, 0] [1, 0] thetaOrig with
     | some thetaConj => evalNode env [] [] [] thetaConj = (Fp61.ofNat 3, [])
     | none => False) ∧
    evalNode env [] [] [] thetaOrig = (Fp61.ofNat 3, []) ∧
    (evalNode env [] [] [] thetaUnsound).1 ≠ Fp61.ofNat 3 := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have hOpt : conjugateThetaNode [1, 0] [1, 0]
        (.theta [.const (Fp61.ofNat 5), .const (Fp61.ofNat 2)] none 4
          (.mk 2 none [.simple (.sub (.input 0) (.input 1)) none] [.const Fp61.zero, .node 0, .input 1] none) 0 none) =
        some (.theta [.const (Fp61.ofNat 2), .const (Fp61.ofNat 5)] none 4
          (.mk 2 none [.simple (.sub (.input 1) (.input 0)) none] [.const Fp61.zero, .input 0, .node 0] none) 1 none) :=
      rfl
    rw [hOpt]
    simp only [evalNode, evalThetaSteps, evalRegion, evalNodes, evalSimpleOp, evalPortRef]
    decide
  · simp only [evalNode, evalThetaSteps, evalRegion, evalNodes, evalSimpleOp, evalPortRef]
    decide
  · simp only [evalNode, evalThetaSteps, evalRegion, evalNodes, evalSimpleOp, evalPortRef]
    decide

/-! ## 6. 3-Point Binding-Time Lattice (`PubPolicy ⊏ PrivFrozen ⊏ DynHole`) & `hoistPrivFrozen`

Separates public-policy 1st-Futamura specialization from private frozen owner state. The residual
capability membrane (`vk_policy`) is compiled without `s_priv`, so its shape cannot depend on it
through constant folding, symmetry permutations, dead `γ`-arm pruning, static `lutQuery`
elimination, EqSat guards or `θ`-loop unrolling. Maximal pure `PubPolicy ⊔ PrivFrozen` sub-DAGs are
still hoisted into an offline precomputation region `R_pre(s_priv) -> u_cache`. -/

/-- 3-point Binding-Time Lattice: `pubPolicy ⊏ privFrozen ⊏ dynHole`.
* `pubPolicy`: public static policy parameters (eligible for 1st-Futamura specialization & EqSat);
* `privFrozen`: owner-private state fixed at capability minting (kept opaque during specialization,
  eligible for purely-static BTA hoisting into offline `R_pre`);
* `dynHole`: invocation-time dynamic arguments (or stateful operations touching `LinStore`). -/
inductive BindingTime where
  | pubPolicy
  | privFrozen
  | dynHole
  deriving DecidableEq, Repr, Inhabited

def BindingTime.rank : BindingTime → Nat
  | .pubPolicy => 0
  | .privFrozen => 1
  | .dynHole => 2

/-- Lattice partial order `a ⊑ b`. -/
def BindingTime.le (a b : BindingTime) : Bool :=
  decide (a.rank ≤ b.rank)

/-- Lattice join `a ⊔ b`. -/
def BindingTime.join : BindingTime → BindingTime → BindingTime
  | .dynHole, _ | _, .dynHole => .dynHole
  | .privFrozen, _ | _, .privFrozen => .privFrozen
  | .pubPolicy, .pubPolicy => .pubPolicy

/-- Lattice meet `a ⊓ b`. -/
def BindingTime.meet : BindingTime → BindingTime → BindingTime
  | .pubPolicy, _ | _, .pubPolicy => .pubPolicy
  | .privFrozen, _ | _, .privFrozen => .privFrozen
  | .dynHole, .dynHole => .dynHole

/-- True iff `bt ⊑ privFrozen` (`PubPolicy ⊔ PrivFrozen`), i.e. independent of `DynHole`. -/
def BindingTime.isPreComputable : BindingTime → Bool
  | .pubPolicy | .privFrozen => true
  | .dynHole => false

theorem BindingTime.le_refl (a : BindingTime) : a.le a = true := by
  cases a <;> rfl

theorem BindingTime.le_trans {a b c : BindingTime} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp [BindingTime.le, BindingTime.rank] at h1 h2 ⊢

theorem BindingTime.le_antisymm {a b : BindingTime} (h1 : a.le b = true) (h2 : b.le a = true) :
    a = b := by
  cases a <;> cases b <;> simp [BindingTime.le, BindingTime.rank] at h1 h2 ⊢

theorem BindingTime.pubPolicy_le (a : BindingTime) : BindingTime.pubPolicy.le a = true := by
  cases a <;> rfl

theorem BindingTime.le_dynHole (a : BindingTime) : a.le .dynHole = true := by
  cases a <;> rfl

theorem BindingTime.join_comm (a b : BindingTime) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem BindingTime.join_assoc (a b c : BindingTime) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem BindingTime.join_idem (a : BindingTime) : a.join a = a := by
  cases a <;> rfl

theorem BindingTime.join_isPreComputable_iff (a b : BindingTime) :
    (a.join b).isPreComputable = true ↔ a.isPreComputable = true ∧ b.isPreComputable = true := by
  cases a <;> cases b <;> simp [BindingTime.join, BindingTime.isPreComputable]

/-- Join a list of binding times (empty list is `pubPolicy`). -/
def btJoinList : List BindingTime → BindingTime
  | [] => .pubPolicy
  | b :: bs => b.join (btJoinList bs)

theorem btJoinList_isPreComputable_iff (bs : List BindingTime) :
    (btJoinList bs).isPreComputable = true ↔ ∀ b ∈ bs, b.isPreComputable = true := by
  induction bs with
  | nil => simp [btJoinList, BindingTime.isPreComputable]
  | cons b bs ih =>
    simp only [btJoinList, BindingTime.join_isPreComputable_iff, ih, List.mem_cons,
      forall_eq_or_imp]

/-! ### Purity Analysis (Linear-Store Independence for Hoistable Sub-DAGs) -/

/-- A simple RVSDG op is pure iff it neither reads nor mutates the linear `LinStore`. -/
def isPureOp {R : Type} : RvsdgOp R → Bool
  | .stateRead _ _ | .stateWrite _ _ _ => false
  | _ => true

mutual
def isPureRegion {R : Type} : RvsdgRegion R → Bool
  | .mk _ stIn ns _ stOut => stIn.isNone && stOut.isNone && isPureNodes ns
termination_by r => (sizeOf r, 0)
decreasing_by simp_wf; omega

def isPureNodes {R : Type} : List (RvsdgNode R) → Bool
  | [] => true
  | n :: ns => isPureNode n && isPureNodes ns
termination_by ns => (sizeOf ns, 0)
decreasing_by all_goals simp_wf; omega

def isPureNode {R : Type} : RvsdgNode R → Bool
  | .simple op stOut => isPureOp op && stOut.isNone
  | .gamma _ _ stIn arms _ stOut => stIn.isNone && stOut.isNone && isPureRegions arms
  | .theta _ stIn _ body _ stOut => stIn.isNone && stOut.isNone && isPureRegion body
termination_by n => (sizeOf n, 0)
decreasing_by all_goals simp_wf; omega

def isPureRegions {R : Type} : List (RvsdgRegion R) → Bool
  | [] => true
  | r :: rs => isPureRegion r && isPureRegions rs
termination_by rs => (sizeOf rs, 0)
decreasing_by all_goals simp_wf; omega
end

private theorem evalSimpleOp_pure_store_indep {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals nodeVals : List R) (st₁ st₂ : LinStore R) (op : RvsdgOp R)
    (hPure : isPureOp op = true) :
    (evalSimpleOp env inVals nodeVals st₁ op).1 = (evalSimpleOp env inVals nodeVals st₂ op).1 ∧
    (evalSimpleOp env inVals nodeVals st₁ op).2 = st₁ := by
  cases op <;> simp [isPureOp, evalSimpleOp] at hPure ⊢

mutual
private theorem evalRegion_pure_store_indep {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) :
    ∀ (r : RvsdgRegion R), isPureRegion r = true →
      ∀ (inVals : List R) (st₁ st₂ : LinStore R),
        (evalRegion env r inVals st₁).1 = (evalRegion env r inVals st₂).1 ∧
        (evalRegion env r inVals st₁).2 = st₁
  | .mk numIn stIn ns outs stOut, hPure, inVals, st₁, st₂ => by
    simp only [isPureRegion, Bool.and_eq_true] at hPure
    have hNs := evalNodes_pure_store_indep env ns hPure.2 inVals [] st₁ st₂
    simp only [evalRegion]
    exact ⟨by rw [hNs.1], hNs.2⟩
termination_by r => (sizeOf r, 0)
decreasing_by simp_wf; omega

private theorem evalNodes_pure_store_indep {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) :
    ∀ (ns : List (RvsdgNode R)), isPureNodes ns = true →
      ∀ (inVals nv : List R) (st₁ st₂ : LinStore R),
        (evalNodes env inVals ns nv st₁).1 = (evalNodes env inVals ns nv st₂).1 ∧
        (evalNodes env inVals ns nv st₁).2 = st₁
  | [], _, _, _, _, _ => ⟨by simp [evalNodes], by simp [evalNodes]⟩
  | n :: ns, hPure, inVals, nv, st₁, st₂ => by
    simp only [isPureNodes, Bool.and_eq_true] at hPure
    have hN1 := evalNode_pure_store_indep env n hPure.1 inVals nv st₁ st₂
    have hN2 := evalNode_pure_store_indep env n hPure.1 inVals nv st₂ st₁
    simp only [evalNodes]
    rw [hN1.1, hN1.2, hN2.2]
    exact evalNodes_pure_store_indep env ns hPure.2 inVals _ st₁ st₂
termination_by ns => (sizeOf ns, 0)
decreasing_by all_goals simp_wf; omega

private theorem evalNode_pure_store_indep {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) :
    ∀ (n : RvsdgNode R), isPureNode n = true →
      ∀ (inVals nv : List R) (st₁ st₂ : LinStore R),
        (evalNode env inVals nv st₁ n).1 = (evalNode env inVals nv st₂ n).1 ∧
        (evalNode env inVals nv st₁ n).2 = st₁
  | .simple op stOut, hPure, inVals, nv, st₁, st₂ => by
    simp only [isPureNode, Bool.and_eq_true] at hPure
    simp only [evalNode]
    exact evalSimpleOp_pure_store_indep env inVals nv st₁ st₂ op hPure.1
  | .gamma pred inputs stIn arms outIdx stOut, hPure, inVals, nv, st₁, st₂ => by
    simp only [isPureNode, Bool.and_eq_true] at hPure
    have hA := evalGammaArm_pure_store_indep env arms hPure.2
      (env.valToIndex (evalPortRef inVals nv pred)) (inputs.map (evalPortRef inVals nv)) st₁ st₂
    simp only [evalNode]
    exact ⟨by rw [hA.1], hA.2⟩
  | .theta initInputs stIn maxIter body outIdx stOut, hPure, inVals, nv, st₁, st₂ => by
    simp only [isPureNode, Bool.and_eq_true] at hPure
    have hT := evalThetaSteps_pure_store_indep env body hPure.2 maxIter
      (initInputs.map (evalPortRef inVals nv)) st₁ st₂
    simp only [evalNode]
    exact ⟨by rw [hT.1], hT.2⟩
termination_by n => (sizeOf n, 0)
decreasing_by all_goals simp_wf; omega

private theorem evalGammaArm_pure_store_indep {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) :
    ∀ (arms : List (RvsdgRegion R)), isPureRegions arms = true →
      ∀ (sel : Nat) (armIn : List R) (st₁ st₂ : LinStore R),
        (evalGammaArm env sel armIn st₁ arms).1 = (evalGammaArm env sel armIn st₂ arms).1 ∧
        (evalGammaArm env sel armIn st₁ arms).2 = st₁
  | [], _, _, _, _, _ => ⟨by simp [evalGammaArm], by simp [evalGammaArm]⟩
  | r :: [], hPure, sel, armIn, st₁, st₂ => by
    simp only [isPureRegions, Bool.and_eq_true] at hPure
    cases sel <;> simpa [evalGammaArm] using evalRegion_pure_store_indep env r hPure.1 armIn st₁ st₂
  | r :: r₂ :: rs, hPure, 0, armIn, st₁, st₂ => by
    simp only [isPureRegions, Bool.and_eq_true] at hPure
    simpa [evalGammaArm] using evalRegion_pure_store_indep env r hPure.1 armIn st₁ st₂
  | r :: r₂ :: rs, hPure, sel + 1, armIn, st₁, st₂ => by
    rw [isPureRegions, Bool.and_eq_true] at hPure
    simpa [evalGammaArm] using evalGammaArm_pure_store_indep env (r₂ :: rs) hPure.2 sel armIn st₁ st₂
termination_by arms => (sizeOf arms, 0)
decreasing_by all_goals simp_wf; omega

private theorem evalThetaSteps_pure_store_indep {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (body : RvsdgRegion R) (hPure : isPureRegion body = true) :
    ∀ (rem : Nat) (curVals : List R) (st₁ st₂ : LinStore R),
      (evalThetaSteps env body rem curVals st₁).1 = (evalThetaSteps env body rem curVals st₂).1 ∧
      (evalThetaSteps env body rem curVals st₁).2 = st₁
  | 0, _, _, _ => ⟨by simp [evalThetaSteps], by simp [evalThetaSteps]⟩
  | k + 1, curVals, st₁, st₂ => by
    have hB1 := evalRegion_pure_store_indep env body hPure curVals st₁ st₂
    have hB2 := evalRegion_pure_store_indep env body hPure curVals st₂ st₁
    simp only [evalThetaSteps]
    rw [hB1.1, hB1.2, hB2.2]
    split
    · exact ⟨rfl, rfl⟩
    · exact evalThetaSteps_pure_store_indep env body hPure k _ st₁ st₂
termination_by rem => (sizeOf body, rem + 1)
decreasing_by all_goals simp_wf; omega
end

/-! ### Stage 1: Strict `PubPolicy`-Only Specialization (`specializePubPolicyOnly`) -/

/-- **Stage 1 (`specializePubPolicyOnly`)**:
    Feeds ONLY `p_pub` (`PubPolicy` inputs) into `specializeRegion` and translation-validated
    slotted EqSat (`opt`). Both `PrivFrozen` and `DynHole` ports remain opaque symbolic `.input`
    slots throughout specialization and equality saturation! -/
def specializePubPolicyOnly {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (p_pub : List R)
    (opt : RvsdgRegion R → RvsdgRegion R × EqSatCert R) : RvsdgRegion R :=
  let spec := specializeRegion env reg p_pub
  let (cand, cert) := opt spec
  if checkEqSatCert env spec cand cert then cand else spec

theorem specializePubPolicyOnly_eval_eq {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (p_pub s_priv y_dyn : List R)
    (opt : RvsdgRegion R → RvsdgRegion R × EqSatCert R) (st : LinStore R) :
    evalRegion env (specializePubPolicyOnly env reg p_pub opt) (s_priv ++ y_dyn) st =
      evalRegion env reg (p_pub ++ s_priv ++ y_dyn) st := by
  unfold specializePubPolicyOnly
  dsimp only
  split
  · rename_i hCert
    have hEq := checkEqSatCert_preserves_futamura env reg (opt (specializeRegion env reg p_pub)).1
      p_pub (s_priv ++ y_dyn) st (opt (specializeRegion env reg p_pub)).2 hCert
    simpa [List.append_assoc] using hEq
  · simpa [List.append_assoc] using specializeRegion_eval_eq env reg p_pub (s_priv ++ y_dyn) st

/-! ### Stage 2: Static Binding-Time Analysis & `hoistPrivFrozen` -/

/-- Binding-time classification of a `PortRef` under input BTs `inBts` and prior-node BTs `nodeBts`. -/
def btOfPort {R : Type} (inBts nodeBts : List BindingTime) : PortRef R → BindingTime
  | .input idx => inBts[idx]?.getD .dynHole
  | .node idx => nodeBts[idx]?.getD .dynHole
  | .const _ => .pubPolicy
  | .erased => .pubPolicy

/-- Binding-time classification of a simple RVSDG op (stateful ops are unconditionally `dynHole`). -/
def btOfOp {R : Type} (inBts nodeBts : List BindingTime) : RvsdgOp R → BindingTime
  | .const _ => .pubPolicy
  | .add a b | .sub a b | .mul a b | .bitAnd a b | .bitXor a b =>
    (btOfPort inBts nodeBts a).join (btOfPort inBts nodeBts b)
  | .scale _ a | .eqZero a | .lutQuery _ a => btOfPort inBts nodeBts a
  | .coprocCall _ args => btJoinList (args.map (btOfPort inBts nodeBts))
  | .stateRead _ _ | .stateWrite _ _ _ => .dynHole

/-- Binding-time classification of a structured RVSDG node: impure nodes are always `dynHole`;
    pure nodes take the join of their top-level value port BTs. -/
def btOfNode {R : Type} (inBts nodeBts : List BindingTime) (n : RvsdgNode R) : BindingTime :=
  if !isPureNode n then .dynHole
  else match n with
    | .simple op _ => btOfOp inBts nodeBts op
    | .gamma pred inputs _ _ _ _ =>
      (btOfPort inBts nodeBts pred).join (btJoinList (inputs.map (btOfPort inBts nodeBts)))
    | .theta initInputs _ _ _ _ _ =>
      btJoinList (initInputs.map (btOfPort inBts nodeBts))

/-- Top-level ports read directly by a simple op. -/
def opPorts {R : Type} : RvsdgOp R → List (PortRef R)
  | .const _ => []
  | .add a b | .sub a b | .mul a b | .bitAnd a b | .bitXor a b | .stateWrite _ a b => [a, b]
  | .scale _ a | .eqZero a | .lutQuery _ a | .stateRead _ a => [a]
  | .coprocCall _ args => args

/-- Top-level ports read directly by a structured node. -/
def nodePorts {R : Type} : RvsdgNode R → List (PortRef R)
  | .simple op _ => opPorts op
  | .gamma pred inputs _ _ _ _ => pred :: inputs
  | .theta initInputs _ _ _ _ _ => initInputs

/-- Map a port transformer over top-level value ports of a node (subregions are SESE). -/
def mapPortsNode {R : Type} (f : PortRef R → PortRef R) : RvsdgNode R → RvsdgNode R
  | .simple op stOut => .simple (mapPortsOp f op) stOut
  | .gamma pred inputs stIn arms outIdx stOut =>
    .gamma (f pred) (inputs.map f) stIn arms outIdx stOut
  | .theta initInputs stIn maxIter body outIdx stOut =>
    .theta (initInputs.map f) stIn maxIter body outIdx stOut

/-- Remap a port inside a hoisted `R_pre` node (`nodeMap[j] = .inl preIdx`). -/
def remapPortPre {R : Type} (nodeMap : List (Sum Nat Nat)) : PortRef R → PortRef R
  | .input idx => .input idx
  | .node j =>
    match nodeMap[j]? with
    | some (.inl pi) => .node pi
    | _ => .erased
  | .const v => .const v
  | .erased => .erased

/-- Remap a port inside the residual membrane `R_mem`:
    * `s_priv` inputs (`idx < nPriv`) stay at `idx`;
    * hoisted node references (`nodeMap[j] = .inl pi`, `j < bound`) become fixed-width `.input (nPriv + slot)`
      reading `u_cache[slot]`;
    * remaining dynamic nodes (`nodeMap[j] = .inr mi`, `j < bound`) become `.node mi`;
    * `y_dyn` inputs (`idx ≥ nPriv`) shift by `+ frontier.length` past `u_cache`. -/
def remapPortMem {R : Type} (nPriv : Nat) (nodeMap : List (Sum Nat Nat))
    (frontier : List Nat) (bound : Nat) : PortRef R → PortRef R
  | .input idx => if idx < nPriv then .input idx else .input (idx + frontier.length)
  | .node j =>
    if j < bound then
      match nodeMap[j]? with
      | some (.inl pi) =>
        match frontier.idxOf? pi with
        | some slot => .input (nPriv + slot)
        | none => .erased
      | some (.inr mi) => .node mi
      | none => .erased
    else .erased
  | .const v => .const v
  | .erased => .erased

/-- Pass 1 accumulator for `hoistPrivFrozen`. -/
structure HoistScanState (R : Type) where
  nodeBts : List BindingTime := []
  nodeMap : List (Sum Nat Nat) := []
  preNodes : List (RvsdgNode R) := []
  memRaw : List (Nat × RvsdgNode R) := []
  deriving Repr

def hoistScanStep {R : Type} (inBts : List BindingTime) (st : HoistScanState R) (n : RvsdgNode R) :
    HoistScanState R :=
  let bt := btOfNode inBts st.nodeBts n
  if bt.isPreComputable then
    let pi := st.preNodes.length
    { nodeBts := st.nodeBts ++ [bt]
      nodeMap := st.nodeMap ++ [.inl pi]
      preNodes := st.preNodes ++ [mapPortsNode (remapPortPre st.nodeMap) n]
      memRaw := st.memRaw }
  else
    let mi := st.memRaw.length
    { nodeBts := st.nodeBts ++ [bt]
      nodeMap := st.nodeMap ++ [.inr mi]
      preNodes := st.preNodes
      memRaw := st.memRaw ++ [(st.nodeMap.length, n)] }

def hoistScan {R : Type} (inBts : List BindingTime) (ns : List (RvsdgNode R)) : HoistScanState R :=
  ns.foldl (hoistScanStep inBts) {}

/-- Append `x` to `xs` only if not already present (deduplicating the maximal `u_cache` frontier). -/
def pushUnique (xs : List Nat) (x : Nat) : List Nat :=
  if x ∈ xs then xs else xs ++ [x]

def collectFrontierPort {R : Type} (nodeMap : List (Sum Nat Nat)) (bound : Nat)
    (acc : List Nat) : PortRef R → List Nat
  | .node j =>
    if j < bound then
      match nodeMap[j]? with
      | some (.inl pi) => pushUnique acc pi
      | _ => acc
    else acc
  | _ => acc

def collectFrontierPorts {R : Type} (nodeMap : List (Sum Nat Nat)) (bound : Nat)
    (ps : List (PortRef R)) (acc : List Nat) : List Nat :=
  ps.foldl (collectFrontierPort nodeMap bound) acc

def collectFrontierMem {R : Type} (nodeMap : List (Sum Nat Nat))
    (memRaw : List (Nat × RvsdgNode R)) (outs : List (PortRef R)) (numNodes : Nat) : List Nat :=
  let acc1 := memRaw.foldl (fun acc (k, n) => collectFrontierPorts nodeMap k (nodePorts n) acc) []
  collectFrontierPorts nodeMap numNodes outs acc1

/-- Result of factoring a region into offline precomputation `rPre` and residual membrane `rMem`. -/
structure HoistSplit (R : Type) where
  rPre : RvsdgRegion R
  rMem : RvsdgRegion R
  cacheWidth : Nat
  deriving Repr

/-- **Purely-Static BTA Frozen-Closure Hoisting (`hoistPrivFrozenWithBts`)**:
    Factors `reg` solely from `(nPriv, inBts)` into `(rPre, rMem)` where every maximal pure
    `PubPolicy ⊔ PrivFrozen` sub-DAG is hoisted into `rPre(s_priv) -> u_cache` and replaced in
    `rMem(s_priv, u_cache, y_dyn)` by fixed-width `.input` reads of `u_cache`! -/
def hoistPrivFrozenWithBts {R : Type} (nPriv : Nat) (inBts : List BindingTime)
    (reg : RvsdgRegion R) : HoistSplit R :=
  match reg with
  | .mk numIn stIn ns outs stOut =>
    let scan := hoistScan inBts ns
    let frontier := collectFrontierMem scan.nodeMap scan.memRaw outs ns.length
    let rPre : RvsdgRegion R := .mk nPriv none scan.preNodes (frontier.map PortRef.node) none
    let memNodes := scan.memRaw.map (fun (k, n) => mapPortsNode (remapPortMem nPriv scan.nodeMap frontier k) n)
    let memOuts := outs.map (remapPortMem nPriv scan.nodeMap frontier ns.length)
    let rMem : RvsdgRegion R := .mk (numIn + frontier.length) stIn memNodes memOuts stOut
    { rPre, rMem, cacheWidth := frontier.length }

/-- Canonical `hoistPrivFrozen` for a region whose first `nPriv` inputs are `PrivFrozen` and
    remaining inputs are `DynHole`. -/
def hoistPrivFrozen {R : Type} (nPriv : Nat) (reg : RvsdgRegion R) : HoistSplit R :=
  hoistPrivFrozenWithBts nPriv (List.replicate nPriv .privFrozen) reg

/-- **Two-Stage Policy Membrane Compiler (`compilePolicyMembrane`)**:
    1. Specializes `reg` strictly on `p_pub` (`PubPolicy`) + validated slotted EqSat (`opt`);
    2. Applies purely static `hoistPrivFrozen` using public `inBts` (`nPub` `PubPolicy`, `nPriv`
       `PrivFrozen`, remaining `DynHole`).
    `s_priv` is not an argument, so one `(rPre, rMem)` serves every owner; what it computes for two
    of them is `compilePolicyMembrane_two_priv`. -/
def compilePolicyMembrane {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (nPriv : Nat) (p_pub : List R)
    (opt : RvsdgRegion R → RvsdgRegion R × EqSatCert R) : HoistSplit R :=
  hoistPrivFrozen nPriv (specializePubPolicyOnly env reg p_pub opt)

/-! ### Proof of `hoistPrivFrozen_eval_eq` & `compilePolicyMembrane_eval_eq` -/

private theorem mem_pushUnique_self (xs : List Nat) (x : Nat) : x ∈ pushUnique xs x := by
  unfold pushUnique
  split
  · assumption
  · simp

private theorem mem_pushUnique_of_mem {xs : List Nat} {y : Nat} (x : Nat) (hy : y ∈ xs) :
    y ∈ pushUnique xs x := by
  unfold pushUnique
  split
  · exact hy
  · exact List.mem_append.mpr (Or.inl hy)

private theorem mem_collectFrontierPort_mono {R : Type} (nodeMap : List (Sum Nat Nat)) (bound : Nat)
    (acc : List Nat) (p : PortRef R) {x : Nat} (hx : x ∈ acc) :
    x ∈ collectFrontierPort nodeMap bound acc p := by
  cases p with
  | input _ | const _ | erased => exact hx
  | node j =>
    simp only [collectFrontierPort]
    split
    · split
      · exact mem_pushUnique_of_mem _ hx
      · exact hx
    · exact hx

private theorem mem_collectFrontierPorts_mono {R : Type} (nodeMap : List (Sum Nat Nat)) (bound : Nat)
    (ps : List (PortRef R)) (acc : List Nat) {x : Nat} (hx : x ∈ acc) :
    x ∈ collectFrontierPorts nodeMap bound ps acc := by
  unfold collectFrontierPorts
  induction ps generalizing acc with
  | nil => exact hx
  | cons p ps ih => exact ih _ (mem_collectFrontierPort_mono nodeMap bound acc p hx)

private theorem mem_collectFrontierPorts_of_mem {R : Type} (nodeMap : List (Sum Nat Nat)) (bound : Nat)
    (ps : List (PortRef R)) (acc : List Nat) {j pi : Nat}
    (hp : PortRef.node j ∈ ps) (hj : j < bound) (hm : nodeMap[j]? = some (.inl pi)) :
    pi ∈ collectFrontierPorts nodeMap bound ps acc := by
  unfold collectFrontierPorts
  induction ps generalizing acc with
  | nil => cases hp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hTail
    · apply mem_collectFrontierPorts_mono
      simp only [collectFrontierPort, hj, ↓reduceIte, hm]
      exact mem_pushUnique_self acc pi
    · exact ih _ hTail

private theorem mem_foldl_collectFrontierMem_mono {R : Type} (nodeMap : List (Sum Nat Nat))
    (memRaw : List (Nat × RvsdgNode R)) (acc : List Nat) {x : Nat} (hx : x ∈ acc) :
    x ∈ memRaw.foldl (fun a (k, n) => collectFrontierPorts nodeMap k (nodePorts n) a) acc := by
  induction memRaw generalizing acc with
  | nil => exact hx
  | cons kn rest ih =>
    exact ih _ (mem_collectFrontierPorts_mono nodeMap kn.1 (nodePorts kn.2) acc hx)

private theorem mem_collectFrontierMem_of_node {R : Type} (nodeMap : List (Sum Nat Nat))
    (memRaw : List (Nat × RvsdgNode R)) (outs : List (PortRef R)) (numNodes : Nat)
    {k : Nat} {n : RvsdgNode R} {j pi : Nat}
    (hMem : (k, n) ∈ memRaw) (hp : PortRef.node j ∈ nodePorts n)
    (hj : j < k) (hm : nodeMap[j]? = some (.inl pi)) :
    pi ∈ collectFrontierMem nodeMap memRaw outs numNodes := by
  unfold collectFrontierMem
  apply mem_collectFrontierPorts_mono
  suffices ∀ acc, pi ∈ memRaw.foldl (fun a (k', n') => collectFrontierPorts nodeMap k' (nodePorts n') a) acc from
    this []
  induction memRaw with
  | nil => cases hMem
  | cons kn rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact mem_foldl_collectFrontierMem_mono nodeMap rest _
        (mem_collectFrontierPorts_of_mem nodeMap k (nodePorts n) acc hp hj hm)
    · exact ih hTail _

private theorem mem_collectFrontierMem_of_out {R : Type} (nodeMap : List (Sum Nat Nat))
    (memRaw : List (Nat × RvsdgNode R)) (outs : List (PortRef R)) (numNodes : Nat)
    {j pi : Nat} (hp : PortRef.node j ∈ outs) (hj : j < numNodes) (hm : nodeMap[j]? = some (.inl pi)) :
    pi ∈ collectFrontierMem nodeMap memRaw outs numNodes := by
  unfold collectFrontierMem
  exact mem_collectFrontierPorts_of_mem nodeMap numNodes outs _ hp hj hm

private theorem idxOf?_some_of_mem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) {x : α}, x ∈ xs → ∃ slot, xs.idxOf? x = some slot ∧ xs[slot]? = some x
  | [], _, hx => by cases hx
  | y :: ys, x, hx => by
    by_cases hxy : y == x
    · have heq : y = x := eq_of_beq hxy
      subst heq
      refine ⟨0, ?_, by simp⟩
      simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
    · rcases List.mem_cons.mp hx with rfl | hTail
      · simp at hxy
      · obtain ⟨slot, hIdx, hGet⟩ := idxOf?_some_of_mem ys hTail
        refine ⟨slot + 1, ?_, by simpa using hGet⟩
        have hFind : List.findIdx?.go (fun a => a == x) ys 1 =
            (List.findIdx?.go (fun a => a == x) ys 0).map (· + 1) := by
          have hShift : ∀ (l : List α) (k : Nat),
              List.findIdx?.go (fun a => a == x) l (k + 1) =
                (List.findIdx?.go (fun a => a == x) l k).map (· + 1) := by
            intro l
            induction l with
            | nil => intro k; rfl
            | cons a as iha =>
              intro k
              simp only [List.findIdx?.go]
              split
              · rfl
              · exact iha (k + 1)
          exact hShift ys 0
        have hne : (y == x) = false := Bool.eq_false_iff.mpr hxy
        simp only [List.idxOf?, List.findIdx?, List.findIdx?.go, hne] at hIdx ⊢
        rw [hFind, hIdx]
        rfl

private theorem evalNodes_append {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) (ns₁ ns₂ : List (RvsdgNode R)) (acc : List R) (st : LinStore R) :
    evalNodes env inVals (ns₁ ++ ns₂) acc st =
      let r₁ := evalNodes env inVals ns₁ acc st
      evalNodes env inVals ns₂ r₁.1 r₁.2 := by
  induction ns₁ generalizing acc st with
  | nil => simp [evalNodes]
  | cons n ns ih =>
    simp only [List.cons_append, evalNodes]
    exact ih _ _

private theorem evalNodes_len {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) (ns : List (RvsdgNode R)) (acc : List R) (st : LinStore R) :
    (evalNodes env inVals ns acc st).1.length = acc.length + ns.length := by
  induction ns generalizing acc st with
  | nil => simp [evalNodes]
  | cons n ns ih =>
    simp only [evalNodes, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem evalNodes_prefix_eq {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) (ns : List (RvsdgNode R)) (acc : List R) (st : LinStore R)
    {i : Nat} (hi : i < acc.length) :
    (evalNodes env inVals ns acc st).1[i]? = acc[i]? := by
  induction ns generalizing acc st with
  | nil => simp [evalNodes]
  | cons n ns ih =>
    simp only [evalNodes]
    have hlt : i < (acc ++ [(evalNode env inVals acc st n).1]).length := by
      simp; omega
    rw [ih _ _ hlt, List.getElem?_append_left hi]

private theorem evalSimpleOp_port_congr {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (in₁ nv₁ in₂ nv₂ : List R) (st : LinStore R)
    (f : PortRef R → PortRef R) (op : RvsdgOp R)
    (hPorts : ∀ p ∈ opPorts op, evalPortRef in₁ nv₁ (f p) = evalPortRef in₂ nv₂ p) :
    evalSimpleOp env in₁ nv₁ st (mapPortsOp f op) = evalSimpleOp env in₂ nv₂ st op := by
  cases op with
  | const _ => rfl
  | add a b | sub a b | mul a b | bitAnd a b | bitXor a b | stateWrite _ a b =>
    have ha := hPorts a (by simp [opPorts])
    have hb := hPorts b (by simp [opPorts])
    simp [mapPortsOp, evalSimpleOp, ha, hb]
  | scale _ a | eqZero a | lutQuery _ a | stateRead _ a =>
    have ha := hPorts a (by simp [opPorts])
    simp [mapPortsOp, evalSimpleOp, ha]
  | coprocCall cid args =>
    simp only [opPorts] at hPorts
    have hMap : (args.map f).map (evalPortRef in₁ nv₁) = args.map (evalPortRef in₂ nv₂) := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => hPorts p hp
    simp [mapPortsOp, evalSimpleOp, hMap]

private theorem evalNode_port_congr {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (in₁ nv₁ in₂ nv₂ : List R) (st : LinStore R)
    (f : PortRef R → PortRef R) (n : RvsdgNode R)
    (hPorts : ∀ p ∈ nodePorts n, evalPortRef in₁ nv₁ (f p) = evalPortRef in₂ nv₂ p) :
    evalNode env in₁ nv₁ st (mapPortsNode f n) = evalNode env in₂ nv₂ st n := by
  cases n with
  | simple op stOut =>
    simp only [mapPortsNode, evalNode]
    exact evalSimpleOp_port_congr env in₁ nv₁ in₂ nv₂ st f op hPorts
  | gamma pred inputs stIn arms outIdx stOut =>
    simp only [nodePorts, List.mem_cons, forall_eq_or_imp] at hPorts
    have hMap : (inputs.map f).map (evalPortRef in₁ nv₁) = inputs.map (evalPortRef in₂ nv₂) := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => hPorts.2 p hp
    simp [mapPortsNode, evalNode, hPorts.1, hMap]
  | theta initInputs stIn maxIter body outIdx stOut =>
    simp only [nodePorts] at hPorts
    have hMap : (initInputs.map f).map (evalPortRef in₁ nv₁) = initInputs.map (evalPortRef in₂ nv₂) := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => hPorts p hp
    simp [mapPortsNode, evalNode, hMap]

private theorem btOfOp_preComputable_ports {R : Type} (inBts nodeBts : List BindingTime) (op : RvsdgOp R)
    (hBt : (btOfOp inBts nodeBts op).isPreComputable = true) :
    ∀ p ∈ opPorts op, (btOfPort inBts nodeBts p).isPreComputable = true := by
  cases op with
  | const _ => simp [opPorts]
  | add a b | sub a b | mul a b | bitAnd a b | bitXor a b =>
    simp only [btOfOp, BindingTime.join_isPreComputable_iff] at hBt
    intro p hp; simp only [opPorts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hBt.1
    · exact hBt.2
  | scale _ a | eqZero a | lutQuery _ a =>
    intro p hp; simp only [opPorts, List.mem_singleton] at hp; subst hp; exact hBt
  | coprocCall _ args =>
    simp only [btOfOp, btJoinList_isPreComputable_iff, List.mem_map] at hBt
    intro p hp; exact hBt _ ⟨p, hp, rfl⟩
  | stateRead _ _ | stateWrite _ _ _ =>
    simp [btOfOp, BindingTime.isPreComputable] at hBt

private theorem btOfNode_preComputable_spec {R : Type} (inBts nodeBts : List BindingTime) (n : RvsdgNode R)
    (hBt : (btOfNode inBts nodeBts n).isPreComputable = true) :
    isPureNode n = true ∧ ∀ p ∈ nodePorts n, (btOfPort inBts nodeBts p).isPreComputable = true := by
  unfold btOfNode at hBt
  cases hPure : isPureNode n with
  | false => simp [hPure, BindingTime.isPreComputable] at hBt
  | true =>
    simp only [hPure, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBt
    refine ⟨rfl, ?_⟩
    cases n with
    | simple op stOut => exact btOfOp_preComputable_ports inBts nodeBts op hBt
    | gamma pred inputs _ _ _ _ =>
      simp only [BindingTime.join_isPreComputable_iff, btJoinList_isPreComputable_iff, List.mem_map] at hBt
      intro p hp; simp only [nodePorts, List.mem_cons] at hp
      rcases hp with rfl | hTail
      · exact hBt.1
      · exact hBt.2 _ ⟨p, hTail, rfl⟩
    | theta initInputs _ _ _ _ _ =>
      simp only [btJoinList_isPreComputable_iff, List.mem_map] at hBt
      intro p hp; exact hBt _ ⟨p, hp, rfl⟩

private structure HoistScanInv {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inBts : List BindingTime) (s_priv y_dyn : List R)
    (scan : HoistScanState R) (origVals : List R) (origSt : LinStore R) : Prop where
  len_bts : scan.nodeBts.length = origVals.length
  len_map : scan.nodeMap.length = origVals.length
  bt_iff_pre : ∀ j < origVals.length,
    (scan.nodeBts[j]?.getD .dynHole).isPreComputable = true ↔ ∃ pi, scan.nodeMap[j]? = some (Sum.inl pi)
  pre_agree : ∀ (j pi : Nat), scan.nodeMap[j]? = some (Sum.inl pi) →
    (evalNodes env s_priv scan.preNodes [] []).1[pi]? = origVals[j]?
  mem_raw_bound : ∀ kn ∈ scan.memRaw, kn.1 < origVals.length
  mem_raw_map : ∀ i, i < scan.memRaw.length →
    ∃ j, j = (scan.memRaw[i]?).elim 0 Prod.fst ∧ scan.nodeMap[j]? = some (Sum.inr i)
  pre_pure : isPureNodes scan.preNodes = true

private theorem isPureNodes_append {R : Type} (xs ys : List (RvsdgNode R)) :
    isPureNodes (xs ++ ys) = (isPureNodes xs && isPureNodes ys) := by
  induction xs with
  | nil => simp [isPureNodes]
  | cons x xs ih => simp [isPureNodes, ih, Bool.and_assoc]

private theorem hoistScan_invariant {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (nPriv : Nat) (inBts : List BindingTime)
    (hInBts : ∀ idx, (inBts[idx]?.getD .dynHole).isPreComputable = true → idx < nPriv)
    (s_priv y_dyn : List R) (hPrivLen : s_priv.length = nPriv) :
    ∀ (ns : List (RvsdgNode R)) (scan : HoistScanState R) (origVals : List R) (origSt : LinStore R),
      HoistScanInv env inBts s_priv y_dyn scan origVals origSt →
      let scan' := ns.foldl (hoistScanStep inBts) scan
      let origRes := evalNodes env (s_priv ++ y_dyn) ns origVals origSt
      HoistScanInv env inBts s_priv y_dyn scan' origRes.1 origRes.2 ∧
      (∀ j < scan.nodeMap.length, scan'.nodeMap[j]? = scan.nodeMap[j]?) ∧
      (∀ pi < scan.preNodes.length,
        (evalNodes env s_priv scan'.preNodes [] []).1[pi]? =
          (evalNodes env s_priv scan.preNodes [] []).1[pi]?) ∧
      ∃ memSuffix, scan'.memRaw = scan.memRaw ++ memSuffix
  | [], scan, origVals, origSt, hInv =>
    ⟨by simpa [evalNodes] using hInv, fun _ _ => rfl, fun _ _ => rfl, [], by simp⟩
  | n :: ns, scan, origVals, origSt, hInv => by
    simp only [List.foldl_cons, evalNodes]
    have hLenBts : scan.nodeBts.length = origVals.length := hInv.len_bts
    have hLenMap : scan.nodeMap.length = origVals.length := hInv.len_map
    let bt := btOfNode inBts scan.nodeBts n
    let vOrig := (evalNode env (s_priv ++ y_dyn) origVals origSt n).1
    let stOrig' := (evalNode env (s_priv ++ y_dyn) origVals origSt n).2
    let scan1 := hoistScanStep inBts scan n
    have hStep : HoistScanInv env inBts s_priv y_dyn scan1 (origVals ++ [vOrig]) stOrig' ∧
        (∀ j < scan.nodeMap.length, scan1.nodeMap[j]? = scan.nodeMap[j]?) ∧
        (∀ pi < scan.preNodes.length,
          (evalNodes env s_priv scan1.preNodes [] []).1[pi]? =
            (evalNodes env s_priv scan.preNodes [] []).1[pi]?) ∧
        ∃ suf1, scan1.memRaw = scan.memRaw ++ suf1 := by
      unfold scan1 hoistScanStep
      dsimp only
      cases hPre : (btOfNode inBts scan.nodeBts n).isPreComputable with
      | true =>
        simp only [↓reduceIte]
        have ⟨hPureN, hPortsBt⟩ := btOfNode_preComputable_spec inBts scan.nodeBts n hPre
        let preVals := (evalNodes env s_priv scan.preNodes [] []).1
        let preSt := (evalNodes env s_priv scan.preNodes [] []).2
        have hPreLen : preVals.length = scan.preNodes.length := by
          simpa [preVals] using evalNodes_len env s_priv scan.preNodes [] []
        have hPortEq : ∀ p ∈ nodePorts n,
            evalPortRef s_priv preVals (remapPortPre scan.nodeMap p) =
              evalPortRef (s_priv ++ y_dyn) origVals p := by
          intro p hp
          have hPBt := hPortsBt p hp
          cases p with
          | const _ | erased => rfl
          | input idx =>
            have hlt : idx < s_priv.length := hPrivLen ▸ hInBts idx hPBt
            simp [remapPortPre, evalPortRef, List.getElem?_append_left hlt]
          | node j =>
            simp only [btOfPort] at hPBt
            have hjLt : j < origVals.length := by
              by_cases h : j < scan.nodeBts.length
              · omega
              · rw [List.getElem?_eq_none (by omega)] at hPBt
                simp [BindingTime.isPreComputable] at hPBt
            obtain ⟨pi, hMapJ⟩ := (hInv.bt_iff_pre j hjLt).mp hPBt
            have hAg := hInv.pre_agree j pi hMapJ
            simp [remapPortPre, hMapJ, evalPortRef, preVals, hAg]
        have hEvalNode :
            (evalNode env s_priv preVals preSt (mapPortsNode (remapPortPre scan.nodeMap) n)).1 = vOrig := by
          have h1 := evalNode_port_congr env s_priv preVals (s_priv ++ y_dyn) origVals preSt
            (remapPortPre scan.nodeMap) n hPortEq
          have h2 := (evalNode_pure_store_indep env n hPureN (s_priv ++ y_dyn) origVals preSt origSt).1
          exact (congrArg Prod.fst h1).trans h2
        have hPreNew : (evalNodes env s_priv (scan.preNodes ++ [mapPortsNode (remapPortPre scan.nodeMap) n]) [] []).1 =
            preVals ++ [vOrig] := by
          rw [evalNodes_append]
          simp only [evalNodes, preVals, preSt, hEvalNode]
        have hPureNew : isPureNodes (scan.preNodes ++ [mapPortsNode (remapPortPre scan.nodeMap) n]) = true := by
          rw [isPureNodes_append, hInv.pre_pure]
          have hPureMap : isPureNode (mapPortsNode (remapPortPre scan.nodeMap) n) = true := by
            cases n with
            | simple op stOut =>
              cases op <;> (simp [mapPortsNode, mapPortsOp, isPureNode, isPureOp] at hPureN ⊢; try exact hPureN)
            | gamma _ _ _ _ _ _ => simpa [mapPortsNode, isPureNode] using hPureN
            | theta _ _ _ _ _ _ => simpa [mapPortsNode, isPureNode] using hPureN
          simp [isPureNodes, hPureMap]
        refine ⟨⟨by simp [hInv.len_bts], by simp [hInv.len_map], ?_, ?_, ?_, ?_, hPureNew⟩, ?_, ?_, [], by simp⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < origVals.length
          · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
            exact hInv.bt_iff_pre j hlt
          · have hjeq : j = origVals.length := by omega
            subst hjeq
            have h1 : (scan.nodeBts ++ [btOfNode inBts scan.nodeBts n])[origVals.length]? =
                some (btOfNode inBts scan.nodeBts n) := by
              rw [← hInv.len_bts]; simp
            have h2 : (scan.nodeMap ++ [.inl scan.preNodes.length])[origVals.length]? =
                some (.inl scan.preNodes.length) := by
              rw [← hInv.len_map]; simp
            simp [h1, h2, hPre]
        · intro j pi hMapJ
          rw [hPreNew]
          by_cases hlt : j < origVals.length
          · rw [List.getElem?_append_left (by omega)] at hMapJ
            have hAg := hInv.pre_agree j pi hMapJ
            have hpiLt : pi < preVals.length := by
              cases hG : preVals[pi]? with
              | none =>
                rw [hG] at hAg
                have hSome : origVals[j]?.isSome := by simp [hlt]
                rw [← hAg] at hSome; cases hSome
              | some _ => exact (List.getElem?_eq_some_iff.mp hG).1
            rw [List.getElem?_append_left hpiLt, List.getElem?_append_left hlt]
            exact hAg
          · by_cases hjeq : j = origVals.length
            · subst hjeq
              rw [← hInv.len_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hMapJ
              simp only [List.getElem?_cons_zero, Option.some.injEq, Sum.inl.injEq] at hMapJ
              subst hMapJ
              rw [← hPreLen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            · rw [List.getElem?_eq_none (by simp [hInv.len_map]; omega)] at hMapJ; cases hMapJ
        · intro kn hkn; have := hInv.mem_raw_bound kn hkn; simp; omega
        · intro i hi
          obtain ⟨j, hj1, hj2⟩ := hInv.mem_raw_map i hi
          have hjLt : j < scan.nodeMap.length := by
            have := hInv.mem_raw_bound (scan.memRaw[i]'hi) (List.getElem_mem hi)
            simp [hi] at hj1; omega
          exact ⟨j, hj1, by rw [List.getElem?_append_left hjLt]; exact hj2⟩
        · intro j hj; exact List.getElem?_append_left hj
        · intro pi hpi
          rw [hPreNew, List.getElem?_append_left (by omega)]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨by simp [hInv.len_bts], by simp [hInv.len_map], ?_, ?_, ?_, ?_, hInv.pre_pure⟩,
          ?_, fun _ _ => trivial, [(scan.nodeMap.length, n)], by simp⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < origVals.length
          · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
            exact hInv.bt_iff_pre j hlt
          · have hjeq : j = origVals.length := by omega
            subst hjeq
            have h1 : (scan.nodeBts ++ [btOfNode inBts scan.nodeBts n])[origVals.length]? =
                some (btOfNode inBts scan.nodeBts n) := by
              rw [← hInv.len_bts]; simp
            have h2 : (scan.nodeMap ++ [.inr scan.memRaw.length])[origVals.length]? =
                some (.inr scan.memRaw.length) := by
              rw [← hInv.len_map]; simp
            simp [h1, h2, hPre]
        · intro j pi hMapJ
          by_cases hlt : j < origVals.length
          · rw [List.getElem?_append_left (by omega)] at hMapJ
            rw [List.getElem?_append_left hlt]
            exact hInv.pre_agree j pi hMapJ
          · by_cases hjeq : j = origVals.length
            · subst hjeq
              rw [← hInv.len_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hMapJ
              simp at hMapJ
            · rw [List.getElem?_eq_none (by simp [hInv.len_map]; omega)] at hMapJ; cases hMapJ
        · intro kn hkn
          rcases List.mem_append.mp hkn with hOld | hNew
          · have := hInv.mem_raw_bound kn hOld; simp; omega
          · simp only [List.mem_singleton] at hNew; subst hNew; simp [hInv.len_map]
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < scan.memRaw.length
          · obtain ⟨j, hj1, hj2⟩ := hInv.mem_raw_map i hlt
            have hjLt : j < scan.nodeMap.length := by
              have := hInv.mem_raw_bound (scan.memRaw[i]'hlt) (List.getElem_mem hlt)
              simp [hlt] at hj1; omega
            refine ⟨j, ?_, by rw [List.getElem?_append_left hjLt]; exact hj2⟩
            rw [List.getElem?_append_left hlt]; exact hj1
          · have hieq : i = scan.memRaw.length := by omega
            subst hieq
            refine ⟨scan.nodeMap.length, ?_, ?_⟩
            · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        · intro j hj; exact List.getElem?_append_left hj
    have hRec := hoistScan_invariant env nPriv inBts hInBts s_priv y_dyn hPrivLen ns
      scan1 (origVals ++ [vOrig]) stOrig' hStep.1
    refine ⟨hRec.1, ?_, ?_, ?_⟩
    · intro j hj
      have h1 := hStep.2.1 j hj
      have hj1 : j < scan1.nodeMap.length := by
        cases hB : (btOfNode inBts scan.nodeBts n).isPreComputable <;>
          simp [scan1, hoistScanStep, hB] <;> omega
      exact (hRec.2.1 j hj1).trans h1
    · intro pi hpi
      have h1 := hStep.2.2.1 pi hpi
      have hpi1 : pi < scan1.preNodes.length := by
        cases hB : (btOfNode inBts scan.nodeBts n).isPreComputable <;>
          simp [scan1, hoistScanStep, hB] <;> omega
      exact (hRec.2.2.1 pi hpi1).trans h1
    · obtain ⟨s1, hs1⟩ := hStep.2.2.2
      obtain ⟨s2, hs2⟩ := hRec.2.2.2
      exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩

private theorem evalPortRef_remapPortMem {R : Type} [CommRingOps R] [DecidableEq R]
    (nPriv : Nat) (s_priv u_cache y_dyn : List R)
    (nodeMap : List (Sum Nat Nat)) (frontier : List Nat) (bound : Nat)
    (hPrivLen : s_priv.length = nPriv) (hCacheLen : u_cache.length = frontier.length)
    (origVals memVals preVals : List R)
    (hBound : bound = origVals.length)
    (hMapLen : bound ≤ nodeMap.length)
    (hCache : ∀ (slot : Nat) (pi : Nat), frontier[slot]? = some pi → u_cache[slot]? = some (preVals[pi]?.getD zero))
    (hPreAgree : ∀ (j pi : Nat), j < bound → nodeMap[j]? = some (Sum.inl pi) → preVals[pi]? = origVals[j]?)
    (hMemAgree : ∀ (j mi : Nat), j < bound → nodeMap[j]? = some (Sum.inr mi) → memVals[mi]? = origVals[j]?)
    (p : PortRef R)
    (hFront : ∀ (j pi : Nat), p = .node j → j < bound → nodeMap[j]? = some (Sum.inl pi) → pi ∈ frontier) :
    evalPortRef (s_priv ++ u_cache ++ y_dyn) memVals (remapPortMem nPriv nodeMap frontier bound p) =
      evalPortRef (s_priv ++ y_dyn) origVals p := by
  cases p with
  | const _ | erased => rfl
  | input idx =>
    simp only [remapPortMem]
    by_cases hlt : idx < nPriv
    · simp only [hlt, ↓reduceIte, evalPortRef]
      rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    · simp only [hlt, ↓reduceIte, evalPortRef]
      have hge1 : (s_priv ++ u_cache).length ≤ idx + frontier.length := by simp [hPrivLen, hCacheLen]; omega
      have hge2 : s_priv.length ≤ idx := by omega
      rw [List.getElem?_append_right hge1, List.getElem?_append_right hge2]
      have hSub : idx + frontier.length - (s_priv ++ u_cache).length = idx - s_priv.length := by
        simp [hPrivLen, hCacheLen]; omega
      rw [hSub]
  | node j =>
    simp only [remapPortMem]
    by_cases hlt : j < bound
    · simp only [hlt, ↓reduceIte]
      cases hMap : nodeMap[j]? with
      | none =>
        have hLtMap : j < nodeMap.length := Nat.lt_of_lt_of_le hlt hMapLen
        have hSome : nodeMap[j]?.isSome := by simp [hLtMap]
        rw [hMap] at hSome; cases hSome
      | some s =>
        cases s with
        | inl pi =>
          have hMemF : pi ∈ frontier := hFront j pi rfl hlt hMap
          obtain ⟨slot, hIdx, hGet⟩ := idxOf?_some_of_mem frontier hMemF
          simp only [hIdx, evalPortRef]
          have hSlotLt : slot < u_cache.length := by
            have := (List.getElem?_eq_some_iff.mp hGet).1; omega
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            show nPriv + slot - s_priv.length = slot by omega,
            List.getElem?_append_left hSlotLt, hCache slot pi hGet, hPreAgree j pi hlt hMap]
          rfl
        | inr mi =>
          simp only [evalPortRef, hMemAgree j mi hlt hMap]
    · simp only [hlt, ↓reduceIte, evalPortRef]
      rw [List.getElem?_eq_none (by omega)]
      rfl

/-- Helper simulation of `memNodes` against `ns` given the finalized `(nodeMap, frontier, preVals)`. -/
private theorem hoistMem_eval_sim {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (nPriv : Nat) (inBts : List BindingTime)
    (hInBts : ∀ idx, (inBts[idx]?.getD .dynHole).isPreComputable = true → idx < nPriv)
    (s_priv u_cache y_dyn : List R) (frontier : List Nat)
    (fullMap : List (Sum Nat Nat)) (fullPreVals : List R)
    (hPrivLen : s_priv.length = nPriv) (hCacheLen : u_cache.length = frontier.length)
    (hCache : ∀ (slot pi : Nat), frontier[slot]? = some pi → u_cache[slot]? = some (fullPreVals[pi]?.getD (zero : R))) :
    ∀ (ns : List (RvsdgNode R)) (scan : HoistScanState R)
      (origVals memVals : List R) (st : LinStore R),
      HoistScanInv env inBts s_priv y_dyn scan origVals st →
      let scanFinal := ns.foldl (hoistScanStep inBts) scan
      scanFinal.nodeMap.length ≤ fullMap.length →
      (∀ j < scanFinal.nodeMap.length, fullMap[j]? = scanFinal.nodeMap[j]?) →
      (∀ j pi, j < scanFinal.nodeMap.length → fullMap[j]? = some (.inl pi) →
        fullPreVals[pi]? = (evalNodes env (s_priv ++ y_dyn) ns origVals st).1[j]?) →
      (∀ kn ∈ scanFinal.memRaw, ∀ j pi, PortRef.node j ∈ nodePorts kn.2 → j < kn.1 →
        fullMap[j]? = some (.inl pi) → pi ∈ frontier) →
      memVals.length = scan.memRaw.length →
      (∀ j mi, j < origVals.length → fullMap[j]? = some (.inr mi) → memVals[mi]? = origVals[j]?) →
      let suffixRaw := scanFinal.memRaw.drop scan.memRaw.length
      let memRes := evalNodes env (s_priv ++ u_cache ++ y_dyn)
        (suffixRaw.map (fun (k, n) => mapPortsNode (remapPortMem nPriv fullMap frontier k) n))
        memVals st
      let origRes := evalNodes env (s_priv ++ y_dyn) ns origVals st
      memRes.2 = origRes.2 ∧
      (∀ j mi, j < origRes.1.length → fullMap[j]? = some (.inr mi) → memRes.1[mi]? = origRes.1[j]?)
  | [], scan, origVals, memVals, st, _, _, _, _, _, _, hMemAg => by
    simp only [List.foldl_nil, List.drop_length, List.map_nil, evalNodes]
    exact ⟨trivial, hMemAg⟩
  | n :: ns, scan, origVals, memVals, st, hInv, hFullLen, hFullMap, hPreAg, hFront, hMemLen, hMemAg => by
    simp only [List.foldl_cons, evalNodes] at hFullLen hFullMap hPreAg hFront ⊢
    let scan1 := hoistScanStep inBts scan n
    let vOrig := (evalNode env (s_priv ++ y_dyn) origVals st n).1
    let stOrig' := (evalNode env (s_priv ++ y_dyn) origVals st n).2
    have hOne := hoistScan_invariant env nPriv inBts hInBts s_priv y_dyn hPrivLen [n] scan origVals st hInv
    simp only [List.foldl_cons, List.foldl_nil, evalNodes] at hOne
    have hRest := hoistScan_invariant env nPriv inBts hInBts s_priv y_dyn hPrivLen ns scan1
      (origVals ++ [vOrig]) stOrig' hOne.1
    cases hBt : (btOfNode inBts scan.nodeBts n).isPreComputable with
    | true =>
      have hScan1Eq : scan1.memRaw = scan.memRaw := by
        simp [scan1, hoistScanStep, hBt]
      have ⟨hPureN, _⟩ := btOfNode_preComputable_spec inBts scan.nodeBts n hBt
      have hStEq : stOrig' = st := (evalNode_pure_store_indep env n hPureN (s_priv ++ y_dyn) origVals st st).2
      have hMemAg1 : ∀ j mi, j < (origVals ++ [vOrig]).length → fullMap[j]? = some (.inr mi) →
          memVals[mi]? = (origVals ++ [vOrig])[j]? := by
        intro j mi hj hmj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < origVals.length
        · rw [List.getElem?_append_left hlt]; exact hMemAg j mi hlt hmj
        · have hjeq : j = origVals.length := by omega
          subst hjeq
          have hj1 : origVals.length < scan1.nodeMap.length := by
            simp [scan1, hoistScanStep, hBt, hInv.len_map]
          have hjFin : origVals.length < (ns.foldl (hoistScanStep inBts) scan1).nodeMap.length := by
            have := hRest.1.len_map
            have := evalNodes_len env (s_priv ++ y_dyn) ns (origVals ++ [vOrig]) stOrig'
            simp at this; omega
          have hFm := (hFullMap origVals.length hjFin).trans (hRest.2.1 origVals.length hj1)
          have hS1 : scan1.nodeMap[origVals.length]? = some (.inl scan.preNodes.length) := by
            simp [scan1, hoistScanStep, hBt, ← hInv.len_map]
          rw [hFm, hS1] at hmj; cases hmj
      have hRec := hoistMem_eval_sim env nPriv inBts hInBts s_priv u_cache y_dyn frontier fullMap fullPreVals
        hPrivLen hCacheLen hCache ns scan1 (origVals ++ [vOrig]) memVals stOrig'
        hOne.1 hFullLen hFullMap hPreAg hFront (by rw [hScan1Eq]; exact hMemLen) hMemAg1
      have hLhsEq :
          evalNodes env (s_priv ++ u_cache ++ y_dyn)
            (((ns.foldl (hoistScanStep inBts) scan1).memRaw.drop scan.memRaw.length).map
              (fun (k, n) => mapPortsNode (remapPortMem nPriv fullMap frontier k) n))
            memVals st =
          evalNodes env (s_priv ++ u_cache ++ y_dyn)
            (((ns.foldl (hoistScanStep inBts) scan1).memRaw.drop scan1.memRaw.length).map
              (fun (k, n) => mapPortsNode (remapPortMem nPriv fullMap frontier k) n))
            memVals stOrig' := by
        rw [hScan1Eq, hStEq]
      exact ⟨by rw [hLhsEq]; exact hRec.1, fun j mi hj hmj => by rw [hLhsEq]; exact hRec.2 j mi hj hmj⟩
    | false =>
      have hLenMap := hInv.len_map
      have hScan1Raw : scan1.memRaw = scan.memRaw ++ [(scan.nodeMap.length, n)] := by
        simp [scan1, hoistScanStep, hBt]
      obtain ⟨suf, hSuf⟩ := hRest.2.2.2
      have hDropCons : (ns.foldl (hoistScanStep inBts) scan1).memRaw.drop scan.memRaw.length =
          (scan.nodeMap.length, n) :: (ns.foldl (hoistScanStep inBts) scan1).memRaw.drop scan1.memRaw.length := by
        rw [hSuf, List.drop_left, hScan1Raw, List.append_assoc, List.drop_left, List.cons_append, List.nil_append]
      rw [hDropCons, List.map_cons, evalNodes]
      have hMemInFinal : (scan.nodeMap.length, n) ∈ (ns.foldl (hoistScanStep inBts) scan1).memRaw := by
        rw [hSuf, hScan1Raw]; simp
      have hPreAgLocal : ∀ j pi, j < scan.nodeMap.length → fullMap[j]? = some (.inl pi) →
          fullPreVals[pi]? = origVals[j]? := by
        intro j pi hj hmj
        have hjOrig : j < origVals.length := by omega
        have hjFin : j < (ns.foldl (hoistScanStep inBts) scan1).nodeMap.length := by
          have h1 := hRest.1.len_map
          have h2 := evalNodes_len env (s_priv ++ y_dyn) ns (origVals ++ [vOrig]) stOrig'
          simp at h2; omega
        have h1 := hPreAg j pi hjFin hmj
        have h2 := evalNodes_prefix_eq env (s_priv ++ y_dyn) ns (origVals ++ [vOrig]) stOrig'
          (by simp; omega : j < (origVals ++ [vOrig]).length)
        rw [h2, List.getElem?_append_left hjOrig] at h1
        exact h1
      have hPortEq : ∀ p ∈ nodePorts n,
          evalPortRef (s_priv ++ u_cache ++ y_dyn) memVals
            (remapPortMem nPriv fullMap frontier scan.nodeMap.length p) =
          evalPortRef (s_priv ++ y_dyn) origVals p := by
        intro p hp
        exact evalPortRef_remapPortMem nPriv s_priv u_cache y_dyn
          fullMap frontier scan.nodeMap.length hPrivLen hCacheLen origVals memVals fullPreVals hInv.len_map
          (by
            have h1 : (ns.foldl (hoistScanStep inBts) (hoistScanStep inBts scan n)).nodeMap.length =
                (evalNodes env (s_priv ++ y_dyn) ns (origVals ++ [vOrig]) stOrig').1.length := hRest.1.len_map
            have h2 := evalNodes_len env (s_priv ++ y_dyn) ns (origVals ++ [vOrig]) stOrig'
            have h3 : (origVals ++ [vOrig]).length = origVals.length + 1 := by simp
            omega)
          hCache hPreAgLocal (fun j mi hj => hMemAg j mi (by omega)) p
          (fun j pi hEq hj hm => hFront _ hMemInFinal j pi (hEq ▸ hp) hj hm)
      have hNodeEq :
          evalNode env (s_priv ++ u_cache ++ y_dyn) memVals st
            (mapPortsNode (remapPortMem nPriv fullMap frontier scan.nodeMap.length) n) =
          evalNode env (s_priv ++ y_dyn) origVals st n :=
        evalNode_port_congr env (s_priv ++ u_cache ++ y_dyn) memVals (s_priv ++ y_dyn) origVals st
          (remapPortMem nPriv fullMap frontier scan.nodeMap.length) n hPortEq
      rw [hNodeEq]
      have hMemAg1 : ∀ j mi, j < (origVals ++ [vOrig]).length → fullMap[j]? = some (.inr mi) →
          (memVals ++ [vOrig])[mi]? = (origVals ++ [vOrig])[j]? := by
        intro j mi hj hmj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < origVals.length
        · have hOld := hMemAg j mi hlt hmj
          have hmiLt : mi < memVals.length := by
            cases hG : memVals[mi]? with
            | none =>
              rw [hG] at hOld
              have hS : origVals[j]?.isSome := by simp [hlt]
              rw [← hOld] at hS; cases hS
            | some _ => exact (List.getElem?_eq_some_iff.mp hG).1
          rw [List.getElem?_append_left hmiLt, List.getElem?_append_left hlt]
          exact hOld
        · have hjeq : j = origVals.length := by omega
          subst hjeq
          have hj1 : origVals.length < scan1.nodeMap.length := by
            simp [scan1, hoistScanStep, hBt, hInv.len_map]
          have hjFin : origVals.length < (ns.foldl (hoistScanStep inBts) scan1).nodeMap.length := by
            have := hRest.1.len_map
            have := evalNodes_len env (s_priv ++ y_dyn) ns (origVals ++ [vOrig]) stOrig'
            simp at this; omega
          have hFm := (hFullMap origVals.length hjFin).trans (hRest.2.1 origVals.length hj1)
          have hS1 : scan1.nodeMap[origVals.length]? = some (.inr scan.memRaw.length) := by
            simp [scan1, hoistScanStep, hBt, ← hInv.len_map]
          rw [hFm, hS1] at hmj
          simp only [Option.some.injEq, Sum.inr.injEq] at hmj
          subst hmj
          rw [← hMemLen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      exact hoistMem_eval_sim env nPriv inBts hInBts s_priv u_cache y_dyn frontier fullMap fullPreVals
        hPrivLen hCacheLen hCache ns scan1 (origVals ++ [vOrig]) (memVals ++ [vOrig]) stOrig'
        hOne.1 hFullLen hFullMap hPreAg hFront (by simp [hScan1Raw, hMemLen]) hMemAg1

/-- **Semantic Equivalence of `hoistPrivFrozenWithBts` (`hoistPrivFrozenWithBts_eval_eq`)**:
    Evaluating `rPre` offline once on `s_priv` to obtain `u_cache`, then evaluating `rMem` on
    `(s_priv ++ u_cache ++ y_dyn)` with linear store `st`, produces the **exact same** output
    values and final linear store as evaluating `reg` directly on `(s_priv ++ y_dyn)`! -/
theorem hoistPrivFrozenWithBts_eval_eq {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (nPriv : Nat) (inBts : List BindingTime)
    (hInBts : ∀ idx, (inBts[idx]?.getD .dynHole).isPreComputable = true → idx < nPriv)
    (reg : RvsdgRegion R) (s_priv y_dyn : List R) (hPrivLen : s_priv.length = nPriv)
    (st : LinStore R) :
    let split := hoistPrivFrozenWithBts nPriv inBts reg
    evalRegion env split.rMem (s_priv ++ (evalRegion env split.rPre s_priv []).1 ++ y_dyn) st =
      evalRegion env reg (s_priv ++ y_dyn) st := by
  cases reg with
  | mk numIn stIn ns outs stOut =>
    dsimp only [hoistPrivFrozenWithBts]
    let scan := hoistScan inBts ns
    let frontier := collectFrontierMem scan.nodeMap scan.memRaw outs ns.length
    let preVals := (evalNodes env s_priv scan.preNodes [] []).1
    let u_cache := (frontier.map PortRef.node).map (evalPortRef s_priv preVals)
    have hInv0 : HoistScanInv env inBts s_priv y_dyn {} [] st :=
      ⟨rfl, rfl, (fun _ h => False.elim (Nat.not_lt_zero _ h)), (fun _ _ h => by simp at h),
       (fun _ h => by cases h), (fun _ h => False.elim (Nat.not_lt_zero _ h)), (by simp [isPureNodes])⟩
    have hScan := hoistScan_invariant env nPriv inBts hInBts s_priv y_dyn hPrivLen ns {} [] st hInv0
    have hOrigLen : (evalNodes env (s_priv ++ y_dyn) ns [] st).1.length = ns.length := by
      simpa using evalNodes_len env (s_priv ++ y_dyn) ns [] st
    have hCacheLen : u_cache.length = frontier.length := by simp [u_cache]
    have hCacheAt : ∀ (slot pi : Nat), frontier[slot]? = some pi →
        u_cache[slot]? = some (preVals[pi]?.getD (zero : R)) := by
      intro slot pi hGet
      simp [u_cache, List.getElem?_map, hGet, evalPortRef]
    have hSim := hoistMem_eval_sim env nPriv inBts hInBts s_priv u_cache y_dyn frontier
      scan.nodeMap preVals hPrivLen hCacheLen hCacheAt ns {} [] [] st hInv0
      (Nat.le_refl _) (fun _ _ => rfl)
      (fun j pi _ hm => hScan.1.pre_agree j pi hm)
      (fun kn hkn j pi hp hj hm => mem_collectFrontierMem_of_node scan.nodeMap scan.memRaw outs ns.length hkn hp hj hm)
      rfl (fun _ _ h => False.elim (Nat.not_lt_zero _ h))
    simp only [List.length_nil, List.drop_zero] at hSim
    simp only [evalRegion]
    have hOutEq :
        (outs.map (remapPortMem nPriv scan.nodeMap frontier ns.length)).map
          (evalPortRef (s_priv ++ u_cache ++ y_dyn)
            (evalNodes env (s_priv ++ u_cache ++ y_dyn)
              (scan.memRaw.map (fun (k, n) => mapPortsNode (remapPortMem nPriv scan.nodeMap frontier k) n))
              [] st).1) =
        outs.map (evalPortRef (s_priv ++ y_dyn) (evalNodes env (s_priv ++ y_dyn) ns [] st).1) := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp => ?_
      exact evalPortRef_remapPortMem nPriv s_priv u_cache y_dyn
        scan.nodeMap frontier ns.length hPrivLen hCacheLen
        (evalNodes env (s_priv ++ y_dyn) ns [] st).1
        (evalNodes env (s_priv ++ u_cache ++ y_dyn)
          (scan.memRaw.map (fun (k, n) => mapPortsNode (remapPortMem nPriv scan.nodeMap frontier k) n)) [] st).1
        preVals hOrigLen.symm
        (by show ns.length ≤ (ns.foldl (hoistScanStep inBts) {}).nodeMap.length; rw [hScan.1.len_map, hOrigLen]; exact Nat.le_refl _) hCacheAt
        (fun j pi _ hm => hScan.1.pre_agree j pi hm)
        (fun j mi hj hm => hSim.2 j mi (by omega) hm)
        p (fun j pi hEq hj hm => mem_collectFrontierMem_of_out scan.nodeMap scan.memRaw outs ns.length (hEq ▸ hp) hj hm)
    exact Prod.ext hOutEq hSim.1

/-- **Main Frozen-Closure Hoisting Theorem (`hoistPrivFrozen_eval_eq`)**:
    `eval R_mem (s_priv ++ (eval R_pre s_priv []).1 ++ y_dyn) st = eval R (s_priv ++ y_dyn) st`. -/
theorem hoistPrivFrozen_eval_eq {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (nPriv : Nat) (reg : RvsdgRegion R)
    (s_priv y_dyn : List R) (hPrivLen : s_priv.length = nPriv) (st : LinStore R) :
    let split := hoistPrivFrozen nPriv reg
    evalRegion env split.rMem (s_priv ++ (evalRegion env split.rPre s_priv []).1 ++ y_dyn) st =
      evalRegion env reg (s_priv ++ y_dyn) st := by
  apply hoistPrivFrozenWithBts_eval_eq env nPriv (List.replicate nPriv .privFrozen)
  · intro idx hBt
    by_cases h : idx < nPriv
    · exact h
    · rw [List.getElem?_eq_none (by simp; omega)] at hBt
      simp [BindingTime.isPreComputable] at hBt
  · exact hPrivLen

/-- **End-to-End Two-Stage Membrane Soundness (`compilePolicyMembrane_eval_eq`)**:
    Composes Stage 1 (`specializePubPolicyOnly`) + Stage 2 (`hoistPrivFrozen`):
    `eval R_mem (s_priv ++ (eval R_pre s_priv []).1 ++ y_dyn) st = eval reg (p_pub ++ s_priv ++ y_dyn) st`. -/
theorem compilePolicyMembrane_eval_eq {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (nPriv : Nat)
    (p_pub s_priv y_dyn : List R) (hPrivLen : s_priv.length = nPriv)
    (opt : RvsdgRegion R → RvsdgRegion R × EqSatCert R) (st : LinStore R) :
    let split := compilePolicyMembrane env reg nPriv p_pub opt
    evalRegion env split.rMem (s_priv ++ (evalRegion env split.rPre s_priv []).1 ++ y_dyn) st =
      evalRegion env reg (p_pub ++ s_priv ++ y_dyn) st := by
  dsimp only [compilePolicyMembrane]
  exact (hoistPrivFrozen_eval_eq env nPriv _ s_priv y_dyn hPrivLen st).trans
    (specializePubPolicyOnly_eval_eq env reg p_pub s_priv y_dyn opt st)

private theorem evalRegion_output_length {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (inputs : List R) (st : LinStore R) :
    (evalRegion env reg inputs st).1.length = reg.outputs.length := by
  cases reg
  simp [evalRegion, RvsdgRegion.outputs]

/-- The cache that `rPre` computes from any private input has `cacheWidth` words. -/
theorem compilePolicyMembrane_cache_length {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (nPriv : Nat) (p_pub s_priv : List R)
    (opt : RvsdgRegion R → RvsdgRegion R × EqSatCert R) :
    let split := compilePolicyMembrane env reg nPriv p_pub opt
    (evalRegion env split.rPre s_priv []).1.length = split.cacheWidth := by
  dsimp only
  rw [evalRegion_output_length]
  unfold compilePolicyMembrane hoistPrivFrozen hoistPrivFrozenWithBts
  split
  simp [RvsdgRegion.outputs]

/-- **One compiled membrane runs the policy for every private input.** `compilePolicyMembrane` has
no private input among its arguments, so `split` (and any verifying key computed from `split.rMem`)
is fixed before one is chosen. For any two private inputs of the declared length, on the same
dynamic inputs and store:

* `split.rMem` takes the same number of input words, `nPriv + cacheWidth + y_dyn.length`;
* with the cache `split.rPre` computes from that private input, it returns what the source region
  returns on it;
* so its two results are equal exactly when the source region's are: the membrane separates two
  private inputs only where the policy itself does.

This is about the compiled region and its results. That a proof of a run hides the private words is
the proof system's theorem, not this one. -/
theorem compilePolicyMembrane_two_priv {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (nPriv : Nat)
    (p_pub s_priv₁ s_priv₂ y_dyn : List R)
    (h₁ : s_priv₁.length = nPriv) (h₂ : s_priv₂.length = nPriv)
    (opt : RvsdgRegion R → RvsdgRegion R × EqSatCert R) (st : LinStore R) :
    let split := compilePolicyMembrane env reg nPriv p_pub opt
    let memIn := fun s_priv => s_priv ++ (evalRegion env split.rPre s_priv []).1 ++ y_dyn
    ((memIn s_priv₁).length = nPriv + split.cacheWidth + y_dyn.length ∧
      (memIn s_priv₂).length = nPriv + split.cacheWidth + y_dyn.length) ∧
    (evalRegion env split.rMem (memIn s_priv₁) st =
        evalRegion env reg (p_pub ++ s_priv₁ ++ y_dyn) st ∧
      evalRegion env split.rMem (memIn s_priv₂) st =
        evalRegion env reg (p_pub ++ s_priv₂ ++ y_dyn) st) ∧
    (evalRegion env split.rMem (memIn s_priv₁) st = evalRegion env split.rMem (memIn s_priv₂) st ↔
      evalRegion env reg (p_pub ++ s_priv₁ ++ y_dyn) st =
        evalRegion env reg (p_pub ++ s_priv₂ ++ y_dyn) st) := by
  intro split memIn
  have hLen : ∀ s : List R, s.length = nPriv →
      (memIn s).length = nPriv + split.cacheWidth + y_dyn.length := by
    intro s hs
    have hc : (evalRegion env split.rPre s []).1.length = split.cacheWidth :=
      compilePolicyMembrane_cache_length env reg nPriv p_pub s opt
    simp only [memIn, List.length_append, hs, hc]
  have e₁ : evalRegion env split.rMem (memIn s_priv₁) st =
      evalRegion env reg (p_pub ++ s_priv₁ ++ y_dyn) st :=
    compilePolicyMembrane_eval_eq env reg nPriv p_pub s_priv₁ y_dyn h₁ opt st
  have e₂ : evalRegion env split.rMem (memIn s_priv₂) st =
      evalRegion env reg (p_pub ++ s_priv₂ ++ y_dyn) st :=
    compilePolicyMembrane_eval_eq env reg nPriv p_pub s_priv₂ y_dyn h₂ opt st
  exact ⟨⟨hLen _ h₁, hLen _ h₂⟩, ⟨e₁, e₂⟩, by rw [e₁, e₂]⟩

/-- **Linear `StatePort` Preservation (`hoistPrivFrozen_preserves_linearity`)**:
    Because every hoisted node is strictly pure (`stateOut = none` and stateless subregions),
    removing hoisted nodes from `rMem` preserves `checkRegionLinearity` identically! -/
private theorem checkNodeLinearity_mapPorts {R : Type} (f : PortRef R → PortRef R)
    (tok : Option StatePort) (n : RvsdgNode R) :
    checkNodeLinearity tok (mapPortsNode f n) = checkNodeLinearity tok n := by
  cases n with
  | simple op stOut => cases op <;> simp [mapPortsNode, mapPortsOp, checkNodeLinearity, checkSimpleOpLinearity]
  | gamma _ _ stIn _ _ stOut => cases stIn <;> cases stOut <;> simp [mapPortsNode, checkNodeLinearity]
  | theta _ stIn _ _ _ stOut => cases stIn <;> cases stOut <;> simp [mapPortsNode, checkNodeLinearity]

private theorem checkNodeLinearity_pure_noop {R : Type} (tok : Option StatePort) (n : RvsdgNode R)
    (hPure : isPureNode n = true) (hSome : (checkNodeLinearity tok n).isSome = true) :
    checkNodeLinearity tok n = some tok := by
  cases n with
  | simple op stOut =>
    simp only [isPureNode, Bool.and_eq_true] at hPure
    cases stOut with
    | some _ => cases hPure.2
    | none =>
      cases op <;> simp [isPureOp, checkNodeLinearity, checkSimpleOpLinearity] at hPure ⊢
  | gamma _ _ stIn arms _ stOut =>
    simp only [isPureNode, Bool.and_eq_true] at hPure
    cases stIn <;> cases stOut <;> try (simp at hPure)
    simp only [checkNodeLinearity] at hSome ⊢
    split at hSome
    · rename_i hArms; simp [hArms]
    · cases hSome
  | theta _ stIn _ body _ stOut =>
    simp only [isPureNode, Bool.and_eq_true] at hPure
    cases stIn <;> cases stOut <;> try (simp at hPure)
    simp only [checkNodeLinearity] at hSome ⊢
    split at hSome
    · rename_i hB; simp [hB]
    · cases hSome

theorem hoistPrivFrozen_preserves_linearity {R : Type} (nPriv : Nat) (reg : RvsdgRegion R)
    (hLin : checkRegionLinearity reg = true) :
    checkRegionLinearity (hoistPrivFrozen nPriv reg).rMem = true := by
  cases reg with
  | mk numIn stIn ns outs stOut =>
    simp only [checkRegionLinearity] at hLin
    cases hNs : checkNodesLinearity stIn ns with
    | none => rw [hNs] at hLin; cases hLin
    | some finTok =>
      rw [hNs] at hLin
      simp only [hoistPrivFrozen, hoistPrivFrozenWithBts, checkRegionLinearity]
      let inBts := List.replicate nPriv BindingTime.privFrozen
      let scan := hoistScan inBts ns
      let frontier := collectFrontierMem scan.nodeMap scan.memRaw outs ns.length
      suffices ∀ (rem : List (RvsdgNode R)) (sc : HoistScanState R) (tok : Option StatePort),
          checkNodesLinearity tok rem = some finTok →
          checkNodesLinearity tok
            (((rem.foldl (hoistScanStep inBts) sc).memRaw.drop sc.memRaw.length).map
              (fun (k, n) => mapPortsNode (remapPortMem nPriv scan.nodeMap frontier k) n)) =
            some finTok by
        have hEq := this ns {} stIn hNs
        simp only [List.length_nil, List.drop_zero] at hEq
        change (match checkNodesLinearity stIn
          (scan.memRaw.map (fun (k, n) => mapPortsNode (remapPortMem nPriv scan.nodeMap frontier k) n)) with
          | some finalTok => finalTok == stOut
          | none => false) = true
        rw [show scan.memRaw = (ns.foldl (hoistScanStep inBts) {}).memRaw from rfl, hEq]
        exact hLin
      intro rem
      induction rem with
      | nil =>
        intro sc tok hCk
        simp only [List.foldl_nil, List.drop_length, List.map_nil, checkNodesLinearity] at hCk ⊢
        exact hCk
      | cons n rest ih =>
        intro sc tok hCk
        simp only [checkNodesLinearity] at hCk
        cases hN : checkNodeLinearity tok n with
        | none => rw [hN] at hCk; cases hCk
        | some nxtTok =>
          rw [hN] at hCk
          simp only [List.foldl_cons]
          let sc1 := hoistScanStep inBts sc n
          have hSuf : ∀ (l : List (RvsdgNode R)) (s : HoistScanState R),
              ∃ suf, (l.foldl (hoistScanStep inBts) s).memRaw = s.memRaw ++ suf := by
            intro l
            induction l with
            | nil => intro s; exact ⟨[], by simp⟩
            | cons x xs ihx =>
              intro s
              simp only [List.foldl_cons]
              obtain ⟨suf2, hs2⟩ := ihx (hoistScanStep inBts s x)
              cases hBx : (btOfNode inBts s.nodeBts x).isPreComputable with
              | true =>
                have hRawX : (hoistScanStep inBts s x).memRaw = s.memRaw := by
                  simp [hoistScanStep, hBx]
                rw [hRawX] at hs2
                exact ⟨suf2, hs2⟩
              | false =>
                have hRawX : (hoistScanStep inBts s x).memRaw = s.memRaw ++ [(s.nodeMap.length, x)] := by
                  simp [hoistScanStep, hBx]
                rw [hRawX, List.append_assoc] at hs2
                exact ⟨(s.nodeMap.length, x) :: suf2, hs2⟩
          cases hBt : (btOfNode inBts sc.nodeBts n).isPreComputable with
          | true =>
            have hPureN : isPureNode n = true := (btOfNode_preComputable_spec inBts sc.nodeBts n hBt).1
            have hEqTok : nxtTok = tok := by
              have hP := checkNodeLinearity_pure_noop tok n hPureN (by simp [hN])
              rw [hP] at hN; exact (Option.some.inj hN).symm
            rw [hEqTok] at hCk
            have hRawEq : sc1.memRaw = sc.memRaw := by simp [sc1, hoistScanStep, hBt]
            rw [← hRawEq]
            exact ih sc1 tok hCk
          | false =>
            have hRaw1 : sc1.memRaw = sc.memRaw ++ [(sc.nodeMap.length, n)] := by
              simp [sc1, hoistScanStep, hBt]
            obtain ⟨suf, hSufEq⟩ := hSuf rest sc1
            have hDrop : (rest.foldl (hoistScanStep inBts) sc1).memRaw.drop sc.memRaw.length =
                (sc.nodeMap.length, n) :: (rest.foldl (hoistScanStep inBts) sc1).memRaw.drop sc1.memRaw.length := by
              rw [hSufEq, List.drop_left, hRaw1, List.append_assoc, List.drop_left, List.cons_append, List.nil_append]
            rw [hDrop, List.map_cons, checkNodesLinearity, checkNodeLinearity_mapPorts, hN]
            exact ih sc1 nxtTok hCk

/-- **Falsifier (`falsifier_naive_specialize_leaks_priv`)**:
    On a capability membrane `reg(p_pub, s_priv, y_dyn)` computing
    `cache = (p_pub + s_priv) * (s_priv + 7)` (pure `PubPolicy ⊔ PrivFrozen` sub-DAG!) and
    `out = s_priv * y_dyn + cache`:
    1. Naively feeding `s_priv` into `specializeRegion` leaks `s_priv = 0` vs `s_priv = 1`
       through residual circuit geometry (Channel 4.1: `mul (.const 0) b ↦ .const 0` vs `.scale 1 b`);
    2. `compilePolicyMembrane` produces bit-for-bit IDENTICAL `rMem` across `s_priv = 0` and
       `s_priv = 1`, hoists ALL 3 secret-only arithmetic nodes out of `rMem` into `rPre`
       (`rPre.nodes.length = 3`, `cacheWidth = 1`, `rMem.nodes.length = 2 < 5`), and matches full
       evaluation identically! -/
theorem falsifier_naive_specialize_leaks_priv :
    let env : RvsdgEnv Fp61 := { valToIndex := Fp61.val }
    let idOpt : RvsdgRegion Fp61 → RvsdgRegion Fp61 × EqSatCert Fp61 := fun r => (r, ⟨[]⟩)
    -- Inputs: 0 = p_pub, 1 = s_priv, 2 = y_dyn
    -- Node 0: p_pub + s_priv (hoistable)
    -- Node 1: s_priv + 7 (hoistable)
    -- Node 2: node0 * node1 (hoistable frontier -> u_cache[0])
    -- Node 3: s_priv * y_dyn (dynamic)
    -- Node 4: node3 + node2 (dynamic)
    let reg : RvsdgRegion Fp61 :=
      .mk 3 none
        [ .simple (.add (.input 0) (.input 1)) none
        , .simple (.add (.input 1) (.const (Fp61.ofNat 7))) none
        , .simple (.mul (.node 0) (.node 1)) none
        , .simple (.mul (.input 1) (.input 2)) none
        , .simple (.add (.node 3) (.node 2)) none
        ]
        [.node 4]
        none
    let p_pub : List Fp61 := [Fp61.ofNat 3]
    let naive0 := specializeRegion env reg (p_pub ++ [Fp61.zero])
    let naive1 := specializeRegion env reg (p_pub ++ [Fp61.one])
    let split := compilePolicyMembrane env reg 1 p_pub idOpt
    naive0.nodes ≠ naive1.nodes ∧
    split.rPre.nodes.length = 3 ∧
    split.cacheWidth = 1 ∧
    split.rMem.nodes.length = 2 ∧
    evalRegion env split.rMem ([Fp61.ofNat 5] ++ (evalRegion env split.rPre [Fp61.ofNat 5] []).1 ++ [Fp61.ofNat 2]) [] =
      evalRegion env reg (p_pub ++ [Fp61.ofNat 5] ++ [Fp61.ofNat 2]) [] := by
  dsimp only
  have hNe30 : Fp61.ofNat 3 ≠ (zero : Fp61) := by decide
  have hNe70 : Fp61.ofNat 7 ≠ (zero : Fp61) := by decide
  have hSpecEq :
      specializePubPolicyOnly { valToIndex := Fp61.val }
        (RvsdgRegion.mk 3 none
          [ .simple (.add (.input 0) (.input 1)) none
          , .simple (.add (.input 1) (.const (Fp61.ofNat 7))) none
          , .simple (.mul (.node 0) (.node 1)) none
          , .simple (.mul (.input 1) (.input 2)) none
          , .simple (.add (.node 3) (.node 2)) none
          ] [.node 4] none)
        [Fp61.ofNat 3] (fun r => (r, ⟨[]⟩)) =
      specializeRegion { valToIndex := Fp61.val }
        (RvsdgRegion.mk 3 none
          [ .simple (.add (.input 0) (.input 1)) none
          , .simple (.add (.input 1) (.const (Fp61.ofNat 7))) none
          , .simple (.mul (.node 0) (.node 1)) none
          , .simple (.mul (.input 1) (.input 2)) none
          , .simple (.add (.node 3) (.node 2)) none
          ] [.node 4] none)
        [Fp61.ofNat 3] := by
    simp [specializePubPolicyOnly, checkEqSatCert, checkRegionLinearity, checkNodesLinearity,
      checkNodeLinearity, checkSimpleOpLinearity, specializeRegion, specializeNode,
      foldSpecializedOp, mapPortsOp, specializePort, regionToSlotted, nodesToSlotted,
      nodeToSlotted, hNe30, hNe70]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h3 := congrArg (fun ns => ns[3]?) h
    simp [specializeRegion, specializeNode, foldSpecializedOp, mapPortsOp, specializePort,
      RvsdgRegion.nodes, zero, one, Fp61.zero, Fp61.one] at h3
  · rw [compilePolicyMembrane, hSpecEq]
    simp [hoistPrivFrozen, hoistPrivFrozenWithBts, hoistScan, hoistScanStep, btOfNode, btOfOp,
      btOfPort, isPureNode, isPureOp, BindingTime.isPreComputable, BindingTime.join,
      specializeRegion, specializeNode, foldSpecializedOp, mapPortsOp, specializePort,
      RvsdgRegion.nodes, hNe30, hNe70]
  · rw [compilePolicyMembrane, hSpecEq]
    simp [hoistPrivFrozen, hoistPrivFrozenWithBts, hoistScan, hoistScanStep, btOfNode, btOfOp,
      btOfPort, isPureNode, isPureOp, BindingTime.isPreComputable, BindingTime.join,
      collectFrontierMem, collectFrontierPorts, collectFrontierPort, nodePorts, opPorts, pushUnique,
      specializeRegion, specializeNode, foldSpecializedOp, mapPortsOp, specializePort, hNe30, hNe70]
  · rw [compilePolicyMembrane, hSpecEq]
    simp [hoistPrivFrozen, hoistPrivFrozenWithBts, hoistScan, hoistScanStep, btOfNode, btOfOp,
      btOfPort, isPureNode, isPureOp, BindingTime.isPreComputable, BindingTime.join,
      specializeRegion, specializeNode, foldSpecializedOp, mapPortsOp, specializePort,
      RvsdgRegion.nodes, hNe30, hNe70]
  · exact compilePolicyMembrane_eval_eq { valToIndex := Fp61.val } _ 1
      [Fp61.ofNat 3] [Fp61.ofNat 5] [Fp61.ofNat 2] rfl (fun r => (r, ⟨[]⟩)) []

#assert_std_axioms compilePolicyMembrane_cache_length compilePolicyMembrane_two_priv

end Dsig.Compiler
