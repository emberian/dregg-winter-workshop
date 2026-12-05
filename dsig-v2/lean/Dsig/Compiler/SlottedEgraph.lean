import Dsig.Compiler.Rvsdg
import Dsig.Emit.Pass
import Dsig.Emit.Dcbor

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

end Dsig.Compiler
