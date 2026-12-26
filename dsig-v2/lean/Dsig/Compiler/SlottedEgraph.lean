import Dsig.Compiler.Rvsdg
import Dsig.Emit.Pass
import Dsig.Emit.Dcbor
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-! # Checked rewrites, specialization and hoisting of regions

* An optimizer outside Lean proposes a region and a certificate, a chain of rewrite steps for each
  output. `checkEqSatCert` checks it; `checkEqSatCert_sound` says an accepted region returns the same
  values and store and, per output, has the same lookups in range. `slottedEgraphValidatedPass` wraps
  this as a `Pass`. The checker covers stateless regions of ring operations, table lookups and
  two-armed conditionals.
* `specializeRegion` substitutes the first inputs and folds constants, lookups and decided
  conditionals; `specializeRegion_eval_eq` is its correctness, for every region.
* `conjugateThetaNode` permutes the variables of a loop.
* `hoistPrivFrozen` moves the state-free nodes that depend only on private inputs into a region run
  once, whose results the remaining region reads as inputs. `compilePolicyMembrane` specializes to
  the public inputs and then hoists.
-/
namespace Dsig.Compiler

open Dsig.Piop
open Dsig.Emit
open CommRingOps LawfulCommRing

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Templates -/

/-- `smap[j]` is the slot that slot `j` of a template is renamed to. -/
abbrev SlotMap := List Nat

/-- An expression over numbered slots. `prim1` and `prim2` are the environment's operations on one and two
operands (`RvsdgEnv.coprocEval`), about which the rules know nothing but congruence. -/
inductive SlottedTemplate (R : Type) where
  | slot (idx : Nat)
  | const (val : R)
  | add (lhs rhs : SlottedTemplate R)
  | sub (lhs rhs : SlottedTemplate R)
  | mul (lhs rhs : SlottedTemplate R)
  | scale (coeff : R) (src : SlottedTemplate R)
  | gammaMux (sel whenFalse whenTrue : SlottedTemplate R)
  | lutQuery (tableId : Nat) (idx : SlottedTemplate R)
  | prim1 (id : Nat) (arg : SlottedTemplate R)
  | prim2 (id : Nat) (lhs rhs : SlottedTemplate R)
  deriving DecidableEq, Repr

/-- The value of a template when slot `i` holds `slots[i]`, `zero` past the end. -/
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
  | .prim1 id a => env.coprocEval id [evalSlottedTemplate env slots a]
  | .prim2 id a b => env.coprocEval id [evalSlottedTemplate env slots a, evalSlottedTemplate env slots b]

/-- Every lookup on the arms taken has an index `lutOk` accepts. A lookup in the arm not taken does not
count, so moving it out of a conditional can break this. -/
def slottedLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (slots : List R) : SlottedTemplate R → Bool
  | .slot _ | .const _ => true
  | .scale _ a | .prim1 _ a => slottedLutSafe env lutOk slots a
  | .add a b | .sub a b | .mul a b | .prim2 _ a b =>
    slottedLutSafe env lutOk slots a && slottedLutSafe env lutOk slots b
  | .gammaMux sel wf wt =>
    slottedLutSafe env lutOk slots sel &&
    (if env.valToIndex (evalSlottedTemplate env slots sel) == 0 then
      slottedLutSafe env lutOk slots wf
     else
      slottedLutSafe env lutOk slots wt)
  | .lutQuery tid idx =>
    slottedLutSafe env lutOk slots idx && lutOk tid (evalSlottedTemplate env slots idx)

/-- The template has no lookup. -/
def isPureNoLut {R : Type} : SlottedTemplate R → Bool
  | .slot _ | .const _ => true
  | .scale _ a | .prim1 _ a => isPureNoLut a
  | .add a b | .sub a b | .mul a b | .prim2 _ a b => isPureNoLut a && isPureNoLut b
  | .gammaMux s f t => isPureNoLut s && isPureNoLut f && isPureNoLut t
  | .lutQuery _ _ => false

/-- A template without lookups is safe on every input. -/
theorem pureNoLut_implies_lutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (slots : List R) :
    ∀ t : SlottedTemplate R, isPureNoLut t = true → slottedLutSafe env lutOk slots t = true
  | .slot _, _ | .const _, _ => rfl
  | .scale _ a, h | .prim1 _ a, h => pureNoLut_implies_lutSafe env lutOk slots a h
  | .add a b, h | .sub a b, h | .mul a b, h | .prim2 _ a b, h => by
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

/-- Rename slots by `smap`; a slot outside `smap` becomes `zero`. -/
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
  | .prim1 id a => .prim1 id (renameSlots smap a)
  | .prim2 id a b => .prim2 id (renameSlots smap a) (renameSlots smap b)

/-- Evaluating a renamed template is evaluating the template on the renamed slots. -/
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
  | .prim1 _ a => by
    simp [renameSlots, evalSlottedTemplate,
      evalSlottedTemplate_renameSlots env callerSlots smap a]
  | .prim2 _ a b => by
    simp [renameSlots, evalSlottedTemplate,
      evalSlottedTemplate_renameSlots env callerSlots smap a,
      evalSlottedTemplate_renameSlots env callerSlots smap b]

/-! ## 2. Rewrite steps -/

/-- Every slot of the template is below `arity`. -/
def checkSlotsInBounds {R : Type} (arity : Nat) : SlottedTemplate R → Bool
  | .slot idx => decide (idx < arity)
  | .const _ => true
  | .scale _ a | .prim1 _ a => checkSlotsInBounds arity a
  | .add a b | .sub a b | .mul a b | .prim2 _ a b => checkSlotsInBounds arity a && checkSlotsInBounds arity b
  | .gammaMux s f t =>
    checkSlotsInBounds arity s && checkSlotsInBounds arity f && checkSlotsInBounds arity t
  | .lutQuery _ i => checkSlotsInBounds arity i

/-- A rewrite step. The rules ending in `Pure` drop a subterm that would have been evaluated, and require
it to have no lookup. `slotAlphaEq` relates two instances of one template under equal slot maps, so
it relates only equal terms; it records which e-class the terms came from. -/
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
  | factorAddMul
  | factorSubMul
  | factorAddCoeff
  | factorSubCoeff
  | gammaConstFalse
  | gammaConstTrue
  | gammaSameArms
  | slotAlphaEq (arity : Nat) (smapL smapR : SlotMap) (base : SlottedTemplate R)
  | congrAdd (rL rR : SlottedStepRule R)
  | congrSub (rL rR : SlottedStepRule R)
  | congrMul (rL rR : SlottedStepRule R)
  | congrScale (rA : SlottedStepRule R)
  | congrGamma (rS rF rT : SlottedStepRule R)
  | congrLut (rIdx : SlottedStepRule R)
  | congrPrim1 (rA : SlottedStepRule R)
  | congrPrim2 (rL rR : SlottedStepRule R)
  deriving Repr

/-- Whether `rule` rewrites `lhs` to `rhs`. -/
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
  | .factorAddMul, .add (.mul a c) (.mul b c'), rhs => decide (c = c' ∧ .mul (.add a b) c = rhs)
  | .factorSubMul, .sub (.mul a c) (.mul b c'), rhs => decide (c = c' ∧ .mul (.sub a b) c = rhs)
  | .factorAddCoeff, .add (.scale c a) (.scale c' b), rhs => decide (c = c' ∧ .scale c (.add a b) = rhs)
  | .factorSubCoeff, .sub (.scale c a) (.scale c' b), rhs => decide (c = c' ∧ .scale c (.sub a b) = rhs)
  | .gammaConstFalse, .gammaMux (.const s) wf _, rhs =>
    decide (env.valToIndex s = 0 ∧ wf = rhs)
  | .gammaConstTrue, .gammaMux (.const s) _ wt, rhs =>
    decide (env.valToIndex s ≠ 0 ∧ wt = rhs)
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
  | .congrPrim1 rA, .prim1 id₁ a₁, .prim1 id₂ a₂ => decide (id₁ = id₂) && checkSlottedStep env rA a₁ a₂
  | .congrPrim2 rL rR, .prim2 id₁ a₁ b₁, .prim2 id₂ a₂ b₂ =>
    decide (id₁ = id₂) && checkSlottedStep env rL a₁ a₂ && checkSlottedStep env rR b₁ b₂
  | _, _, _ => false

private theorem safe_factor (a b c : Bool) : ((a && b) && c) = ((a && c) && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

set_option maxHeartbeats 800000 in
/-- An accepted step keeps the value and the safety of lookups, on every input and for every `lutOk`. -/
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
  | gammaConstFalse =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i s wf wt; cases s <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨hs0, rfl⟩
    simp [evalSlottedTemplate, slottedLutSafe, hs0]
  | gammaConstTrue =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i s wf wt; cases s <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨hsNe, rfl⟩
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
  | factorAddMul =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i x y
    cases x <;> try cases h
    cases y <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨by simp [evalSlottedTemplate, right_distrib], ?_⟩
    simp only [slottedLutSafe]
    exact safe_factor _ _ _
  | factorSubMul =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i x y
    cases x <;> try cases h
    cases y <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨by simp [evalSlottedTemplate, sub_eq_add_neg, right_distrib, neg_mul], ?_⟩
    simp only [slottedLutSafe]
    exact safe_factor _ _ _
  | factorAddCoeff =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i x y
    cases x <;> try cases h
    cases y <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp [evalSlottedTemplate, left_distrib], rfl⟩
  | factorSubCoeff =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    rename_i x y
    cases x <;> try cases h
    cases y <;> try cases h
    simp only [checkSlottedStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp [evalSlottedTemplate, sub_eq_add_neg, left_distrib, mul_neg], rfl⟩
  | congrPrim1 rA ihA =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hA⟩
    obtain ⟨heA, hsA⟩ := ihA _ _ hA slots
    simp [evalSlottedTemplate, slottedLutSafe, heA, hsA]
  | congrPrim2 rL rR ihL ihR =>
    intro lhs rhs h slots
    cases lhs <;> try cases h
    cases rhs <;> try cases h
    simp only [checkSlottedStep, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    obtain ⟨he1, hs1⟩ := ihL _ _ h1 slots
    obtain ⟨he2, hs2⟩ := ihR _ _ h2 slots
    simp [evalSlottedTemplate, slottedLutSafe, he1, he2, hs1, hs2]

/-! ## 3. Certificates between regions -/

/-- Replace slot `i` by `args[i]`, `zero` past the end. -/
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
  | .prim1 id a => .prim1 id (substSlottedTemplate args a)
  | .prim2 id a b => .prim2 id (substSlottedTemplate args a) (substSlottedTemplate args b)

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
  | .prim1 _ a => by
    simp [substSlottedTemplate, evalSlottedTemplate, eval_substSlottedTemplate env inVals args a]
  | .prim2 _ a b => by
    simp [substSlottedTemplate, evalSlottedTemplate,
      eval_substSlottedTemplate env inVals args a, eval_substSlottedTemplate env inVals args b]

/-- The template of a port, given those of the values computed so far. -/
def portToSlotted {R : Type} [CommRingOps R] (nodeTs : List (SlottedTemplate R)) :
    PortRef R → Option (SlottedTemplate R)
  | .input idx => some (.slot idx)
  | .node idx => nodeTs[idx]?
  | .const v => some (.const v)
  | .erased => some (.const zero)

/-- The template of a simple operation. State operations, zero tests, bit operations and coprocessor calls
on other than one or two operands have none. -/
def opToSlotted {R : Type} [CommRingOps R] (acc : List (SlottedTemplate R)) :
    RvsdgOp R → Option (SlottedTemplate R)
  | .const v => some (.const v)
  | .add a b => do return .add (← portToSlotted acc a) (← portToSlotted acc b)
  | .sub a b => do return .sub (← portToSlotted acc a) (← portToSlotted acc b)
  | .mul a b => do return .mul (← portToSlotted acc a) (← portToSlotted acc b)
  | .scale c a => do return .scale c (← portToSlotted acc a)
  | .lutQuery tid i => do return .lutQuery tid (← portToSlotted acc i)
  | .coprocCall id [a] => do return .prim1 id (← portToSlotted acc a)
  | .coprocCall id [a, b] => do return .prim2 id (← portToSlotted acc a) (← portToSlotted acc b)
  | _ => none

/-- Result `j` of a two-armed conditional with selector `sel` and arguments `args`. -/
def muxOutput {R : Type} [CommRingOps R] (sel : SlottedTemplate R) (args fOuts tOuts : List (SlottedTemplate R))
    (j : Nat) : Option (SlottedTemplate R) :=
  match fOuts[j]?, tOuts[j]? with
  | some f, some t => some (.gammaMux sel (substSlottedTemplate args f) (substSlottedTemplate args t))
  | _, _ => none

mutual
/-- The templates of a region's outputs over its inputs, for a stateless region without loops whose
conditionals have two arms. A node that no output depends on leaves no trace here. -/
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
    let ts ← nodeToSlotted acc n
    nodesToSlotted ns (acc ++ ts)
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

def nodeToSlotted {R : Type} [CommRingOps R] (acc : List (SlottedTemplate R)) :
    RvsdgNode R → Option (List (SlottedTemplate R))
  | .simple op none => do return [← opToSlotted acc op]
  | .gamma pred inputs none (armF :: armT :: []) outIdxs none => do
    let sp ← portToSlotted acc pred
    let inTs ← inputs.mapM (portToSlotted acc)
    let fOuts ← regionToSlotted armF
    let tOuts ← regionToSlotted armT
    outIdxs.mapM (muxOutput sp inTs fOuts tOuts)
  | _ => none
termination_by n => (sizeOf n, 0)
decreasing_by
  all_goals simp_wf; omega
end

/- The executable checker accumulates a region's templates in node order. An operand
can name any earlier result. Index those results directly, and index both arms and
their common arguments once for each conditional. -/
section SlottedArrays

variable {R : Type} [CommRingOps R]

private def substSlottedArray (args : Array (SlottedTemplate R)) :
    SlottedTemplate R → SlottedTemplate R
  | .slot idx => args[idx]?.getD (.const zero)
  | .const v => .const v
  | .add a b => .add (substSlottedArray args a) (substSlottedArray args b)
  | .sub a b => .sub (substSlottedArray args a) (substSlottedArray args b)
  | .mul a b => .mul (substSlottedArray args a) (substSlottedArray args b)
  | .scale c a => .scale c (substSlottedArray args a)
  | .gammaMux s f t => .gammaMux (substSlottedArray args s) (substSlottedArray args f)
      (substSlottedArray args t)
  | .lutQuery tid i => .lutQuery tid (substSlottedArray args i)
  | .prim1 id a => .prim1 id (substSlottedArray args a)
  | .prim2 id a b => .prim2 id (substSlottedArray args a) (substSlottedArray args b)

private theorem substSlottedArray_eq (args : Array (SlottedTemplate R)) (t : SlottedTemplate R) :
    substSlottedArray args t = substSlottedTemplate args.toList t := by
  induction t <;> simp [substSlottedArray, substSlottedTemplate, *]

private def portToSlottedArray (acc : Array (SlottedTemplate R)) :
    PortRef R → Option (SlottedTemplate R)
  | .input idx => some (.slot idx)
  | .node idx => acc[idx]?
  | .const v => some (.const v)
  | .erased => some (.const zero)

private theorem portToSlottedArray_eq (acc : Array (SlottedTemplate R)) :
    portToSlottedArray acc = portToSlotted acc.toList := by
  funext p
  cases p <;> simp [portToSlottedArray, portToSlotted]

private def opToSlottedArray (acc : Array (SlottedTemplate R)) :
    RvsdgOp R → Option (SlottedTemplate R)
  | .const v => some (.const v)
  | .add a b => do return .add (← portToSlottedArray acc a) (← portToSlottedArray acc b)
  | .sub a b => do return .sub (← portToSlottedArray acc a) (← portToSlottedArray acc b)
  | .mul a b => do return .mul (← portToSlottedArray acc a) (← portToSlottedArray acc b)
  | .scale c a => do return .scale c (← portToSlottedArray acc a)
  | .lutQuery tid i => do return .lutQuery tid (← portToSlottedArray acc i)
  | .coprocCall id [a] => do return .prim1 id (← portToSlottedArray acc a)
  | .coprocCall id [a, b] => do return .prim2 id (← portToSlottedArray acc a) (← portToSlottedArray acc b)
  | _ => none

private theorem opToSlottedArray_eq (acc : Array (SlottedTemplate R)) (op : RvsdgOp R) :
    opToSlottedArray acc op = opToSlotted acc.toList op := by
  cases op with
  | coprocCall _ args =>
    rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [opToSlottedArray, opToSlotted, portToSlottedArray_eq]
  | _ => simp only [opToSlottedArray, opToSlotted, portToSlottedArray_eq]

private def muxOutputArray (sel : SlottedTemplate R) (args fOuts tOuts : Array (SlottedTemplate R))
    (j : Nat) : Option (SlottedTemplate R) :=
  match fOuts[j]?, tOuts[j]? with
  | some f, some t => some (.gammaMux sel (substSlottedArray args f) (substSlottedArray args t))
  | _, _ => none

private theorem muxOutputArray_eq (sel : SlottedTemplate R) (args f t : List (SlottedTemplate R)) :
    muxOutputArray sel args.toArray f.toArray t.toArray = muxOutput sel args f t := by
  funext j
  simp [muxOutputArray, muxOutput, substSlottedArray_eq]

mutual
/-- The node table stays an array from the first definition through the final outputs. -/
def regionToSlottedArray : RvsdgRegion R → Option (List (SlottedTemplate R))
  | .mk _ (some _) _ _ _ => none
  | .mk _ _ _ _ (some _) => none
  | .mk _ none ns outs none => do
    let nodeTs ← nodesToSlottedArray ns #[]
    outs.mapM (portToSlottedArray nodeTs)
termination_by r => (sizeOf r, 0)
decreasing_by simp_wf; omega

private def nodesToSlottedArray :
    List (RvsdgNode R) → Array (SlottedTemplate R) → Option (Array (SlottedTemplate R))
  | [], acc => some acc
  | n :: ns, acc => do
    let ts ← nodeToSlottedArray acc n
    nodesToSlottedArray ns (acc ++ ts)
termination_by ns => (sizeOf ns, 0)
decreasing_by all_goals simp_wf; omega

private def nodeToSlottedArray (acc : Array (SlottedTemplate R)) :
    RvsdgNode R → Option (List (SlottedTemplate R))
  | .simple op none => do return [← opToSlottedArray acc op]
  | .gamma pred inputs none [armF, armT] outIdxs none => do
    let sp ← portToSlottedArray acc pred
    let inTs ← inputs.mapM (portToSlottedArray acc)
    let fOuts ← regionToSlottedArray armF
    let tOuts ← regionToSlottedArray armT
    outIdxs.mapM (muxOutputArray sp inTs.toArray fOuts.toArray tOuts.toArray)
  | _ => none
termination_by n => (sizeOf n, 0)
decreasing_by all_goals simp_wf; omega
end

mutual
private theorem regionToSlottedArray_eq :
    ∀ r : RvsdgRegion R, regionToSlottedArray r = regionToSlotted r
  | .mk _ (some _) _ _ _ => by simp [regionToSlottedArray, regionToSlotted]
  | .mk _ none _ _ (some _) => by simp [regionToSlottedArray, regionToSlotted]
  | .mk _ none ns outs none => by
    have hn := nodesToSlottedArray_eq ns #[]
    rw [Array.toList_empty] at hn
    rw [regionToSlottedArray, regionToSlotted, ← hn]
    cases nodesToSlottedArray ns #[] <;> simp [portToSlottedArray_eq]
termination_by r => (sizeOf r, 0)
decreasing_by simp_wf; omega

private theorem nodesToSlottedArray_eq :
    ∀ (ns : List (RvsdgNode R)) (acc : Array (SlottedTemplate R)),
      (nodesToSlottedArray ns acc).map Array.toList = nodesToSlotted ns acc.toList
  | [], acc => by simp [nodesToSlottedArray, nodesToSlotted]
  | n :: ns, acc => by
    rw [nodesToSlottedArray, nodesToSlotted, ← nodeToSlottedArray_eq acc n]
    cases nodeToSlottedArray acc n with
    | none => rfl
    | some ts => simpa using nodesToSlottedArray_eq ns (acc ++ ts)
termination_by ns => (sizeOf ns, 0)
decreasing_by all_goals simp_wf; omega

private theorem nodeToSlottedArray_eq (acc : Array (SlottedTemplate R)) (n : RvsdgNode R) :
    nodeToSlottedArray acc n = nodeToSlotted acc.toList n := by
  cases n with
  | simple op st =>
    cases st <;> simp only [nodeToSlottedArray, nodeToSlotted, opToSlottedArray_eq]
  | theta => simp only [nodeToSlottedArray, nodeToSlotted]
  | gamma pred inputs si arms outIdxs so =>
    rcases arms with _ | ⟨f, _ | ⟨t, _ | ⟨_, _⟩⟩⟩ <;> cases si <;> cases so <;>
      simp only [nodeToSlottedArray, nodeToSlotted]
    simp only [portToSlottedArray_eq, regionToSlottedArray_eq f, regionToSlottedArray_eq t,
      muxOutputArray_eq]
termination_by (sizeOf n, 0)
decreasing_by all_goals simp_wf; omega
end

end SlottedArrays

/-- Array extraction returns exactly the same templates or rejection, including on
malformed references, unsupported operations and conditionals with bad arms. -/
@[csimp] theorem regionToSlotted_eq_array : @regionToSlotted = @regionToSlottedArray := by
  funext R inst r
  exact (regionToSlottedArray_eq r).symm

/-- The first node is available to the second. An index naming the second
node itself or any later result must fail, even when the constant is zero. -/
#tooth regionToSlottedArray_reference_bound :
    ∀ {R : Type} [CommRingOps R] (v : R) (i : Nat),
      regionToSlottedArray (.mk 1 none [.simple (.const v), .simple (.add (.node i) (.input 0))]
        [.node 1] none) = if i = 0 then some [.add (.const v) (.slot 0)] else none := by
  intro R inst v i
  cases i <;> simp [← regionToSlotted_eq_array, regionToSlotted, nodesToSlotted,
    nodeToSlotted, opToSlotted, portToSlotted]

#assert_std_axioms regionToSlotted_eq_array regionToSlottedArray_reference_bound

/-- If `f` succeeds on every element, and each result measures as its source does, so do the lists. -/
private theorem mapM_some_map {α β γ : Type} {f : α → Option β} {g : β → γ} {h : α → γ}
    (hf : ∀ x t, f x = some t → g t = h x) :
    ∀ (xs : List α) (ts : List β), xs.mapM f = some ts → ts.map g = xs.map h
  | [], ts, e => by simp at e; subst e; rfl
  | x :: xs, ts, e => by
    simp only [List.mapM_cons, bind, Option.bind] at e
    cases hx : f x with
    | none => rw [hx] at e; cases e
    | some t =>
      rw [hx] at e; dsimp only at e
      cases hxs : xs.mapM f with
      | none => rw [hxs] at e; cases e
      | some ts' =>
        rw [hxs] at e
        simp only [pure, Option.some.injEq] at e
        subst e
        simp [hf x t hx, mapM_some_map hf xs ts' hxs]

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

private theorem opToSlotted_eval {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) (acc : List (SlottedTemplate R)) (st : LinStore R)
    (op : RvsdgOp R) (t : SlottedTemplate R) (h : opToSlotted acc op = some t) :
    evalSimpleOp env inVals (acc.map (evalSlottedTemplate env inVals)) st op =
      (evalSlottedTemplate env inVals t, st) := by
  cases op with
  | const v => cases h; rfl
  | add a b | sub a b | mul a b =>
    simp only [opToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; dsimp only at h
      cases hb : portToSlotted acc b with
      | none => rw [hb] at h; cases h
      | some tb =>
        rw [hb] at h; cases h
        simp [evalSimpleOp, evalSlottedTemplate, portToSlotted_eval env inVals acc a ta ha,
          portToSlotted_eval env inVals acc b tb hb]
  | scale _ a | lutQuery _ a =>
    simp only [opToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; cases h
      simp [evalSimpleOp, evalSlottedTemplate, portToSlotted_eval env inVals acc a ta ha]
  | eqZero _ | bitAnd _ _ | bitXor _ _ | stateRead _ _ | stateWrite _ _ _ => cases h
  | coprocCall id args =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · cases h
    · simp only [opToSlotted, bind, Option.bind] at h
      cases ha : portToSlotted acc a with
      | none => rw [ha] at h; cases h
      | some ta =>
        rw [ha] at h; cases h
        simp [evalSimpleOp, evalSlottedTemplate, portToSlotted_eval env inVals acc a ta ha]
    · simp only [opToSlotted, bind, Option.bind] at h
      cases ha : portToSlotted acc a with
      | none => rw [ha] at h; cases h
      | some ta =>
        rw [ha] at h; dsimp only at h
        cases hb : portToSlotted acc b with
        | none => rw [hb] at h; cases h
        | some tb =>
          rw [hb] at h; cases h
          simp [evalSimpleOp, evalSlottedTemplate, portToSlotted_eval env inVals acc a ta ha, portToSlotted_eval env inVals acc b tb hb]
    · cases h

private theorem evalGammaArm_two {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (sel : Nat) (vals : List R) (st : LinStore R) (armF armT : RvsdgRegion R) :
    evalGammaArm env sel vals st [armF, armT] =
      if sel == 0 then evalRegion env armF vals st else evalRegion env armT vals st := by
  match sel with
  | 0 | 1 | _ + 2 => simp [evalGammaArm]

/-- A conditional with a template: its parts all have one. -/
private theorem gammaToSlotted_some {R : Type} [CommRingOps R] {acc : List (SlottedTemplate R)}
    {pred : PortRef R} {inputs : List (PortRef R)} {armF armT : RvsdgRegion R} {outIdxs : List Nat}
    {ts : List (SlottedTemplate R)}
    (h : nodeToSlotted acc (.gamma pred inputs none [armF, armT] outIdxs none) = some ts) :
    ∃ sp inTs fOuts tOuts, portToSlotted acc pred = some sp ∧
      inputs.mapM (portToSlotted acc) = some inTs ∧ regionToSlotted armF = some fOuts ∧
      regionToSlotted armT = some tOuts ∧ outIdxs.mapM (muxOutput sp inTs fOuts tOuts) = some ts := by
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
          rw [ht] at h
          exact ⟨sp, inTs, fOuts, tOuts, rfl, rfl, rfl, rfl, h⟩

private theorem muxOutput_some {R : Type} [CommRingOps R] {sel : SlottedTemplate R}
    {args fOuts tOuts : List (SlottedTemplate R)} {j : Nat} {t : SlottedTemplate R}
    (h : muxOutput sel args fOuts tOuts j = some t) :
    ∃ f g, fOuts[j]? = some f ∧ tOuts[j]? = some g ∧
      t = .gammaMux sel (substSlottedTemplate args f) (substSlottedTemplate args g) := by
  unfold muxOutput at h
  split at h
  · rename_i f g hf hg
    exact ⟨f, g, hf, hg, (Option.some.inj h).symm⟩
  · cases h

/-- Only simple operations and two-armed stateless conditionals have templates. -/
private theorem nodeToSlotted_shape {R : Type} [CommRingOps R] {acc : List (SlottedTemplate R)}
    {n : RvsdgNode R} {ts : List (SlottedTemplate R)} (h : nodeToSlotted acc n = some ts) :
    (∃ op t, n = .simple op none ∧ opToSlotted acc op = some t ∧ ts = [t]) ∨
    ∃ pred inputs armF armT outIdxs, n = .gamma pred inputs none [armF, armT] outIdxs none := by
  unfold nodeToSlotted at h
  split at h
  · rename_i op
    simp only [bind, Option.bind] at h
    cases ho : opToSlotted acc op with
    | none => rw [ho] at h; cases h
    | some t => rw [ho] at h; cases h; exact .inl ⟨op, t, rfl, ho, rfl⟩
  · exact .inr ⟨_, _, _, _, _, rfl⟩
  · cases h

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
      exact Prod.ext (mapM_some_map (portToSlotted_eval env inVals nodeTs) outs ts h).symm rfl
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
      have h2 := nodesToSlotted_eval env ns (acc ++ tn) nodeTs h inVals st
      simp only [evalNodes, h1, List.map_append] at h2 ⊢
      exact h2
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

private theorem nodeToSlotted_eval {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (acc : List (SlottedTemplate R)) (n : RvsdgNode R)
    (tn : List (SlottedTemplate R)) (h : nodeToSlotted acc n = some tn)
    (inVals : List R) (st : LinStore R) :
    evalNode env inVals (acc.map (evalSlottedTemplate env inVals)) st n =
      (tn.map (evalSlottedTemplate env inVals), st) := by
  rcases nodeToSlotted_shape h with ⟨op, t, rfl, ho, rfl⟩ | ⟨pred, inputs, armF, armT, outIdxs, rfl⟩
  · simp [evalNode, opToSlotted_eval env inVals acc st op t ho]
  · obtain ⟨sp, inTs, fOuts, tOuts, hp, hin, hf, ht, ho⟩ := gammaToSlotted_some h
    have hPred := portToSlotted_eval env inVals acc pred sp hp
    have hArgs := mapM_some_map (portToSlotted_eval env inVals acc) inputs inTs hin
    have hEf := regionToSlotted_eval env armF fOuts hf (inTs.map (evalSlottedTemplate env inVals)) st
    have hEt := regionToSlotted_eval env armT tOuts ht (inTs.map (evalSlottedTemplate env inVals)) st
    simp only [evalNode, ← hPred, ← hArgs, evalGammaArm_two, hEf, hEt]
    by_cases hz : (env.valToIndex (evalSlottedTemplate env inVals sp) == 0) = true
    · simp only [hz, ↓reduceIte, selectVals]
      refine Prod.ext (mapM_some_map (fun j t hj => ?_) outIdxs tn ho).symm rfl
      obtain ⟨f, g, hf', _, rfl⟩ := muxOutput_some hj
      simp [evalSlottedTemplate, hz, eval_substSlottedTemplate, hf']
    · simp only [hz, ↓reduceIte, selectVals, Bool.false_eq_true]
      refine Prod.ext (mapM_some_map (fun j t hj => ?_) outIdxs tn ho).symm rfl
      obtain ⟨f, g, _, hg', rfl⟩ := muxOutput_some hj
      simp [evalSlottedTemplate, hz, eval_substSlottedTemplate, hg']
termination_by (sizeOf n, 0)
decreasing_by
  all_goals subst_vars; simp_wf; omega
end

/-- Top-level ports read by a simple operation. -/
def opPorts {R : Type} : RvsdgOp R → List (PortRef R)
  | .const _ => []
  | .add a b | .sub a b | .mul a b | .bitAnd a b | .bitXor a b | .stateWrite _ a b => [a, b]
  | .scale _ a | .eqZero a | .lutQuery _ a | .stateRead _ a => [a]
  | .coprocCall _ args => args

/-- Whether the lookups behind a port were in range, given that of the inputs and earlier values. An
input without an entry counts as safe. -/
def evalPortLutSafe {R : Type} (inSafes nodeSafes : List Bool) : PortRef R → Bool
  | .input idx => inSafes[idx]?.getD true
  | .node idx => nodeSafes[idx]?.getD true
  | .const _ | .erased => true

/-- A simple operation is safe if its operands are and its own lookup, if it is one, is in range.
State operations are reported unsafe: this analysis does not follow the store. -/
def opLutSafe {R : Type} [CommRingOps R] (lutOk : Nat → R → Bool)
    (inVals : List R) (inSafes : List Bool) (nodeVals : List R) (nodeSafes : List Bool) (op : RvsdgOp R) : Bool :=
  (opPorts op).all (evalPortLutSafe inSafes nodeSafes) &&
    match op with
    | .lutQuery tid i => lutOk tid (evalPortRef inVals nodeVals i)
    | .stateRead _ _ | .stateWrite _ _ _ => false
    | _ => true

mutual
/-- Each output with whether every lookup it depends on, along the arms taken, satisfies `lutOk`.
A lookup that no output depends on is not reported. Loops, conditionals without exactly two arms and
state operations are reported unsafe. -/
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
    let rs := evalNodeWithLutSafe env lutOk inVals inSafes nodeVals nodeSafes n
    evalNodesWithLutSafe env lutOk inVals inSafes ns
      (nodeVals ++ rs.map Prod.fst) (nodeSafes ++ rs.map Prod.snd)
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

def evalNodeWithLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool)
    (inVals : List R) (inSafes : List Bool) (nodeVals : List R) (nodeSafes : List Bool) :
    RvsdgNode R → List (R × Bool)
  | .simple op _ =>
    [((evalSimpleOp env inVals nodeVals [] op).1, opLutSafe lutOk inVals inSafes nodeVals nodeSafes op)]
  | .gamma pred inputs _ (armF :: armT :: []) outIdxs _ =>
    let vp := evalPortRef inVals nodeVals pred
    let sp := evalPortLutSafe inSafes nodeSafes pred
    let armVals := inputs.map (evalPortRef inVals nodeVals)
    let armSafes := inputs.map (evalPortLutSafe inSafes nodeSafes)
    let armRes :=
      if env.valToIndex vp == 0 then
        evalRegionWithLutSafe env lutOk armF armVals armSafes
      else
        evalRegionWithLutSafe env lutOk armT armVals armSafes
    outIdxs.map fun j =>
      let (vo, so) := armRes[j]?.getD (zero, true)
      (vo, sp && so)
  | n =>
    (evalNode env inVals nodeVals [] n).1.map fun v => (v, false)
termination_by n => (sizeOf n, 0)
decreasing_by
  all_goals simp_wf; omega
end

/-- For each output, whether every lookup it depends on was in range. -/
def evalRegionLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (reg : RvsdgRegion R) (inVals : List R) : List Bool :=
  (evalRegionWithLutSafe env lutOk reg inVals []).map Prod.snd

/-- `slottedLutSafe` when the slots carry their own safety. -/
def slottedLutSafeWith {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (slots : List R) (slotSafes : List Bool) :
    SlottedTemplate R → Bool
  | .slot idx => slotSafes[idx]?.getD true
  | .const _ => true
  | .scale _ a | .prim1 _ a => slottedLutSafeWith env lutOk slots slotSafes a
  | .add a b | .sub a b | .mul a b | .prim2 _ a b =>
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
  | .scale _ a | .prim1 _ a => slottedLutSafeWith_nil env lutOk slots a
  | .add a b | .sub a b | .mul a b | .prim2 _ a b => by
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
  | .scale _ a | .prim1 _ a => slottedLutSafeWith_subst env lutOk inVals inSafes args a
  | .add a b | .sub a b | .mul a b | .prim2 _ a b => by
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

private theorem opToSlotted_lutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (inVals : List R) (inSafes : List Bool)
    (acc : List (SlottedTemplate R)) (op : RvsdgOp R) (t : SlottedTemplate R)
    (h : opToSlotted acc op = some t) :
    opLutSafe lutOk inVals inSafes (acc.map (evalSlottedTemplate env inVals))
        (acc.map (slottedLutSafeWith env lutOk inVals inSafes)) op =
      slottedLutSafeWith env lutOk inVals inSafes t := by
  cases op with
  | const v => cases h; rfl
  | add a b | sub a b | mul a b =>
    simp only [opToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; dsimp only at h
      cases hb : portToSlotted acc b with
      | none => rw [hb] at h; cases h
      | some tb =>
        rw [hb] at h; cases h
        simp [opLutSafe, opPorts, slottedLutSafeWith,
          portToSlotted_lutSafe env lutOk inVals inSafes acc a ta ha,
          portToSlotted_lutSafe env lutOk inVals inSafes acc b tb hb]
  | scale _ a | lutQuery _ a =>
    simp only [opToSlotted, bind, Option.bind] at h
    cases ha : portToSlotted acc a with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h; cases h
      simp [opLutSafe, opPorts, slottedLutSafeWith, portToSlotted_eval env inVals acc a ta ha,
        portToSlotted_lutSafe env lutOk inVals inSafes acc a ta ha]
  | eqZero _ | bitAnd _ _ | bitXor _ _ | stateRead _ _ | stateWrite _ _ _ => cases h
  | coprocCall id args =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · cases h
    · simp only [opToSlotted, bind, Option.bind] at h
      cases ha : portToSlotted acc a with
      | none => rw [ha] at h; cases h
      | some ta =>
        rw [ha] at h; cases h
        simp [opLutSafe, opPorts, slottedLutSafeWith, portToSlotted_lutSafe env lutOk inVals inSafes acc a ta ha]
    · simp only [opToSlotted, bind, Option.bind] at h
      cases ha : portToSlotted acc a with
      | none => rw [ha] at h; cases h
      | some ta =>
        rw [ha] at h; dsimp only at h
        cases hb : portToSlotted acc b with
        | none => rw [hb] at h; cases h
        | some tb =>
          rw [hb] at h; cases h
          simp [opLutSafe, opPorts, slottedLutSafeWith, portToSlotted_lutSafe env lutOk inVals inSafes acc a ta ha, portToSlotted_lutSafe env lutOk inVals inSafes acc b tb hb]
    · cases h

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
      exact (mapM_some_map (fun p t hp => by
        rw [portToSlotted_eval env inVals nodeTs p t hp,
          portToSlotted_lutSafe env lutOk inVals inSafes nodeTs p t hp]) outs ts h).symm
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
      have h2 := nodesToSlotted_withLutSafe env lutOk ns (acc ++ tn) nodeTs h inVals inSafes
      simp only [evalNodesWithLutSafe, h1, List.map_append, List.map_map] at h2 ⊢
      exact h2
termination_by ns => (sizeOf ns, 0)
decreasing_by
  all_goals simp_wf; omega

private theorem nodeToSlotted_withLutSafe {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (lutOk : Nat → R → Bool) (acc : List (SlottedTemplate R)) (n : RvsdgNode R)
    (tn : List (SlottedTemplate R)) (h : nodeToSlotted acc n = some tn)
    (inVals : List R) (inSafes : List Bool) :
    evalNodeWithLutSafe env lutOk inVals inSafes
        (acc.map (evalSlottedTemplate env inVals))
        (acc.map (slottedLutSafeWith env lutOk inVals inSafes)) n =
      tn.map (fun t => (evalSlottedTemplate env inVals t, slottedLutSafeWith env lutOk inVals inSafes t)) := by
  rcases nodeToSlotted_shape h with ⟨op, t, rfl, ho, rfl⟩ | ⟨pred, inputs, armF, armT, outIdxs, rfl⟩
  · simp [evalNodeWithLutSafe, opToSlotted_eval env inVals acc [] op t ho,
      opToSlotted_lutSafe env lutOk inVals inSafes acc op t ho]
  · obtain ⟨sp, inTs, fOuts, tOuts, hp, hin, hf, ht, ho⟩ := gammaToSlotted_some h
    have hPredV := portToSlotted_eval env inVals acc pred sp hp
    have hPredS := portToSlotted_lutSafe env lutOk inVals inSafes acc pred sp hp
    have hArgsV := mapM_some_map (portToSlotted_eval env inVals acc) inputs inTs hin
    have hArgsS := mapM_some_map (portToSlotted_lutSafe env lutOk inVals inSafes acc) inputs inTs hin
    have hEf := regionToSlotted_withLutSafe env lutOk armF fOuts hf
      (inTs.map (evalSlottedTemplate env inVals)) (inTs.map (slottedLutSafeWith env lutOk inVals inSafes))
    have hEt := regionToSlotted_withLutSafe env lutOk armT tOuts ht
      (inTs.map (evalSlottedTemplate env inVals)) (inTs.map (slottedLutSafeWith env lutOk inVals inSafes))
    simp only [evalNodeWithLutSafe, ← hPredV, ← hPredS, ← hArgsV, ← hArgsS, hEf, hEt]
    refine (mapM_some_map (fun j t hj => ?_) outIdxs tn ho).symm
    obtain ⟨f, g, hf', hg', rfl⟩ := muxOutput_some hj
    by_cases hz : (env.valToIndex (evalSlottedTemplate env inVals sp) == 0) = true
    · simp [evalSlottedTemplate, slottedLutSafeWith, hz, eval_substSlottedTemplate,
        slottedLutSafeWith_subst, hf']
    · simp [evalSlottedTemplate, slottedLutSafeWith, hz, eval_substSlottedTemplate,
        slottedLutSafeWith_subst, hg']
termination_by (sizeOf n, 0)
decreasing_by
  all_goals subst_vars; simp_wf; omega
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

/-- A chain of steps for each output of the source region. -/
structure EqSatCert (R : Type) where
  chains : List (List (SlottedStepRule R × SlottedTemplate R))
  deriving Repr

/-- One accepted chain for each output. -/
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

/-- Check a certificate from `src` to `dst`: equal input counts, both regions linear in their state tokens,
both with templates, and an accepted chain for every output. -/
def checkEqSatCert {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (src dst : RvsdgRegion R) (cert : EqSatCert R) : Bool :=
  decide (src.numInputs = dst.numInputs) &&
  checkRegionLinearity src &&
  checkRegionLinearity dst &&
  match regionToSlotted src, regionToSlotted dst with
  | some srcTs, some dstTs => checkAllOutputChains env srcTs dstTs cert.chains
  | _, _ => false

/-- An accepted certificate: `dst` passes the token check, returns the values and store of `src` on every
input, and each of its outputs has its lookups in range exactly when that output of `src` does, for
every `lutOk`.

A lookup that no output of `src` depends on is outside this: `dst` may drop it. A lookup made only as
a range check must be returned as an output to be kept. -/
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

/-- The optimizer `opt` as a `Pass`: its region is used when the certificate checks, the source otherwise.
It preserves every property `ok` of the values, the store and the per-output safety. -/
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

/-- `s₀ - s₁` and `s₁ - s₀` differ, and the step that would relate them is refused. -/
example :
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

/-- A lookup defined only for `x ≠ 0`, guarded by `x`, is safe at `x = 0`. Unguarded it is not, and the
step that would erase `0 * lookup` is refused. Dropping it in the arm not taken is accepted. -/
example :
    let env : RvsdgEnv Fp61 := { valToIndex := Fp61.val }
    let lutOk : Nat → Fp61 → Bool := fun _ x => decide (x ≠ Fp61.zero)
    let guardedGamma : SlottedTemplate Fp61 :=
      .gammaMux (.slot 0) (.const Fp61.zero) (.lutQuery 0 (.slot 0))
    let unguardedHoist : SlottedTemplate Fp61 :=
      .mul (.const Fp61.zero) (.lutQuery 0 (.slot 0))
    slottedLutSafe env lutOk [Fp61.zero] guardedGamma = true ∧
    slottedLutSafe env lutOk [Fp61.zero] unguardedHoist = false ∧
    checkSlottedStep env .mulZeroLeftPure unguardedHoist (.const Fp61.zero) = false ∧
    checkSlottedStep env .gammaConstFalse
      (.gammaMux (.const Fp61.zero) (.slot 0) (.lutQuery 0 (.slot 0))) (.slot 0) = true := by
  dsimp only
  decide

/-! ## 4. Specializing a region to its first inputs -/

/-- The first inputs become constants and the others move down. -/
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

/-- A specialized port reads what the port read with the static inputs in front. -/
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

/-- Fold constants, the units and zeros of the ring operations, and lookups at a constant index. -/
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

/-- Apply `f` to every port of an operation. -/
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

/-- The arm that index selects, as a list of one, by the rule of `evalGammaArm`. -/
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

/-- Specialize a node. A conditional whose selector becomes constant keeps only the arm it takes. -/
def specializeNode {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (staticInputs : List R) : RvsdgNode R → RvsdgNode R
  | .simple op stOut =>
    .simple (foldSpecializedOp env (mapPortsOp (specializePort staticInputs) op)) stOut
  | .gamma pred inputs stIn arms outIdxs stOut =>
    let pred' := specializePort staticInputs pred
    let inputs' := inputs.map (specializePort staticInputs)
    let arms' := match pred' with
      | .const pv => selectArmStatic (env.valToIndex pv) arms
      | _ => arms
    .gamma pred' inputs' stIn arms' outIdxs stOut
  | .theta initInputs stIn maxIter body outIdxs stOut =>
    .theta (initInputs.map (specializePort staticInputs)) stIn maxIter body outIdxs stOut

/-- Fix the first `staticInputs.length` inputs of a region. Bodies of arms and loops are left as they are. -/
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
    simp only [specializeNode, evalNode, eval_foldSpecializedOp, evalSimpleOp_mapSpecialize]
  | gamma pred inputs stIn arms outIdxs stOut =>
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
  | theta initInputs stIn maxIter body outIdxs stOut =>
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

/-- The specialized region on `dynInputs` returns the values and store of the region on
`staticInputs ++ dynInputs`. -/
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

/-- A region certified against the specialized one computes the original on `staticInputs ++ dynInputs`. -/
theorem checkEqSatCert_preserves_futamura {R : Type} [LawfulCommRing R] [DecidableEq R]
    (env : RvsdgEnv R) (interp optSpec : RvsdgRegion R)
    (staticInputs dynInputs : List R) (st : LinStore R) (cert : EqSatCert R)
    (hCert : checkEqSatCert env (specializeRegion env interp staticInputs) optSpec cert = true) :
    evalRegion env optSpec dynInputs st =
      evalRegion env interp (staticInputs ++ dynInputs) st :=
  ((checkEqSatCert_sound env _ optSpec cert hCert).2.1 dynInputs st).trans
    (specializeRegion_eval_eq env interp staticInputs dynInputs st)

/-! ## 5. Permuting the variables of a loop -/

/-- `perm` and `invPerm` are inverse permutations of `0 .. k - 1`. -/
def checkSlotBijection (k : Nat) (perm invPerm : List Nat) : Bool :=
  decide (perm.length = k ∧ invPerm.length = k) &&
  (List.range k).all fun i =>
    match perm[i]?, invPerm[i]? with
    | some pi, some qi =>
      decide (pi < k ∧ qi < k ∧ invPerm[pi]? = some i ∧ perm[qi]? = some i)
    | _, _ => false

/-- An input port is below `k`. -/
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

/-- Send input `i` to `invPerm[i]`. -/
def remapTopInput {R : Type} (invPerm : List Nat) : PortRef R → PortRef R
  | .input idx => .input (invPerm[idx]?.getD idx)
  | p => p

def remapTopInputNode {R : Type} (invPerm : List Nat) : RvsdgNode R → RvsdgNode R
  | .simple op stOut => .simple (mapPortsOp (remapTopInput invPerm) op) stOut
  | .gamma pred inputs stIn arms outIdxs stOut =>
    .gamma (remapTopInput invPerm pred) (inputs.map (remapTopInput invPerm)) stIn arms outIdxs stOut
  | .theta initInputs stIn maxIter body outIdxs stOut =>
    .theta (initInputs.map (remapTopInput invPerm)) stIn maxIter body outIdxs stOut

/-- Reorder the loop variables of a `theta` node by `perm`, with inverse `invPerm`: the initial values,
the body's inputs, its next variables and the node's `outIdxs` all move together. `none` if the
permutation or a port is out of range. -/
def conjugateThetaNode {R : Type} (perm invPerm : List Nat) : RvsdgNode R → Option (RvsdgNode R)
  | .theta initInputs stIn maxIter (.mk numIn bStIn ns (contPort :: nextPorts) bStOut) outIdxs stOut =>
    let k := perm.length
    if checkSlotBijection k perm invPerm &&
       decide (initInputs.length = k ∧ numIn = k ∧ nextPorts.length = k) &&
       outIdxs.all (fun o => decide (o < k)) &&
       ns.all (checkNodeInputsBounded k) &&
       topPortBounded k contPort &&
       nextPorts.all (topPortBounded k) then
      let initInputs' := perm.map (fun j => initInputs[j]?.getD .erased)
      let ns' := ns.map (remapTopInputNode invPerm)
      let contPort' := remapTopInput invPerm contPort
      let remappedNexts := nextPorts.map (remapTopInput invPerm)
      let nextPorts' := perm.map (fun j => remappedNexts[j]?.getD .erased)
      let outIdxs' := outIdxs.map (fun o => invPerm[o]?.getD o)
      some (.theta initInputs' stIn maxIter (.mk numIn bStIn ns' (contPort' :: nextPorts') bStOut) outIdxs' stOut)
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
    evalPortRef (selectVals perm vals) nv (remapTopInput invPerm p) =
      evalPortRef vals nv p := by
  cases p with
  | node _ | const _ | erased => rfl
  | input idx =>
    simp only [topPortBounded, decide_eq_true_eq] at hp
    simp only [checkSlotBijection, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hBij
    have hIdx := hBij.2 idx (List.mem_range.mpr hp)
    cases hP : perm[idx]? <;> cases hQ : invPerm[idx]? <;> rw [hP, hQ] at hIdx <;> try cases hIdx
    simp only [decide_eq_true_eq] at hIdx
    simp only [remapTopInput, hQ, Option.getD_some, evalPortRef, selectVals, List.getElem?_map, hIdx.2.2.2]
    rfl

private theorem evalNodes_remapTopInput {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) {k : Nat} {perm invPerm : List Nat}
    (hBij : checkSlotBijection k perm invPerm = true) (vals : List R) :
    ∀ (ns : List (RvsdgNode R)) (nv : List R) (st : LinStore R),
      ns.all (checkNodeInputsBounded k) = true →
      evalNodes env (selectVals perm vals) (ns.map (remapTopInputNode invPerm)) nv st =
        evalNodes env vals ns nv st
  | [], _, _, _ => by simp [evalNodes]
  | n :: ns, nv, st, hAll => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    have hn : evalNode env (selectVals perm vals) nv st (remapTopInputNode invPerm n) =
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
          have hMap : (args.map (remapTopInput invPerm)).map (evalPortRef (selectVals perm vals) nv) =
              args.map (evalPortRef vals nv) := by
            rw [List.map_map]
            exact List.map_congr_left fun p hp => evalPortRef_remapTopInput hBij vals nv (hN p hp)
          simp [remapTopInputNode, mapPortsOp, evalNode, evalSimpleOp, hMap]
      | gamma pred inputs stIn arms outIdxs stOut =>
        simp only [checkNodeInputsBounded, Bool.and_eq_true, List.all_eq_true] at hN
        have hMap : (inputs.map (remapTopInput invPerm)).map (evalPortRef (selectVals perm vals) nv) =
            inputs.map (evalPortRef vals nv) := by
          rw [List.map_map]
          exact List.map_congr_left fun p hp => evalPortRef_remapTopInput hBij vals nv (hN.2 p hp)
        simp [remapTopInputNode, evalNode, evalPortRef_remapTopInput hBij vals nv hN.1, hMap]
      | theta initInputs stIn maxIter body outIdxs stOut =>
        simp only [checkNodeInputsBounded, List.all_eq_true] at hN
        have hMap : (initInputs.map (remapTopInput invPerm)).map (evalPortRef (selectVals perm vals) nv) =
            initInputs.map (evalPortRef vals nv) := by
          rw [List.map_map]
          exact List.map_congr_left fun p hp => evalPortRef_remapTopInput hBij vals nv (hN p hp)
        simp [remapTopInputNode, evalNode, hMap]
    simp only [List.map_cons, evalNodes, hn]
    exact evalNodes_remapTopInput env hBij vals ns _ _ hAll.2

/-- The permuted loop yields the same values and store. -/
theorem conjugateThetaNode_sound {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (perm invPerm : List Nat) (n n' : RvsdgNode R)
    (hConj : conjugateThetaNode perm invPerm n = some n')
    (inVals nodeVals : List R) (st : LinStore R) :
    evalNode env inVals nodeVals st n' = evalNode env inVals nodeVals st n := by
  cases n with
  | simple _ _ | gamma _ _ _ _ _ _ => simp [conjugateThetaNode] at hConj
  | theta initInputs stIn maxIter body outIdxs stOut =>
    cases body with
    | mk numIn bStIn ns outs bStOut =>
      cases outs with
      | nil => simp [conjugateThetaNode] at hConj
      | cons contPort nextPorts =>
        simp only [conjugateThetaNode] at hConj
        split at hConj <;> cases hConj
        rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨⟨hBij, _, _, _⟩, hOutLt⟩, hNsBnd⟩, hContBnd⟩, hNextBnd⟩
        let bodyOrig : RvsdgRegion R := .mk numIn bStIn ns (contPort :: nextPorts) bStOut
        let bodyConj : RvsdgRegion R :=
          .mk numIn bStIn (ns.map (remapTopInputNode invPerm))
            (remapTopInput invPerm contPort ::
              perm.map (fun j => ((nextPorts.map (remapTopInput invPerm))[j]?).getD .erased)) bStOut
        have hStep : ∀ (rem : Nat) (curVals : List R) (curSt : LinStore R),
            evalThetaSteps env bodyConj rem (selectVals perm curVals) curSt =
              (selectVals perm (evalThetaSteps env bodyOrig rem curVals curSt).1,
               (evalThetaSteps env bodyOrig rem curVals curSt).2) := by
          intro rem
          induction rem with
          | zero => intros; simp [evalThetaSteps]
          | succ m ih =>
            intro curVals curSt
            have hNsEq := evalNodes_remapTopInput env hBij curVals ns [] curSt hNsBnd
            rcases hEv : evalNodes env curVals ns [] curSt with ⟨nv, st₁⟩
            have hContEq := evalPortRef_remapTopInput hBij curVals nv hContBnd
            have hRemapMap : (nextPorts.map (remapTopInput invPerm)).map (evalPortRef (selectVals perm curVals) nv) =
                nextPorts.map (evalPortRef curVals nv) := by
              rw [List.all_eq_true] at hNextBnd
              rw [List.map_map]
              exact List.map_congr_left fun p hp => evalPortRef_remapTopInput hBij curVals nv (hNextBnd p hp)
            have hNextPerm : (perm.map (fun j => ((nextPorts.map (remapTopInput invPerm))[j]?).getD .erased)).map
                (evalPortRef (selectVals perm curVals) nv) =
                selectVals perm (nextPorts.map (evalPortRef curVals nv)) := by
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
            selectVals perm (initInputs.map (evalPortRef inVals nodeVals)) := by
          rw [List.map_map]
          exact List.map_congr_left fun j _ => evalPortRef_getD_erased inVals nodeVals initInputs j
        simp only [evalNode, hInit]
        rw [hStep]
        simp only [checkSlotBijection, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hBij
        simp only [List.all_eq_true, decide_eq_true_eq] at hOutLt
        refine Prod.ext ?_ rfl
        simp only [selectVals, List.map_map]
        refine List.map_congr_left fun o ho => ?_
        have hO := hBij.2 o (List.mem_range.mpr (hOutLt o ho))
        cases hP : perm[o]? <;> cases hQ : invPerm[o]? <;> rw [hP, hQ] at hO <;> try cases hO
        simp only [decide_eq_true_eq] at hO
        simp only [Function.comp, hQ, Option.getD_some, List.getElem?_map, hO.2.2.2]
        rfl

/-- On `(a, b) ↦ (a - b, b)` from `(5, 2)`: the permuted loop still returns 3, and swapping only the
body's inputs does not. -/
example :
    let env : RvsdgEnv Fp61 := { valToIndex := Fp61.val }
    let bodyOrig : RvsdgRegion Fp61 :=
      .mk 2 none [.simple (.sub (.input 0) (.input 1)) none] [.const Fp61.zero, .node 0, .input 1] none
    let thetaOrig : RvsdgNode Fp61 :=
      .theta [.const (Fp61.ofNat 5), .const (Fp61.ofNat 2)] none 4 bodyOrig [0] none
    let bodyUnsoundPerm : RvsdgRegion Fp61 :=
      .mk 2 none [.simple (.sub (.input 1) (.input 0)) none] [.const Fp61.zero, .node 0, .input 1] none
    let thetaUnsound : RvsdgNode Fp61 :=
      .theta [.const (Fp61.ofNat 5), .const (Fp61.ofNat 2)] none 4 bodyUnsoundPerm [0] none
    (conjugateThetaNode [1, 0] [1, 0] thetaOrig).isSome = true ∧
    (match conjugateThetaNode [1, 0] [1, 0] thetaOrig with
     | some thetaConj => evalNode env [] [] [] thetaConj = ([Fp61.ofNat 3], [])
     | none => False) ∧
    evalNode env [] [] [] thetaOrig = ([Fp61.ofNat 3], []) ∧
    (evalNode env [] [] [] thetaUnsound).1 ≠ [Fp61.ofNat 3] := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have hOpt : conjugateThetaNode [1, 0] [1, 0]
        (.theta [.const (Fp61.ofNat 5), .const (Fp61.ofNat 2)] none 4
          (.mk 2 none [.simple (.sub (.input 0) (.input 1)) none] [.const Fp61.zero, .node 0, .input 1] none) [0] none) =
        some (.theta [.const (Fp61.ofNat 2), .const (Fp61.ofNat 5)] none 4
          (.mk 2 none [.simple (.sub (.input 1) (.input 0)) none] [.const Fp61.zero, .input 0, .node 0] none) [1] none) :=
      rfl
    rw [hOpt]
    simp only [evalNode, evalThetaSteps, evalRegion, evalNodes, evalSimpleOp, evalPortRef]
    decide
  · simp only [evalNode, evalThetaSteps, evalRegion, evalNodes, evalSimpleOp, evalPortRef]
    decide
  · simp only [evalNode, evalThetaSteps, evalRegion, evalNodes, evalSimpleOp, evalPortRef]
    decide

/-! ## 6. Hoisting what depends only on private inputs

The inputs of a policy are public parameters, the owner's private words, and the words of one call.
The public ones are substituted. The private ones are not: folding them would let the shape of the
residual region depend on them. Instead the state-free nodes that depend on no call input move to a
region `rPre`, run once per owner, and the residual region `rMem` reads their results as inputs. -/

/-- When a value is known: `pubPolicy` at compile time, `privFrozen` once per owner, `dynHole` per call. -/
inductive BindingTime where
  | pubPolicy
  | privFrozen
  | dynHole
  deriving DecidableEq, Repr, Inhabited

def BindingTime.rank : BindingTime → Nat
  | .pubPolicy => 0
  | .privFrozen => 1
  | .dynHole => 2

/-- The order `pubPolicy ≤ privFrozen ≤ dynHole`. -/
def BindingTime.le (a b : BindingTime) : Bool :=
  decide (a.rank ≤ b.rank)

/-- The later of two. -/
def BindingTime.join : BindingTime → BindingTime → BindingTime
  | .dynHole, _ | _, .dynHole => .dynHole
  | .privFrozen, _ | _, .privFrozen => .privFrozen
  | .pubPolicy, .pubPolicy => .pubPolicy

/-- The earlier of two. -/
def BindingTime.meet : BindingTime → BindingTime → BindingTime
  | .pubPolicy, _ | _, .pubPolicy => .pubPolicy
  | .privFrozen, _ | _, .privFrozen => .privFrozen
  | .dynHole, .dynHole => .dynHole

/-- Known before any call. -/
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

/-- The latest of a list, `pubPolicy` for the empty one. -/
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

/-! ### Nodes that do not touch the store -/

/-- The operation neither reads nor writes the store. -/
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
    have hO := evalSimpleOp_pure_store_indep env inVals nv st₁ st₂ op hPure.1
    simp only [evalNode]
    exact ⟨by rw [hO.1], hO.2⟩
  | .gamma pred inputs stIn arms outIdxs stOut, hPure, inVals, nv, st₁, st₂ => by
    simp only [isPureNode, Bool.and_eq_true] at hPure
    have hA := evalGammaArm_pure_store_indep env arms hPure.2
      (env.valToIndex (evalPortRef inVals nv pred)) (inputs.map (evalPortRef inVals nv)) st₁ st₂
    simp only [evalNode]
    exact ⟨by rw [hA.1], hA.2⟩
  | .theta initInputs stIn maxIter body outIdxs stOut, hPure, inVals, nv, st₁, st₂ => by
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

/-! ### Substituting the public inputs -/

/-- Specialize to the public inputs and run `opt`, keeping its result if the certificate checks. Private
and call inputs stay symbolic. -/
def specializePubPolicyOnly {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (p_pub : List R)
    (opt : RvsdgRegion R → RvsdgRegion R × EqSatCert R) : RvsdgRegion R :=
  let spec := specializeRegion env reg p_pub
  let (cand, cert) := opt spec
  if checkEqSatCert env spec cand cert then cand else spec

/-- On the remaining inputs it computes the original region with `p_pub` in front. -/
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

/-! ### Hoisting -/

/-- When the value at a port is known, given that of the inputs and earlier values. -/
def btOfPort {R : Type} (inBts nodeBts : List BindingTime) : PortRef R → BindingTime
  | .input idx => inBts[idx]?.getD .dynHole
  | .node idx => nodeBts[idx]?.getD .dynHole
  | .const _ => .pubPolicy
  | .erased => .pubPolicy

/-- When an operation's result is known; state operations are per call. -/
def btOfOp {R : Type} (inBts nodeBts : List BindingTime) : RvsdgOp R → BindingTime
  | .const _ => .pubPolicy
  | .add a b | .sub a b | .mul a b | .bitAnd a b | .bitXor a b =>
    (btOfPort inBts nodeBts a).join (btOfPort inBts nodeBts b)
  | .scale _ a | .eqZero a | .lutQuery _ a => btOfPort inBts nodeBts a
  | .coprocCall _ args => btJoinList (args.map (btOfPort inBts nodeBts))
  | .stateRead _ _ | .stateWrite _ _ _ => .dynHole

/-- When a node's values are known: the latest of its ports, or per call if it touches the store. -/
def btOfNode {R : Type} (inBts nodeBts : List BindingTime) (n : RvsdgNode R) : BindingTime :=
  if !isPureNode n then .dynHole
  else match n with
    | .simple op _ => btOfOp inBts nodeBts op
    | .gamma pred inputs _ _ _ _ =>
      (btOfPort inBts nodeBts pred).join (btJoinList (inputs.map (btOfPort inBts nodeBts)))
    | .theta initInputs _ _ _ _ _ =>
      btJoinList (initInputs.map (btOfPort inBts nodeBts))

/-- The ports a node reads. Its subregions read only through them. -/
def nodePorts {R : Type} : RvsdgNode R → List (PortRef R)
  | .simple op _ => opPorts op
  | .gamma pred inputs _ _ _ _ => pred :: inputs
  | .theta initInputs _ _ _ _ _ => initInputs

/-- Apply `f` to the ports a node reads. -/
def mapPortsNode {R : Type} (f : PortRef R → PortRef R) : RvsdgNode R → RvsdgNode R
  | .simple op stOut => .simple (mapPortsOp f op) stOut
  | .gamma pred inputs stIn arms outIdxs stOut =>
    .gamma (f pred) (inputs.map f) stIn arms outIdxs stOut
  | .theta initInputs stIn maxIter body outIdxs stOut =>
    .theta (initInputs.map f) stIn maxIter body outIdxs stOut

/-- A port of a hoisted node, in `rPre`. -/
def remapPortPre {R : Type} (nodeMap : List (Sum Nat Nat)) : PortRef R → PortRef R
  | .input idx => .input idx
  | .node j =>
    match nodeMap[j]? with
    | some (.inl pi) => .node pi
    | _ => .erased
  | .const v => .const v
  | .erased => .erased

/-- A port of a kept node, in `rMem`, whose inputs are the private words, the cache and the call words. A
hoisted value is read from the cache; `bound` is the number of values the original port could see. -/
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

/-- The scan of `hoistPrivFrozen` over the nodes. Entries of `nodeBts` and `nodeMap` are per value.
`nodeMap[j] = .inl p` sends value `j` to value `p` of the hoisted nodes, `.inr m` to value `m` of the
kept ones; `preCount` and `memCount` count those values. A kept node is stored with the number of
values before it. -/
structure HoistScanState (R : Type) where
  nodeBts : List BindingTime := []
  nodeMap : List (Sum Nat Nat) := []
  preNodes : List (RvsdgNode R) := []
  preCount : Nat := 0
  memRaw : List (Nat × RvsdgNode R) := []
  memCount : Nat := 0
  deriving Repr

def hoistScanStep {R : Type} (inBts : List BindingTime) (st : HoistScanState R) (n : RvsdgNode R) :
    HoistScanState R :=
  let bt := btOfNode inBts st.nodeBts n
  if bt.isPreComputable then
    { nodeBts := st.nodeBts ++ List.replicate n.numOuts bt
      nodeMap := st.nodeMap ++ (List.range n.numOuts).map (fun i => .inl (st.preCount + i))
      preNodes := st.preNodes ++ [mapPortsNode (remapPortPre st.nodeMap) n]
      preCount := st.preCount + n.numOuts
      memRaw := st.memRaw
      memCount := st.memCount }
  else
    { nodeBts := st.nodeBts ++ List.replicate n.numOuts bt
      nodeMap := st.nodeMap ++ (List.range n.numOuts).map (fun i => .inr (st.memCount + i))
      preNodes := st.preNodes
      preCount := st.preCount
      memRaw := st.memRaw ++ [(st.nodeMap.length, n)]
      memCount := st.memCount + n.numOuts }

def hoistScan {R : Type} (inBts : List BindingTime) (ns : List (RvsdgNode R)) : HoistScanState R :=
  ns.foldl (hoistScanStep inBts) {}

/-- Append `x` unless it is there already. -/
def pushUnique (xs : List Nat) (x : Nat) : List Nat :=
  if x ∈ xs then xs else xs ++ [x]

/-- Add the hoisted value a port reads to `acc`. -/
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

/-- The hoisted values that a kept node or an output reads, each once: the contents of the cache. -/
def collectFrontierMem {R : Type} (nodeMap : List (Sum Nat Nat))
    (memRaw : List (Nat × RvsdgNode R)) (outs : List (PortRef R)) (numNodes : Nat) : List Nat :=
  let acc1 := memRaw.foldl (fun acc (k, n) => collectFrontierPorts nodeMap k (nodePorts n) acc) []
  collectFrontierPorts nodeMap numNodes outs acc1

/-- A region split in two: `rPre` computes `cacheWidth` words from the private inputs and `rMem` reads them. -/
structure HoistSplit (R : Type) where
  rPre : RvsdgRegion R
  rMem : RvsdgRegion R
  cacheWidth : Nat
  deriving Repr

/-- Split a region whose first `nPriv` inputs are private, given when each input is known. -/
def hoistPrivFrozenWithBts {R : Type} (nPriv : Nat) (inBts : List BindingTime)
    (reg : RvsdgRegion R) : HoistSplit R :=
  match reg with
  | .mk numIn stIn ns outs stOut =>
    let scan := hoistScan inBts ns
    let frontier := collectFrontierMem scan.nodeMap scan.memRaw outs scan.nodeMap.length
    let rPre : RvsdgRegion R := .mk nPriv none scan.preNodes (frontier.map PortRef.node) none
    let memNodes := scan.memRaw.map (fun (k, n) => mapPortsNode (remapPortMem nPriv scan.nodeMap frontier k) n)
    let memOuts := outs.map (remapPortMem nPriv scan.nodeMap frontier scan.nodeMap.length)
    let rMem : RvsdgRegion R := .mk (numIn + frontier.length) stIn memNodes memOuts stOut
    { rPre, rMem, cacheWidth := frontier.length }

/-- Split a region whose first `nPriv` inputs are private and whose others are per call. -/
def hoistPrivFrozen {R : Type} (nPriv : Nat) (reg : RvsdgRegion R) : HoistSplit R :=
  hoistPrivFrozenWithBts nPriv (List.replicate nPriv .privFrozen) reg

/-- Specialize to `p_pub`, then hoist. The private inputs are not an argument, so one `(rPre, rMem)` serves
every owner; what it computes for two of them is `compilePolicyMembrane_two_priv`. -/
def compilePolicyMembrane {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (reg : RvsdgRegion R) (nPriv : Nat) (p_pub : List R)
    (opt : RvsdgRegion R → RvsdgRegion R × EqSatCert R) : HoistSplit R :=
  hoistPrivFrozen nPriv (specializePubPolicyOnly env reg p_pub opt)

/-! ### Hoisting preserves the results -/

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

private theorem evalNodes_prefix_eq {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inVals : List R) (ns : List (RvsdgNode R)) (acc : List R) (st : LinStore R)
    {i : Nat} (hi : i < acc.length) :
    (evalNodes env inVals ns acc st).1[i]? = acc[i]? := by
  induction ns generalizing acc st with
  | nil => simp [evalNodes]
  | cons n ns ih =>
    simp only [evalNodes]
    have hlt : i < (acc ++ (evalNode env inVals acc st n).1).length := by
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
    simp only [mapPortsNode, evalNode, evalSimpleOp_port_congr env in₁ nv₁ in₂ nv₂ st f op hPorts]
  | gamma pred inputs stIn arms outIdxs stOut =>
    simp only [nodePorts, List.mem_cons, forall_eq_or_imp] at hPorts
    have hMap : (inputs.map f).map (evalPortRef in₁ nv₁) = inputs.map (evalPortRef in₂ nv₂) := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => hPorts.2 p hp
    simp [mapPortsNode, evalNode, hPorts.1, hMap]
  | theta initInputs stIn maxIter body outIdxs stOut =>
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

/-- What the scan has established after nodes whose values, in the original region, are `origVals`. -/
private structure HoistScanInv {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (inBts : List BindingTime) (s_priv : List R)
    (scan : HoistScanState R) (origVals : List R) : Prop where
  len_bts : scan.nodeBts.length = origVals.length
  len_map : scan.nodeMap.length = origVals.length
  len_pre : (evalNodes env s_priv scan.preNodes [] []).1.length = scan.preCount
  bt_iff_pre : ∀ j < origVals.length,
    (scan.nodeBts[j]?.getD .dynHole).isPreComputable = true ↔ ∃ pi, scan.nodeMap[j]? = some (Sum.inl pi)
  pre_agree : ∀ (j pi : Nat), scan.nodeMap[j]? = some (Sum.inl pi) →
    (evalNodes env s_priv scan.preNodes [] []).1[pi]? = origVals[j]?
  pre_pure : isPureNodes scan.preNodes = true

private theorem mapPortsNode_numOuts {R : Type} (f : PortRef R → PortRef R) (n : RvsdgNode R) :
    (mapPortsNode f n).numOuts = n.numOuts := by
  cases n <;> rfl

private theorem mapPortsNode_pure {R : Type} (f : PortRef R → PortRef R) (n : RvsdgNode R) :
    isPureNode (mapPortsNode f n) = isPureNode n := by
  cases n with
  | simple op stOut => cases op <;> simp [mapPortsNode, mapPortsOp, isPureNode, isPureOp]
  | gamma _ _ _ _ _ _ => simp [mapPortsNode, isPureNode]
  | theta _ _ _ _ _ _ => simp [mapPortsNode, isPureNode]

/-- Entry `j` of a map extended by `k` consecutive targets from `base`. -/
private theorem getElem?_append_targets {β : Type} (l : List β) (k base j : Nat) (f : Nat → β) :
    (l ++ (List.range k).map (fun i => f (base + i)))[j]? =
      if j < l.length then l[j]? else if j - l.length < k then some (f (base + (j - l.length))) else none := by
  rw [List.getElem?_append]
  split
  · rfl
  · by_cases h : j - l.length < k <;> simp [h]

private theorem isPureNodes_append {R : Type} (xs ys : List (RvsdgNode R)) :
    isPureNodes (xs ++ ys) = (isPureNodes xs && isPureNodes ys) := by
  induction xs with
  | nil => simp [isPureNodes]
  | cons x xs ih => simp [isPureNodes, ih, Bool.and_assoc]

private theorem hoistScanStep_inv {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (nPriv : Nat) (inBts : List BindingTime)
    (hInBts : ∀ idx, (inBts[idx]?.getD .dynHole).isPreComputable = true → idx < nPriv)
    (s_priv y_dyn : List R) (hPrivLen : s_priv.length = nPriv)
    (n : RvsdgNode R) (scan : HoistScanState R) (origVals : List R) (origSt : LinStore R)
    (hInv : HoistScanInv env inBts s_priv scan origVals) :
    HoistScanInv env inBts s_priv (hoistScanStep inBts scan n)
      (origVals ++ (evalNode env (s_priv ++ y_dyn) origVals origSt n).1) := by
  have hOut := evalNode_length env (s_priv ++ y_dyn) origVals origSt n
  generalize hv : (evalNode env (s_priv ++ y_dyn) origVals origSt n).1 = vs at hOut ⊢
  have hBts : ∀ j < (origVals ++ vs).length,
      ((scan.nodeBts ++ List.replicate n.numOuts (btOfNode inBts scan.nodeBts n))[j]?.getD .dynHole) =
        if j < origVals.length then scan.nodeBts[j]?.getD .dynHole else btOfNode inBts scan.nodeBts n := by
    intro j hj
    rw [List.length_append] at hj
    rw [List.getElem?_append, hInv.len_bts]
    split
    · rfl
    · have : j - origVals.length < n.numOuts := by omega
      simp [this]
  unfold hoistScanStep
  dsimp only
  cases hPre : (btOfNode inBts scan.nodeBts n).isPreComputable with
  | true =>
    simp only [↓reduceIte]
    have ⟨hPureN, hPortsBt⟩ := btOfNode_preComputable_spec inBts scan.nodeBts n hPre
    have hPortEq : ∀ p ∈ nodePorts n,
        evalPortRef s_priv (evalNodes env s_priv scan.preNodes [] []).1 (remapPortPre scan.nodeMap p) =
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
          · have := hInv.len_bts
            omega
          · rw [List.getElem?_eq_none (by omega)] at hPBt
            simp [BindingTime.isPreComputable] at hPBt
        obtain ⟨pi, hMapJ⟩ := (hInv.bt_iff_pre j hjLt).mp hPBt
        simp [remapPortPre, hMapJ, evalPortRef, hInv.pre_agree j pi hMapJ]
    have hPreNew : (evalNodes env s_priv
        (scan.preNodes ++ [mapPortsNode (remapPortPre scan.nodeMap) n]) [] []).1 =
        (evalNodes env s_priv scan.preNodes [] []).1 ++ vs := by
      rw [evalNodes_append]
      simp only [evalNodes]
      rw [evalNode_port_congr env s_priv _ (s_priv ++ y_dyn) origVals _
        (remapPortPre scan.nodeMap) n hPortEq,
        (evalNode_pure_store_indep env n hPureN (s_priv ++ y_dyn) origVals _ origSt).1, hv]
    refine ⟨by simp [hInv.len_bts, hOut], by simp [hInv.len_map, hOut],
      by rw [hPreNew, List.length_append, hInv.len_pre, hOut], fun j hj => ?_, fun j pi hMapJ => ?_,
      by simp [isPureNodes_append, hInv.pre_pure, isPureNodes, mapPortsNode_pure, hPureN]⟩
    · rw [hBts j hj, getElem?_append_targets, hInv.len_map]
      split
      · rename_i hlt
        exact hInv.bt_iff_pre j hlt
      · rw [List.length_append] at hj
        have : j - origVals.length < n.numOuts := by omega
        simp [this, hPre]
    · rw [getElem?_append_targets, hInv.len_map] at hMapJ
      rw [hPreNew]
      split at hMapJ
      · rename_i hlt
        have hAg := hInv.pre_agree j pi hMapJ
        have hpi : pi < (evalNodes env s_priv scan.preNodes [] []).1.length := by
          rw [List.getElem?_eq_getElem hlt] at hAg
          exact (List.getElem?_eq_some_iff.mp hAg).1
        rw [List.getElem?_append_left hpi, List.getElem?_append_left hlt, hAg]
      · split at hMapJ
        · cases hMapJ
          rw [List.getElem?_append_right (by rw [hInv.len_pre]; omega),
            List.getElem?_append_right (by omega), hInv.len_pre, Nat.add_sub_cancel_left]
        · cases hMapJ
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp [hInv.len_bts, hOut], by simp [hInv.len_map, hOut], hInv.len_pre,
      fun j hj => ?_, fun j pi hMapJ => ?_, hInv.pre_pure⟩
    · rw [hBts j hj, getElem?_append_targets, hInv.len_map]
      split
      · rename_i hlt
        exact hInv.bt_iff_pre j hlt
      · rw [List.length_append] at hj
        have : j - origVals.length < n.numOuts := by omega
        simp [this, hPre]
    · rw [getElem?_append_targets, hInv.len_map] at hMapJ
      split at hMapJ
      · rename_i hlt
        rw [List.getElem?_append_left hlt]
        exact hInv.pre_agree j pi hMapJ
      · split at hMapJ <;> cases hMapJ

/-- The scan keeps its invariant, never changes an entry of `nodeMap` it has written, and only
appends kept nodes. -/
private theorem hoistScan_invariant {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (nPriv : Nat) (inBts : List BindingTime)
    (hInBts : ∀ idx, (inBts[idx]?.getD .dynHole).isPreComputable = true → idx < nPriv)
    (s_priv y_dyn : List R) (hPrivLen : s_priv.length = nPriv) :
    ∀ (ns : List (RvsdgNode R)) (scan : HoistScanState R) (origVals : List R) (origSt : LinStore R),
      HoistScanInv env inBts s_priv scan origVals →
      let scan' := ns.foldl (hoistScanStep inBts) scan
      HoistScanInv env inBts s_priv scan' (evalNodes env (s_priv ++ y_dyn) ns origVals origSt).1 ∧
      scan.nodeMap.length ≤ scan'.nodeMap.length ∧
      (∀ j < scan.nodeMap.length, scan'.nodeMap[j]? = scan.nodeMap[j]?) ∧
      ∃ memSuffix, scan'.memRaw = scan.memRaw ++ memSuffix
  | [], scan, origVals, origSt, hInv =>
    ⟨by simpa [evalNodes] using hInv, Nat.le_refl _, fun _ _ => rfl, [], by simp⟩
  | n :: ns, scan, origVals, origSt, hInv => by
    simp only [List.foldl_cons, evalNodes]
    have hStep := hoistScanStep_inv env nPriv inBts hInBts s_priv y_dyn hPrivLen n scan origVals origSt hInv
    have hRec := hoistScan_invariant env nPriv inBts hInBts s_priv y_dyn hPrivLen ns
      (hoistScanStep inBts scan n) _ (evalNode env (s_priv ++ y_dyn) origVals origSt n).2 hStep
    have hMap : ∃ suf, (hoistScanStep inBts scan n).nodeMap = scan.nodeMap ++ suf := by
      unfold hoistScanStep; dsimp only; split <;> exact ⟨_, rfl⟩
    have hRaw : ∃ suf, (hoistScanStep inBts scan n).memRaw = scan.memRaw ++ suf := by
      unfold hoistScanStep; dsimp only
      split
      · exact ⟨[], by simp⟩
      · exact ⟨_, rfl⟩
    obtain ⟨m, hm⟩ := hMap
    obtain ⟨s1, hs1⟩ := hRaw
    obtain ⟨s2, hs2⟩ := hRec.2.2.2
    have hLen : scan.nodeMap.length ≤ (hoistScanStep inBts scan n).nodeMap.length := by simp [hm]
    refine ⟨hRec.1, Nat.le_trans hLen hRec.2.1, fun j hj => ?_, s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩
    rw [hRec.2.2.1 j (by omega), hm, List.getElem?_append_left hj]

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

/-- The kept nodes, with ports renamed by the final map and frontier, leave the store of the original
nodes and compute each value that was not hoisted. -/
private theorem hoistMem_eval_sim {R : Type} [CommRingOps R] [DecidableEq R]
    (env : RvsdgEnv R) (nPriv : Nat) (inBts : List BindingTime)
    (hInBts : ∀ idx, (inBts[idx]?.getD .dynHole).isPreComputable = true → idx < nPriv)
    (s_priv u_cache y_dyn : List R) (frontier : List Nat)
    (fullMap : List (Sum Nat Nat)) (fullPreVals : List R)
    (hPrivLen : s_priv.length = nPriv) (hCacheLen : u_cache.length = frontier.length)
    (hCache : ∀ (slot pi : Nat), frontier[slot]? = some pi → u_cache[slot]? = some (fullPreVals[pi]?.getD (zero : R))) :
    ∀ (ns : List (RvsdgNode R)) (scan : HoistScanState R)
      (origVals memVals : List R) (st : LinStore R),
      HoistScanInv env inBts s_priv scan origVals →
      let scanFinal := ns.foldl (hoistScanStep inBts) scan
      scanFinal.nodeMap = fullMap →
      (∀ j pi : Nat, fullMap[j]? = some (.inl pi) →
        fullPreVals[pi]? = (evalNodes env (s_priv ++ y_dyn) ns origVals st).1[j]?) →
      (∀ kn ∈ scanFinal.memRaw, ∀ j pi, PortRef.node j ∈ nodePorts kn.2 → j < kn.1 →
        fullMap[j]? = some (.inl pi) → pi ∈ frontier) →
      memVals.length = scan.memCount →
      (∀ j mi, j < origVals.length → fullMap[j]? = some (.inr mi) → memVals[mi]? = origVals[j]?) →
      let suffixRaw := scanFinal.memRaw.drop scan.memRaw.length
      let memRes := evalNodes env (s_priv ++ u_cache ++ y_dyn)
        (suffixRaw.map (fun (k, n) => mapPortsNode (remapPortMem nPriv fullMap frontier k) n))
        memVals st
      let origRes := evalNodes env (s_priv ++ y_dyn) ns origVals st
      memRes.2 = origRes.2 ∧
      (∀ j mi, j < origRes.1.length → fullMap[j]? = some (.inr mi) → memRes.1[mi]? = origRes.1[j]?)
  | [], scan, origVals, memVals, st, _, _, _, _, _, hMemAg => by
    simp only [List.foldl_nil, List.drop_length, List.map_nil, evalNodes]
    exact ⟨trivial, hMemAg⟩
  | n :: ns, scan, origVals, memVals, st, hInv, hFullMap, hPreAg, hFront, hMemLen, hMemAg => by
    simp only [List.foldl_cons, evalNodes] at hFullMap hPreAg hFront ⊢
    have hOne := hoistScanStep_inv env nPriv inBts hInBts s_priv y_dyn hPrivLen n scan origVals st hInv
    have hRest := hoistScan_invariant env nPriv inBts hInBts s_priv y_dyn hPrivLen ns
      (hoistScanStep inBts scan n) _ (evalNode env (s_priv ++ y_dyn) origVals st n).2 hOne
    have hOut := evalNode_length env (s_priv ++ y_dyn) origVals st n
    -- the entries of the final map for this node's values
    have hEntry : ∀ j < (hoistScanStep inBts scan n).nodeMap.length,
        fullMap[j]? = (hoistScanStep inBts scan n).nodeMap[j]? := by
      rw [← hFullMap]
      exact hRest.2.2.1
    cases hBt : (btOfNode inBts scan.nodeBts n).isPreComputable with
    | true =>
      have hRaw : (hoistScanStep inBts scan n).memRaw = scan.memRaw := by simp [hoistScanStep, hBt]
      have hCount : (hoistScanStep inBts scan n).memCount = scan.memCount := by simp [hoistScanStep, hBt]
      have hSt : (evalNode env (s_priv ++ y_dyn) origVals st n).2 = st :=
        (evalNode_pure_store_indep env n (btOfNode_preComputable_spec inBts scan.nodeBts n hBt).1
          (s_priv ++ y_dyn) origVals st st).2
      have hRec := hoistMem_eval_sim env nPriv inBts hInBts s_priv u_cache y_dyn frontier fullMap fullPreVals
        hPrivLen hCacheLen hCache ns (hoistScanStep inBts scan n) _ memVals
        (evalNode env (s_priv ++ y_dyn) origVals st n).2 hOne hFullMap hPreAg hFront
        (by rw [hCount]; exact hMemLen)
        (by
          intro j mi hj hmj
          rw [← hOne.len_map] at hj
          have hNew := hEntry j hj
          rw [hmj] at hNew
          simp only [hoistScanStep, hBt, ↓reduceIte] at hNew
          rw [getElem?_append_targets, hInv.len_map] at hNew
          split at hNew
          · rename_i hlt
            rw [List.getElem?_append_left hlt]
            exact hMemAg j mi hlt hmj
          · split at hNew <;> cases hNew)
      rw [hRaw] at hRec
      rw [hSt] at hRec ⊢
      exact hRec
    | false =>
      have hRaw : (hoistScanStep inBts scan n).memRaw = scan.memRaw ++ [(scan.nodeMap.length, n)] := by
        simp [hoistScanStep, hBt]
      have hCount : (hoistScanStep inBts scan n).memCount = scan.memCount + n.numOuts := by
        simp [hoistScanStep, hBt]
      obtain ⟨suf, hSuf⟩ := hRest.2.2.2
      have hDropCons : (ns.foldl (hoistScanStep inBts) (hoistScanStep inBts scan n)).memRaw.drop scan.memRaw.length =
          (scan.nodeMap.length, n) ::
            (ns.foldl (hoistScanStep inBts) (hoistScanStep inBts scan n)).memRaw.drop
              (hoistScanStep inBts scan n).memRaw.length := by
        rw [hSuf, List.drop_left, hRaw, List.append_assoc, List.drop_left, List.cons_append, List.nil_append]
      rw [hDropCons, List.map_cons, evalNodes]
      have hMemInFinal : (scan.nodeMap.length, n) ∈
          (ns.foldl (hoistScanStep inBts) (hoistScanStep inBts scan n)).memRaw := by
        rw [hSuf, hRaw]; simp
      have hPortEq : ∀ p ∈ nodePorts n,
          evalPortRef (s_priv ++ u_cache ++ y_dyn) memVals
            (remapPortMem nPriv fullMap frontier scan.nodeMap.length p) =
          evalPortRef (s_priv ++ y_dyn) origVals p := by
        intro p hp
        refine evalPortRef_remapPortMem nPriv s_priv u_cache y_dyn
          fullMap frontier scan.nodeMap.length hPrivLen hCacheLen origVals memVals fullPreVals hInv.len_map
          ?_ hCache (fun j pi hj hmj => ?_) (fun j mi hj => hMemAg j mi (by have := hInv.len_map; omega)) p
          (fun j pi hEq hj hm => hFront _ hMemInFinal j pi (hEq ▸ hp) hj hm)
        · have h1 := hRest.2.1
          have h2 : scan.nodeMap.length ≤ (hoistScanStep inBts scan n).nodeMap.length := by
            rw [hOne.len_map, hInv.len_map]; simp
          rw [← hFullMap]
          omega
        · have hjO : j < origVals.length := by have := hInv.len_map; omega
          have h1 := hPreAg j pi hmj
          rw [evalNodes_prefix_eq env (s_priv ++ y_dyn) ns _ _
            (by rw [List.length_append]; omega), List.getElem?_append_left hjO] at h1
          exact h1
      rw [evalNode_port_congr env (s_priv ++ u_cache ++ y_dyn) memVals (s_priv ++ y_dyn) origVals st
        (remapPortMem nPriv fullMap frontier scan.nodeMap.length) n hPortEq]
      refine hoistMem_eval_sim env nPriv inBts hInBts s_priv u_cache y_dyn frontier fullMap fullPreVals
        hPrivLen hCacheLen hCache ns (hoistScanStep inBts scan n) _ _ _ hOne hFullMap hPreAg hFront
        (by rw [hCount, List.length_append, hMemLen, hOut]) (fun j mi hj hmj => ?_)
      rw [← hOne.len_map] at hj
      have hNew := hEntry j hj
      rw [hmj] at hNew
      simp only [hoistScanStep, hBt, Bool.false_eq_true, ↓reduceIte] at hNew
      rw [getElem?_append_targets, hInv.len_map] at hNew
      split at hNew
      · rename_i hlt
        have hOld := hMemAg j mi hlt hmj
        have hmi : mi < memVals.length := by
          rw [List.getElem?_eq_getElem hlt] at hOld
          exact (List.getElem?_eq_some_iff.mp hOld).1
        rw [List.getElem?_append_left hmi, List.getElem?_append_left hlt]
        exact hOld
      · split at hNew
        · cases hNew
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hMemLen,
            Nat.add_sub_cancel_left]
        · cases hNew

/-- `rMem` on the private words, the cache `rPre` computes from them, and the call words returns the
values and store of the original region, when `inBts` calls only private inputs known early. -/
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
    let frontier := collectFrontierMem scan.nodeMap scan.memRaw outs scan.nodeMap.length
    let preVals := (evalNodes env s_priv scan.preNodes [] []).1
    let u_cache := (frontier.map PortRef.node).map (evalPortRef s_priv preVals)
    have hInv0 : HoistScanInv env inBts s_priv {} [] :=
      ⟨rfl, rfl, by simp [evalNodes], (fun _ h => False.elim (Nat.not_lt_zero _ h)),
       (fun _ _ h => by simp at h), (by simp [isPureNodes])⟩
    have hScan := hoistScan_invariant env nPriv inBts hInBts s_priv y_dyn hPrivLen ns {} [] st hInv0
    have hOrigLen : scan.nodeMap.length = (evalNodes env (s_priv ++ y_dyn) ns [] st).1.length :=
      hScan.1.len_map
    have hCacheLen : u_cache.length = frontier.length := by simp [u_cache]
    have hCacheAt : ∀ (slot pi : Nat), frontier[slot]? = some pi →
        u_cache[slot]? = some (preVals[pi]?.getD (zero : R)) := by
      intro slot pi hGet
      simp [u_cache, List.getElem?_map, hGet, evalPortRef]
    have hSim := hoistMem_eval_sim env nPriv inBts hInBts s_priv u_cache y_dyn frontier
      scan.nodeMap preVals hPrivLen hCacheLen hCacheAt ns {} [] [] st hInv0 rfl
      (fun j pi hm => hScan.1.pre_agree j pi hm)
      (fun kn hkn j pi hp hj hm =>
        mem_collectFrontierMem_of_node scan.nodeMap scan.memRaw outs scan.nodeMap.length hkn hp hj hm)
      rfl (fun _ _ h => False.elim (Nat.not_lt_zero _ h))
    simp only [List.length_nil, List.drop_zero] at hSim
    simp only [evalRegion]
    refine Prod.ext ?_ hSim.1
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    exact evalPortRef_remapPortMem nPriv s_priv u_cache y_dyn
      scan.nodeMap frontier scan.nodeMap.length hPrivLen hCacheLen
      (evalNodes env (s_priv ++ y_dyn) ns [] st).1 _ preVals hOrigLen (Nat.le_refl _) hCacheAt
      (fun j pi _ hm => hScan.1.pre_agree j pi hm)
      (fun j mi hj hm => hSim.2 j mi (by omega) hm)
      p (fun j pi hEq hj hm =>
        mem_collectFrontierMem_of_out scan.nodeMap scan.memRaw outs scan.nodeMap.length (hEq ▸ hp) hj hm)

/-- `hoistPrivFrozenWithBts_eval_eq` for `hoistPrivFrozen`. -/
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

/-- The two parts together compute the source region on `p_pub ++ s_priv ++ y_dyn`. -/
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

/-- One compiled membrane runs the policy for every private input. `compilePolicyMembrane` has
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

/-- `rMem` passes the token check if the region did: a hoisted node carries no token. -/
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
      let frontier := collectFrontierMem scan.nodeMap scan.memRaw outs scan.nodeMap.length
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

/-- For `out = s * y + (p + s) * (s + 7)` with `s` private: specializing to `s` gives different nodes for
`s = 0` and `s = 1`, while hoisting moves the three nodes that do not read `y` into `rPre`, caches
one word, keeps two nodes, and returns the same result. -/
example :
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
      nodeToSlotted, opToSlotted, hNe30, hNe70]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h3 := congrArg (fun ns => ns[3]?) h
    simp [specializeRegion, specializeNode, foldSpecializedOp, mapPortsOp, specializePort,
      RvsdgRegion.nodes, zero, one, Fp61.zero, Fp61.one] at h3
  · rw [compilePolicyMembrane, hSpecEq]
    simp [hoistPrivFrozen, hoistPrivFrozenWithBts, hoistScan, hoistScanStep, btOfNode, btOfOp,
      btOfPort, isPureNode, isPureOp, RvsdgNode.numOuts, BindingTime.isPreComputable, BindingTime.join,
      specializeRegion, specializeNode, foldSpecializedOp, mapPortsOp, specializePort,
      RvsdgRegion.nodes, hNe30, hNe70]
  · rw [compilePolicyMembrane, hSpecEq]
    simp [hoistPrivFrozen, hoistPrivFrozenWithBts, hoistScan, hoistScanStep, btOfNode, btOfOp,
      btOfPort, isPureNode, isPureOp, RvsdgNode.numOuts, BindingTime.isPreComputable, BindingTime.join,
      collectFrontierMem, collectFrontierPorts, collectFrontierPort, nodePorts, opPorts, pushUnique,
      specializeRegion, specializeNode, foldSpecializedOp, mapPortsOp, specializePort, hNe30, hNe70]
  · rw [compilePolicyMembrane, hSpecEq]
    simp [hoistPrivFrozen, hoistPrivFrozenWithBts, hoistScan, hoistScanStep, btOfNode, btOfOp,
      btOfPort, isPureNode, isPureOp, RvsdgNode.numOuts, BindingTime.isPreComputable, BindingTime.join,
      specializeRegion, specializeNode, foldSpecializedOp, mapPortsOp, specializePort,
      RvsdgRegion.nodes, hNe30, hNe70]
  · exact compilePolicyMembrane_eval_eq { valToIndex := Fp61.val } _ 1
      [Fp61.ofNat 3] [Fp61.ofNat 5] [Fp61.ofNat 2] rfl (fun r => (r, ⟨[]⟩)) []

#assert_std_axioms checkSlottedStep_sound checkEqSatCert_sound specializeRegion_eval_eq conjugateThetaNode_sound
  hoistPrivFrozenWithBts_eval_eq hoistPrivFrozen_eval_eq hoistPrivFrozen_preserves_linearity compilePolicyMembrane_cache_length compilePolicyMembrane_two_priv

end Dsig.Compiler
