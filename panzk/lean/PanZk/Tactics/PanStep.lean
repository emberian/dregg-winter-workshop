import Lean
import PanZk.Pancake.Pan

/-!
# `PanZk.Tactics.PanStep` — tactics for proofs about Pancake's `Pan.evaluate`

Used in `PanZk.HolMeta.PanSemPort` and `PanZk.Compile.*`:

1. **`pan_step_err`**: `MetaM` goal-directed error-branch closer recognizing the three recurring
   shapes in Pancake totality/port/monotonicity proofs (`Pan.evaluate` totality existential,
   `Pan.evaluate` port `Except.ok` injection, and clock monotonicity `≤`).
2. **`pan_split_opt h : e as v`**: splits `e : Option _` into `none`/`some v` and immediately closes the
   `none` error branch via `pan_step_err`.
3. **`pan_split_word h : e as w`**: splits `e : Option Pan.Value` across `none`, `some (.Struct _)`,
   and `some (.Val (.Word w))`, immediately closing both error branches and exposing only `w : Word`.
4. **`pan_simp_heval_goal h`**: rewrites with `h` in the goal and in the hypothesis named `heval`.
5. **`pan_dec_lex`**: unified lexicographic termination tactic for `(s.clock, sizeOf p)` across
   `Pan.evaluate` and its port/totality theorems.

The lemmas `shapeEq_iff_eq`, `shapesEq_iff_eq`, `shapeEq_false_of_ne`, `shapeAndBool_true`/`_false` and
`shapeAndLe_true`/`_false` turn the boolean shape guards into propositions.
-/

namespace PanZk.Tactics.PanStep

open Lean Elab Tactic Meta
open PanZk.Pancake

/-! ## 1. Reusable reflection lemmas for Pancake guards -/

mutual
theorem shapeEq_iff_eq : (s1 s2 : Pan.Shape) → (Pan.shapeEq s1 s2 = true ↔ s1 = s2)
  | .One, .One => by simp [Pan.shapeEq]
  | .One, .Comb _ => by simp [Pan.shapeEq]
  | .Comb _, .One => by simp [Pan.shapeEq]
  | .Comb xs, .Comb ys => by
      simp only [Pan.shapeEq, Pan.Shape.Comb.injEq]
      exact shapesEq_iff_eq xs ys

theorem shapesEq_iff_eq : (xs ys : List Pan.Shape) → (Pan.shapesEq xs ys = true ↔ xs = ys)
  | [], [] => by simp [Pan.shapesEq]
  | [], _ :: _ => by simp [Pan.shapesEq]
  | _ :: _, [] => by simp [Pan.shapesEq]
  | x :: xs, y :: ys => by
      simp only [Pan.shapesEq, Bool.and_eq_true, List.cons.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(shapeEq_iff_eq x y).mp h1, (shapesEq_iff_eq xs ys).mp h2⟩,
        fun ⟨h1, h2⟩ => ⟨(shapeEq_iff_eq x y).mpr h1, (shapesEq_iff_eq xs ys).mpr h2⟩⟩
end

theorem shapeEq_false_of_ne {s1 s2 : Pan.Shape} (h : s1 ≠ s2) : Pan.shapeEq s1 s2 = false := by
  cases hq : Pan.shapeEq s1 s2
  · rfl
  · exact absurd ((shapeEq_iff_eq s1 s2).mp hq) h

theorem shapeAndBool_true {s1 s2 : Pan.Shape} {b : Bool}
    (h : s1 = s2 ∧ b = true) : (Pan.shapeEq s1 s2 && b) = true := by
  simp [(shapeEq_iff_eq s1 s2).mpr h.1, h.2]

theorem shapeAndBool_false {s1 s2 : Pan.Shape} {b : Bool}
    (h : ¬ (s1 = s2 ∧ b = true)) : (Pan.shapeEq s1 s2 && b) = false := by
  cases hq : Pan.shapeEq s1 s2 <;> cases b
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨(shapeEq_iff_eq s1 s2).mp hq, rfl⟩ h

theorem shapeAndLe_true {s1 s2 : Pan.Shape} {k m : Nat}
    (h : s1 = s2 ∧ k ≤ m) : (Pan.shapeEq s1 s2 && decide (k ≤ m)) = true := by
  simp [(shapeEq_iff_eq s1 s2).mpr h.1, h.2]

theorem shapeAndLe_false {s1 s2 : Pan.Shape} {k m : Nat}
    (h : ¬ (s1 = s2 ∧ k ≤ m)) : (Pan.shapeEq s1 s2 && decide (k ≤ m)) = false := by
  cases hq : Pan.shapeEq s1 s2 <;> cases hd : decide (k ≤ m)
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨(shapeEq_iff_eq s1 s2).mp hq, of_decide_eq_true hd⟩ h

/-! ## 2. Goal-directed `MetaM` error-branch closer (`pan_step_err`) -/

/-- Inspect the goal and local context to close standard Pancake error/base branches:
- `∃ r s1, ... ∧ s1.clock ≤ s.clock ∧ s1.code = s.code ∧ StateWF s1` (totality invariants);
- `... ≤ s.clock` (clock monotonicity);
- port-forward goals where `heval : .ok (some .Error, s) = .ok (r, s1)`. -/
elab "pan_step_err" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  -- Case 1: Clock monotonicity `... ≤ ...`
  if ty.isAppOf ``LE.le then
    evalTactic (← `(tactic| first | exact Nat.le_refl _ | omega))
    return
  -- Case 2: Existential totality/invariant goal `∃ r s1, ...`
  if ty.isAppOf ``Exists then
    let lctx ← getLCtx
    -- Find `s : PanState` and `hWF : StateWF s` in context
    let mut sIdent? : Option Ident := none
    let mut hwfIdent? : Option Ident := none
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let dty ← instantiateMVars decl.type
      if dty.isConstOf ``PanState then
        sIdent? := some (mkIdent decl.userName)
      if dty.getAppFn.isConst && dty.getAppFn.constName!.getString! == "StateWF" then
        hwfIdent? := some (mkIdent decl.userName)
    if let (some sId, some hwfId) := (sIdent?, hwfIdent?) then
      evalTactic (← `(tactic|
        first
        | exact ⟨some .Error, $sId, rfl, Nat.le_refl _, rfl, $hwfId⟩
        | exact ⟨some .Error, $sId, by simp [*], Nat.le_refl _, rfl, $hwfId⟩))
      return
  -- Case 3: Port-forward goal with `heval` hypothesis
  let lctx ← getLCtx
  if let some decl := lctx.findFromUserName? `heval then
    let hId := mkIdent decl.userName
    evalTactic (← `(tactic|
      (simp only [Except.ok.injEq, Prod.mk.injEq, *] at $hId:ident ⊢;
       first
       | (obtain ⟨rfl, rfl⟩ := $hId:ident; rfl)
       | (obtain ⟨h_r_tmp, h_s_tmp⟩ := $hId:ident; subst h_r_tmp; subst h_s_tmp; rfl)
       | rfl)))
    return
  -- Fallback: pure `rfl` / `simp [*]`
  evalTactic (← `(tactic| first | rfl | (simp only [*]; rfl)))

/-! ## 3. Structured `Option` and `Option Value` (`Word`) splitters -/

/-- Rewrite hypothesis `h` in `heval` (if present) and in the target goal, without rewriting `h`
itself into `True`! -/
private def simpAtGoalAndHeval (h : Ident) : TacticM Unit := withMainContext do
  let lctx ← getLCtx
  if let some decl := lctx.findFromUserName? `heval then
    let hevId := mkIdent decl.userName
    evalTactic (← `(tactic| try simp only [$h:term] at $hevId:ident ⊢))
  else
    evalTactic (← `(tactic| try simp only [$h:term]))

elab "pan_simp_heval_goal" h:ident : tactic => simpAtGoalAndHeval h

syntax "pan_split_opt" ident ":" term "as" ident : tactic

elab_rules : tactic
  | `(tactic| pan_split_opt $h:ident : $e:term as $v:ident) => focus do
    evalTactic (← `(tactic| cases $h:ident : $e))
    let gs ← getUnsolvedGoals
    match gs with
    | [gNone, gSome] =>
      setGoals [gNone]
      simpAtGoalAndHeval h
      evalTactic (← `(tactic| pan_step_err))
      let remNone ← getUnsolvedGoals
      setGoals [gSome]
      evalTactic (← `(tactic| rename_i $v:ident))
      simpAtGoalAndHeval h
      let remSome ← getUnsolvedGoals
      setGoals (remNone ++ remSome)
    | _ =>
      throwError "pan_split_opt: expected an `Option` scrutinee with 2 constructors"

syntax "pan_split_word" ident ":" term "as" ident : tactic

elab_rules : tactic
  | `(tactic| pan_split_word $h:ident : $e:term as $w:ident) => focus do
    evalTactic (← `(tactic| rcases $h:ident : $e with _ | ⟨⟨$w:ident⟩⟩ | _))
    let gs ← getUnsolvedGoals
    match gs with
    | [gNone, gWord, gStruct] =>
      setGoals [gNone]
      simpAtGoalAndHeval h
      evalTactic (← `(tactic| pan_step_err))
      let remNone ← getUnsolvedGoals
      setGoals [gStruct]
      simpAtGoalAndHeval h
      evalTactic (← `(tactic| pan_step_err))
      let remStruct ← getUnsolvedGoals
      setGoals [gWord]
      simpAtGoalAndHeval h
      let remWord ← getUnsolvedGoals
      setGoals (remNone ++ remStruct ++ remWord)
    | _ =>
      throwError "pan_split_word: expected `Option Pan.Value` scrutinee"

/-! ## 4. Unified lexicographic termination tactic (`pan_dec_lex`) -/

theorem lex_of_le_lt {a b c d : Nat} (h1 : a ≤ b) (h2 : c < d) :
    Prod.Lex (· < ·) (· < ·) (a, c) (b, d) := by
  rcases Nat.lt_or_eq_of_le h1 with h | rfl
  · exact .left _ _ h
  · exact .right _ h2

macro "pan_dec_lex" : tactic =>
  `(tactic| (
    all_goals simp_wf
    all_goals first
      | exact Prod.Lex.left _ _ (by assumption)
      | exact Prod.Lex.left _ _ (by simp only [Pan.setKVar]; assumption)
      | exact Prod.Lex.left _ _ (by simp only [Pan.decClock]; omega)
      | exact PanZk.Tactics.PanStep.lex_of_le_lt (by assumption) (by omega)
      | exact Prod.Lex.right _ (by (try split) <;> omega)
      | (left; simp only [Pan.setKVar]; assumption)
      | (simp only [Prod.lex_def, Pan.fixClock, Pan.decClock, Pan.setKVar, Nat.min_def];
         (try split) <;> simp_all <;> omega)))

end PanZk.Tactics.PanStep
