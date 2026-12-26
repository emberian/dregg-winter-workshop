-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.BinaryRouter

/-!
# Symbolic validation with checked slot reads

The BR01 emitter appends one destination per instruction. A source must
precede that destination. Here a missing operand stops the run, even when
substitution of slot zero would yield the expected expression.
-/

namespace Dsig.Piop.Router.Tape

open CommRingOps Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.Piop.Twist.FrobOneHot
set_option autoImplicit false

def checkedReplay : List Instr → List Expr → Option Expr
  | [], regs => regs.getLast?
  | i :: is, regs =>
    if l : i.lhs < regs.length then
      if r : i.rhs < regs.length then
        let op := if i.product then mul else add
        checkedReplay is (regs ++ [op regs[i.lhs] regs[i.rhs]])
      else none
    else none

def priorSlots : Nat → List Instr → Prop
  | _, [] => True
  | dst, i :: is => i.lhs < dst ∧ i.rhs < dst ∧ priorSlots (dst + 1) is

theorem checkedReplay_iff (code : List Instr) (regs : List Expr) (target : Expr)
    (nonempty : regs ≠ []) :
    checkedReplay code regs = some target ↔
      priorSlots regs.length code ∧ replay code regs = target := by
  induction code generalizing regs with
  | nil =>
    simp [checkedReplay, priorSlots, replay, List.getLastD_eq_getLast?, List.getLast?_eq_getLast nonempty]
  | cons i is ih =>
    by_cases l : i.lhs < regs.length
    · by_cases r : i.rhs < regs.length
      · simp [checkedReplay, priorSlots, replay, l, r, List.getD, ih]
      · simp [checkedReplay, priorSlots, l, r]
    · simp [checkedReplay, priorSlots, l]

def checkTape (ρ : Routing) (code : List Instr) : Bool :=
  let n := inputCount ρ
  decide (0 < code.length ∧ n + code.length ≤ 65536 ∧
    checkedReplay code ((List.range n).map Expr.input) = some (lower (template ρ)))

theorem checkTape_iff (ρ : Routing) (code : List Instr) :
    checkTape ρ code = true ↔ 0 < code.length ∧ inputCount ρ + code.length ≤ 65536 ∧
      priorSlots (inputCount ρ) code ∧ validated ρ code := by
  have h : ((List.range (inputCount ρ)).map Expr.input) ≠ [] := by
    intro e
    have := congrArg List.length e
    simp [inputCount] at this
  simp only [checkTape, decide_eq_true_eq, checkedReplay_iff _ _ _ h,
    List.length_map, List.length_range, validated]

theorem checkedTape_eq {F : Type} [LawfulField F] (h2 : Char2 F) (ρ : Routing) (code : List Instr)
    (checked : checkTape ρ code = true) (o u h : List F)
    (ho : o.length = 6) (hu : u.length = 6 + ρ.sourceVars) (hh : h.length = ρ.indexVars) :
    replay code (zero :: one :: (o ++ u ++ h)) = tableExt ρ.table (6 + ρ.sourceVars) o (u ++ h) :=
  validated_eq h2 ρ code ((checkTape_iff _ _).mp checked).2.2.2 o u h ho hu hh

/-- A reference to the destination in its own instruction has the same
defaulted replay as slot zero. The checked execution rejects it. -/
#tooth missing_operand_is_not_zero :
    let regs := [Expr.input 0, Expr.input 1]
    let good : List Instr := [⟨false, 0, 1⟩]
    let bad : List Instr := [⟨false, 2, 1⟩]
    replay good regs = replay bad regs ∧
      checkedReplay good regs = some (replay good regs) ∧ checkedReplay bad regs = none := by
  exact ⟨rfl, rfl, rfl⟩

#assert_std_axioms checkedReplay_iff checkTape_iff checkedTape_eq missing_operand_is_not_zero

end Dsig.Piop.Router.Tape
