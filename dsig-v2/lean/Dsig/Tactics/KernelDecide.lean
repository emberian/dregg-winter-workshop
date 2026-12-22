-- SPDX-License-Identifier: AGPL-3.0-or-later
import Lean

/-!
# `kernel_decide`

`kernel_decide` closes a goal `p` without free variables by giving the kernel the proof
`of_decide_eq_true (Eq.refl true) : p`, the proof `decide +kernel` gives it: the kernel evaluates
`decide p`, and no axiom enters beyond those of `p`'s `Decidable` instance.

The two differ when the kernel refuses. `decide +kernel` then explains the refusal by reducing the
`Decidable` instance a second time, in the elaborator (`Lean.Elab.Tactic.evalDecideCore`,
`doKernel`), and the command-line driver always renders that explanation. An instance the kernel
evaluates in milliseconds with its literal arithmetic, a compiled region's circuit on a lane's
words for one, takes the elaborator minutes and gigabytes: a canary of `PanZk.Zkvm.SemVmRefine`
whose witness no longer matched the region compiler ran eleven minutes and past 5 GB this way
(2026-12-21). `kernel_decide` reports the kernel's refusal and reduces nothing, so a wrong witness
costs what a right one does.
-/

namespace Dsig.Tactics.KernelDecide

open Lean Meta Elab Tactic

/-- `kernel_decide` proves a closed decidable proposition by the kernel's evaluation of `decide`.
A proposition the kernel does not evaluate to `true` is an error, at no further cost. -/
elab (name := kernelDecide) "kernel_decide" : tactic =>
  closeMainGoalUsing `kernel_decide fun expectedType _ => do
    let mut p ← instantiateMVars expectedType
    if p.hasFVar then
      p ← zetaReduce p
    if p.hasMVar || p.hasFVar then
      throwError "kernel_decide: the goal has free variables or metavariables{indentExpr p}"
    let pf ← mkDecideProof p
    let levelsInType := (collectLevelParams {} p).params
    let lemmaLevels := (← Term.getLevelNames).reverse.filter levelsInType.contains
    try
      -- synchronously, so that the kernel's refusal is an exception here
      let lemmaName ← withOptions (Elab.async.set · false) do
        mkAuxLemma lemmaLevels p pf
      return mkConst lemmaName (lemmaLevels.map .param)
    catch ex =>
      throwError "kernel_decide: the kernel does not evaluate `decide` of{indentExpr p}\nto `true`. \
        The proposition is false, or its `Decidable` instance does not reduce in the kernel; \
        nothing was reduced to tell which. The kernel's message:{indentD ex.toMessageData}"

end Dsig.Tactics.KernelDecide

/-! ## Self-tests -/

example : (2 : Nat) + 2 = 4 := by kernel_decide
example : ∀ i < 8, (i * i) % 2 = i % 2 := by kernel_decide
example : ([1, 2, 3].map (· + 1)).getD 2 0 = 4 := by kernel_decide

/-- info: refused -/
#guard_msgs in
open Lean Elab Tactic in
run_meta do
  let g ← Meta.mkFreshExprMVar (← Meta.mkEq (toExpr (2 + 2 : Nat)) (toExpr (5 : Nat)))
  let ok ← try
      discard <| (Term.TermElabM.run' (run g.mvarId! (evalTactic (← `(tactic| kernel_decide)))) : MetaM _)
      pure true
    catch _ => pure false
  logInfo (if ok then "accepted" else "refused")
