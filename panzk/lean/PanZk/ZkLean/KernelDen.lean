-- SPDX-License-Identifier: AGPL-3.0-or-later
import Lean.Elab.Tactic
import PanZk.ZkLean.KernelPreludeModel

/-!
# PanZk.ZkLean.KernelDen — an exported body denotes the Lean definition, by going through both

`den`: a goal `V C ℓ ρ body σ t`, or that a term denotes a type, whose term `body` was exported from `t` is taken apart at the head of `body`: a variable, a constant, an
application, an abstraction, a connective or a recursor denotes what Lean writes the same way. An environment says how it reads the
recursors of its own types by adding to `den_rec`.
-/

namespace PanZk.ZkLean.KernelDen

open Lean Elab Tactic Meta
open PanZk.ZkLean.KernelModel PanZk.ZkLean.KernelPreludeModel

/-- A recursor with its motive and minor premises. -/
syntax "den_rec" : tactic
macro_rules | `(tactic| den_rec) => `(tactic| refine v_natRec (fun _ => ?_) ?_ ?_)
macro_rules | `(tactic| den_rec) => `(tactic| refine v_bitsRec (fun _ => ?_) ?_ ?_ ?_)

/-- Take one goal apart at the head of its term. -/
elab "den_step" : tactic => withMainContext do
  let g := (← instantiateMVars (← getMainTarget)).consumeMData
  let args := g.getAppArgs
  let isType := !g.getAppFn.isConstOf ``V
  unless g.getAppFn.isConstOf ``V || g.getAppFn.isConstOf ``H || g.getAppFn.isConstOf ``IsT do throwError "den: not about what a term denotes"
  -- the arguments start with the model's height, the model, the values, the levels and the free variables
  let some term := args[5]? | throwError "den: no term"
  let term ← whnfR term
  -- the head of the term's spine
  let mut head := term
  while head.isAppOfArity ``PanZk.ZkLean.Expr.app 2 do head ← whnfR head.appFn!.appArg!
  let c := if head.isAppOfArity ``PanZk.ZkLean.Expr.const 2 then (head.appFn!.appArg!.constName?.getD .anonymous) else .anonymous
  let step (t : TacticM (TSyntax `tactic)) : TacticM Unit := do evalTactic (← t)
  match term.getAppFn.constName with
  | ``PanZk.ZkLean.Expr.bvar => step `(tactic| exact v_var rfl)
  | ``PanZk.ZkLean.Expr.const => if isType then step `(tactic| exact h_const rfl (SetModel.nat_U _)) else step `(tactic| exact v_const rfl)
  | ``PanZk.ZkLean.Expr.sort => step `(tactic| (refine is_prop ?_; assumption))
  | ``PanZk.ZkLean.Expr.lam => step `(tactic| refine v_lam (h_ty (n := 1) ?_) fun _ => ?_)
  | ``PanZk.ZkLean.Expr.forallE =>
    if isType then step `(tactic| refine is_fn ?_ fun _ => ?_)
    else
      let .forallE _ A _ _ := args.back!.consumeMData | throwError "den: a product that is no product"
      if ← isProp A then step `(tactic| refine v_imp ?_ fun _ => ?_) else step `(tactic| refine v_all ?_ fun _ => ?_)
  | ``PanZk.ZkLean.Expr.app =>
    if c == ``PanZk.ZkLean.KernelPrelude.iEq then step `(tactic| refine v_eq ?_ ?_ ?_)
    else if c == ``PanZk.ZkLean.KernelPrelude.iAnd then step `(tactic| refine v_and ?_ ?_)
    else if c == ``PanZk.ZkLean.KernelPrelude.iExists then step `(tactic| refine v_ex ?_ ?_)
    else if c.toString.endsWith "Rec" then step `(tactic| first | den_rec | refine v_app ?_ ?_)
    else step `(tactic| refine v_app ?_ ?_)
  | _ => throwError "den: no rule for {term}"

macro "den" : tactic => `(tactic| repeat' den_step)

end PanZk.ZkLean.KernelDen
