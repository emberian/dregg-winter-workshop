import Lean

/-! Kernel-checked arithmetic and structural checks on security theorem statements. -/

namespace Hfhss

/-- Normalize the supplied modulus equation. Closed bounds use kernel arithmetic,
while bounds with variables go to the linear integer decision procedure. -/
macro "hfhss_bound" "[" eqn:term "]" : tactic =>
  `(tactic| (simp only [$eqn:term] at * <;> first | decide | omega))

open Lean Meta Elab Command in
def checkFalsifier (id : Syntax) (name : Name) : CommandElabM Unit := do
  let .thmInfo info ← getConstInfo name | throwErrorAt id "expected a theorem"
  for ax in ← collectAxioms name do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwErrorAt id "unexpected axiom {ax}"
  liftTermElabM <| forallTelescope info.type fun xs conclusion => do
    if conclusion.isConstOf ``True then throwErrorAt id "trivial conclusion"
    if let some (a, b) := conclusion.eqOrIff? then
      if a == b then throwErrorAt id "reflexive conclusion"
    for x in xs do
      if (← inferType x) == conclusion then throwErrorAt id "conclusion supplied as a premise"

open Lean Meta Elab Command in
/-- Check the transitive axiom set and common syntactic forms of vacuity.
Satisfiability of arbitrary hypotheses still requires a separate witness. -/
elab "#audit_hfhss_theorem " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let .thmInfo info ← getConstInfo n | throwErrorAt id "expected a theorem"
  for ax in ← collectAxioms n do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwErrorAt id "unexpected axiom {ax}"
  liftTermElabM <| forallTelescope info.type fun xs conclusion => do
    if conclusion.isConstOf ``True then throwErrorAt id "trivial conclusion"
    if let some (a, b) := conclusion.eqOrIff? then
      if a == b then throwErrorAt id "reflexive conclusion"
    let proof := (mkAppN info.value xs).headBeta
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then
        if ty.isConstOf ``False then throwErrorAt id "empty premise"
        if ty == conclusion then throwErrorAt id "conclusion supplied as a premise"
        if let some (_, a, b) := ty.ne? <|> ty.not?.bind Expr.eq? then
          if ← withoutModifyingState (isDefEq a b) then
            throwErrorAt id "reflexive disequality premise"
        unless proof.containsFVar x.fvarId! do throwErrorAt id "unused premise {ty}"

end Hfhss
