import Lean

/-!
# `Dsig.Tactics.AxiomAudit` — Compile-Time IACR Theorem Auditor (`#audit_iacr_theorem`)

Kernel-environment metaprogramming audit command (`MetaM` / `CommandElabM`) that inspects any
theorem declaration in Lean's compiled environment and hard-fails if:

1. The declaration is not a kernel theorem (`.thmInfo`), e.g. a bare `axiom` or `opaque`.
2. Its transitive axiom dependencies (`Lean.collectAxioms`) contain:
   * `sorryAx` (incomplete proof),
   * `Lean.ofReduceBool` or `Lean.trustCompiler` (`native_decide` / untrusted compiler execution),
   * any non-standard axiom outside `{propext, Classical.choice, Quot.sound}`.
3. Its statement or proof term exhibits **`P → P` vacuity / tautological triviality**:
   * conclusion is definitionally `True`,
   * any premise (or conjunct of a premise) is definitionally `False`,
   * conclusion (or every conjunct of a conjunctive conclusion) is definitionally equal to a
     premise (or premise conjunct),
   * proof body (after stripping binders) directly returns a premise free variable or projection
     (`fun ... h => h`, `fun ... h => h.1`, `True.intro`).

Passing theorems emit a deterministic single-line certificate (pinnable via `#guard_msgs`)
reporting exact sorted axioms, the total count of `Prop`-typed premises (`prop_hyps`), and EVERY
non-core `Prop`-valued predicate constant or abstract `Prop`/predicate parameter appearing anywhere
inside those premises (`pred_hyps`, inspected directly in `MetaM` without any docstring substring
magic).
-/

namespace Dsig.Tactics.AxiomAudit

open Lean Meta Elab Command

/-- The only axioms permitted in IACR / AFP-grade kernel-checked theorems. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Core logical, equality, order, divisibility, and membership predicates that represent standard
    mathematical relations rather than custom domain/literature assumptions. Everything else in a
    `Prop`-typed premise (including docstring-free custom predicates, predicates hidden under
    `∀`/`∃`/`¬`/`∧`/`∨`/`↔`, and free `Prop`/predicate variables) is reported in `pred_hyps`. -/
def corePropPrimitives : List Name :=
  [ ``Eq, ``Ne, ``HEq, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt,
    ``Membership.mem, ``Dvd.dvd, ``List.Nodup, ``True, ``False ]

/-- Recursively split a `Prop` expression on `And` into its atomic conjuncts. -/
private partial def splitConj (e : Expr) : MetaM (List Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``And 2 then
    let lhs ← splitConj e.appFn!.appArg!
    let rhs ← splitConj e.appArg!
    return lhs ++ rhs
  return [e]

/-- Recursively inspect a `Prop`-typed premise in `MetaM` (descending under `∀`, `∃`, `let`,
    `∧`, `∨`, `¬`, `↔`) and collect every non-core `Prop` predicate constant and every abstract
    `Prop`/predicate free variable (no docstring substring lookup!). -/
private partial def collectPropPredicates (e : Expr) : MetaM (Array String) := do
  let e := e.consumeMData
  match e with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun fvar => do
      let mut acc : Array String := #[]
      if ← isProp dom then
        acc := acc ++ (← collectPropPredicates dom)
      acc := acc ++ (← collectPropPredicates (body.instantiate1 fvar))
      return acc
  | .letE n ty val body _ =>
    withLetDecl n ty val fun fvar =>
      collectPropPredicates (body.instantiate1 fvar)
  | _ =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if (fn.isConstOf ``And || fn.isConstOf ``Or || fn.isConstOf ``Iff) && args.size == 2 then
      return (← collectPropPredicates args[0]!) ++ (← collectPropPredicates args[1]!)
    else if fn.isConstOf ``Not && args.size == 1 then
      return ← collectPropPredicates args[0]!
    else if fn.isConstOf ``Exists && args.size == 2 then
      lambdaTelescope args[1]! fun _ body => collectPropPredicates body
    else if fn.isConst then
      let cName := fn.constName!
      if corePropPrimitives.contains cName then
        return #[]
      else
        return #[toString (privateToUserName cName)]
    else if fn.isFVar then
      let ldecl ← fn.fvarId!.getDecl
      return #[s!"param:{ldecl.userName}"]
    else
      return #[]

/-- Deduplicate and sort a list of strings deterministically. -/
private def sortDedup (xs : Array String) : List String :=
  let sorted := xs.qsort (· < ·) |>.toList
  sorted.eraseDups

/-- Check whether `e` is literally one of `propFVars` or a chain of `And.left`/`And.right`
    projections on one of `propFVars`. -/
private partial def isDirectHypProjection (propFVars : Array FVarId) (e : Expr) : Bool :=
  let e := e.consumeMData
  match e with
  | .fvar fid => propFVars.contains fid
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if (fn.isConstOf ``And.left || fn.isConstOf ``And.right) && args.size == 3 then
      isDirectHypProjection propFVars args[2]!
    else if fn.isConstOf ``True.intro then
      true
    else
      false

/-- Strip leading lambda / let binders of a proof term and check for trivial `fun ... h => h`
    proof bodies (without unfolding definitions). -/
private def checkProofTermNotTrivial (declName : Name) (val : Expr) : MetaM Unit := do
  lambdaTelescope val fun xs body => do
    let mut propFVars : Array FVarId := #[]
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then
        propFVars := propFVars.push x.fvarId!
    if isDirectHypProjection propFVars body then
      throwError "[IACR-AUDIT FAIL] {declName}: vacuous proof body directly returns a hypothesis or `True.intro`"

/-- Check whether a theorem's type is vacuous (`True`, `False → _`, `P → P`, `A ∧ P → P`, etc.)
    and collect the total count of `Prop` premises plus all non-core `Prop` predicates / abstract
    `Prop` parameters appearing inside any `Prop` premise. -/
private def checkTypeVacuityAndHyps (declName : Name) (ty : Expr) : MetaM (Nat × List String) :=
  withTransparency .reducible do
  forallTelescope ty fun xs concl => do
    let conclWhnf ← whnfR concl
    if ← isDefEq conclWhnf (mkConst ``True) then
      throwError "[IACR-AUDIT FAIL] {declName}: vacuous conclusion is `True`"
    let mut premAtoms : Array Expr := #[]
    let mut propCount : Nat := 0
    let mut predHyps : Array String := #[]
    for x in xs do
      let xTy ← inferType x
      if ← isProp xTy then
        propCount := propCount + 1
        predHyps := predHyps ++ (← collectPropPredicates xTy)
        for atom in ← splitConj xTy do
          if ← isDefEq atom (mkConst ``False) then
            throwError "[IACR-AUDIT FAIL] {declName}: vacuous premise contains `False`"
          premAtoms := premAtoms.push atom
    -- Check direct conclusion match (`P → P` or `A ∧ P → P`)
    for p in premAtoms do
      if ← isDefEq p concl then
        throwError "[IACR-AUDIT FAIL] {declName}: vacuous `P → P` theorem (conclusion `{concl}` matches premise `{p}`)"
    -- Check conjunctive conclusion where every conjunct is directly in premises
    let conclAtoms ← splitConj concl
    if conclAtoms.length > 1 then
      let mut allMatched := true
      for c in conclAtoms do
        let mut matched := false
        for p in premAtoms do
          if ← isDefEq p c then
            matched := true
            break
        if !matched then
          allMatched := false
          break
      if allMatched then
        throwError "[IACR-AUDIT FAIL] {declName}: vacuous conjunctive theorem (every conjunct of `{concl}` already appears in premises)"
    return (propCount, sortDedup predHyps)

/-- Run full IACR kernel + axiom + vacuity + `Prop`-hypothesis audit on declaration `name`. -/
def auditTheorem (name : Name) : MetaM String := do
  let disp := privateToUserName name
  let info ← getConstInfo name
  let .thmInfo thmVal := info
    | throwError "[IACR-AUDIT FAIL] {disp}: expected a kernel theorem (`.thmInfo`), not an axiom/opaque/definition"
  let axioms := (← collectAxioms name).toList
  if axioms.contains ``sorryAx then
    throwError "[IACR-AUDIT FAIL] {disp}: depends on `sorryAx` (incomplete proof)"
  if axioms.contains `Lean.ofReduceBool || axioms.contains `Lean.trustCompiler then
    throwError "[IACR-AUDIT FAIL] {disp}: depends on compiler-trust axiom (`native_decide` / `Lean.ofReduceBool`)"
  let bad := axioms.filter fun a => !standardAxioms.contains a
  unless bad.isEmpty do
    throwError "[IACR-AUDIT FAIL] {disp}: depends on non-standard axioms {bad}"
  checkProofTermNotTrivial disp thmVal.value
  let (propCount, preds) ← checkTypeVacuityAndHyps disp thmVal.type
  let axSorted := (axioms.map toString).toArray.qsort (· < ·) |>.toList
  let axStr := if axSorted.isEmpty then "none" else ", ".intercalate axSorted
  let predStr := if preds.isEmpty then "none" else ", ".intercalate preds
  return s!"[IACR-AUDIT PASS] {disp} | axioms: [{axStr}] | vacuity: clean | prop_hyps: {propCount} | pred_hyps: [{predStr}]"

/-- Audit a single theorem for zero `sorryAx`, zero `Lean.ofReduceBool`, standard axioms only,
    non-vacuity (`P → P` rejection), and full `Prop`-hypothesis visibility. -/
elab "#audit_iacr_theorem " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let msg ← liftTermElabM <| auditTheorem name
  logInfo msg

/-- Audit a list of theorems in one command (pinnable as a block with `#guard_msgs`). -/
elab "#audit_iacr_theorems " "[" ids:ident,* "]" : command => do
  let mut lines : Array String := #[]
  for id in ids.getElems do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let msg ← liftTermElabM <| auditTheorem name
    lines := lines.push msg
  logInfo ("\n".intercalate lines.toList)

/-! ## Self-tests: genuine theorem passes; vacuous / `False` / `True` / `sorry` / `native_decide` fail;
    docstring-free and quantified `Prop` predicates are reported unconditionally -/

section SelfTests

private theorem sample_nonvacuous_add_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b

/-- info: [IACR-AUDIT PASS] Dsig.Tactics.AxiomAudit.sample_nonvacuous_add_comm | axioms: [none] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none] -/
#guard_msgs in
#audit_iacr_theorem sample_nonvacuous_add_comm

private def UndocumentedExternalRel (n : Nat) : Prop := n = 7

private theorem sample_undocumented_quantified_hyp (n : Nat) (Q : Prop)
    (hrel : ∀ _ : Unit, UndocumentedExternalRel n) (_hQ : ¬ Q) : n + 1 = 8 := by
  have h : n = 7 := hrel ()
  rw [h]

/-- info: [IACR-AUDIT PASS] Dsig.Tactics.AxiomAudit.sample_undocumented_quantified_hyp | axioms: [none] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.Tactics.AxiomAudit.UndocumentedExternalRel, param:Q] -/
#guard_msgs in
#audit_iacr_theorem sample_undocumented_quantified_hyp

private theorem vacuous_p_to_p (P : Prop) (h : P) : P := h

/-- error: [IACR-AUDIT FAIL] Dsig.Tactics.AxiomAudit.vacuous_p_to_p: vacuous proof body directly returns a hypothesis or `True.intro` -/
#guard_msgs (error) in
#audit_iacr_theorem vacuous_p_to_p

private theorem vacuous_disguised_p_to_p (P : Prop) (h : P) : P := by
  have h1 : P ∧ P := ⟨h, h⟩
  exact h1.1

/-- error: [IACR-AUDIT FAIL] Dsig.Tactics.AxiomAudit.vacuous_disguised_p_to_p: vacuous `P → P` theorem (conclusion `P` matches premise `P`) -/
#guard_msgs (error) in
#audit_iacr_theorem vacuous_disguised_p_to_p

private theorem vacuous_conj_extract (A P : Prop) (h : A ∧ P) : P := by
  cases h with
  | intro _ hp => exact hp

/-- error: [IACR-AUDIT FAIL] Dsig.Tactics.AxiomAudit.vacuous_conj_extract: vacuous `P → P` theorem (conclusion `P` matches premise `P`) -/
#guard_msgs (error) in
#audit_iacr_theorem vacuous_conj_extract

private theorem vacuous_true_concl (n : Nat) : True := by
  have _ := n
  trivial

/-- error: [IACR-AUDIT FAIL] Dsig.Tactics.AxiomAudit.vacuous_true_concl: vacuous conclusion is `True` -/
#guard_msgs (error) in
#audit_iacr_theorem vacuous_true_concl

private theorem vacuous_false_hyp (P : Prop) (hf : False) : P := False.elim hf

/-- error: [IACR-AUDIT FAIL] Dsig.Tactics.AxiomAudit.vacuous_false_hyp: vacuous premise contains `False` -/
#guard_msgs (error) in
#audit_iacr_theorem vacuous_false_hyp

private def not_a_theorem : Nat := 42

/-- error: [IACR-AUDIT FAIL] Dsig.Tactics.AxiomAudit.not_a_theorem: expected a kernel theorem (`.thmInfo`), not an axiom/opaque/definition -/
#guard_msgs (error) in
#audit_iacr_theorem not_a_theorem

end SelfTests

end Dsig.Tactics.AxiomAudit
