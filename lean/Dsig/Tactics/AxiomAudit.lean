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
non-core `Prop` predicate constant, abstract `Prop`/oracle parameter, non-core function/oracle term
nested inside core relations (`Eq`, `LE.le`, `LT.lt`, etc.), and `Type`-sorted structure hypothesis
carrying `Prop` or function/oracle fields (such as `U : Unmodelled`) appearing anywhere in the
theorem's premises (`pred_hyps`, inspected directly in `MetaM` without any docstring substring
magic).
-/

namespace Dsig.Tactics.AxiomAudit

open Lean Meta Elab Command

/-- The only axioms permitted in IACR / AFP-grade kernel-checked theorems. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Core logical, equality, order, divisibility, and membership predicates that represent standard
    mathematical relations rather than custom domain/literature assumptions. Their arguments are
    still traversed recursively so non-core functions/oracles nested inside `Eq`/`LE.le`/etc.
    (e.g. `arbitraryOracle x = true` or `oracleCost x ≤ 1`) are ALWAYS reported in `pred_hyps`. -/
def corePropPrimitives : List Name :=
  [ ``Eq, ``Ne, ``HEq, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt,
    ``Membership.mem, ``Dvd.dvd, ``List.Nodup, ``True, ``False ]

/-- Core Lean/Init/Std root namespaces whose value-level operations (arithmetic, boolean ops,
    containers, tuples) are not domain oracles, though their arguments are still traversed. -/
def coreTermRootNamespaces : List String :=
  [ "Nat", "Int", "Bool", "List", "Array", "Option", "Prod", "PProd", "Sum", "Fin",
    "UInt8", "UInt16", "UInt32", "UInt64", "USize", "BitVec", "String", "Char", "ByteArray",
    "Unit", "PUnit", "Empty", "Subtype", "Sigma", "PSigma", "Decidable", "BEq", "Ord", "Ordering",
    "OfNat", "HAdd", "HSub", "HMul", "HDiv", "HMod", "HPow", "HAppend", "HShiftLeft",
    "HShiftRight", "HAnd", "HOr", "HXor", "Add", "Sub", "Mul", "Div", "Mod", "Pow", "Neg",
    "Complement", "AndOp", "OrOp", "Xor", "ShiftLeft", "ShiftRight", "GetElem", "GetElem?",
    "Function", "Membership", "LE", "LT", "GE", "GT", "Dvd", "Ne", "Eq", "HEq", "And", "Or",
    "Not", "Iff", "Exists", "True", "False", "Rat" ]

/-- Core top-level term functions and standard arithmetic/field operations in `Dsig` whose head
    symbol is not itself an external oracle (their arguments are still traversed). -/
def coreTermConstants : List Name :=
  [ ``ite, ``dite, ``decide, ``cond, ``id, ``absurd, ``cast,
    ``of_decide_eq_true, ``of_decide_eq_false, ``decide_eq_true, ``decide_eq_false,
    ``Nat.cast, ``Int.ofNat, ``Int.negSucc, ``Int.natAbs, ``Int.toNat, ``Bool.toNat ]

/-- Core `Dsig` algebraic / numeric value-level prefixes (not domain oracles). -/
def coreDsigAlgebraPrefixes : List String :=
  [ "Dsig.Piop.CommRingOps.", "Dsig.Piop.Fp61.", "Dsig.ConcreteSecurity.Frac." ]

/-- Core `Type`-sorted value-wrapper structures whose invariant fields (e.g. `< p61`, `0 < den`)
    are pure numeric representation invariants rather than hidden oracle/assumption bundles. -/
def coreValueWrapperStructs : List Name :=
  [ ``Fin, ``BitVec, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
    ``Char, ``String, ``Array, ``ByteArray, ``Subtype, ``Prod, ``PProd, ``Sigma, ``PSigma,
    `Dsig.Piop.Fp61, `Dsig.ConcreteSecurity.Frac, `Dsig.Piop.Ext5, `Dsig.Piop.BinExt ]

/-- Check whether `cName` is a benign core term operator (standard constructor, Lean/Std core op,
    or basic algebraic ring/field arithmetic) rather than a domain function/oracle. `axiom` and
    `opaque` constants are NEVER considered benign. -/
private def isCoreTermConst (env : Environment) (cName : Name) : Bool :=
  match env.find? cName with
  | some (.axiomInfo _) | some (.opaqueInfo _) => false
  | some (.ctorInfo _) => true
  | _ =>
    if coreTermConstants.contains cName then
      true
    else
      let s := toString (privateToUserName cName)
      let root := match s.splitOn "." with | r :: _ => r | [] => ""
      coreTermRootNamespaces.contains root ||
        coreDsigAlgebraPrefixes.any fun pfx => s.startsWith pfx

/-- Recursively split a `Prop` expression on `And` into its atomic conjuncts. -/
private partial def splitConj (e : Expr) : MetaM (List Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``And 2 then
    let lhs ← splitConj e.appFn!.appArg!
    let rhs ← splitConj e.appArg!
    return lhs ++ rhs
  return [e]

mutual

/-- Traverse a value-level term nested inside a `Prop` premise (e.g. arguments of `Eq`, `LE.le`,
    `LT.lt`, `decide`, `ite`) and surface:
    * any nested `Prop` sub-expression (via `collectPropPredicates`),
    * any non-core function application / `opaque` / `axiom` constant (e.g. `arbitraryOracle x`),
    * any top-level theorem parameter applied as a function/oracle (`param:oracle`),
    * any projection on a non-core oracle structure. -/
private partial def collectTermOracles (topFVars : Array FVarId) (e : Expr) : MetaM (Array String) := do
  let e := e.consumeMData
  if ← isProp e then
    return ← collectPropPredicates topFVars e
  if (← isType e) || e.isSort then
    return #[]
  match e with
  | .lam n dom body bi =>
    withLocalDecl n bi dom fun fvar =>
      collectTermOracles topFVars (body.instantiate1 fvar)
  | .letE n ty val body _ =>
    let acc1 ← collectTermOracles topFVars val
    let acc2 ← withLetDecl n ty val fun fvar =>
      collectTermOracles topFVars (body.instantiate1 fvar)
    return acc1 ++ acc2
  | .proj sName _ s =>
    let env ← getEnv
    let mut acc ← collectTermOracles topFVars s
    if !Lean.isClass env sName && !coreValueWrapperStructs.contains sName then
      if let some sinfo := Lean.getStructureInfo? env sName then
        -- Check whether the projected field has function or Prop type
        let ty ← inferType e
        if (← isProp ty) || ty.isForall then
          acc := acc.push s!"struct:{privateToUserName sName}"
        let _ := sinfo
    return acc
  | _ =>
    let env ← getEnv
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    let mut acc : Array String := #[]
    if fn.isConst then
      let cName := fn.constName!
      if !isCoreTermConst env cName then
        let isOpaqueOrAx := match env.find? cName with
          | some (.axiomInfo _) | some (.opaqueInfo _) => true
          | _ => false
        let isPlainDataProj : Bool ← match env.getProjectionFnInfo? cName with
          | some _ => do
            let eTy ← inferType e
            let eTyWhnf ← whnfR eTy
            pure (!(← isProp eTyWhnf) && !eTyWhnf.isForall)
          | none => pure false
        -- Report any applied non-core function/predicate or any opaque/axiom constant
        -- (skipping plain non-function, non-Prop data field projections like `s.val` or `c.point`)
        let hasValueArg ← args.anyM fun a => do
          let aTy ← inferType a
          return !(← isType a) && !a.isSort && !(← isProof a) && !(Lean.isClass env aTy.getAppFn.constName)
        if isOpaqueOrAx || (hasValueArg && !isPlainDataProj) then
          acc := acc.push (toString (privateToUserName cName))
    else if fn.isFVar then
      if args.size > 0 && topFVars.contains fn.fvarId! then
        let ldecl ← fn.fvarId!.getDecl
        if !ldecl.binderInfo.isInstImplicit then
          acc := acc.push s!"param:{ldecl.userName}"
    -- Recurse into all non-type, non-instance, non-proof arguments (plus any Prop argument)
    let fnTy ← inferType fn
    let bInfos ← forallBoundedTelescope fnTy args.size fun bvars _ =>
      bvars.mapM fun bv => return (← bv.fvarId!.getDecl).binderInfo
    for i in [:args.size] do
      let a := args[i]!
      let bi := bInfos.getD i .default
      if bi.isInstImplicit then
        continue
      if ← isProp a then
        acc := acc ++ (← collectPropPredicates topFVars a)
      else if !(← isType a) && !a.isSort && !(← isProof a) then
        acc := acc ++ (← collectTermOracles topFVars a)
    return acc

/-- Recursively inspect a `Prop`-typed premise in `MetaM` (descending under `∀`, `∃`, `let`,
    `∧`, `∨`, `¬`, `↔`, AND into the arguments of `Eq`/`LE.le`/other `corePropPrimitives`) and
    collect every non-core `Prop` predicate constant, non-core term oracle, and abstract
    `Prop`/predicate/oracle parameter (no docstring substring lookup!). -/
private partial def collectPropPredicates (topFVars : Array FVarId) (e : Expr) : MetaM (Array String) := do
  let e := e.consumeMData
  match e with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun fvar => do
      let mut acc : Array String := #[]
      if ← isProp dom then
        acc := acc ++ (← collectPropPredicates topFVars dom)
      acc := acc ++ (← collectPropPredicates topFVars (body.instantiate1 fvar))
      return acc
  | .letE n ty val body _ =>
    let acc1 ← collectTermOracles topFVars val
    let acc2 ← withLetDecl n ty val fun fvar =>
      collectPropPredicates topFVars (body.instantiate1 fvar)
    return acc1 ++ acc2
  | _ =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if (fn.isConstOf ``And || fn.isConstOf ``Or || fn.isConstOf ``Iff) && args.size == 2 then
      return (← collectPropPredicates topFVars args[0]!) ++ (← collectPropPredicates topFVars args[1]!)
    else if fn.isConstOf ``Not && args.size == 1 then
      return ← collectPropPredicates topFVars args[0]!
    else if fn.isConstOf ``Exists && args.size == 2 then
      lambdaTelescope args[1]! fun _ body => collectPropPredicates topFVars body
    else if fn.isConst then
      let cName := fn.constName!
      let mut acc : Array String := #[]
      if !corePropPrimitives.contains cName then
        acc := acc.push (toString (privateToUserName cName))
      -- Always traverse arguments (especially for `Eq`, `LE.le`, `LT.lt`, etc. so
      -- `arbitraryOracle x = true` and `oracleBound x ≤ 1` are never hidden!).
      let fnTy ← inferType fn
      let bInfos ← forallBoundedTelescope fnTy args.size fun bvars _ =>
        bvars.mapM fun bv => return (← bv.fvarId!.getDecl).binderInfo
      for i in [:args.size] do
        let a := args[i]!
        let bi := bInfos.getD i .default
        if bi.isInstImplicit then
          continue
        if ← isProp a then
          acc := acc ++ (← collectPropPredicates topFVars a)
        else if !(← isType a) && !a.isSort && !(← isProof a) then
          acc := acc ++ (← collectTermOracles topFVars a)
      return acc
    else if fn.isFVar then
      let mut acc : Array String := #[]
      let ldecl ← fn.fvarId!.getDecl
      if topFVars.contains fn.fvarId! || args.isEmpty then
        acc := acc.push s!"param:{ldecl.userName}"
      for a in args do
        if ← isProp a then
          acc := acc ++ (← collectPropPredicates topFVars a)
        else if !(← isType a) && !a.isSort && !(← isProof a) then
          acc := acc ++ (← collectTermOracles topFVars a)
      return acc
    else
      return #[]

end

/-- Recursively inspect a non-typeclass structure hypothesis `x : xTy` (both `Type`-sorted and
    `Prop`-sorted, up to bounded depth `fuel`) for hidden `Prop` fields, function/oracle fields,
    nested structures, or embedded `False` fields. -/
private def inspectStructAux : Nat → Name → Array FVarId → Expr → Expr → Name → MetaM (Array String)
  | 0, _, _, _, _, _ => return #[]
  | fuel + 1, declName, topFVars, x, xTy, binderName => do
    let env ← getEnv
    let xTyWhnf ← whnfR xTy
    let tyFn := xTyWhnf.getAppFn.consumeMData
    if !tyFn.isConst then
      return #[]
    let sName := tyFn.constName!
    if Lean.isClass env sName || coreValueWrapperStructs.contains sName then
      return #[]
    let some sinfo := Lean.getStructureInfo? env sName
      | return #[]
    let mut hasPropOrOracle := false
    let mut acc : Array String := #[]
    for fi in sinfo.fieldInfo do
      let proj ← mkProjection x fi.fieldName
      let fTy ← inferType proj
      if ← isProp fTy then
        hasPropOrOracle := true
        for atom in ← splitConj fTy do
          if ← isDefEq atom (mkConst ``False) then
            throwError "[IACR-AUDIT FAIL] {declName}: vacuous structure premise `{binderName}` ({privateToUserName sName}) has `False` field `{fi.fieldName}`"
        acc := acc ++ (← collectPropPredicates topFVars fTy)
        let sub ← inspectStructAux fuel declName topFVars proj fTy binderName
        acc := acc ++ sub
      else
        let fTyWhnf ← whnfR fTy
        if fTyWhnf.isForall then
          hasPropOrOracle := true
        let sub ← inspectStructAux fuel declName topFVars proj fTy binderName
        if !sub.isEmpty then
          hasPropOrOracle := true
          acc := acc ++ sub
    if hasPropOrOracle then
      acc := acc.push s!"struct:{privateToUserName sName}"
    return acc

/-- Inspect a non-typeclass structure hypothesis `x : xTy` (whether `Type`-sorted or `Prop`-sorted)
    recursively for hidden `Prop` fields, oracle/function fields, and embedded `False` fields. -/
private def inspectTypeStructHyp (declName : Name) (topFVars : Array FVarId)
    (x : Expr) (xTy : Expr) : MetaM (Array String) := do
  let ldecl ← x.fvarId!.getDecl
  if ldecl.binderInfo.isInstImplicit then
    return #[]
  inspectStructAux 8 declName topFVars x xTy ldecl.userName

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
    let topFVars : Array FVarId := xs.map (·.fvarId!)
    for x in xs do
      let xTy ← inferType x
      if ← isProp xTy then
        propCount := propCount + 1
        predHyps := predHyps ++ (← collectPropPredicates topFVars xTy)
        for atom in ← splitConj xTy do
          if ← isDefEq atom (mkConst ``False) then
            throwError "[IACR-AUDIT FAIL] {declName}: vacuous premise contains `False`"
          premAtoms := premAtoms.push atom
        -- Also inspect `Prop`-sorted structure premises recursively and retain their `predHyps`
        predHyps := predHyps ++ (← inspectTypeStructHyp declName topFVars x xTy)
      else
        predHyps := predHyps ++ (← inspectTypeStructHyp declName topFVars x xTy)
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

private def arbitraryOracle (n : Nat) : Bool := n == 7

private theorem sample_bool_eq_oracle_hyp (n : Nat)
    (horacle : arbitraryOracle n = true) : n + 1 = 8 := by
  simp [arbitraryOracle] at horacle
  omega

/-- info: [IACR-AUDIT PASS] Dsig.Tactics.AxiomAudit.sample_bool_eq_oracle_hyp | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Tactics.AxiomAudit.arbitraryOracle] -/
#guard_msgs in
#audit_iacr_theorem sample_bool_eq_oracle_hyp

private def oracleCost (n : Nat) : Nat := n + 1

private theorem sample_le_oracle_hyp (n : Nat) (h : oracleCost n ≤ 3) : n ≤ 2 := by
  unfold oracleCost at h; omega

/-- info: [IACR-AUDIT PASS] Dsig.Tactics.AxiomAudit.sample_le_oracle_hyp | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Tactics.AxiomAudit.oracleCost] -/
#guard_msgs in
#audit_iacr_theorem sample_le_oracle_hyp

private theorem sample_param_bool_oracle_hyp (oracle : Nat → Bool) (n : Nat)
    (h : oracle n = true) : (if oracle n then 1 else 0) = 1 := by
  rw [h]; rfl

/-- info: [IACR-AUDIT PASS] Dsig.Tactics.AxiomAudit.sample_param_bool_oracle_hyp | axioms: [none] | vacuity: clean | prop_hyps: 1 | pred_hyps: [param:oracle] -/
#guard_msgs in
#audit_iacr_theorem sample_param_bool_oracle_hyp

private structure SampleOracleRecord where
  score : Nat → Nat

private theorem sample_type_oracle_struct_hyp (U : SampleOracleRecord) (n : Nat) :
    U.score n + 0 = U.score n := Nat.add_zero _

/-- info: [IACR-AUDIT PASS] Dsig.Tactics.AxiomAudit.sample_type_oracle_struct_hyp | axioms: [none] | vacuity: clean | prop_hyps: 0 | pred_hyps: [struct:Dsig.Tactics.AxiomAudit.SampleOracleRecord] -/
#guard_msgs in
#audit_iacr_theorem sample_type_oracle_struct_hyp

private structure SamplePropBundle where
  val : Nat
  witness : arbitraryOracle val = true

private theorem sample_type_prop_struct_hyp (B : SamplePropBundle) : B.val + 1 = 8 := by
  have h := B.witness
  simp [arbitraryOracle] at h
  omega

/-- info: [IACR-AUDIT PASS] Dsig.Tactics.AxiomAudit.sample_type_prop_struct_hyp | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [Dsig.Tactics.AxiomAudit.arbitraryOracle, struct:Dsig.Tactics.AxiomAudit.SamplePropBundle] -/
#guard_msgs in
#audit_iacr_theorem sample_type_prop_struct_hyp

private structure SampleFalseBundle : Type where
  tag : Nat
  absurdField : False

private theorem vacuous_type_false_struct (B : SampleFalseBundle) : 0 = 1 :=
  False.elim B.absurdField

/-- error: [IACR-AUDIT FAIL] Dsig.Tactics.AxiomAudit.vacuous_type_false_struct: vacuous structure premise `B` (Dsig.Tactics.AxiomAudit.SampleFalseBundle) has `False` field `absurdField` -/
#guard_msgs (error) in
#audit_iacr_theorem vacuous_type_false_struct

private structure SamplePropStruct (n : Nat) : Prop where
  holds : arbitraryOracle n = true

private theorem sample_prop_struct_hyp (n : Nat) (h : SamplePropStruct n) : n + 1 = 8 := by
  have hw := h.holds
  simp [arbitraryOracle] at hw
  omega

/-- info: [IACR-AUDIT PASS] Dsig.Tactics.AxiomAudit.sample_prop_struct_hyp | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Tactics.AxiomAudit.SamplePropStruct, Dsig.Tactics.AxiomAudit.arbitraryOracle, struct:Dsig.Tactics.AxiomAudit.SamplePropStruct] -/
#guard_msgs in
#audit_iacr_theorem sample_prop_struct_hyp

private structure SampleNestedFalse : Type where
  inner : SampleFalseBundle

private theorem vacuous_nested_false_struct (N : SampleNestedFalse) : 0 = 1 :=
  False.elim N.inner.absurdField

/-- error: [IACR-AUDIT FAIL] Dsig.Tactics.AxiomAudit.vacuous_nested_false_struct: vacuous structure premise `N` (Dsig.Tactics.AxiomAudit.SampleFalseBundle) has `False` field `absurdField` -/
#guard_msgs (error) in
#audit_iacr_theorem vacuous_nested_false_struct

end SelfTests

end Dsig.Tactics.AxiomAudit
