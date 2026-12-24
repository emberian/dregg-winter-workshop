/-
Mechanical `MetaM` Artifact-to-Semantics Soundness Gate (`scripts/lean_artifact_gate/ArtifactGate.lean`).

Eliminates "Theatre of Teeth" (proving standalone helper functions while leaving the actual emitted
`SemBook` / `SlabCircuit` / `WordCircuit` artifact unverified) by inspecting compiled `.olean`
constants directly in Lean 4 `MetaM` (zero regex parsing!):

1. Usage on built packages:
     lake env lean --run <repo>/scripts/lean_artifact_gate/ArtifactGate.lean \
       <Module1,Module2,...> <thm1:artifactConst1:targetConst1> [...]

2. Built-in kernel self-test (verifies positive soundness theorems pass AND "Theatre of Teeth"
   disconnected helper lemmas, `P -> P` tautologies, reversed implications, `sorryAx` theorems,
   and non-theorem `def`s are CAUGHT AND REJECTED):
     lake env lean --run <repo>/scripts/lean_artifact_gate/ArtifactGate.lean --self-test
-/
module
import Lean
import all Lean.Util.CollectAxioms

open Lean Meta

def allowedAxioms : NameSet := NameSet.empty
  |>.insert ``propext
  |>.insert ``Classical.choice
  |>.insert ``Quot.sound

/-- Check whether `target` appears as a constant anywhere inside `e`. -/
def hasConstRaw (target : Name) (e : Expr) : Bool :=
  (e.find? fun sub => sub.isConstOf target).isSome

/-- Unfold at most one `abbrev` (reducible definition) at the head of `e`, or one layer under
standard logical connectives (`Not`, `And`, `Or`, `Exists`, `Nonempty`), without arbitrary delta
expansion. -/
partial def unfoldOneAbbrevLayer (e : Expr) (fuel : Nat := 3) : MetaM (Array Expr) := do
  let e ← zetaReduce (← instantiateMVars e)
  let mut candidates : Array Expr := #[e]
  if let some u ← withTransparency .reducible (unfoldDefinition? e) then
    let u' ← zetaReduce u
    candidates := candidates.push u'
  if fuel > 0 then
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``And || fn.isConstOf ``Or || fn.isConstOf ``Not || fn.isConstOf ``Nonempty then
      for arg in args do
        let sub ← unfoldOneAbbrevLayer arg (fuel - 1)
        candidates := candidates ++ sub
    else if fn.isConstOf ``Exists && args.size == 2 then
      let pred := args[1]!
      let sub ← lambdaTelescope pred fun _ body => unfoldOneAbbrevLayer body (fuel - 1)
      candidates := candidates ++ sub
  return candidates

/-- True iff `target` occurs in `e` directly (after `zetaReduce`, which drops unused `let`s!)
or after unfolding at most 1 top-level `abbrev` layer. -/
def mentionsConst (target : Name) (e : Expr) : MetaM Bool := do
  let cands ← unfoldOneAbbrevLayer e
  return cands.any (hasConstRaw target)

/-- Strip metadata and zeta-reduce `let` bindings for structural tautology comparison. -/
def normalizePropExpr (e : Expr) : MetaM Expr := do
  let e ← zetaReduce (← instantiateMVars e)
  return e.consumeMData

/-- True iff antecedent `hyp` and conclusion `concl` represent a trivial `A -> A` tautology
(either syntactically equal after zeta-reduction or equal after 1 reducible `abbrev` unfold). -/
def isTautologicalPair (hyp concl : Expr) : MetaM Bool := do
  let h0 ← normalizePropExpr hyp
  let c0 ← normalizePropExpr concl
  if h0 == c0 then
    return true
  let h1 := (← withTransparency .reducible (unfoldDefinition? h0)).getD h0
  let c1 := (← withTransparency .reducible (unfoldDefinition? c0)).getD c0
  let h1 ← normalizePropExpr h1
  let c1 ← normalizePropExpr c1
  return h1 == c1 || h0 == c1 || h1 == c0

/-- Walk a theorem's `forallE` / `letE` telescope in `MetaM`, collecting:
1. `allDoms`: every binder domain (data + propositional, zeta-reduced),
2. `propHyps`: every propositional hypothesis (`isProp dom == true`), and
3. `concl`: the final propositional conclusion.
What is read of them is read in `k`, where their variables are declared. -/
partial def splitAllTelescope {α : Type} (ty : Expr) (allDoms propHyps : Array Expr) (unfolded : Bool)
    (k : Array Expr → Array Expr → Expr → MetaM α) : MetaM α := do
  let ty := ty.consumeMData
  match ty with
  | .forallE name dom body bi =>
    let domIsProp ← isProp dom
    let domZ ← zetaReduce dom
    let allDoms' := allDoms.push domZ
    let propHyps' := if domIsProp then propHyps.push domZ else propHyps
    withLocalDecl name bi dom fun x =>
      splitAllTelescope (body.instantiate1 x) allDoms' propHyps' unfolded k
  | .letE name lTy lVal body nonDep =>
    withLetDecl name lTy lVal (nondep := nonDep) fun x =>
      splitAllTelescope (body.instantiate1 x) allDoms propHyps unfolded k
  | _ =>
    if !unfolded then
      if let some ty' ← withTransparency .reducible (unfoldDefinition? ty) then
        if ty'.consumeMData.isForall || ty'.consumeMData.isLet then
          return ← splitAllTelescope ty' allDoms propHyps true k
    let conclZ ← zetaReduce ty
    k allDoms propHyps conclZ

/-- Strip metadata, zeta-reduce `let` bindings, and peel up to `fuel` reducible `abbrev` layers
(stopping before relational `PrhlTriple` / `PrhlCoupling` / `tvDist` heads so their distribution
arguments remain visible). -/
private def constLastSegment? (fn : Expr) : Option String :=
  match fn.consumeMData with
  | .const n _ =>
    match n.eraseMacroScopes with
    | .str _ s => some s
    | _ => none
  | _ => none

private def isRelationalDistHead (fn : Expr) : Bool :=
  match constLastSegment? fn with
  | some "PrhlTriple" | some "PrhlCoupling" | some "tvDist" => true
  | _ => false

partial def peelAbbrev (e : Expr) (fuel : Nat := 6) : MetaM Expr := do
  let e := (← zetaReduce (← instantiateMVars e)).consumeMData
  if fuel == 0 || isRelationalDistHead e.getAppFn then
    return e
  if let some u ← withTransparency .reducible (unfoldDefinition? e) then
    peelAbbrev u (fuel - 1)
  else
    return e

/-- Flatten top-level `And` conjuncts of a hypothesis. -/
partial def flattenAndConjuncts (e : Expr) (fuel : Nat := 16) : MetaM (Array Expr) := do
  let e ← peelAbbrev e
  if fuel > 0 then
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if fn.isConstOf ``And && args.size == 2 then
      return (← flattenAndConjuncts args[0]! (fuel - 1)) ++ (← flattenAndConjuncts args[1]! (fuel - 1))
  return #[e]

/-- Flatten top-level `Or` disjuncts of a disjunction tree. -/
partial def flattenOrDisjuncts (e : Expr) (fuel : Nat := 16) : MetaM (Array Expr) := do
  let e ← peelAbbrev e
  if fuel > 0 then
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if fn.isConstOf ``Or && args.size == 2 then
      return (← flattenOrDisjuncts args[0]! (fuel - 1)) ++ (← flattenOrDisjuncts args[1]! (fuel - 1))
  return #[e]

/-- Extract the negated proposition `P` from `¬ P` or `P → False`, if present. -/
private def negatedProp? (e : Expr) : MetaM (Option Expr) := do
  let e ← peelAbbrev e
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  if fn.isConstOf ``Not && args.size == 1 then
    return some args[0]!
  if let .forallE _ dom body _ := e then
    if !body.hasLooseBVars && (← isProp dom) then
      if (← peelAbbrev body).getAppFn.consumeMData.isConstOf ``False then
        return some dom
  return none

/-- Check `tvDist` applications (either value-level `tvDist ... d₁ d₂` inside `=` / `≤`, or
propositional `tvDist ... d₁ d₂ eps`) for definitionally equal distribution arguments. -/
partial def checkSubAppTvDist (e : Expr) (fuel : Nat := 24) : MetaM (Option String) := do
  let e := e.consumeMData
  if fuel == 0 || e.hasLooseBVars then
    return none
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  if constLastSegment? fn == some "tvDist" then
    if (← isProp e) then
      if args.size ≥ 3 then
        let lhs := args[args.size - 3]!
        let rhs := args[args.size - 2]!
        if (← withoutModifyingState <| isDefEq lhs rhs) then
          return some "disguised relational reflexivity in `tvDist`: compared distributions are definitionally equal"
    else if args.size ≥ 2 then
      let lhs := args[args.size - 2]!
      let rhs := args[args.size - 1]!
      if (← withoutModifyingState <| isDefEq lhs rhs) then
        return some "disguised relational reflexivity in `tvDist`: compared distributions are definitionally equal"
  for arg in args do
    if let some err ← checkSubAppTvDist arg (fuel - 1) then
      return some err
  return none

/-- Reject disguised relational reflexivity in `PrhlTriple`, `PrhlCoupling`, or `tvDist` where the
two compared distributions `lhsDist` and `rhsDist` satisfy `isDefEq lhsDist rhsDist`. -/
def checkRelationalReflexivity (e : Expr) : MetaM (Option String) := do
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match constLastSegment? fn with
  | some "PrhlTriple" =>
    if args.size ≥ 5 then
      let lhs := args[args.size - 4]!
      let rhs := args[args.size - 3]!
      if (← withoutModifyingState <| isDefEq lhs rhs) then
        return some "disguised relational reflexivity in `PrhlTriple`: lhs and rhs distributions are definitionally equal"
  | some "PrhlCoupling" =>
    if args.size ≥ 6 then
      let lhs := args[args.size - 4]!
      let rhs := args[args.size - 3]!
      if (← withoutModifyingState <| isDefEq lhs rhs) then
        return some "disguised relational reflexivity in `PrhlCoupling`: lhs and rhs distributions are definitionally equal"
  | _ => pure ()
  checkSubAppTvDist e

/-- Recursively inspect the theorem conclusion to rule out vacuous heads/summands (`True`,
`P ∨ True`, `True ∨ P`, `P ∨ ¬ P`, `P ∨ (a = a)`, `... → True`, `∃ _, True`) and disguised
relational reflexivity (`PrhlTriple` / `PrhlCoupling` / `tvDist` with `isDefEq` distributions). -/
partial def inspectConclusion (raw : Expr) (inOrBranch : Bool := false) (fuel : Nat := 32) :
    MetaM (Option String) := do
  if fuel == 0 then
    return none
  -- Check relational heads before and after reducible `abbrev` peeling.
  let rawZ := (← zetaReduce (← instantiateMVars raw)).consumeMData
  if let some err ← checkRelationalReflexivity rawZ then
    return some err
  let e ← peelAbbrev rawZ
  if let some err ← checkRelationalReflexivity e then
    return some err
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  if fn.isConstOf ``True then
    return some (if inOrBranch then "vacuous `True` summand in `Or` conclusion"
                 else "vacuous `True` head in theorem conclusion")
  if let .letE name lTy lVal body nonDep := e then
    return ← withLetDecl name lTy lVal (nondep := nonDep) fun x =>
      inspectConclusion (body.instantiate1 x) inOrBranch (fuel - 1)
  if let .forallE name dom body bi := e then
    if (← peelAbbrev dom).getAppFn.consumeMData.isConstOf ``False then
      return some "vacuous `False → ...` implication in theorem conclusion"
    return ← withLocalDecl name bi dom fun x => do
      let b := body.instantiate1 x
      if (← peelAbbrev b).getAppFn.consumeMData.isConstOf ``True then
        return some "vacuous `... → True` head in theorem conclusion"
      if (← isProp dom) && (← isTautologicalPair dom b) then
        return some "vacuous `P → P` implication in theorem conclusion"
      inspectConclusion b inOrBranch (fuel - 1)
  if fn.isConstOf ``Exists && args.size == 2 then
    return ← withLocalDeclD `_ex args[0]! fun x => do
      let b := (mkApp args[1]! x).headBeta
      if (← peelAbbrev b).getAppFn.consumeMData.isConstOf ``True then
        return some "vacuous `∃ _, True` head in theorem conclusion"
      inspectConclusion b inOrBranch (fuel - 1)
  if fn.isConstOf ``Or && args.size == 2 then
    let disjuncts ← flattenOrDisjuncts e
    for d in disjuncts do
      if let some err ← inspectConclusion d true (fuel - 1) then
        return some err
    for d in disjuncts do
      if let some negP ← negatedProp? d then
        for d2 in disjuncts do
          if (← withoutModifyingState <| isDefEq negP d2) then
            return some "vacuous excluded-middle `P ∨ ¬ P` disjunction in theorem conclusion"
    return none
  if fn.isConstOf ``And && args.size == 2 then
    if let some err ← inspectConclusion args[0]! false (fuel - 1) then
      return some err
    return ← inspectConclusion args[1]! false (fuel - 1)
  if inOrBranch then
    if let some negP ← negatedProp? e then
      if (← peelAbbrev negP).getAppFn.consumeMData.isConstOf ``False then
        return some "vacuous `¬ False` summand in `Or` conclusion"
    if fn.isConstOf ``Eq && args.size == 3 then
      if (← withoutModifyingState <| isDefEq args[1]! args[2]!) then
        return some "vacuous reflexive `a = a` summand in `Or` conclusion"
    if fn.isConstOf ``Iff && args.size == 2 then
      if (← withoutModifyingState <| isDefEq args[0]! args[1]!) then
        return some "vacuous reflexive `P ↔ P` summand in `Or` conclusion"
  return none

structure ArtifactSpec where
  thmName       : Name
  artifactConst : Name
  targetConst   : Name
  deriving Repr

/-- Inspect a single `(thmName, artifactConst, targetConst)` triple inside `env`.
Returns `Except.ok ()` on pass or `Except.error reason` on any soundness-gate violation. -/
def checkArtifactSpec (env : Environment)
    (exportedAxioms : Environment → Name → Option (Array Name))
    (spec : ArtifactSpec) : IO (Except String Unit) := do
  if spec.artifactConst == spec.targetConst then
    return .error s!"vacuous spec: requiredArtifactConst == requiredTargetConst ({spec.artifactConst})"
  if (env.find? spec.artifactConst).isNone then
    return .error s!"missing requiredArtifactConst '{spec.artifactConst}' in environment"
  if (env.find? spec.targetConst).isNone then
    return .error s!"missing requiredTargetConst '{spec.targetConst}' in environment"
  let some cinfo := env.find? spec.thmName
    | return .error s!"theorem '{spec.thmName}' not found in environment"
  let .thmInfo tv := cinfo
    | return .error s!"'{spec.thmName}' is not a TheoremVal (found non-theorem declaration)"
  -- 1. Check standard-only axiom closure (`{propext, Classical.choice, Quot.sound}`).
  let axs := CollectAxioms.runM (env.setExporting false) do
    CollectAxioms.collectAndGet exportedAxioms spec.thmName
  let disallowed := axs.filter fun a => !allowedAxioms.contains a
  unless disallowed.isEmpty do
    return .error s!"disallowed axioms in '{spec.thmName}': {disallowed.toList}"
  -- 2. Run MetaM kernel-type structural inspection.
  let coreCtx : Core.Context := { fileName := "<ArtifactGate>", fileMap := default }
  let coreSt  : Core.State   := { env := env.setExporting false }
  let checkM : MetaM (Except String Unit) := splitAllTelescope tv.type #[] #[] false fun allDoms hyps concl => do
    unless (← isProp concl) do
      return .error s!"conclusion of '{spec.thmName}' is not a Prop"
    let conclPeeled ← peelAbbrev concl
    if conclPeeled.getAppFn.consumeMData.isConstOf ``False then
      return .error s!"conclusion of '{spec.thmName}' is bare `False` (negative tooth, not positive target '{spec.targetConst}')"
    if conclPeeled.getAppFn.consumeMData.isConstOf ``True then
      return .error s!"vacuous `True` / `... → True` conclusion rejected in '{spec.thmName}'"
    if hyps.isEmpty then
      return .error s!"'{spec.thmName}' has zero propositional hypotheses/antecedents (cannot take artifact satisfaction as premise)"
    for h in hyps do
      if (← isTautologicalPair h concl) then
        return .error s!"tautological `A -> A` implication rejected in '{spec.thmName}'"
      for c in (← flattenAndConjuncts h) do
        if (← peelAbbrev c).getAppFn.consumeMData.isConstOf ``False then
          return .error s!"vacuous `False` antecedent rejected in '{spec.thmName}'"
    for d in allDoms do
      if (← mentionsConst spec.targetConst d) then
        return .error s!"circular premise rejected: requiredTargetConst '{spec.targetConst}' occurs inside a binder/hypothesis of '{spec.thmName}'"
    let mut foundArtifactInHyp := false
    let mut foundParameterizedArtifactHyp := false
    for h in hyps do
      for c in (← flattenAndConjuncts h) do
        if (← mentionsConst spec.artifactConst c) then
          foundArtifactInHyp := true
          if c.hasFVar then
            foundParameterizedArtifactHyp := true
    unless foundArtifactInHyp do
      return .error s!"THEATRE OF TEETH REJECTED: requiredArtifactConst '{spec.artifactConst}' does NOT occur in any propositional antecedent of '{spec.thmName}'"
    unless foundParameterizedArtifactHyp do
      return .error s!"vacuous closed artifact premise rejected: requiredArtifactConst '{spec.artifactConst}' occurs only in a parameter-free closed antecedent of '{spec.thmName}'"
    if let some vacReason ← inspectConclusion concl false then
      return .error s!"vacuous conclusion rejected in '{spec.thmName}': {vacReason}"
    unless (← mentionsConst spec.targetConst concl) do
      return .error s!"missing target semantics: requiredTargetConst '{spec.targetConst}' does NOT occur in conclusion of '{spec.thmName}'"
    return .ok ()
  let (res, _) ← (checkM.run').toIO coreCtx coreSt
  return res

/-- Add a synthetic declaration through the real Lean 4 kernel (`Lean.addDecl`). -/
private def addKernelDecl (env : Environment) (decl : Declaration) : IO Environment := do
  let coreCtx : Core.Context := { fileName := "<self-test>", fileMap := default }
  let (_, coreSt) ← (Lean.addDecl decl).toIO coreCtx { env }
  return coreSt.env

/-- Built-in kernel self-test verifying positive acceptance AND negative rejection of:
  1. "Theatre of Teeth" disconnected helper-lemma theorem,
  2. `let _unused := emittedCircuit` unused-let smuggling attempt,
  3. `P -> P` tautology theorem,
  4. Reversed `DomainSpec -> EmittedCircuit.Sat` theorem (artifact only in conclusion),
  5. Disallowed custom axiom (`sorryAx`-equivalent) theorem,
  6. Non-theorem `def` masquerading as a theorem. -/
def runSelfTest : IO UInt32 := do
  initSearchPath (← findSysroot)
  let baseEnv ← importModules #[{ module := `Init }] {} (trustLevel := 1024)
  let mut env := baseEnv

  let nArtifact := `SelfTest.emittedCircuit
  let nHelper   := `SelfTest.toyHelperFn
  let nSat      := `SelfTest.CircuitSat
  let nTarget   := `SelfTest.DomainValid
  let nBadAx    := `SelfTest.cheatingAxiom

  -- `def emittedCircuit : Nat := 42`
  env ← addKernelDecl env (.defnDecl {
    name := nArtifact, levelParams := [], type := mkConst ``Nat,
    value := mkNatLit 42, hints := .regular 0, safety := .safe })
  -- `def toyHelperFn (x : Nat) : Bool := true`
  env ← addKernelDecl env (.defnDecl {
    name := nHelper, levelParams := [],
    type := .forallE `x (mkConst ``Nat) (mkConst ``Bool) .default,
    value := .lam `x (mkConst ``Nat) (mkConst ``Bool.true) .default,
    hints := .regular 0, safety := .safe })
  -- `def CircuitSat (c w : Nat) : Prop := c = w`
  let eqNat (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) a b
  env ← addKernelDecl env (.defnDecl {
    name := nSat, levelParams := [],
    type := .forallE `c (mkConst ``Nat) (.forallE `w (mkConst ``Nat) (.sort Level.zero) .default) .default,
    value := .lam `c (mkConst ``Nat) (.lam `w (mkConst ``Nat) (eqNat (.bvar 1) (.bvar 0)) .default) .default,
    hints := .regular 0, safety := .safe })
  -- `def DomainValid (w : Nat) : Prop := 42 = w`
  env ← addKernelDecl env (.defnDecl {
    name := nTarget, levelParams := [],
    type := .forallE `w (mkConst ``Nat) (.sort Level.zero) .default,
    value := .lam `w (mkConst ``Nat) (eqNat (mkNatLit 42) (.bvar 0)) .default,
    hints := .regular 0, safety := .safe })
  -- `axiom cheatingAxiom : ∀ (w : Nat), CircuitSat emittedCircuit w → DomainValid w`
  let goodStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp (mkConst nTarget) (.bvar 1)) .default) .default
  env ← addKernelDecl env (.axiomDecl {
    name := nBadAx, levelParams := [], type := goodStmt, isUnsafe := false })

  -- (A) POSITIVE: `thm_genuine_sound : ∀ w, CircuitSat emittedCircuit w → DomainValid w`
  let nGoodThm := `SelfTest.thm_genuine_sound
  env ← addKernelDecl env (.thmDecl {
    name := nGoodThm, levelParams := [], type := goodStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0)) (.bvar 0) .default) .default })

  -- (B) NEGATIVE 1 ("Theatre of Teeth"): proves `toyHelperFn w = true → DomainValid 42`
  -- without referencing `emittedCircuit` in any premise!
  let nTheatreThm := `SelfTest.thm_theatre_of_teeth
  let eqBoolTrue (e : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) e (mkConst ``Bool.true)
  let theatreStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (eqBoolTrue (mkApp (mkConst nHelper) (.bvar 0)))
        (mkApp (mkConst nTarget) (mkNatLit 42)) .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nTheatreThm, levelParams := [], type := theatreStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (eqBoolTrue (mkApp (mkConst nHelper) (.bvar 0)))
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 42)) .default) .default })

  -- (C) NEGATIVE 2 (Unused-`let` smuggling): `let _unused := emittedCircuit; toyHelperFn 0 = true → DomainValid 42`
  let nSmuggleThm := `SelfTest.thm_unused_let_smuggle
  let smuggleStmt : Expr :=
    .letE `_unused (mkConst ``Nat) (mkConst nArtifact)
      (.forallE `h (eqBoolTrue (mkApp (mkConst nHelper) (mkNatLit 0)))
        (mkApp (mkConst nTarget) (mkNatLit 42)) .default) true
  env ← addKernelDecl env (.thmDecl {
    name := nSmuggleThm, levelParams := [], type := smuggleStmt,
    value := .lam `h (eqBoolTrue (mkApp (mkConst nHelper) (mkNatLit 0)))
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 42)) .default })

  -- (D) NEGATIVE 3 (`P -> P` vacuous tautology): `∀ w, CircuitSat emittedCircuit w → CircuitSat emittedCircuit w`
  let nTautThm := `SelfTest.thm_tautology
  let tautStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 1)) .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nTautThm, levelParams := [], type := tautStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0)) (.bvar 0) .default) .default })

  -- (E) NEGATIVE 4 (Reversed direction): `∀ w, DomainValid w → CircuitSat emittedCircuit w`
  let nRevThm := `SelfTest.thm_reversed
  let revStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (mkApp (mkConst nTarget) (.bvar 0))
        (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 1)) .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nRevThm, levelParams := [], type := revStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp (mkConst nTarget) (.bvar 0)) (.bvar 0) .default) .default })

  -- (F) NEGATIVE 5 (Tainted by disallowed axiom `cheatingAxiom`)
  let nAxThm := `SelfTest.thm_bad_axiom
  env ← addKernelDecl env (.thmDecl {
    name := nAxThm, levelParams := [], type := goodStmt,
    value := mkConst nBadAx })

  -- (G) NEGATIVE 6 (`def` instead of `theorem`)
  let nDefFake := `SelfTest.def_not_theorem
  env ← addKernelDecl env (.defnDecl {
    name := nDefFake, levelParams := [], type := goodStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0)) (.bvar 0) .default) .default,
    hints := .opaque, safety := .safe })

  -- (H) NEGATIVE 7 (Circular target smuggled in conjunction premise: `CircuitSat c w ∧ DomainValid w → DomainValid w`)
  let nConjSmuggle := `SelfTest.thm_conj_target_smuggle
  let conjPrem (wBVar : Expr) : Expr :=
    mkApp2 (mkConst ``And)
      (mkApp2 (mkConst nSat) (mkConst nArtifact) wBVar)
      (mkApp (mkConst nTarget) wBVar)
  let conjStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (conjPrem (.bvar 0))
        (mkApp (mkConst nTarget) (.bvar 1)) .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nConjSmuggle, levelParams := [], type := conjStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (conjPrem (.bvar 0))
        (mkProj ``And 1 (.bvar 0)) .default) .default })

  -- (I) NEGATIVE 8 (`Target ∨ True` vacuous disjunction — REVIEW_11 critical bypass):
  -- `∀ w, CircuitSat emittedCircuit w → DomainValid w ∨ True := fun _ _ => Or.inr True.intro`
  let nOrTrue := `SelfTest.thm_target_or_true
  let orTrueStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp2 (mkConst ``Or) (mkApp (mkConst nTarget) (.bvar 1)) (mkConst ``True)) .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nOrTrue, levelParams := [], type := orTrueStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp3 (mkConst ``Or.inr) (mkApp (mkConst nTarget) (.bvar 1)) (mkConst ``True)
          (mkConst ``True.intro)) .default) .default })

  -- (J) NEGATIVE 9 (`True ∨ Target` vacuous disjunction):
  let nTrueOr := `SelfTest.thm_true_or_target
  let trueOrStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp2 (mkConst ``Or) (mkConst ``True) (mkApp (mkConst nTarget) (.bvar 1))) .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nTrueOr, levelParams := [], type := trueOrStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp3 (mkConst ``Or.inl) (mkConst ``True) (mkApp (mkConst nTarget) (.bvar 1))
          (mkConst ``True.intro)) .default) .default })

  -- (K) NEGATIVE 10 (`∃ x : Nat, DomainValid x → True` vacuous existential/implication head):
  let nExImpTrue := `SelfTest.thm_exists_imp_true
  let exPred : Expr :=
    .lam `x (mkConst ``Nat)
      (.forallE `_ (mkApp (mkConst nTarget) (.bvar 0)) (mkConst ``True) .default) .default
  let exImpTrueStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp2 (mkConst ``Exists [Level.one]) (mkConst ``Nat) exPred) .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nExImpTrue, levelParams := [], type := exImpTrueStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp4 (mkConst ``Exists.intro [Level.one]) (mkConst ``Nat) exPred (mkNatLit 0)
          (.lam `_ (mkApp (mkConst nTarget) (mkNatLit 0)) (mkConst ``True.intro) .default))
        .default) .default })

  -- Relational `PrhlTriple` / `PrhlCoupling` / `tvDist` fixtures for positive + disguised-reflexive probes:
  let distTy : Expr := .forallE `i (mkConst ``Nat) (mkConst ``Nat) .default
  let relTy  : Expr := .forallE `a (mkConst ``Nat) (.forallE `b (mkConst ``Nat) (.sort Level.zero) .default) .default
  let nRealDist  := `SelfTest.realDist
  let nAliasDist := `SelfTest.aliasDist
  let nIdealDist := `SelfTest.idealDist
  let nPrhlT     := `SelfTest.PrhlTriple
  let nPrhlC     := `SelfTest.PrhlCoupling
  let nTvDist    := `SelfTest.tvDist
  -- `def realDist (i : Nat) : Nat := i`
  env ← addKernelDecl env (.defnDecl {
    name := nRealDist, levelParams := [], type := distTy,
    value := .lam `i (mkConst ``Nat) (.bvar 0) .default,
    hints := .regular 0, safety := .safe })
  -- `def aliasDist (i : Nat) : Nat := realDist i` (definitionally equal to `realDist`!)
  env ← addKernelDecl env (.defnDecl {
    name := nAliasDist, levelParams := [], type := distTy,
    value := .lam `i (mkConst ``Nat) (mkApp (mkConst nRealDist) (.bvar 0)) .default,
    hints := .regular 0, safety := .safe })
  -- `def idealDist (i : Nat) : Nat := 1 - i` (permuted coin view, NOT `isDefEq` to `realDist`!)
  env ← addKernelDecl env (.defnDecl {
    name := nIdealDist, levelParams := [], type := distTy,
    value := .lam `i (mkConst ``Nat) (mkApp2 (mkConst ``Nat.sub) (mkNatLit 1) (.bvar 0)) .default,
    hints := .regular 0, safety := .safe })
  -- `def PrhlTriple (n : Nat) (c1 c2 : Nat → Nat) (R : Nat → Nat → Prop) (eps : Nat) : Prop := c1 0 + c1 1 = c2 0 + c2 1`
  let sum2 (f : Expr) : Expr :=
    mkApp2 (mkConst ``Nat.add) (mkApp f (mkNatLit 0)) (mkApp f (mkNatLit 1))
  env ← addKernelDecl env (.defnDecl {
    name := nPrhlT, levelParams := [],
    type := .forallE `n (mkConst ``Nat) (.forallE `c1 distTy (.forallE `c2 distTy
      (.forallE `R relTy (.forallE `eps (mkConst ``Nat) (.sort Level.zero) .default) .default) .default) .default) .default,
    value := .lam `n (mkConst ``Nat) (.lam `c1 distTy (.lam `c2 distTy
      (.lam `R relTy (.lam `eps (mkConst ``Nat) (eqNat (sum2 (.bvar 3)) (sum2 (.bvar 2))) .default) .default) .default) .default) .default,
    hints := .regular 0, safety := .safe })
  -- `def PrhlCoupling (n1 n2 : Nat) (c1 c2 : Nat → Nat) (R : Nat → Nat → Prop) (eps : Nat) : Prop := c1 0 + c1 1 = c2 0 + c2 1`
  env ← addKernelDecl env (.defnDecl {
    name := nPrhlC, levelParams := [],
    type := .forallE `n1 (mkConst ``Nat) (.forallE `n2 (mkConst ``Nat) (.forallE `c1 distTy (.forallE `c2 distTy
      (.forallE `R relTy (.forallE `eps (mkConst ``Nat) (.sort Level.zero) .default) .default) .default) .default) .default) .default,
    value := .lam `n1 (mkConst ``Nat) (.lam `n2 (mkConst ``Nat) (.lam `c1 distTy (.lam `c2 distTy
      (.lam `R relTy (.lam `eps (mkConst ``Nat) (eqNat (sum2 (.bvar 3)) (sum2 (.bvar 2))) .default) .default) .default) .default) .default) .default,
    hints := .regular 0, safety := .safe })
  -- `def tvDist (n : Nat) (c1 c2 : Nat → Nat) : Nat := 0`
  env ← addKernelDecl env (.defnDecl {
    name := nTvDist, levelParams := [],
    type := .forallE `n (mkConst ``Nat) (.forallE `c1 distTy (.forallE `c2 distTy (mkConst ``Nat) .default) .default) .default,
    value := .lam `n (mkConst ``Nat) (.lam `c1 distTy (.lam `c2 distTy (mkNatLit 0) .default) .default) .default,
    hints := .regular 0, safety := .safe })

  let eqNatRel : Expr := mkApp (mkConst ``Eq [Level.one]) (mkConst ``Nat)

  -- (A2) POSITIVE 2: `thm_genuine_prhl : ∀ w, CircuitSat emittedCircuit w → PrhlTriple 2 realDist idealDist Eq 0`
  let nGoodPrhl := `SelfTest.thm_genuine_prhl
  let goodPrhlStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp5 (mkConst nPrhlT) (mkNatLit 2) (mkConst nRealDist) (mkConst nIdealDist) eqNatRel (mkNatLit 0))
        .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nGoodPrhl, levelParams := [], type := goodPrhlStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 1)) .default) .default })

  -- (L) NEGATIVE 11 (Disguised-reflexive `PrhlTriple 2 realDist aliasDist Eq 0`):
  let nReflPrhlT := `SelfTest.thm_reflexive_prhl_triple
  let reflPrhlTStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp5 (mkConst nPrhlT) (mkNatLit 2) (mkConst nRealDist) (mkConst nAliasDist) eqNatRel (mkNatLit 0))
        .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nReflPrhlT, levelParams := [], type := reflPrhlTStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 1)) .default) .default })

  -- (M) NEGATIVE 12 (Disguised-reflexive `PrhlCoupling 2 2 realDist realDist Eq 0`):
  let nReflPrhlC := `SelfTest.thm_reflexive_prhl_coupling
  let reflPrhlCStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp6 (mkConst nPrhlC) (mkNatLit 2) (mkNatLit 2) (mkConst nRealDist) (mkConst nRealDist) eqNatRel (mkNatLit 0))
        .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nReflPrhlC, levelParams := [], type := reflPrhlCStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 1)) .default) .default })

  -- (N) NEGATIVE 13 (Disguised-reflexive `tvDist 2 realDist aliasDist = 0`):
  let nReflTv := `SelfTest.thm_reflexive_tvdist
  let reflTvStmt : Expr :=
    .forallE `w (mkConst ``Nat)
      (.forallE `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (eqNat (mkApp3 (mkConst nTvDist) (mkNatLit 2) (mkConst nRealDist) (mkConst nAliasDist)) (mkNatLit 0))
        .default) .default
  env ← addKernelDecl env (.thmDecl {
    name := nReflTv, levelParams := [], type := reflTvStmt,
    value := .lam `w (mkConst ``Nat)
      (.lam `h (mkApp2 (mkConst nSat) (mkConst nArtifact) (.bvar 0))
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0)) .default) .default })

  let noPrecomp : Environment → Name → Option (Array Name) := fun _ _ => none
  let mut failures : Nat := 0

  -- Verify Positives pass:
  for (label, spec) in [
    ("genuine-artifact-domain", ⟨nGoodThm, nArtifact, nTarget⟩),
    ("genuine-prhl-real-vs-ideal", ⟨nGoodPrhl, nArtifact, nIdealDist⟩)
  ] do
    match (← checkArtifactSpec env noPrecomp spec) with
    | .ok () => IO.println s!"  [PASS] positive '{label}' theorem accepted"
    | .error e =>
      IO.eprintln s!"  [FAIL] positive '{label}' theorem unexpectedly rejected: {e}"
      failures := failures + 1

  -- Verify all 13 Negatives are CAUGHT AND REJECTED:
  let negCases : List (String × ArtifactSpec) := [
    ("theatre-of-teeth-helper",       ⟨nTheatreThm,  nArtifact, nTarget⟩),
    ("unused-let-smuggle",            ⟨nSmuggleThm,  nArtifact, nTarget⟩),
    ("p-implies-p-tautology",         ⟨nTautThm,     nArtifact, nSat⟩),
    ("conj-target-in-premise",        ⟨nConjSmuggle, nArtifact, nTarget⟩),
    ("reversed-implication",          ⟨nRevThm,      nArtifact, nSat⟩),
    ("disallowed-axiom",              ⟨nAxThm,       nArtifact, nTarget⟩),
    ("def-not-theorem",               ⟨nDefFake,     nArtifact, nTarget⟩),
    ("vacuous-target-or-true",        ⟨nOrTrue,      nArtifact, nTarget⟩),
    ("vacuous-true-or-target",        ⟨nTrueOr,      nArtifact, nTarget⟩),
    ("vacuous-exists-implies-true",   ⟨nExImpTrue,   nArtifact, nTarget⟩),
    ("reflexive-prhl-triple",         ⟨nReflPrhlT,   nArtifact, nPrhlT⟩),
    ("reflexive-prhl-coupling",       ⟨nReflPrhlC,   nArtifact, nPrhlC⟩),
    ("reflexive-tvdist",              ⟨nReflTv,      nArtifact, nTvDist⟩)
  ]
  for (label, spec) in negCases do
    match (← checkArtifactSpec env noPrecomp spec) with
    | .ok () =>
      IO.eprintln s!"  [FAIL] negative probe '{label}' was NOT caught!"
      failures := failures + 1
    | .error reason =>
      IO.println s!"  [PASS] negative probe '{label}' caught and rejected ({reason})"

  if failures == 0 then
    IO.println "artifact-gate --self-test: ALL 15 PROBES PASSED"
    return 0
  else
    IO.eprintln s!"artifact-gate --self-test: {failures} probe(s) FAILED"
    return 1

private def parseTriple (raw : String) : Except String ArtifactSpec := do
  match raw.splitOn ":" with
  | [t, a, g] =>
    if t.isEmpty || a.isEmpty || g.isEmpty then
      .error s!"empty field in triple '{raw}' (expected thm:artifactConst:targetConst)"
    else
      .ok { thmName := t.toName, artifactConst := a.toName, targetConst := g.toName }
  | _ => .error s!"malformed triple '{raw}' (expected thm:artifactConst:targetConst)"

public def main (args : List String) : IO UInt32 := do
  if args == ["--self-test"] then
    return (← runSelfTest)
  let modsRaw :: triplesRaw := args
    | IO.eprintln "usage: ArtifactGate --self-test | ArtifactGate <Mod1,Mod2,...> <thm:artifactConst:targetConst>..."
      return 2
  if triplesRaw.isEmpty then
    IO.eprintln "artifact-gate: at least one <thm:artifactConst:targetConst> triple is required"
    return 2
  let modNames := (modsRaw.splitOn ",").filter (!·.isEmpty) |>.map String.toName
  if modNames.isEmpty then
    IO.eprintln "artifact-gate: empty module list"
    return 2
  let mut specs : Array ArtifactSpec := #[]
  for raw in triplesRaw do
    match parseTriple raw with
    | .ok s => specs := specs.push s
    | .error e =>
      IO.eprintln s!"artifact-gate: {e}"
      return 2
  initSearchPath (← findSysroot)
  let imports := modNames.toArray.map fun m => ({ module := m } : Import)
  let env ← importModules imports {} (trustLevel := 1024)
  let axState := exportedAxiomsExt.getState (asyncMode := .mainOnly) env
  let mut bad : Nat := 0
  for spec in specs do
    match (← checkArtifactSpec env axState.find? spec) with
    | .ok () =>
      IO.println s!"  OK   {spec.thmName}: {spec.artifactConst} ==> {spec.targetConst}"
    | .error err =>
      IO.eprintln s!"  FAIL {spec.thmName}: {err}"
      bad := bad + 1
  IO.println s!"artifact-gate {modNames}: {specs.size} artifact theorem(s) checked, {bad} failed"
  return if bad == 0 then 0 else 1
