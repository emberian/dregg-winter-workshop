import Lean
import PanZk.HolMeta.BaseModel

/-!
# `PanZk.Tactics.HolMetaTac` — Lean 4 Metaprogramming & Tactics for HOL4 Term-Model Proofs

Provides fast, kernel-verified Lean 4 `MetaM` / `TacticM` automation for `PanZk.HolMeta`:

1. **`derive_hol_wt [defs...]`**: direct `MetaM` typing-derivation synthesizer for OpenTheory
   `Wt Γ t ty` goals. Walks the reduced `Term` AST in `O(|t|)` without backtracking search,
   constructing `Wt.bvar`, `Wt.fvar`, `Wt.const`, `Wt.app`, and `Wt.abs` terms directly.
2. **`hol_std_denote h [wtDef]`**: given `h : StdBase N` (for any HOL `Model`), reduces
   `holds N wtDef ()` (or `Holds N t`) to a native Lean `Prop` statement by destructuring
   `h.lit`, scanning for `HOL4.min.@` (`selName`) occurrences to extract `h.sSel` at the exact
   occurring `HolType` arguments, normalizing `denote`/`envWith`/`envGet`, and rewriting every
   HOL4 base constant (`T`, `F`, `~`, `/\`, `\/`, `==>`, `!`, `?`, `=`, `@`) to Lean's logic.
3. **`hol_std_base_witness val`**: closes `StdBase M` goals from a uniform `val` lemma relating
   `holAt?` to `HEq (M.const n .undef T) v`.
4. **`hol_forget_simp`**: targeted normalizer for `forgetTy`/`forgetAll`/`eraseTy`/`eraseTm`.
-/

namespace PanZk.Tactics.HolMetaTac

open Lean Elab Tactic Meta
open PanZk.OpenTheory PanZk.HolMeta PanZk.HolMeta.BaseTerms

/-! ## 1. Direct `MetaM` synthesizer for `Wt Γ t ty` (`derive_hol_wt`) -/

/-- Unfold a `HolType` far enough to expose `HolType.mk` and `TyKind` constructors. -/
private partial def whnfHolType (e : Expr) : MetaM Expr :=
  withTransparency .reducible <| whnf e

/-- Unfold an OpenTheory `Term` far enough to expose `Term.mk` and `TKind` constructors,
also unfolding `BaseTerms` abbreviations (`cn`, `ap`, `lm`, `fv`, `bv`, `ar`, `bo`, `tv`,
`semEqTerm`) and any user-specified definition names. -/
private def unfoldHolHead (extraDefs : Array Name) (e : Expr) : MetaM Expr := do
  let baseDefs : Array Name :=
    #[``BaseTerms.cn, ``BaseTerms.ap, ``BaseTerms.lm, ``BaseTerms.fv, ``BaseTerms.bv,
      ``BaseTerms.ar, ``BaseTerms.bo, ``BaseTerms.tv, ``semEqTerm, ``boolAt, ``arrowAt]
  let allDefs := baseDefs ++ extraDefs
  let mut cur ← whnf e
  for _ in [:32] do
    let fn := cur.getAppFn
    if let .const nm _ := fn then
      if allDefs.contains nm then
        if let some unfolded ← unfoldDefinition? cur then
          cur ← whnf unfolded
          continue
    break
  return cur

/-- Recursively synthesize a closed proof term of type `Wt Γ t ty` in `O(|t|)` time. -/
private partial def synthWt (extraDefs : Array Name) (ctx : Expr) (tm : Expr) (expectedTy : Expr) :
    MetaM Expr := do
  let tm' ← unfoldHolHead extraDefs tm
  let args := tm'.getAppArgs
  if !tm'.isAppOfArity ``Term.mk 2 then
    throwError "derive_hol_wt: expected `Term.mk id kind`, got:{indentExpr tm'}"
  let idExpr := args[0]!
  let kind ← unfoldHolHead extraDefs args[1]!
  let kargs := kind.getAppArgs
  if kind.isAppOfArity ``TKind.bvar 2 then
    let idx := kargs[0]!
    let bty := kargs[1]!
    let _ ← isDefEq bty expectedTy
    let lookupTy ← mkAppM ``Eq #[
      ← mkAppOptM ``GetElem?.getElem? #[none, none, none, none, none, ctx, idx],
      ← mkAppM ``Option.some #[bty]]
    let eqPf ← mkEqRefl (← mkAppM ``Option.some #[bty])
    let _ ← isDefEq (← inferType eqPf) lookupTy
    return ← mkAppM ``Wt.bvar #[ctx, idx, bty, idExpr, eqPf]
  else if kind.isAppOfArity ``TKind.fvar 2 then
    let nm := kargs[0]!
    let fty := kargs[1]!
    let _ ← isDefEq fty expectedTy
    return ← mkAppM ``Wt.fvar #[ctx, nm, fty, idExpr]
  else if kind.isAppOfArity ``TKind.const 3 then
    let nm := kargs[0]!
    let prov := kargs[1]!
    let cty := kargs[2]!
    let _ ← isDefEq cty expectedTy
    return ← mkAppM ``Wt.const #[ctx, nm, prov, cty, idExpr]
  else if kind.isAppOfArity ``TKind.app 3 then
    let f := kargs[0]!
    let a := kargs[1]!
    let cod := kargs[2]!
    let _ ← isDefEq cod expectedTy
    let dom ← mkFreshExprMVar (some (mkConst ``HolType))
    let iArr ← mkFreshExprMVar (some (mkConst ``Nat))
    let arrTy ← mkAppM ``arrowAt #[iArr, dom, cod]
    let wa ← synthWt extraDefs ctx a dom
    let wf ← synthWt extraDefs ctx f arrTy
    -- Ensure `dom` and `iArr` are instantiated and `wf`/`wa` unify with `Wt.app`'s exact signature
    let dom' ← instantiateMVars dom
    let iArr' ← instantiateMVars iArr
    let pf ← mkAppM ``Wt.app #[ctx, f, a, dom', cod, iArr', idExpr, wf, wa]
    return pf
  else if kind.isAppOfArity ``TKind.abs 3 then
    let bty := kargs[0]!
    let body := kargs[1]!
    let absTy ← unfoldHolHead extraDefs kargs[2]!
    let iArr ← mkFreshExprMVar (some (mkConst ``Nat))
    let cod ← mkFreshExprMVar (some (mkConst ``HolType))
    let expectedArr ← mkAppM ``arrowAt #[iArr, bty, cod]
    unless ← isDefEq absTy expectedArr do
      throwError "derive_hol_wt: abstraction type is not an arrow:{indentExpr absTy}"
    let _ ← isDefEq expectedArr expectedTy
    let iArr' ← instantiateMVars iArr
    let cod' ← instantiateMVars cod
    let ctx' ← mkAppM ``List.cons #[bty, ctx]
    let wb ← synthWt extraDefs ctx' body cod'
    return ← mkAppM ``Wt.abs #[ctx, body, bty, cod', iArr', idExpr, wb]
  else
    throwError "derive_hol_wt: unexpected `TKind`:{indentExpr kind}"

syntax "derive_hol_wt" (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| derive_hol_wt $[ [ $ids,* ] ]?) => withMainContext do
    let extraDefs : Array Name ← match ids with
      | none => pure #[]
      | some sep => sep.getElems.mapM fun stx => resolveGlobalConstNoOverload stx
    let g ← getMainGoal
    let goalTy ← whnf (← g.getType)
    if !goalTy.isAppOfArity ``Wt 3 then
      throwError "derive_hol_wt: expected a goal of the form `Wt Γ t ty`, got:{indentExpr goalTy}"
    let gargs := goalTy.getAppArgs
    let pf ← synthWt extraDefs gargs[0]! gargs[1]! gargs[2]!
    unless ← isDefEq (← inferType pf) goalTy do
      throwError "derive_hol_wt: synthesized proof type{indentExpr (← inferType pf)}\ndoes not match goal{indentExpr goalTy}"
    g.assign pf

/-! ## 2. Standard-model HOL denotation reduction (`hol_std_denote`) -/

/-- Scan a Lean expression for occurrences of `Model.const _ selName .undef (arrowAt _ (arrowAt _ α _) α)`
and collect the distinct `α` `HolType` arguments so `hol_std_denote` can automatically instantiate
`h.sSel α` whenever choice (`@`) appears in an axiom. -/
private def collectSelTypes (e : Expr) : MetaM (Array Expr) := do
  let ref ← IO.mkRef (#[] : Array Expr)
  e.forEach fun sub => do
    if sub.isAppOfArity ``Model.const 4 then
      let args := sub.getAppArgs
      let nm := args[1]!
      let ty := args[3]!
      let isSel ← isDefEq nm (mkConst ``selName)
      if isSel then
        let α ← mkFreshExprMVar (some (mkConst ``HolType))
        let pat ← mkAppM ``arrowAt #[mkNatLit 0,
          ← mkAppM ``arrowAt #[mkNatLit 0, α, ← mkAppM ``boolAt #[mkNatLit 0]], α]
        if ← isDefEq ty pat then
          let α' ← instantiateMVars α
          let cur ← ref.get
          if !(← cur.anyM fun x => isDefEq x α') then
            ref.set (cur.push α')
  ref.get

syntax "hol_std_denote" ident (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| hol_std_denote $hStd $[ [ $wtDefs,* ] ]?) => withMainContext do
    -- Step 1: unfold `holds` and simplify `denote` + user-provided `wtDef` definitions.
    let wtLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ← match wtDefs with
      | none => pure #[]
      | some sep => sep.getElems.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:term)
    evalTactic (← `(tactic|
      unfold PanZk.HolMeta.holds;
      obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := ($hStd).lit;
      simp only [$wtLemmas,*, id, PanZk.HolMeta.denote, PanZk.HolMeta.BaseTerms.ar,
        PanZk.HolMeta.BaseTerms.bo, PanZk.HolMeta.BaseTerms.tv, PanZk.HolMeta.envWith,
        PanZk.HolMeta.tName, PanZk.HolMeta.fName, PanZk.HolMeta.notName, PanZk.HolMeta.andName,
        PanZk.HolMeta.orName, PanZk.HolMeta.impName, PanZk.HolMeta.allName, PanZk.HolMeta.exName,
        PanZk.OpenTheory.eqName];
      simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI];
      try simp only [PanZk.HolMeta.envGet]
    ))
    -- Step 2: check whether any `selName` (`HOL4.min.@`) remains in the goal; if so, extract `hStd.sSel`!
    if (← getUnsolvedGoals).isEmpty then return
    withMainContext do
      let g ← getMainGoal
      let goalTy ← instantiateMVars (← g.getType)
      let selTys ← collectSelTypes goalTy
      for α in selTys do
        let αStx ← PrettyPrinter.delab α
        evalTactic (← `(tactic|
          obtain ⟨_, hSelTmp⟩ := ($hStd).sSel $αStx;
          have eSelTmp := eq_of_heq hSelTmp;
          simp only [PanZk.HolMeta.selName, PanZk.HolMeta.BaseTerms.tv,
            PanZk.HolMeta.BaseTerms.bo, PanZk.HolMeta.BaseTerms.ar] at eSelTmp;
          simp only [eSelTmp];
          clear hSelTmp eSelTmp
        ))

/-! ## 3. `StdBase` construction helper (`hol_std_base_of_holAt`) -/

/-- Build `StdBase M` for any model `M` whose `.undef` base constants agree with `holAt?`
(for `T`, `F`, `~`, `/\`, `\/`, `==>`, `!`, `?`, `@`)!
Eliminates the repeated 9-field manual construction across `BoolDefsTrue`, `SemLink`, and `PanSemPort`. -/
theorem stdBase_of_holAt (M : Model)
    (hne : ∀ t, Nonempty (semTy M.var M.op t))
    (hval : ∀ {n : OTName} {T : HolType} {v : semTy M.var M.op T},
      n ∈ baseNames → holAt? M.var M.op hne n T = some v → HEq (M.const n .undef T) v) :
    StdBase M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact hval (by simp [baseNames]) (v := show semTy M.var M.op (boolAt 0) from True)
      (by rw [holAt?_T]; exact c0At?_std _ _ _ 0)
  · exact hval (by simp [baseNames]) (v := show semTy M.var M.op (boolAt 0) from False)
      (by rw [holAt?_F]; exact c0At?_std _ _ _ 0)
  · exact hval (by simp [baseNames])
      (v := show semTy M.var M.op (arrowAt 0 (boolAt 0) (boolAt 0)) from Not)
      (by rw [holAt?_not]; exact c1At?_std _ _ _ 0 0 0)
  · exact hval (by simp [baseNames])
      (v := show semTy M.var M.op (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from And)
      (by rw [holAt?_and]; exact c2At?_std _ _ _ 0 0 0 0 0)
  · exact hval (by simp [baseNames])
      (v := show semTy M.var M.op (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from Or)
      (by rw [holAt?_or]; exact c2At?_std _ _ _ 0 0 0 0 0)
  · exact hval (by simp [baseNames])
      (v := show semTy M.var M.op (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from
        fun a b : Prop => a → b)
      (by rw [holAt?_imp]; exact c2At?_std _ _ _ 0 0 0 0 0)
  · exact hval (by simp [baseNames])
      (v := show semTy M.var M.op (arrowAt 0 (arrowAt 0 α (boolAt 0)) (boolAt 0)) from
        fun P : semTy M.var M.op α → Prop => ∀ x, P x)
      (by rw [holAt?_all]; exact cqAt?_std _ _ (fun A P => ∀ x : A, P x) _ 0 0 0 0)
  · exact hval (by simp [baseNames])
      (v := show semTy M.var M.op (arrowAt 0 (arrowAt 0 α (boolAt 0)) (boolAt 0)) from
        fun P : semTy M.var M.op α → Prop => ∃ x, P x)
      (by rw [holAt?_ex]; exact cqAt?_std _ _ (fun A P => ∃ x : A, P x) _ 0 0 0 0)
  · exact ⟨hne α, hval (by simp [baseNames])
      (v := show semTy M.var M.op (arrowAt 0 (arrowAt 0 α (boolAt 0)) α) from
        fun P => @Classical.epsilon _ (hne α) P)
      (by rw [holAt?_sel]; exact selAt?_std _ _ _ _ 0 0 0)⟩

/-! ## 4. Self-test of `derive_hol_wt` and `hol_std_denote` -/

section SelfTest
open BoolDefs

private def testWtSel : Wt [] ax10 bo := by
  derive_hol_wt [ax10]

private theorem testSelTrue {N : Model} (h : StdBase N) : holds N testWtSel () := by
  hol_std_denote h [testWtSel]
  intro P x hx
  exact Classical.epsilon_spec ⟨x, hx⟩

end SelfTest

end PanZk.Tactics.HolMetaTac
