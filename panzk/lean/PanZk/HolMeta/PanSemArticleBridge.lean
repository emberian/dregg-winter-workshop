import PanZk.HolMeta.PanSemPort

/-!
# Concrete Linked-Article Bridge: `articles/pancake/panSem.ot.art.xz` Export `[139]` → `PanEvaluateEquations`

Eliminates the remaining abstract gap in `HolMeta/CompilerBridge.lean`:

Previously, `checkPanSemEvaluateExport` checked only the LHS head constructor
(`HOL4.panLang.<Ctor>`) of each clause in `panSem.ot.art.xz` export `[139]`, and
`CompilerBridge` assumed `PanEvaluateEquations M R` as an abstract hypothesis.

This module closes that seam completely (`0 sorry`, `0 native_decide`, standard axioms only):

1. **Exact typed OpenTheory ASTs (`clause0_Skip .. clause19_ExtCall`)**: constructs all 18
   `noShMem` defining equations of `HOL4.panSem.evaluate` as well-typed `TTerm [] bo` values
   carrying BOTH their exact erased `Term` (matching `articles/pancake/panSem.ot.art.xz` export
   `[139]` bit-for-bit, including every binder type and constant type!) AND their constructive
   `Wt [] _ bo` typing derivations.
2. **Exact decidable checker (`checkPanSemEvaluateExact`)**: verifies via `tmBeq` (giving
   propositional equality via `tmBeq_eq`) that an exported OpenTheory theorem `th` has empty
   hypotheses and that all 18 `noShMem` clauses of `splitHolAnd (forgetAll th.concl)` are
   **syntactically and type-identical** to `clause0_Skip .. clause19_ExtCall` (plus head checks on
   the 2 `ShMem` clauses). Executed live by `panzk-art --check-port` on `panSem.ot.art.xz`!
3. **Semantic derivation (`panEvaluateEquations_of_article_export`)**: given any `StdBase M`
   model (in particular `linkModel (eLD Dx) V` produced by `LinkFastSem.linkFastSem_residual_sound`)
   satisfying `PanSemArticleModel M` (standard interpretations of auxiliary HOL4 datatypes and
   helper constants — with **zero** assumption on `HOL4.panSem.evaluate`!), derives all 27 fields
   of `PanEvaluateEquations M A.rep` directly from `checkPanSemEvaluateExact th = true` and
   `Holds M (forgetAll th.concl)`.
4. **End-to-end linked-article theorem (`linked_article_pan_evaluate_port`)**: composes
   `LinkFastSem.linkFastSem_residual_sound`, `checkPanSemEvaluateExport_clauses_hold`,
   `panEvaluateEquations_of_article_export`, and `PanSemPort.pan_evaluate_port` so every
   `CompilerBridge` soundness theorem connects directly to `checkText` + `linkFastSem` +
   `checkPanSemEvaluateExact` over the vendored Pancake OpenTheory articles!
-/

namespace PanZk.HolMeta.PanSemArticleBridge

open PanZk.OpenTheory PanZk.HolMeta PanZk.HolMeta.BaseTerms PanZk.Pancake
open Classical

set_option autoImplicit false

/-! ## 1. Typed OpenTheory Term Combinators (`TTerm`) -/

/-- An erased OpenTheory term bundled with its `Wt` typing derivation in context `Γ`. -/
structure TTerm (Γ : List HolType) (ty : HolType) where
  tm : Term
  wt : Wt Γ tm ty

def tCn {Γ : List HolType} (n : OTName) (ty : HolType) : TTerm Γ ty :=
  ⟨cn n ty, Wt.const Γ n .undef ty 0⟩

def tBv {Γ : List HolType} (i : Nat) {ty : HolType} (h : Γ[i]? = some ty := by rfl) : TTerm Γ ty :=
  ⟨bv i ty, Wt.bvar Γ i ty 0 h⟩

def tAp {Γ : List HolType} {a b : HolType} (f : TTerm Γ (ar a b)) (x : TTerm Γ a) : TTerm Γ b :=
  ⟨ap f.tm x.tm b, Wt.app Γ f.tm x.tm a b 0 0 f.wt x.wt⟩

def tLm {Γ : List HolType} (a : HolType) {b : HolType} (body : TTerm (a :: Γ) b) : TTerm Γ (ar a b) :=
  ⟨lm a body.tm (ar a b), Wt.abs Γ body.tm a b 0 0 body.wt⟩

def tFa {Γ : List HolType} (a : HolType) (body : TTerm (a :: Γ) bo) : TTerm Γ bo :=
  tAp (tCn allName (ar (ar a bo) bo)) (tLm a body)

def tEq {Γ : List HolType} (a : HolType) (l r : TTerm Γ a) : TTerm Γ bo :=
  tAp (tAp (tCn eqName (ar a (ar a bo))) l) r

def tNot {Γ : List HolType} (x : TTerm Γ bo) : TTerm Γ bo :=
  tAp (tCn notName (ar bo bo)) x

def tAnd {Γ : List HolType} (x y : TTerm Γ bo) : TTerm Γ bo :=
  tAp (tAp (tCn andName (ar bo (ar bo bo))) x) y

theorem denote_tCn (M : Model) {Γ : List HolType} (ρ : Env M.var M.op Γ) (n : OTName) (ty : HolType) :
    denote M ρ (tCn n ty).wt = M.const n .undef ty := rfl

theorem denote_tAp (M : Model) {Γ : List HolType} {a b : HolType} (ρ : Env M.var M.op Γ)
    (f : TTerm Γ (ar a b)) (x : TTerm Γ a) :
    denote M ρ (tAp f x).wt = (denote M ρ f.wt) (denote M ρ x.wt) := rfl

def envNil (M : Model) : Env M.var M.op [] := ()

theorem denote_tLm (M : Model) {Γ : List HolType} (a : HolType) {b : HolType} (ρ : Env M.var M.op Γ)
    (body : TTerm (a :: Γ) b) :
    denote M ρ (tLm a body).wt = fun v => denote M (envWith a v ρ) body.wt := rfl

theorem denote_tFa {M : Model} (hStd : StdBase M) {Γ : List HolType} (a : HolType)
    (ρ : Env M.var M.op Γ) (body : TTerm (a :: Γ) bo) :
    denote M ρ (tFa a body).wt = ∀ x : semTy M.var M.op a, denote M (envWith a x ρ) body.wt := by
  show (M.const allName .undef (ar (ar a bo) bo) : (semTy M.var M.op a → Prop) → Prop)
    (fun x => denote M (envWith a x ρ) body.wt) = _
  have hAll : (M.const allName .undef (ar (ar a bo) bo) : (semTy M.var M.op a → Prop) → Prop) =
      (fun P => ∀ x, P x) := eq_of_heq (hStd.sAll a)
  rw [hAll]

theorem denote_tEq {M : Model} {Γ : List HolType} (a : HolType) (ρ : Env M.var M.op Γ)
    (l r : TTerm Γ a) :
    denote M ρ (tEq a l r).wt = (denote M ρ l.wt = denote M ρ r.wt) := by
  change (M.const eqName .undef (arrowAt 0 a (arrowAt 0 a (boolAt 0))) :
    semTy M.var M.op a → semTy M.var M.op a → Prop)
    (denote M ρ l.wt) (denote M ρ r.wt) = _
  rw [M.eqStd a 0 0 0]

theorem denote_tNot {M : Model} (hStd : StdBase M) {Γ : List HolType} (ρ : Env M.var M.op Γ)
    (x : TTerm Γ bo) :
    denote M ρ (tNot x).wt = ¬ denote M ρ x.wt := by
  show (M.const notName .undef (ar bo bo) : Prop → Prop) (denote M ρ x.wt) = _
  have hN : (M.const notName .undef (ar bo bo) : Prop → Prop) = Not := eq_of_heq hStd.sNot
  rw [hN]

theorem denote_tAnd {M : Model} (hStd : StdBase M) {Γ : List HolType} (ρ : Env M.var M.op Γ)
    (x y : TTerm Γ bo) :
    denote M ρ (tAnd x y).wt = (denote M ρ x.wt ∧ denote M ρ y.wt) := by
  show (M.const andName .undef (ar bo (ar bo bo)) : Prop → Prop → Prop)
    (denote M ρ x.wt) (denote M ρ y.wt) = _
  have hA : (M.const andName .undef (ar bo (ar bo bo)) : Prop → Prop → Prop) = And := eq_of_heq hStd.sAnd
  rw [hA]

theorem holds_to_denote {M : Model} (t : TTerm [] bo) (h : Holds M t.tm) :
    denote M (envNil M) t.wt := by
  obtain ⟨w, hw⟩ := h
  exact cast (denote_unique M w t.wt ()) hw

/-! ## 2. Exact Erased HOL4 Types & Constant Names of `panSem.ot.art.xz` Export `[139]` -/

def tyOp0 (comps : List String) (args : List HolType := []) : HolType :=
  .mk 0 (.op ⟨comps⟩ .undef args)

def tA : HolType := tv "A"
def tFfiVar : HolType := tv "ffi"
def tOne : HolType := tyOp0 ["HOL4", "one", "one"]
def tBit0 (a : HolType) : HolType := tyOp0 ["HOL4", "fcp", "bit0"] [a]
def tCart (a b : HolType) : HolType := tyOp0 ["HOL4", "fcp", "cart"] [a, b]
def tWord : HolType := tCart bo tA
def tWord8 : HolType := tCart bo (tBit0 (tBit0 (tBit0 tOne)))
def tWord32 : HolType := tCart bo (tBit0 (tBit0 (tBit0 (tBit0 (tBit0 tOne)))))
def tNat : HolType := tyOp0 ["HOL4", "num", "num"]
def tName : HolType := tyOp0 ["HOL4", "mlstring", "mlstring"]
def tShape : HolType := tyOp0 ["HOL4", "panLang", "shape"]
def tVarKind : HolType := tyOp0 ["HOL4", "panLang", "varkind"]
def tExp : HolType := tyOp0 ["HOL4", "panLang", "exp"] [tA]
def tProg : HolType := tyOp0 ["HOL4", "panLang", "prog"] [tA]
def tWordLab : HolType := tyOp0 ["HOL4", "panSem", "word_lab"] [tA]
def tVal : HolType := tyOp0 ["HOL4", "panSem", "v"] [tA]
def tResult : HolType := tyOp0 ["HOL4", "panSem", "result"] [tA]
def tState : HolType := tyOp0 ["HOL4", "panSem", "state"] [tA, tFfiVar]
def tFfiState : HolType := tyOp0 ["HOL4", "ffi", "ffi_state"] [tFfiVar]
def tFfiName : HolType := tyOp0 ["HOL4", "ffi", "ffiname"]
def tFfiResult : HolType := tyOp0 ["HOL4", "ffi", "ffi_result"] [tFfiVar]
def tFinalEv : HolType := tyOp0 ["HOL4", "ffi", "final_event"]
def tPair (a b : HolType) : HolType := tyOp0 ["HOL4", "pair", "prod"] [a, b]
def tOpt (a : HolType) : HolType := tyOp0 ["HOL4", "option", "option"] [a]
def tList (a : HolType) : HolType := tyOp0 ["HOL4", "list", "list"] [a]
def tFmap (a b : HolType) : HolType := tyOp0 ["HOL4", "finite_map", "fmap"] [a, b]
def tLocals : HolType := tFmap tName tVal
def tMemory : HolType := ar tWord tWordLab
def tMemaddrs : HolType := ar tWord bo
def tEshapes : HolType := tFmap tName tShape
def tCode : HolType := tFmap tName (tPair (tList (tPair tName tShape)) tProg)
abbrev tCallTarget : HolType := tOpt (tPair tVarKind tName)
abbrev tCallHandler : HolType := tOpt (tPair tName (tPair tName tProg))
abbrev tCallType : HolType := tOpt (tPair tCallTarget tCallHandler)
abbrev tRet : HolType := tPair (tOpt tResult) tState

-- Exact HOL4 constant names from `panSem.ot.art.xz` export `[139]`
def nPair : OTName := ⟨["HOL4", "pair", ","]⟩
def nPairCase : OTName := ⟨["HOL4", "pair", "pair_CASE"]⟩
def nUncurry : OTName := ⟨["HOL4", "pair", "UNCURRY"]⟩
def nNone : OTName := ⟨["HOL4", "option", "NONE"]⟩
def nSome : OTName := ⟨["HOL4", "option", "SOME"]⟩
def nOptCase : OTName := ⟨["HOL4", "option", "option_CASE"]⟩
def nCond : OTName := ⟨["HOL4", "bool", "COND"]⟩
def nLet : OTName := ⟨["HOL4", "bool", "LET"]⟩
def nK : OTName := ⟨["HOL4", "combin", "K"]⟩
def nFlookup : OTName := ⟨["HOL4", "finite_map", "FLOOKUP"]⟩
def nFupdate : OTName := ⟨["HOL4", "finite_map", "FUPDATE"]⟩
def nOptMmap : OTName := ⟨["HOL4", "list", "OPT_MMAP"]⟩
def nZero : OTName := ⟨["HOL4", "num", "0"]⟩
def nArithZero : OTName := ⟨["HOL4", "arithmetic", "ZERO"]⟩
def nBit1 : OTName := ⟨["HOL4", "arithmetic", "BIT1"]⟩
def nBit2 : OTName := ⟨["HOL4", "arithmetic", "BIT2"]⟩
def nLe : OTName := ⟨["HOL4", "arithmetic", "<="]⟩
def nN2w : OTName := ⟨["HOL4", "words", "n2w"]⟩
def nW2n : OTName := ⟨["HOL4", "words", "w2n"]⟩
def nW2w : OTName := ⟨["HOL4", "words", "w2w"]⟩
def nReadBytes : OTName := ⟨["HOL4", "misc", "read_bytearray"]⟩
def nFfiExtCall : OTName := ⟨["HOL4", "ffi", "ExtCall"]⟩
def nCallFfi : OTName := ⟨["HOL4", "ffi", "call_FFI"]⟩
def nFfiResCase : OTName := ⟨["HOL4", "ffi", "ffi_result_CASE"]⟩

def nSkip : OTName := ⟨["HOL4", "panLang", "Skip"]⟩
def nDec : OTName := ⟨["HOL4", "panLang", "Dec"]⟩
def nAssign : OTName := ⟨["HOL4", "panLang", "Assign"]⟩
def nStore : OTName := ⟨["HOL4", "panLang", "Store"]⟩
def nStore32 : OTName := ⟨["HOL4", "panLang", "Store32"]⟩
def nStoreByte : OTName := ⟨["HOL4", "panLang", "StoreByte"]⟩
def nSeq : OTName := ⟨["HOL4", "panLang", "Seq"]⟩
def nIf : OTName := ⟨["HOL4", "panLang", "If"]⟩
def nBreakP : OTName := ⟨["HOL4", "panLang", "Break"]⟩
def nContP : OTName := ⟨["HOL4", "panLang", "Continue"]⟩
def nWhile : OTName := ⟨["HOL4", "panLang", "While"]⟩
def nReturnP : OTName := ⟨["HOL4", "panLang", "Return"]⟩
def nRaise : OTName := ⟨["HOL4", "panLang", "Raise"]⟩
def nTick : OTName := ⟨["HOL4", "panLang", "Tick"]⟩
def nAnnot : OTName := ⟨["HOL4", "panLang", "Annot"]⟩
def nCall : OTName := ⟨["HOL4", "panLang", "Call"]⟩
def nDecCall : OTName := ⟨["HOL4", "panLang", "DecCall"]⟩
def nExtCall : OTName := ⟨["HOL4", "panLang", "ExtCall"]⟩
def nLocal : OTName := ⟨["HOL4", "panLang", "Local"]⟩
def nSizeOfShape : OTName := ⟨["HOL4", "panLang", "size_of_shape"]⟩

def nError : OTName := ⟨["HOL4", "panSem", "Error"]⟩
def nTimeOut : OTName := ⟨["HOL4", "panSem", "TimeOut"]⟩
def nBreakR : OTName := ⟨["HOL4", "panSem", "Break"]⟩
def nContR : OTName := ⟨["HOL4", "panSem", "Continue"]⟩
def nReturnR : OTName := ⟨["HOL4", "panSem", "Return"]⟩
def nExceptionR : OTName := ⟨["HOL4", "panSem", "Exception"]⟩
def nFinalFfiR : OTName := ⟨["HOL4", "panSem", "FinalFFI"]⟩
def nResCase : OTName := ⟨["HOL4", "panSem", "result_CASE"]⟩
def nVCase : OTName := ⟨["HOL4", "panSem", "v_CASE"]⟩
def nWlCase : OTName := ⟨["HOL4", "panSem", "word_lab_CASE"]⟩
def nEval : OTName := ⟨["HOL4", "panSem", "eval"]⟩
def nEvaluate : OTName := holPanSemEvaluateName
def nFlatten : OTName := ⟨["HOL4", "panSem", "flatten"]⟩
def nIsValid : OTName := ⟨["HOL4", "panSem", "is_valid_value"]⟩
def nSetKVar : OTName := ⟨["HOL4", "panSem", "set_kvar"]⟩
def nSetVar : OTName := ⟨["HOL4", "panSem", "set_var"]⟩
def nEmptyLocals : OTName := ⟨["HOL4", "panSem", "empty_locals"]⟩
def nDecClock : OTName := ⟨["HOL4", "panSem", "dec_clock"]⟩
def nResVar : OTName := ⟨["HOL4", "panSem", "res_var"]⟩
def nMemStores : OTName := ⟨["HOL4", "panSem", "mem_stores"]⟩
def nMemStore32 : OTName := ⟨["HOL4", "panSem", "mem_store_32"]⟩
def nMemStoreByte : OTName := ⟨["HOL4", "panSem", "mem_store_byte"]⟩
def nMemLoadByte : OTName := ⟨["HOL4", "panSem", "mem_load_byte"]⟩
def nWriteBytes : OTName := ⟨["HOL4", "panSem", "write_bytearray"]⟩
def nLookupCode : OTName := ⟨["HOL4", "panSem", "lookup_code"]⟩
def nShapeOf : OTName := ⟨["HOL4", "panSem", "shape_of"]⟩

def nSelLocals : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.locals"]⟩
def nFupdLocals : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.locals_fupd"]⟩
def nSelMemory : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.memory"]⟩
def nFupdMemory : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.memory_fupd"]⟩
def nSelMemaddrs : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.memaddrs"]⟩
def nSelBe : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.be"]⟩
def nSelClock : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.clock"]⟩
def nSelEshapes : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.eshapes"]⟩
def nSelCode : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.code"]⟩
def nSelFfi : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.ffi"]⟩
def nFupdFfi : OTName := ⟨["HOL4", "panSem", "recordtype.state.seldef.ffi_fupd"]⟩

/-! ## 3. Exact Typed ASTs of All 18 `noShMem` Clauses in Export `[139]` -/

section Clauses

private def mkPair {Γ : List HolType} {a b : HolType} (x : TTerm Γ a) (y : TTerm Γ b) : TTerm Γ (tPair a b) :=
  tAp (tAp (tCn nPair (ar a (ar b (tPair a b)))) x) y

private def mkPairCase {Γ : List HolType} {a b c : HolType} (p : TTerm Γ (tPair a b))
    (f : TTerm Γ (ar a (ar b c))) : TTerm Γ c :=
  tAp (tAp (tCn nPairCase (ar (tPair a b) (ar (ar a (ar b c)) c))) p) f

private def mkUncurry {Γ : List HolType} {a b c : HolType} (f : TTerm Γ (ar a (ar b c))) :
    TTerm Γ (ar (tPair a b) c) :=
  tAp (tCn nUncurry (ar (ar a (ar b c)) (ar (tPair a b) c))) f

private def mkOptCase {Γ : List HolType} {a b : HolType} (o : TTerm Γ (tOpt a))
    (n : TTerm Γ b) (s : TTerm Γ (ar a b)) : TTerm Γ b :=
  tAp (tAp (tAp (tCn nOptCase (ar (tOpt a) (ar b (ar (ar a b) b)))) o) n) s

private def mkCond {Γ : List HolType} {a : HolType} (c : TTerm Γ bo) (t e : TTerm Γ a) : TTerm Γ a :=
  tAp (tAp (tAp (tCn nCond (ar bo (ar a (ar a a)))) c) t) e

private def mkLet {Γ : List HolType} {a b : HolType} (f : TTerm Γ (ar a b)) (x : TTerm Γ a) : TTerm Γ b :=
  tAp (tAp (tCn nLet (ar (ar a b) (ar a b))) f) x

private def mkK {Γ : List HolType} {a : HolType} (x : TTerm Γ a) : TTerm Γ (ar a a) :=
  tAp (tCn nK (ar a (ar a a))) x

private def mkNoneR {Γ : List HolType} : TTerm Γ (tOpt tResult) :=
  tCn nNone (tOpt tResult)

private def mkSomeR {Γ : List HolType} (r : TTerm Γ tResult) : TTerm Γ (tOpt tResult) :=
  tAp (tCn nSome (ar tResult (tOpt tResult))) r

private def mkErr {Γ : List HolType} (s : TTerm Γ tState) : TTerm Γ tRet :=
  mkPair (mkSomeR (tCn nError tResult)) s

private def mkTimeout {Γ : List HolType} (s : TTerm Γ tState) : TTerm Γ tRet :=
  mkPair (mkSomeR (tCn nTimeOut tResult)) (tAp (tCn nEmptyLocals (ar tState tState)) s)

private def mkEv {Γ : List HolType} (p : TTerm Γ tProg) (s : TTerm Γ tState) : TTerm Γ tRet :=
  tAp (tCn nEvaluate (ar (tPair tProg tState) tRet)) (mkPair p s)

private def mkEval {Γ : List HolType} (s : TTerm Γ tState) (e : TTerm Γ tExp) : TTerm Γ (tOpt tVal) :=
  tAp (tAp (tCn nEval (ar tState (ar tExp (tOpt tVal)))) s) e

private def mkVCase {Γ : List HolType} (v : TTerm Γ tVal)
    (bW : TTerm Γ (ar tWordLab tRet)) (bS : TTerm Γ (ar (tList tVal) tRet)) : TTerm Γ tRet :=
  tAp (tAp (tAp (tCn nVCase (ar tVal (ar (ar tWordLab tRet) (ar (ar (tList tVal) tRet) tRet)))) v) bW) bS

private def mkWlCase {Γ : List HolType} (wl : TTerm Γ tWordLab) (bW : TTerm Γ (ar tWord tRet)) : TTerm Γ tRet :=
  tAp (tAp (tCn nWlCase (ar tWordLab (ar (ar tWord tRet) tRet))) wl) bW

private def mkResCase {Γ : List HolType} (r : TTerm Γ tResult)
    (bErr bTo bBrk bCnt : TTerm Γ tRet) (bRet : TTerm Γ (ar tVal tRet))
    (bExc : TTerm Γ (ar tName (ar tVal tRet))) (bFfi : TTerm Γ (ar tFinalEv tRet)) : TTerm Γ tRet :=
  tAp (tAp (tAp (tAp (tAp (tAp (tAp (tAp
    (tCn nResCase (ar tResult (ar tRet (ar tRet (ar tRet (ar tRet
      (ar (ar tVal tRet) (ar (ar tName (ar tVal tRet)) (ar (ar tFinalEv tRet) tRet)))))))))
    r) bErr) bTo) bBrk) bCnt) bRet) bExc) bFfi

private def mkWithLocals {Γ : List HolType} (l : TTerm Γ tLocals) (s : TTerm Γ tState) : TTerm Γ tState :=
  tAp (tAp (tCn nFupdLocals (ar (ar tLocals tLocals) (ar tState tState))) (mkK l)) s

private def mkWithMemory {Γ : List HolType} (m : TTerm Γ tMemory) (s : TTerm Γ tState) : TTerm Γ tState :=
  tAp (tAp (tCn nFupdMemory (ar (ar tMemory tMemory) (ar tState tState))) (mkK m)) s

private def mkWithFfi {Γ : List HolType} (f : TTerm Γ tFfiState) (s : TTerm Γ tState) : TTerm Γ tState :=
  tAp (tAp (tCn nFupdFfi (ar (ar tFfiState tFfiState) (ar tState tState))) (mkK f)) s

private def mk32 {Γ : List HolType} : TTerm Γ tNat :=
  let z := tCn nArithZero tNat
  let b1 := tCn nBit1 (ar tNat tNat)
  let b2 := tCn nBit2 (ar tNat tNat)
  tAp b2 (tAp b1 (tAp b1 (tAp b1 (tAp b1 z))))

/-- Clause 0: `∀ s. evaluate (Skip, s) = (NONE, s)` -/
def clause0_Skip : TTerm [] bo :=
  tFa tState (tEq tRet (mkEv (tCn nSkip tProg) (tBv 0)) (mkPair mkNoneR (tBv 0)))

/-- Clause 1: `∀ v shape s prog e. evaluate (Dec v shape e prog, s) = ...` -/
def clause1_Dec : TTerm [] bo :=
  tFa tName <| tFa tShape <| tFa tState <| tFa tProg <| tFa tExp <|
    -- Γ: 0=e, 1=prog, 2=s, 3=shape, 4=v
    let pDec := tAp (tAp (tAp (tAp (tCn nDec (ar tName (ar tShape (ar tExp (ar tProg tProg)))))
      (tBv 4)) (tBv 3)) (tBv 0)) (tBv 1)
    let rhs := mkOptCase (mkEval (tBv 2) (tBv 0)) (mkErr (tBv 2)) (tLm tVal (
      -- Γ: 0=value, 1=e, 2=prog, 3=s, 4=shape, 5=v
      let sLocs := tAp (tCn nSelLocals (ar tState tLocals)) (tBv 3)
      let updLocs := tAp (tAp (tCn nFupdate (ar tLocals (ar (tPair tName tVal) tLocals))) sLocs)
        (mkPair (tBv 5) (tBv 0))
      let s' := mkWithLocals updLocs (tBv 3)
      let cont := mkUncurry (tLm (tOpt tResult) (tLm tState (
        -- Γ: 0=st, 1=res, 2=value, 3=e, 4=prog, 5=s, 6=shape, 7=v
        let stLocs := tAp (tCn nSelLocals (ar tState tLocals)) (tBv 0)
        let origLoc := tAp (tAp (tCn nFlookup (ar tLocals (ar tName (tOpt tVal))))
          (tAp (tCn nSelLocals (ar tState tLocals)) (tBv 5))) (tBv 7)
        let resLocs := tAp (tAp (tCn nResVar (ar tLocals (ar (tPair tName (tOpt tVal)) tLocals))) stLocs)
          (mkPair (tBv 7) origLoc)
        mkPair (tBv 1) (mkWithLocals resLocs (tBv 0)))))
      mkLet cont (mkEv (tBv 2) s')))
    tEq tRet (mkEv pDec (tBv 2)) rhs

/-- Clause 2: `∀ vk v src s. evaluate (Assign vk v src, s) = ...` -/
def clause2_Assign : TTerm [] bo :=
  tFa tVarKind <| tFa tName <| tFa tExp <| tFa tState <|
    -- Γ: 0=s, 1=src, 2=v, 3=vk
    let pAss := tAp (tAp (tAp (tCn nAssign (ar tVarKind (ar tName (ar tExp tProg)))) (tBv 3)) (tBv 2)) (tBv 1)
    let rhs := mkOptCase (mkEval (tBv 0) (tBv 1)) (mkErr (tBv 0)) (tLm tVal (
      -- Γ: 0=val, 1=s, 2=src, 3=v, 4=vk
      let valid := tAp (tAp (tAp (tAp (tCn nIsValid (ar tState (ar tVarKind (ar tName (ar tVal bo)))))
        (tBv 1)) (tBv 4)) (tBv 3)) (tBv 0)
      let s' := tAp (tAp (tAp (tAp (tCn nSetKVar (ar tVarKind (ar tName (ar tVal (ar tState tState)))))
        (tBv 4)) (tBv 3)) (tBv 0)) (tBv 1)
      mkCond valid (mkPair mkNoneR s') (mkErr (tBv 1))))
    tEq tRet (mkEv pAss (tBv 0)) rhs

/-- Clause 3: `∀ src s dst. evaluate (Store dst src, s) = ...` -/
def clause3_Store : TTerm [] bo :=
  tFa tExp <| tFa tState <| tFa tExp <|
    -- Γ: 0=dst, 1=s, 2=src
    let pSt := tAp (tAp (tCn nStore (ar tExp (ar tExp tProg))) (tBv 0)) (tBv 2)
    let rhs := mkPairCase (mkPair (mkEval (tBv 1) (tBv 0)) (mkEval (tBv 1) (tBv 2)))
      (tLm (tOpt tVal) (tLm (tOpt tVal) (
        -- Γ: 0=v3, 1=v2, 2=dst, 3=s, 4=src
        mkOptCase (tBv 1) (mkErr (tBv 3)) (tLm tVal (
          -- Γ: 0=v5, 1=v3, 2=v2, 3=dst, 4=s, 5=src
          mkVCase (tBv 0)
            (tLm tWordLab (
              -- Γ: 0=v8, 1=v5, 2=v3, 3=v2, 4=dst, 5=s, 6=src
              mkOptCase (tBv 2) (mkErr (tBv 5)) (tLm tVal (
                -- Γ: 0=val, 1=v8, 2=v5, 3=v3, 4=v2, 5=dst, 6=s, 7=src
                mkWlCase (tBv 1) (tLm tWord (
                  -- Γ: 0=addr, 1=val, 2=v8, 3=v5, 4=v3, 5=v2, 6=dst, 7=s, 8=src
                  let flat := tAp (tCn nFlatten (ar tVal (tList tWordLab))) (tBv 1)
                  let ma := tAp (tCn nSelMemaddrs (ar tState tMemaddrs)) (tBv 7)
                  let mem := tAp (tCn nSelMemory (ar tState tMemory)) (tBv 7)
                  let ms := tAp (tAp (tAp (tAp (tCn nMemStores
                    (ar tWord (ar (tList tWordLab) (ar tMemaddrs (ar tMemory (tOpt tMemory))))))
                    (tBv 0)) flat) ma) mem
                  mkOptCase ms (mkErr (tBv 7)) (tLm tMemory (
                    mkPair mkNoneR (mkWithMemory (tBv 0) (tBv 8))))))))))
            (tLm (tList tVal) (mkErr (tBv 5))))))))
    tEq tRet (mkEv pSt (tBv 1)) rhs

/-- Clause 4: `∀ src s dst. evaluate (Store32 dst src, s) = ...` -/
def clause4_Store32 : TTerm [] bo :=
  tFa tExp <| tFa tState <| tFa tExp <|
    let pSt := tAp (tAp (tCn nStore32 (ar tExp (ar tExp tProg))) (tBv 0)) (tBv 2)
    let rhs := mkPairCase (mkPair (mkEval (tBv 1) (tBv 0)) (mkEval (tBv 1) (tBv 2)))
      (tLm (tOpt tVal) (tLm (tOpt tVal) (
        mkOptCase (tBv 1) (mkErr (tBv 3)) (tLm tVal (
          mkVCase (tBv 0)
            (tLm tWordLab (
              mkOptCase (tBv 2) (mkErr (tBv 5)) (tLm tVal (
                mkVCase (tBv 0)
                  (tLm tWordLab (
                    mkWlCase (tBv 0) (tLm tWord (
                      -- Γ: 0=wval(x9), 1=v8(x8), 2=v7(x7), 3=v6(x6), 4=v5, 5=v4, 6=v3, 7=dst, 8=s, 9=src
                      mkWlCase (tBv 3) (tLm tWord (
                        -- Γ: 0=addr(x10), 1=wval(x9), ..., 9=s
                        let mem := tAp (tCn nSelMemory (ar tState tMemory)) (tBv 9)
                        let ma := tAp (tCn nSelMemaddrs (ar tState tMemaddrs)) (tBv 9)
                        let be := tAp (tCn nSelBe (ar tState bo)) (tBv 9)
                        let w32 := tAp (tCn nW2w (ar tWord tWord32)) (tBv 1)
                        let ms := tAp (tAp (tAp (tAp (tAp (tCn nMemStore32
                          (ar tMemory (ar tMemaddrs (ar bo (ar tWord (ar tWord32 (tOpt tMemory)))))))
                          mem) ma) be) (tBv 0)) w32
                        mkOptCase ms (mkErr (tBv 9)) (tLm tMemory (
                          mkPair mkNoneR (mkWithMemory (tBv 0) (tBv 10))))))))))
                  (tLm (tList tVal) (mkErr (tBv 7)))))))
            (tLm (tList tVal) (mkErr (tBv 5))))))))
    tEq tRet (mkEv pSt (tBv 1)) rhs

/-- Clause 5: `∀ src s dst. evaluate (StoreByte dst src, s) = ...` -/
def clause5_StoreByte : TTerm [] bo :=
  tFa tExp <| tFa tState <| tFa tExp <|
    let pSt := tAp (tAp (tCn nStoreByte (ar tExp (ar tExp tProg))) (tBv 0)) (tBv 2)
    let rhs := mkPairCase (mkPair (mkEval (tBv 1) (tBv 0)) (mkEval (tBv 1) (tBv 2)))
      (tLm (tOpt tVal) (tLm (tOpt tVal) (
        mkOptCase (tBv 1) (mkErr (tBv 3)) (tLm tVal (
          mkVCase (tBv 0)
            (tLm tWordLab (
              mkOptCase (tBv 2) (mkErr (tBv 5)) (tLm tVal (
                mkVCase (tBv 0)
                  (tLm tWordLab (
                    mkWlCase (tBv 0) (tLm tWord (
                      mkWlCase (tBv 3) (tLm tWord (
                        let mem := tAp (tCn nSelMemory (ar tState tMemory)) (tBv 9)
                        let ma := tAp (tCn nSelMemaddrs (ar tState tMemaddrs)) (tBv 9)
                        let be := tAp (tCn nSelBe (ar tState bo)) (tBv 9)
                        let w8 := tAp (tCn nW2w (ar tWord tWord8)) (tBv 1)
                        let ms := tAp (tAp (tAp (tAp (tAp (tCn nMemStoreByte
                          (ar tMemory (ar tMemaddrs (ar bo (ar tWord (ar tWord8 (tOpt tMemory)))))))
                          mem) ma) be) (tBv 0)) w8
                        mkOptCase ms (mkErr (tBv 9)) (tLm tMemory (
                          mkPair mkNoneR (mkWithMemory (tBv 0) (tBv 10))))))))))
                  (tLm (tList tVal) (mkErr (tBv 7)))))))
            (tLm (tList tVal) (mkErr (tBv 5))))))))
    tEq tRet (mkEv pSt (tBv 1)) rhs

/-- Clause 8: `∀ s c2 c1. evaluate (Seq c1 c2, s) = ...` -/
def clause8_Seq : TTerm [] bo :=
  tFa tState <| tFa tProg <| tFa tProg <|
    -- Γ: 0=c1, 1=c2, 2=s
    let pSeq := tAp (tAp (tCn nSeq (ar tProg (ar tProg tProg))) (tBv 0)) (tBv 1)
    let cont := mkUncurry (tLm (tOpt tResult) (tLm tState (
      -- Γ: 0=s1, 1=res, 2=c1, 3=c2, 4=s
      mkCond (tEq (tOpt tResult) (tBv 1) mkNoneR) (mkEv (tBv 3) (tBv 0)) (mkPair (tBv 1) (tBv 0)))))
    tEq tRet (mkEv pSeq (tBv 2)) (mkLet cont (mkEv (tBv 0) (tBv 2)))

/-- Clause 9: `∀ s e c2 c1. evaluate (If e c1 c2, s) = ...` -/
def clause9_If : TTerm [] bo :=
  tFa tState <| tFa tExp <| tFa tProg <| tFa tProg <|
    -- Γ: 0=c1, 1=c2, 2=e, 3=s
    let pIf := tAp (tAp (tAp (tCn nIf (ar tExp (ar tProg (ar tProg tProg)))) (tBv 2)) (tBv 0)) (tBv 1)
    let rhs := mkOptCase (mkEval (tBv 3) (tBv 2)) (mkErr (tBv 3)) (tLm tVal (
      mkVCase (tBv 0)
        (tLm tWordLab (
          mkWlCase (tBv 0) (tLm tWord (
            -- Γ: 0=w, 1=wl, 2=v, 3=c1, 4=c2, 5=e, 6=s
            let w0 := tAp (tCn nN2w (ar tNat tWord)) (tCn nZero tNat)
            let br := mkCond (tNot (tEq tWord (tBv 0) w0)) (tBv 3) (tBv 4)
            mkEv br (tBv 6)))))
        (tLm (tList tVal) (mkErr (tBv 5)))))
    tEq tRet (mkEv pIf (tBv 3)) rhs

/-- Clause 10: `∀ s. evaluate (Break, s) = (SOME Break, s)` -/
def clause10_Break : TTerm [] bo :=
  tFa tState (tEq tRet (mkEv (tCn nBreakP tProg) (tBv 0)) (mkPair (mkSomeR (tCn nBreakR tResult)) (tBv 0)))

/-- Clause 11: `∀ s. evaluate (Continue, s) = (SOME Continue, s)` -/
def clause11_Continue : TTerm [] bo :=
  tFa tState (tEq tRet (mkEv (tCn nContP tProg) (tBv 0)) (mkPair (mkSomeR (tCn nContR tResult)) (tBv 0)))

/-- Clause 12: `∀ s e c. evaluate (While e c, s) = ...` -/
def clause12_While : TTerm [] bo :=
  tFa tState <| tFa tExp <| tFa tProg <|
    -- Γ: 0=c, 1=e, 2=s
    let pWh := tAp (tAp (tCn nWhile (ar tExp (ar tProg tProg))) (tBv 1)) (tBv 0)
    let rhs := mkOptCase (mkEval (tBv 2) (tBv 1)) (mkErr (tBv 2)) (tLm tVal (
      mkVCase (tBv 0)
        (tLm tWordLab (
          mkWlCase (tBv 0) (tLm tWord (
            -- Γ: 0=w, 1=wl, 2=v, 3=c, 4=e, 5=s
            let w0 := tAp (tCn nN2w (ar tNat tWord)) (tCn nZero tNat)
            let clk0 := tEq tNat (tAp (tCn nSelClock (ar tState tNat)) (tBv 5)) (tCn nZero tNat)
            let decS := tAp (tCn nDecClock (ar tState tState)) (tBv 5)
            let cont := mkUncurry (tLm (tOpt tResult) (tLm tState (
              -- Γ: 0=st, 1=res, 2=w, 3=wl, 4=v, 5=c, 6=e, 7=s
              let recWh := mkEv (tAp (tAp (tCn nWhile (ar tExp (ar tProg tProg))) (tBv 6)) (tBv 5)) (tBv 0)
              mkOptCase (tBv 1) recWh (tLm tResult (
                -- Γ: 0=r, 1=st, 2=res, 3=w, 4=wl, 5=v, 6=c, 7=e, 8=s
                let pass := mkPair (tBv 2) (tBv 1)
                let recWh' := mkEv (tAp (tAp (tCn nWhile (ar tExp (ar tProg tProg))) (tBv 7)) (tBv 6)) (tBv 1)
                mkResCase (tBv 0)
                  pass pass (mkPair mkNoneR (tBv 1)) recWh'
                  (tLm tVal (mkPair (tBv 3) (tBv 2)))
                  (tLm tName (tLm tVal (mkPair (tBv 4) (tBv 3))))
                  (tLm tFinalEv (mkPair (tBv 3) (tBv 2))))))))
            mkCond (tNot (tEq tWord (tBv 0) w0))
              (mkCond clk0 (mkTimeout (tBv 5)) (mkLet cont (mkEv (tBv 3) decS)))
              (mkPair mkNoneR (tBv 5))))))
        (tLm (tList tVal) (mkErr (tBv 4)))))
    tEq tRet (mkEv pWh (tBv 2)) rhs

/-- Clause 13: `∀ s e. evaluate (Return e, s) = ...` -/
def clause13_Return : TTerm [] bo :=
  tFa tState <| tFa tExp <|
    -- Γ: 0=e, 1=s
    let pRet := tAp (tCn nReturnP (ar tExp tProg)) (tBv 0)
    let rhs := mkOptCase (mkEval (tBv 1) (tBv 0)) (mkErr (tBv 1)) (tLm tVal (
      -- Γ: 0=val, 1=e, 2=s
      let sz := tAp (tCn nSizeOfShape (ar tShape tNat)) (tAp (tCn nShapeOf (ar tVal tShape)) (tBv 0))
      let okSz := tAp (tAp (tCn nLe (ar tNat (ar tNat bo))) sz) mk32
      let retPair := mkPair (mkSomeR (tAp (tCn nReturnR (ar tVal tResult)) (tBv 0)))
        (tAp (tCn nEmptyLocals (ar tState tState)) (tBv 2))
      mkCond okSz retPair (mkErr (tBv 2))))
    tEq tRet (mkEv pRet (tBv 1)) rhs

/-- Clause 14: `∀ s eid e. evaluate (Raise eid e, s) = ...` -/
def clause14_Raise : TTerm [] bo :=
  tFa tState <| tFa tName <| tFa tExp <|
    -- Γ: 0=e, 1=eid, 2=s
    let pRaise := tAp (tAp (tCn nRaise (ar tName (ar tExp tProg))) (tBv 1)) (tBv 0)
    let fl := tAp (tAp (tCn nFlookup (ar tEshapes (ar tName (tOpt tShape))))
      (tAp (tCn nSelEshapes (ar tState tEshapes)) (tBv 2))) (tBv 1)
    let rhs := mkPairCase (mkPair fl (mkEval (tBv 2) (tBv 0)))
      (tLm (tOpt tShape) (tLm (tOpt tVal) (
        -- Γ: 0=ov, 1=osh, 2=e, 3=eid, 4=s
        mkOptCase (tBv 1) (mkErr (tBv 4)) (tLm tShape (
          -- Γ: 0=sh, 1=ov, 2=osh, 3=e, 4=eid, 5=s
          mkOptCase (tBv 1) (mkErr (tBv 5)) (tLm tVal (
            -- Γ: 0=val, 1=sh, 2=ov, 3=osh, 4=e, 5=eid, 6=s
            let shOf := tAp (tCn nShapeOf (ar tVal tShape)) (tBv 0)
            let ok := tAnd (tEq tShape shOf (tBv 1))
              (tAp (tAp (tCn nLe (ar tNat (ar tNat bo))) (tAp (tCn nSizeOfShape (ar tShape tNat)) shOf)) mk32)
            let excPair := mkPair (mkSomeR (tAp (tAp (tCn nExceptionR (ar tName (ar tVal tResult))) (tBv 5)) (tBv 0)))
              (tAp (tCn nEmptyLocals (ar tState tState)) (tBv 6))
            mkCond ok excPair (mkErr (tBv 6)))))))))
    tEq tRet (mkEv pRaise (tBv 2)) rhs

/-- Clause 15: `∀ s. evaluate (Tick, s) = ...` -/
def clause15_Tick : TTerm [] bo :=
  tFa tState <|
    let clk0 := tEq tNat (tAp (tCn nSelClock (ar tState tNat)) (tBv 0)) (tCn nZero tNat)
    let rhs := mkCond clk0 (mkTimeout (tBv 0)) (mkPair mkNoneR (tAp (tCn nDecClock (ar tState tState)) (tBv 0)))
    tEq tRet (mkEv (tCn nTick tProg) (tBv 0)) rhs

/-- Clause 16: `∀ v1 v0 s. evaluate (Annot v0 v1, s) = (NONE, s)` -/
def clause16_Annot : TTerm [] bo :=
  tFa tName <| tFa tName <| tFa tState <|
    -- Γ: 0=s, 1=v0, 2=v1
    let pAn := tAp (tAp (tCn nAnnot (ar tName (ar tName tProg))) (tBv 1)) (tBv 2)
    tEq tRet (mkEv pAn (tBv 0)) (mkPair mkNoneR (tBv 0))

/-- Clause 17: `∀ s fname caltyp argexps. evaluate (Call caltyp fname argexps, s) = ...` -/
def clause17_Call : TTerm [] bo :=
  tFa tState <| tFa tName <| tFa tCallType <| tFa (tList tExp) <|
    -- Γ: 0=argexps, 1=caltyp, 2=fname, 3=s
    let pCall := tAp (tAp (tAp (tCn nCall (ar tCallType (ar tName (ar (tList tExp) tProg))))
      (tBv 1)) (tBv 2)) (tBv 0)
    let evArgs := tAp (tAp (tCn nOptMmap (ar (ar tExp (tOpt tVal)) (ar (tList tExp) (tOpt (tList tVal)))))
      (tAp (tCn nEval (ar tState (ar tExp (tOpt tVal)))) (tBv 3))) (tBv 0)
    let rhs := mkOptCase evArgs (mkErr (tBv 3)) (tLm (tList tVal) (
      -- Γ: 0=args, 1=argexps, 2=caltyp, 3=fname, 4=s
      let lc := tAp (tAp (tAp (tCn nLookupCode (ar tCode (ar tName (ar (tList tVal) (tOpt (tPair tProg tLocals))))))
        (tAp (tCn nSelCode (ar tState tCode)) (tBv 4))) (tBv 3)) (tBv 0)
      mkOptCase lc (mkErr (tBv 4)) (tLm (tPair tProg tLocals) (
        mkPairCase (tBv 0) (tLm tProg (tLm tLocals (
          -- Γ: 0=newLocs(x7), 1=prog(x6), 2=v5, 3=args, 4=argexps, 5=caltyp(x2), 6=fname, 7=s(x0)
          let clk0 := tEq tNat (tAp (tCn nSelClock (ar tState tNat)) (tBv 7)) (tCn nZero tNat)
          let calleeS := mkWithLocals (tBv 0) (tAp (tCn nDecClock (ar tState tState)) (tBv 7))
          let cont := tLm tRet (mkPairCase (tBv 0) (tLm (tOpt tResult) (tLm tState (
            -- Γ: 0=st(x10), 1=cr(x9), 2=x8, 3=newLocs, 4=prog, 5=v5, 6=args, 7=argexps, 8=caltyp(x2), 9=fname, 10=s(x0)
            mkOptCase (tBv 1) (mkErr (tBv 0)) (tLm tResult (
              -- Γ: 0=r(x11), 1=st(x10), ..., 9=caltyp(x2), 11=s(x0)
              let emp := tAp (tCn nEmptyLocals (ar tState tState)) (tBv 1)
              let bErr := mkPair (mkSomeR (tCn nError tResult)) emp
              let bTo := mkPair (mkSomeR (tCn nTimeOut tResult)) emp
              let bBC := mkErr (tBv 1)
              let bRet := tLm tVal (
                -- Γ: 0=rv(x12), 1=r, 2=st(x10), ..., 10=caltyp(x2), 12=s(x0)
                let tailRet := mkPair (mkSomeR (tAp (tCn nReturnR (ar tVal tResult)) (tBv 0)))
                  (tAp (tCn nEmptyLocals (ar tState tState)) (tBv 2))
                mkOptCase (tBv 10) tailRet (tLm (tPair tCallTarget tCallHandler) (
                  mkPairCase (tBv 0) (tLm tCallTarget (tLm tCallHandler (
                    -- Γ: 0=h(x15), 1=t(x14), 2=p(x13), 3=rv(x12), 4=r, 5=st(x10), ..., 15=s(x0)
                    let restoreLocs := mkWithLocals (tAp (tCn nSelLocals (ar tState tLocals)) (tBv 15)) (tBv 5)
                    mkOptCase (tBv 1) (mkPair mkNoneR restoreLocs) (tLm (tPair tVarKind tName) (
                      mkPairCase (tBv 0) (tLm tVarKind (tLm tName (
                        -- Γ: 0=v(x18), 1=vk(x17), 2=p(x16), 3=h, 4=t, 5=p13, 6=rv(x12), 7=r, 8=st(x10), ..., 18=s(x0)
                        let valid := tAp (tAp (tAp (tAp (tCn nIsValid (ar tState (ar tVarKind (ar tName (ar tVal bo)))))
                          (tBv 18)) (tBv 1)) (tBv 0)) (tBv 6)
                        let restoreLocs' := mkWithLocals (tAp (tCn nSelLocals (ar tState tLocals)) (tBv 18)) (tBv 8)
                        let setS := tAp (tAp (tAp (tAp (tCn nSetKVar (ar tVarKind (ar tName (ar tVal (ar tState tState)))))
                          (tBv 1)) (tBv 0)) (tBv 6)) restoreLocs'
                        mkCond valid (mkPair mkNoneR setS) (mkErr (tBv 8)))))))))))))
              let bExc := tLm tName (tLm tVal (
                -- Γ: 0=evVal(x13), 1=ev(x12), 2=r, 3=st(x10), ..., 11=caltyp(x2), 13=s(x0)
                let propExc := mkPair (mkSomeR (tAp (tAp (tCn nExceptionR (ar tName (ar tVal tResult))) (tBv 1)) (tBv 0)))
                  (tAp (tCn nEmptyLocals (ar tState tState)) (tBv 3))
                mkOptCase (tBv 11) propExc (tLm (tPair tCallTarget tCallHandler) (
                  mkPairCase (tBv 0) (tLm tCallTarget (tLm tCallHandler (
                    -- Γ: 0=h(x16), 1=t(x15), 2=p(x14), 3=evVal(x13), 4=ev(x12), 5=r, 6=st(x10), ..., 16=s(x0)
                    let propExc' := mkPair (mkSomeR (tAp (tAp (tCn nExceptionR (ar tName (ar tVal tResult))) (tBv 4)) (tBv 3)))
                      (tAp (tCn nEmptyLocals (ar tState tState)) (tBv 6))
                    mkOptCase (tBv 0) propExc' (tLm (tPair tName (tPair tName tProg)) (
                      mkPairCase (tBv 0) (tLm tName (tLm (tPair tName tProg) (
                        mkPairCase (tBv 0) (tLm tName (tLm tProg (
                          -- Γ: 0=hdl(x21), 1=hVar(x20), 2=x19, 3=expEv(x18), 4=x17, 5=h, 6=t, 7=p14, 8=evVal(x13), 9=ev(x12), 10=r, 11=st(x10), ..., 21=s(x0)
                          let fl := tAp (tAp (tCn nFlookup (ar tEshapes (ar tName (tOpt tShape))))
                            (tAp (tCn nSelEshapes (ar tState tEshapes)) (tBv 21))) (tBv 9)
                          let propExc'' := mkPair (mkSomeR (tAp (tAp (tCn nExceptionR (ar tName (ar tVal tResult))) (tBv 9)) (tBv 8)))
                            (tAp (tCn nEmptyLocals (ar tState tState)) (tBv 11))
                          mkCond (tEq tName (tBv 9) (tBv 3))
                            (mkOptCase fl (mkErr (tBv 11)) (tLm tShape (
                              -- Γ: 0=sh(x22), 1=hdl(x21), 2=hVar(x20), ..., 9=evVal(x13), ..., 12=st(x10), ..., 22=s(x0)
                              let ok := tAnd (tEq tShape (tAp (tCn nShapeOf (ar tVal tShape)) (tBv 9)) (tBv 0))
                                (tAp (tAp (tAp (tAp (tCn nIsValid (ar tState (ar tVarKind (ar tName (ar tVal bo)))))
                                  (tBv 22)) (tCn nLocal tVarKind)) (tBv 2)) (tBv 9))
                              let restS := mkWithLocals (tAp (tCn nSelLocals (ar tState tLocals)) (tBv 22)) (tBv 12)
                              let setS := tAp (tAp (tAp (tCn nSetVar (ar tName (ar tVal (ar tState tState))))
                                (tBv 2)) (tBv 9)) restS
                              mkCond ok (mkEv (tBv 1) setS) (mkErr (tBv 12)))))
                            propExc'')))))))))))))))
              let bFfi := tLm tFinalEv (
                mkPair (mkSomeR (tAp (tCn nFinalFfiR (ar tFinalEv tResult)) (tBv 0)))
                  (tAp (tCn nEmptyLocals (ar tState tState)) (tBv 2)))
              mkResCase (tBv 0) bErr bTo bBC bBC bRet bExc bFfi))))))
          mkCond clk0 (mkTimeout (tBv 7)) (mkLet cont (mkEv (tBv 1) calleeS)))))))))
    tEq tRet (mkEv pCall (tBv 3)) rhs

/-- Clause 18: `∀ shape s rt prog1 fname argexps. evaluate (DecCall rt shape fname argexps prog1, s) = ...` -/
def clause18_DecCall : TTerm [] bo :=
  tFa tShape <| tFa tState <| tFa tName <| tFa tProg <| tFa tName <| tFa (tList tExp) <|
    -- Γ: 0=argexps(x5), 1=fname(x4), 2=prog1(x3), 3=rt(x2), 4=s(x1), 5=shape(x0)
    let pDC := tAp (tAp (tAp (tAp (tAp (tCn nDecCall (ar tName (ar tShape (ar tName (ar (tList tExp) (ar tProg tProg))))))
      (tBv 3)) (tBv 5)) (tBv 1)) (tBv 0)) (tBv 2)
    let evArgs := tAp (tAp (tCn nOptMmap (ar (ar tExp (tOpt tVal)) (ar (tList tExp) (tOpt (tList tVal)))))
      (tAp (tCn nEval (ar tState (ar tExp (tOpt tVal)))) (tBv 4))) (tBv 0)
    let rhs := mkOptCase evArgs (mkErr (tBv 4)) (tLm (tList tVal) (
      -- Γ: 0=args, 1=argexps, 2=fname, 3=prog1, 4=rt, 5=s, 6=shape
      let lc := tAp (tAp (tAp (tCn nLookupCode (ar tCode (ar tName (ar (tList tVal) (tOpt (tPair tProg tLocals))))))
        (tAp (tCn nSelCode (ar tState tCode)) (tBv 5))) (tBv 2)) (tBv 0)
      mkOptCase lc (mkErr (tBv 5)) (tLm (tPair tProg tLocals) (
        mkPairCase (tBv 0) (tLm tProg (tLm tLocals (
          -- Γ: 0=newLocs(x9), 1=prog(x8), 2=x7, 3=args, 4=argexps, 5=fname, 6=prog1(x3), 7=rt(x2), 8=s(x1), 9=shape(x0)
          let clk0 := tEq tNat (tAp (tCn nSelClock (ar tState tNat)) (tBv 8)) (tCn nZero tNat)
          let calleeS := mkWithLocals (tBv 0) (tAp (tCn nDecClock (ar tState tState)) (tBv 8))
          let cont := tLm tRet (mkPairCase (tBv 0) (tLm (tOpt tResult) (tLm tState (
            -- Γ: 0=st(x12), 1=cr(x11), 2=x10, 3=newLocs, 4=prog, 5=x7, 6=args, 7=argexps, 8=fname, 9=prog1(x3), 10=rt(x2), 11=s(x1), 12=shape(x0)
            mkOptCase (tBv 1) (mkErr (tBv 0)) (tLm tResult (
              -- Γ: 0=r(x13), 1=st(x12), ..., 10=prog1(x3), 11=rt(x2), 12=s(x1), 13=shape(x0)
              let emp := tAp (tCn nEmptyLocals (ar tState tState)) (tBv 1)
              let bErr := mkPair (mkSomeR (tCn nError tResult)) emp
              let bTo := mkPair (mkSomeR (tCn nTimeOut tResult)) emp
              let bBC := mkErr (tBv 1)
              let bRet := tLm tVal (
                -- Γ: 0=rv(x14), 1=r, 2=st(x12), ..., 11=prog1(x3), 12=rt(x2), 13=s(x1), 14=shape(x0)
                let okSh := tEq tShape (tAp (tCn nShapeOf (ar tVal tShape)) (tBv 0)) (tBv 14)
                let restS := mkWithLocals (tAp (tCn nSelLocals (ar tState tLocals)) (tBv 13)) (tBv 2)
                let setS := tAp (tAp (tAp (tCn nSetVar (ar tName (ar tVal (ar tState tState))))
                  (tBv 12)) (tBv 0)) restS
                let innerCont := mkUncurry (tLm (tOpt tResult) (tLm tState (
                  -- Γ: 0=stk(x16), 1=rk(x15), 2=rv, 3=r, 4=st, ..., 14=rt(x2), 15=s(x1), 16=shape(x0)
                  let stkLocs := tAp (tCn nSelLocals (ar tState tLocals)) (tBv 0)
                  let origLoc := tAp (tAp (tCn nFlookup (ar tLocals (ar tName (tOpt tVal))))
                    (tAp (tCn nSelLocals (ar tState tLocals)) (tBv 15))) (tBv 14)
                  let resLocs := tAp (tAp (tCn nResVar (ar tLocals (ar (tPair tName (tOpt tVal)) tLocals))) stkLocs)
                    (mkPair (tBv 14) origLoc)
                  mkPair (tBv 1) (mkWithLocals resLocs (tBv 0)))))
                mkCond okSh (mkLet innerCont (mkEv (tBv 11) setS)) (mkErr (tBv 2)))
              let bExc := tLm tName (tLm tVal (
                mkPair (mkSomeR (tAp (tAp (tCn nExceptionR (ar tName (ar tVal tResult))) (tBv 1)) (tBv 0)))
                  (tAp (tCn nEmptyLocals (ar tState tState)) (tBv 3))))
              let bFfi := tLm tFinalEv (
                mkPair (mkSomeR (tAp (tCn nFinalFfiR (ar tFinalEv tResult)) (tBv 0)))
                  (tAp (tCn nEmptyLocals (ar tState tState)) (tBv 2)))
              mkResCase (tBv 0) bErr bTo bBC bBC bRet bExc bFfi))))))
          mkCond clk0 (mkTimeout (tBv 8)) (mkLet cont (mkEv (tBv 1) calleeS)))))))))
    tEq tRet (mkEv pDC (tBv 4)) rhs

/-- Clause 19: `∀ s ptr2 ptr1 len2 len1 ffi_index. evaluate (ExtCall ffi_index ptr1 len1 ptr2 len2, s) = ...` -/
def clause19_ExtCall : TTerm [] bo :=
  tFa tState <| tFa tExp <| tFa tExp <| tFa tExp <| tFa tExp <| tFa tName <|
    -- Γ: 0=fn(x5), 1=len1(x4), 2=len2(x3), 3=ptr1(x2), 4=ptr2(x1), 5=s(x0)
    let pExt := tAp (tAp (tAp (tAp (tAp (tCn nExtCall (ar tName (ar tExp (ar tExp (ar tExp (ar tExp tProg))))))
      (tBv 0)) (tBv 3)) (tBv 1)) (tBv 4)) (tBv 2)
    let e1 := mkEval (tBv 5) (tBv 3)
    let e2 := mkEval (tBv 5) (tBv 1)
    let e3 := mkEval (tBv 5) (tBv 4)
    let e4 := mkEval (tBv 5) (tBv 2)
    let quad := mkPair e1 (mkPair e2 (mkPair e3 e4))
    let rhs := mkPairCase quad (tLm (tOpt tVal) (tLm (tPair (tOpt tVal) (tPair (tOpt tVal) (tOpt tVal))) (
      -- Γ: 0=x7, 1=x6, ..., 7=s(x0)
      mkOptCase (tBv 1) (mkErr (tBv 7)) (tLm tVal (
        mkVCase (tBv 0)
          (tLm tWordLab (
            -- Γ: 0=x9, 1=x8, 2=x7, 3=x6, ..., 9=s(x0)
            mkPairCase (tBv 2) (tLm (tOpt tVal) (tLm (tPair (tOpt tVal) (tOpt tVal)) (
              -- Γ: 0=x11, 1=x10, 2=x9, ..., 11=s(x0)
              mkOptCase (tBv 1) (mkErr (tBv 11)) (tLm tVal (
                mkVCase (tBv 0)
                  (tLm tWordLab (
                    -- Γ: 0=x13, 1=x12, 2=x11, ..., 13=s(x0)
                    mkPairCase (tBv 2) (tLm (tOpt tVal) (tLm (tOpt tVal) (
                      -- Γ: 0=x15, 1=x14, 2=x13, ..., 15=s(x0)
                      mkOptCase (tBv 1) (mkErr (tBv 15)) (tLm tVal (
                        mkVCase (tBv 0)
                          (tLm tWordLab (
                            -- Γ: 0=x17, 1=x16, 2=x15, ..., 17=s(x0)
                            mkOptCase (tBv 2) (mkErr (tBv 17)) (tLm tVal (
                              mkVCase (tBv 0)
                                (tLm tWordLab (
                                  -- Γ: 0=x19, 1=x18, 2=x17, 3=x16, 4=x15, 5=x14, 6=x13, ..., 10=x9, ..., 19=s(x0)
                                  mkWlCase (tBv 0) (tLm tWord (
                                    mkWlCase (tBv 3) (tLm tWord (
                                      mkWlCase (tBv 8) (tLm tWord (
                                        mkWlCase (tBv 13) (tLm tWord (
                                          -- Γ: 0=cp(x23), 1=cl(x22), 2=ap(x21), 3=al(x20), ..., 18=fn(x5), 23=s(x0)
                                          let mem := tAp (tCn nSelMemory (ar tState tMemory)) (tBv 23)
                                          let ma := tAp (tCn nSelMemaddrs (ar tState tMemaddrs)) (tBv 23)
                                          let be := tAp (tCn nSelBe (ar tState bo)) (tBv 23)
                                          let mlb := tAp (tAp (tAp (tCn nMemLoadByte
                                            (ar tMemory (ar tMemaddrs (ar bo (ar tWord (tOpt tWord8))))))
                                            mem) ma) be
                                          let rb1 := tAp (tAp (tAp (tCn nReadBytes
                                            (ar tWord (ar tNat (ar (ar tWord (tOpt tWord8)) (tOpt (tList tWord8))))))
                                            (tBv 0)) (tAp (tCn nW2n (ar tWord tNat)) (tBv 1))) mlb
                                          let rb2 := tAp (tAp (tAp (tCn nReadBytes
                                            (ar tWord (ar tNat (ar (ar tWord (tOpt tWord8)) (tOpt (tList tWord8))))))
                                            (tBv 2)) (tAp (tCn nW2n (ar tWord tNat)) (tBv 3))) mlb
                                          mkPairCase (mkPair rb1 rb2) (tLm (tOpt (tList tWord8)) (tLm (tOpt (tList tWord8)) (
                                            -- Γ: 0=x25, 1=x24, 2=cp, 3=cl, 4=ap(x21), 5=al, ..., 20=fn(x5), 25=s(x0)
                                            mkOptCase (tBv 1) (mkErr (tBv 25)) (tLm (tList tWord8) (
                                              mkOptCase (tBv 1) (mkErr (tBv 26)) (tLm (tList tWord8) (
                                                -- Γ: 0=bs(x27), 1=conf(x26), 2=x25, 3=x24, 4=cp, 5=cl, 6=ap(x21), ..., 22=fn(x5), 27=s(x0)
                                                let callRes := tAp (tAp (tAp (tAp (tCn nCallFfi
                                                  (ar tFfiState (ar tFfiName (ar (tList tWord8) (ar (tList tWord8) tFfiResult)))))
                                                  (tAp (tCn nSelFfi (ar tState tFfiState)) (tBv 27)))
                                                  (tAp (tCn nFfiExtCall (ar tName tFfiName)) (tBv 22))) (tBv 1)) (tBv 0)
                                                tAp (tAp (tAp (tCn nFfiResCase
                                                  (ar tFfiResult (ar (ar tFfiState (ar (tList tWord8) tRet)) (ar (ar tFinalEv tRet) tRet))))
                                                  callRes)
                                                  (tLm tFfiState (tLm (tList tWord8) (
                                                    -- Γ: 0=outBs(x29), 1=newFfi(x28), ..., 8=ap(x21), ..., 29=s(x0)
                                                    let wb := tAp (tAp (tAp (tAp (tAp (tCn nWriteBytes
                                                      (ar tWord (ar (tList tWord8) (ar tMemory (ar tMemaddrs (ar bo tMemory))))))
                                                      (tBv 8)) (tBv 0))
                                                      (tAp (tCn nSelMemory (ar tState tMemory)) (tBv 29)))
                                                      (tAp (tCn nSelMemaddrs (ar tState tMemaddrs)) (tBv 29)))
                                                      (tAp (tCn nSelBe (ar tState bo)) (tBv 29))
                                                    mkLet (tLm tMemory (
                                                      mkPair mkNoneR (mkWithMemory (tBv 0) (mkWithFfi (tBv 2) (tBv 30))))) wb))))
                                                  (tLm tFinalEv (
                                                    mkPair (mkSomeR (tAp (tCn nFinalFfiR (ar tFinalEv tResult)) (tBv 0)))
                                                      (tAp (tCn nEmptyLocals (ar tState tState)) (tBv 28)))))))))))))))))))))
                                (tLm (tList tVal) (mkErr (tBv 19)))))))
                          (tLm (tList tVal) (mkErr (tBv 17))))))))))
                  (tLm (tList tVal) (mkErr (tBv 13))))))))))
          (tLm (tList tVal) (mkErr (tBv 9))))))))
    tEq tRet (mkEv pExt (tBv 5)) rhs

end Clauses

/-! ## 4. Exact AST + Type Checker (`checkPanSemEvaluateExact`) -/

/-- Exact decidable checker for `articles/pancake/panSem.ot.art.xz` export `[139]`:
verifies empty hypotheses, exact clause count `20`, **exact AST and type equality (`tmBeq`)**
for all 18 `noShMem` defining clauses (`0..5`, `8..19`), and LHS head checks for the 2 `ShMem`
clauses (`6`, `7`). -/
def checkPanSemEvaluateExact (th : Thm) : Bool :=
  if !th.hyps.isEmpty then false
  else
    match splitHolAnd (forgetAll th.concl) with
    | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19] =>
        tmBeq c0 clause0_Skip.tm &&
        tmBeq c1 clause1_Dec.tm &&
        tmBeq c2 clause2_Assign.tm &&
        tmBeq c3 clause3_Store.tm &&
        tmBeq c4 clause4_Store32.tm &&
        tmBeq c5 clause5_StoreByte.tm &&
        checkEvaluateClauseHead "ShMemLoad" c6 &&
        checkEvaluateClauseHead "ShMemStore" c7 &&
        tmBeq c8 clause8_Seq.tm &&
        tmBeq c9 clause9_If.tm &&
        tmBeq c10 clause10_Break.tm &&
        tmBeq c11 clause11_Continue.tm &&
        tmBeq c12 clause12_While.tm &&
        tmBeq c13 clause13_Return.tm &&
        tmBeq c14 clause14_Raise.tm &&
        tmBeq c15 clause15_Tick.tm &&
        tmBeq c16 clause16_Annot.tm &&
        tmBeq c17 clause17_Call.tm &&
        tmBeq c18 clause18_DecCall.tm &&
        tmBeq c19 clause19_ExtCall.tm
    | _ => false

/-- Diagnostic helper listing which clause indices (0..19) failed `checkPanSemEvaluateExact`. -/
def diagnosePanSemEvaluateExact (th : Thm) : List Nat :=
  let clauses := splitHolAnd (forgetAll th.concl)
  if clauses.length != 20 then [99]
  else
    let checks : List (Nat × Bool) := [
      (0, tmBeq (clauses.getD 0 (cn eqName bo)) clause0_Skip.tm),
      (1, tmBeq (clauses.getD 1 (cn eqName bo)) clause1_Dec.tm),
      (2, tmBeq (clauses.getD 2 (cn eqName bo)) clause2_Assign.tm),
      (3, tmBeq (clauses.getD 3 (cn eqName bo)) clause3_Store.tm),
      (4, tmBeq (clauses.getD 4 (cn eqName bo)) clause4_Store32.tm),
      (5, tmBeq (clauses.getD 5 (cn eqName bo)) clause5_StoreByte.tm),
      (6, checkEvaluateClauseHead "ShMemLoad" (clauses.getD 6 (cn eqName bo))),
      (7, checkEvaluateClauseHead "ShMemStore" (clauses.getD 7 (cn eqName bo))),
      (8, tmBeq (clauses.getD 8 (cn eqName bo)) clause8_Seq.tm),
      (9, tmBeq (clauses.getD 9 (cn eqName bo)) clause9_If.tm),
      (10, tmBeq (clauses.getD 10 (cn eqName bo)) clause10_Break.tm),
      (11, tmBeq (clauses.getD 11 (cn eqName bo)) clause11_Continue.tm),
      (12, tmBeq (clauses.getD 12 (cn eqName bo)) clause12_While.tm),
      (13, tmBeq (clauses.getD 13 (cn eqName bo)) clause13_Return.tm),
      (14, tmBeq (clauses.getD 14 (cn eqName bo)) clause14_Raise.tm),
      (15, tmBeq (clauses.getD 15 (cn eqName bo)) clause15_Tick.tm),
      (16, tmBeq (clauses.getD 16 (cn eqName bo)) clause16_Annot.tm),
      (17, tmBeq (clauses.getD 17 (cn eqName bo)) clause17_Call.tm),
      (18, tmBeq (clauses.getD 18 (cn eqName bo)) clause18_DecCall.tm),
      (19, tmBeq (clauses.getD 19 (cn eqName bo)) clause19_ExtCall.tm)
    ]
    (checks.filter fun (_, ok) => !ok).map Prod.fst

/-- Whenever `checkPanSemEvaluateExact th = true` and `Holds M (forgetAll th.concl)` (with
`StdBase M` and `AndStdTy (forgetAll th.concl)`), ALL 18 exact `noShMem` clauses hold in `M`! -/
theorem exact_clauses_hold {M : Model} (hStd : StdBase M) {th : Thm}
    (hchk : checkPanSemEvaluateExact th = true)
    (hand : AndStdTy (forgetAll th.concl))
    (hConcl : Holds M (forgetAll th.concl)) :
    Holds M clause0_Skip.tm ∧ Holds M clause1_Dec.tm ∧ Holds M clause2_Assign.tm ∧
    Holds M clause3_Store.tm ∧ Holds M clause4_Store32.tm ∧ Holds M clause5_StoreByte.tm ∧
    Holds M clause8_Seq.tm ∧ Holds M clause9_If.tm ∧ Holds M clause10_Break.tm ∧
    Holds M clause11_Continue.tm ∧ Holds M clause12_While.tm ∧ Holds M clause13_Return.tm ∧
    Holds M clause14_Raise.tm ∧ Holds M clause15_Tick.tm ∧ Holds M clause16_Annot.tm ∧
    Holds M clause17_Call.tm ∧ Holds M clause18_DecCall.tm ∧ Holds M clause19_ExtCall.tm := by
  have hall := splitHolAnd_holds hStd (forgetAll th.concl) hand hConcl
  unfold checkPanSemEvaluateExact at hchk
  split at hchk; · cases hchk
  split at hchk
  · rename_i c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 hsp
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, _⟩, _⟩, e8⟩, e9⟩, e10⟩, e11⟩, e12⟩, e13⟩, e14⟩, e15⟩, e16⟩, e17⟩, e18⟩, e19⟩ := hchk
    have hc : ∀ x, x ∈ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19] → Holds M x := by
      intro x hx; exact hall x (hsp ▸ hx)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← tmBeq_eq _ _ e0]; exact hc c0 (by simp)
    · rw [← tmBeq_eq _ _ e1]; exact hc c1 (by simp)
    · rw [← tmBeq_eq _ _ e2]; exact hc c2 (by simp)
    · rw [← tmBeq_eq _ _ e3]; exact hc c3 (by simp)
    · rw [← tmBeq_eq _ _ e4]; exact hc c4 (by simp)
    · rw [← tmBeq_eq _ _ e5]; exact hc c5 (by simp)
    · rw [← tmBeq_eq _ _ e8]; exact hc c8 (by simp)
    · rw [← tmBeq_eq _ _ e9]; exact hc c9 (by simp)
    · rw [← tmBeq_eq _ _ e10]; exact hc c10 (by simp)
    · rw [← tmBeq_eq _ _ e11]; exact hc c11 (by simp)
    · rw [← tmBeq_eq _ _ e12]; exact hc c12 (by simp)
    · rw [← tmBeq_eq _ _ e13]; exact hc c13 (by simp)
    · rw [← tmBeq_eq _ _ e14]; exact hc c14 (by simp)
    · rw [← tmBeq_eq _ _ e15]; exact hc c15 (by simp)
    · rw [← tmBeq_eq _ _ e16]; exact hc c16 (by simp)
    · rw [← tmBeq_eq _ _ e17]; exact hc c17 (by simp)
    · rw [← tmBeq_eq _ _ e18]; exact hc c18 (by simp)
    · rw [← tmBeq_eq _ _ e19]; exact hc c19 (by simp)
  · cases hchk

/-! ## 5. Standard Auxiliary Model Interpretation (`PanSemArticleModel`) & Derivation of `PanEvaluateEquations` -/

/-- Standard interpretations of the auxiliary HOL4 constants (`pair`, `option`, `COND`, `LET`,
`K`, `panLang.*`, `panSem` helpers/record accessors, `ffi`) in a `Model` `M` at the exact erased
types of `articles/pancake/panSem.ot.art.xz` export `[139]`.

Critically, this structure makes **ZERO assumptions about `HOL4.panSem.evaluate`** — all 27
defining equations of `PanEvaluateEquations M A.rep` are *derived* by
`panEvaluateEquations_of_article_export` directly from the verified article export `[139]`! -/
structure PanSemArticleModel (M : Model) where
  rep : PanSemRep M
  -- Exact erased types match `panSem.ot.art.xz` export `[139]`
  hTyProg : rep.tyProg = tProg
  hTyExp : rep.tyExp = tExp
  hTyShape : rep.tyShape = tShape
  hTyVarKind : rep.tyVarKind = tVarKind
  hTyName : rep.tyName = tName
  hTyWord : rep.tyWord = tWord
  hTyWord32 : rep.tyWord32 = tWord32
  hTyWord8 : rep.tyWord8 = tWord8
  hTyNat : rep.tyNat = tNat
  hTyWordLab : rep.tyWordLab = tWordLab
  hTyVal : rep.tyVal = tVal
  hTyResult : rep.tyResult = tResult
  hTyState : rep.tyState = tState
  hTyFfi : rep.tyFfi = tFfiState
  hTyFfiResult : rep.tyFfiResult = tFfiResult
  hTyLocals : rep.tyLocals = tLocals
  hTyMemory : rep.tyMemory = tMemory
  hTyMemaddrs : rep.tyMemaddrs = tMemaddrs
  hTyEshapes : rep.tyEshapes = tEshapes
  hTyCode : rep.tyCode = tCode
  hTyPair : ∀ a b, rep.tyPair a b = tPair a b
  hTyOption : ∀ a, rep.tyOption a = tOpt a
  hTyList : ∀ a, rep.tyList a = tList a

  -- Pair, option, combinator, conditional, LET laws on `M.const`
  pair_const : ∀ a b,
    M.const nPair .undef (ar a (ar b (tPair a b))) =
      fun x y => cast (by rw [hTyPair]) (rep.pair x y)
  none_const : ∀ a,
    M.const nNone .undef (tOpt a) = cast (by rw [hTyOption]) (rep.noneV (a := a))
  some_const : ∀ a,
    M.const nSome .undef (ar a (tOpt a)) = fun x => cast (by rw [hTyOption]) (rep.someV x)
  pairCase_ok : ∀ a b c (x : semTy M.var M.op a) (y : semTy M.var M.op b)
      (f : semTy M.var M.op a → semTy M.var M.op b → semTy M.var M.op c),
    (M.const nPairCase .undef (ar (tPair a b) (ar (ar a (ar b c)) c)))
      (M.const nPair .undef (ar a (ar b (tPair a b))) x y) f = f x y
  uncurry_ok : ∀ a b c (x : semTy M.var M.op a) (y : semTy M.var M.op b)
      (f : semTy M.var M.op a → semTy M.var M.op b → semTy M.var M.op c),
    (M.const nUncurry .undef (ar (ar a (ar b c)) (ar (tPair a b) c))) f
      (M.const nPair .undef (ar a (ar b (tPair a b))) x y) = f x y
  optCase_none : ∀ a b (n : semTy M.var M.op b) (s : semTy M.var M.op a → semTy M.var M.op b),
    (M.const nOptCase .undef (ar (tOpt a) (ar b (ar (ar a b) b))))
      (M.const nNone .undef (tOpt a)) n s = n
  optCase_some : ∀ a b (x : semTy M.var M.op a) (n : semTy M.var M.op b)
      (s : semTy M.var M.op a → semTy M.var M.op b),
    (M.const nOptCase .undef (ar (tOpt a) (ar b (ar (ar a b) b))))
      (M.const nSome .undef (ar a (tOpt a)) x) n s = s x
  let_ok : ∀ a b (f : semTy M.var M.op a → semTy M.var M.op b) (x : semTy M.var M.op a),
    (M.const nLet .undef (ar (ar a b) (ar a b))) f x = f x
  cond_true : ∀ a (P : Prop) (t e : semTy M.var M.op a), P →
    (M.const nCond .undef (ar bo (ar a (ar a a)))) P t e = t
  cond_false : ∀ a (P : Prop) (t e : semTy M.var M.op a), ¬ P →
    (M.const nCond .undef (ar bo (ar a (ar a a)))) P t e = e
  none_ne_some : ∀ (r : PanResult),
    M.const nNone .undef (tOpt tResult) ≠
      M.const nSome .undef (ar tResult (tOpt tResult)) (cast (by rw [hTyResult]) (rep.encResult r))

  -- Encodings of `panLang` constructors via `M.const`
  enc_Skip : cast (by rw [hTyProg]) (rep.encProg .Skip) = M.const nSkip .undef tProg
  enc_Break : cast (by rw [hTyProg]) (rep.encProg .Break) = M.const nBreakP .undef tProg
  enc_Continue : cast (by rw [hTyProg]) (rep.encProg .Continue) = M.const nContP .undef tProg
  enc_Tick : cast (by rw [hTyProg]) (rep.encProg .Tick) = M.const nTick .undef tProg
  enc_Annot : ∀ c t, cast (by rw [hTyProg]) (rep.encProg (.Annot c t)) =
    M.const nAnnot .undef (ar tName (ar tName tProg))
      (cast (by rw [hTyName]) (rep.encName c)) (cast (by rw [hTyName]) (rep.encName t))
  enc_Dec : ∀ v sh e b, cast (by rw [hTyProg]) (rep.encProg (.Dec v sh e b)) =
    M.const nDec .undef (ar tName (ar tShape (ar tExp (ar tProg tProg))))
      (cast (by rw [hTyName]) (rep.encName v)) (cast (by rw [hTyShape]) (rep.encShape sh))
      (cast (by rw [hTyExp]) (rep.encExp e)) (cast (by rw [hTyProg]) (rep.encProg b))
  enc_Assign : ∀ k v e, cast (by rw [hTyProg]) (rep.encProg (.Assign k v e)) =
    M.const nAssign .undef (ar tVarKind (ar tName (ar tExp tProg)))
      (cast (by rw [hTyVarKind]) (rep.encVarKind k)) (cast (by rw [hTyName]) (rep.encName v))
      (cast (by rw [hTyExp]) (rep.encExp e))
  enc_Store : ∀ d s, cast (by rw [hTyProg]) (rep.encProg (.Store d s)) =
    M.const nStore .undef (ar tExp (ar tExp tProg))
      (cast (by rw [hTyExp]) (rep.encExp d)) (cast (by rw [hTyExp]) (rep.encExp s))
  enc_Store32 : ∀ d s, cast (by rw [hTyProg]) (rep.encProg (.Store32 d s)) =
    M.const nStore32 .undef (ar tExp (ar tExp tProg))
      (cast (by rw [hTyExp]) (rep.encExp d)) (cast (by rw [hTyExp]) (rep.encExp s))
  enc_StoreByte : ∀ d s, cast (by rw [hTyProg]) (rep.encProg (.StoreByte d s)) =
    M.const nStoreByte .undef (ar tExp (ar tExp tProg))
      (cast (by rw [hTyExp]) (rep.encExp d)) (cast (by rw [hTyExp]) (rep.encExp s))
  enc_Seq : ∀ p1 p2, cast (by rw [hTyProg]) (rep.encProg (.Seq p1 p2)) =
    M.const nSeq .undef (ar tProg (ar tProg tProg))
      (cast (by rw [hTyProg]) (rep.encProg p1)) (cast (by rw [hTyProg]) (rep.encProg p2))
  enc_If : ∀ c t e, cast (by rw [hTyProg]) (rep.encProg (.If c t e)) =
    M.const nIf .undef (ar tExp (ar tProg (ar tProg tProg)))
      (cast (by rw [hTyExp]) (rep.encExp c)) (cast (by rw [hTyProg]) (rep.encProg t))
      (cast (by rw [hTyProg]) (rep.encProg e))
  enc_While : ∀ c b, cast (by rw [hTyProg]) (rep.encProg (.While c b)) =
    M.const nWhile .undef (ar tExp (ar tProg tProg))
      (cast (by rw [hTyExp]) (rep.encExp c)) (cast (by rw [hTyProg]) (rep.encProg b))
  enc_Return : ∀ e, cast (by rw [hTyProg]) (rep.encProg (.Return e)) =
    M.const nReturnP .undef (ar tExp tProg) (cast (by rw [hTyExp]) (rep.encExp e))
  enc_Raise : ∀ ev e, cast (by rw [hTyProg]) (rep.encProg (.Raise ev e)) =
    M.const nRaise .undef (ar tName (ar tExp tProg))
      (cast (by rw [hTyName]) (rep.encName ev)) (cast (by rw [hTyExp]) (rep.encExp e))
  enc_Call : ∀ rt fn args, cast (by rw [hTyProg]) (rep.encProg (.Call rt fn args)) =
    M.const nCall .undef (ar tCallType (ar tName (ar (tList tExp) tProg)))
      (cast (by rw [hTyOption, hTyPair, hTyOption, hTyPair, hTyVarKind, hTyName, hTyOption, hTyPair, hTyPair, hTyProg]) (rep.encCallType rt))
      (cast (by rw [hTyName]) (rep.encName fn))
      (cast (by rw [hTyList, hTyExp]) (rep.encExpList args))
  enc_DecCall : ∀ rt sh fn args c, cast (by rw [hTyProg]) (rep.encProg (.DecCall rt sh fn args c)) =
    M.const nDecCall .undef (ar tName (ar tShape (ar tName (ar (tList tExp) (ar tProg tProg)))))
      (cast (by rw [hTyName]) (rep.encName rt)) (cast (by rw [hTyShape]) (rep.encShape sh))
      (cast (by rw [hTyName]) (rep.encName fn)) (cast (by rw [hTyList, hTyExp]) (rep.encExpList args))
      (cast (by rw [hTyProg]) (rep.encProg c))
  enc_ExtCall : ∀ fn p1 l1 p2 l2, cast (by rw [hTyProg]) (rep.encProg (.ExtCall fn p1 l1 p2 l2)) =
    M.const nExtCall .undef (ar tName (ar tExp (ar tExp (ar tExp (ar tExp tProg)))))
      (cast (by rw [hTyName]) (rep.encName fn))
      (cast (by rw [hTyExp]) (rep.encExp p1)) (cast (by rw [hTyExp]) (rep.encExp l1))
      (cast (by rw [hTyExp]) (rep.encExp p2)) (cast (by rw [hTyExp]) (rep.encExp l2))
  enc_Local : cast (by rw [hTyVarKind]) (rep.encVarKind .Local) = M.const nLocal .undef tVarKind

  -- Result constructors & `result_CASE`
  enc_ResError : cast (by rw [hTyResult]) (rep.encResult .Error) = M.const nError .undef tResult
  enc_ResTimeOut : cast (by rw [hTyResult]) (rep.encResult .TimeOut) = M.const nTimeOut .undef tResult
  enc_ResBreak : cast (by rw [hTyResult]) (rep.encResult .Break) = M.const nBreakR .undef tResult
  enc_ResContinue : cast (by rw [hTyResult]) (rep.encResult .Continue) = M.const nContR .undef tResult
  enc_ResReturn : ∀ v, cast (by rw [hTyResult]) (rep.encResult (.Return v)) =
    M.const nReturnR .undef (ar tVal tResult) (cast (by rw [hTyVal]) (rep.encVal v))
  enc_ResException : ∀ ev v, cast (by rw [hTyResult]) (rep.encResult (.Exception ev v)) =
    M.const nExceptionR .undef (ar tName (ar tVal tResult))
      (cast (by rw [hTyName]) (rep.encName ev)) (cast (by rw [hTyVal]) (rep.encVal v))
  resCase_ok : ∀ (r : PanResult) bErr bTo bBrk bCnt bRet bExc bFfi,
    (∀ ev, r ≠ .FinalFFI ev) →
    (M.const nResCase .undef (ar tResult (ar tRet (ar tRet (ar tRet (ar tRet
      (ar (ar tVal tRet) (ar (ar tName (ar tVal tRet)) (ar (ar tFinalEv tRet) tRet)))))))))
      (cast (by rw [hTyResult]) (rep.encResult r)) bErr bTo bBrk bCnt bRet bExc bFfi =
      match r with
      | .Error => bErr
      | .TimeOut => bTo
      | .Break => bBrk
      | .Continue => bCnt
      | .Return v => bRet (cast (by rw [hTyVal]) (rep.encVal v))
      | .Exception ev v => bExc (cast (by rw [hTyName]) (rep.encName ev)) (cast (by rw [hTyVal]) (rep.encVal v))
      | .FinalFFI _ => bErr
  resCase_finalFfi : ∀ (ev : FinalEvent) bErr bTo bBrk bCnt bRet bExc bFfi,
    ∃ fev : semTy M.var M.op tFinalEv,
      cast (by rw [hTyResult]) (rep.encResult (.FinalFFI ev)) = M.const nFinalFfiR .undef (ar tFinalEv tResult) fev ∧
      (M.const nResCase .undef (ar tResult (ar tRet (ar tRet (ar tRet (ar tRet
        (ar (ar tVal tRet) (ar (ar tName (ar tVal tRet)) (ar (ar tFinalEv tRet) tRet)))))))))
        (cast (by rw [hTyResult]) (rep.encResult (.FinalFFI ev))) bErr bTo bBrk bCnt bRet bExc bFfi = bFfi fev

  -- `v_CASE` & `word_lab_CASE`
  vCase_val : ∀ wl bW bS,
    (M.const nVCase .undef (ar tVal (ar (ar tWordLab tRet) (ar (ar (tList tVal) tRet) tRet))))
      (cast (by rw [hTyVal]) (rep.encVal (.Val wl))) bW bS = bW (cast (by rw [hTyWordLab]) (rep.encWordLab wl))
  vCase_struct : ∀ vs bW bS,
    (M.const nVCase .undef (ar tVal (ar (ar tWordLab tRet) (ar (ar (tList tVal) tRet) tRet))))
      (cast (by rw [hTyVal]) (rep.encVal (.Struct vs))) bW bS = bS (cast (by rw [hTyList, hTyVal]) (rep.encValList vs))
  wlCase_word : ∀ w bW,
    (M.const nWlCase .undef (ar tWordLab (ar (ar tWord tRet) tRet)))
      (cast (by rw [hTyWordLab]) (rep.encWordLab (.Word w))) bW = bW (cast (by rw [hTyWord]) (rep.encWord w))

  -- Auxiliary HOL4 semantic helpers match `rep`'s helpers
  eval_const : ∀ s e,
    M.const nEval .undef (ar tState (ar tExp (tOpt tVal)))
      (cast (by rw [hTyState]) (rep.encState s)) (cast (by rw [hTyExp]) (rep.encExp e)) =
      cast (by rw [hTyOption, hTyVal]) (rep.holEval (rep.encState s) (rep.encExp e))
  optMmap_eval_const : ∀ s es,
    M.const nOptMmap .undef (ar (ar tExp (tOpt tVal)) (ar (tList tExp) (tOpt (tList tVal))))
      (M.const nEval .undef (ar tState (ar tExp (tOpt tVal))) (cast (by rw [hTyState]) (rep.encState s)))
      (cast (by rw [hTyList, hTyExp]) (rep.encExpList es)) =
      cast (by rw [hTyOption, hTyList, hTyVal]) (rep.holEvalList (rep.encState s) (rep.encExpList es))
  lookupCode_const : ∀ s fn vs,
    M.const nLookupCode .undef (ar tCode (ar tName (ar (tList tVal) (tOpt (tPair tProg tLocals)))))
      (M.const nSelCode .undef (ar tState tCode) (cast (by rw [hTyState]) (rep.encState s)))
      (cast (by rw [hTyName]) (rep.encName fn)) (cast (by rw [hTyList, hTyVal]) (rep.encValList vs)) =
      cast (by rw [hTyOption, hTyPair, hTyProg, hTyLocals]) (rep.holLookupCode (rep.encState s) (rep.encName fn) (rep.encValList vs))
  isValid_const : ∀ s k v val,
    (M.const nIsValid .undef (ar tState (ar tVarKind (ar tName (ar tVal bo))))
      (cast (by rw [hTyState]) (rep.encState s)) (cast (by rw [hTyVarKind]) (rep.encVarKind k))
      (cast (by rw [hTyName]) (rep.encName v)) (cast (by rw [hTyVal]) (rep.encVal val))) ↔
      rep.holIsValid (rep.encState s) (rep.encVarKind k) (rep.encName v) (rep.encVal val)
  setKVar_const : ∀ k v val s,
    M.const nSetKVar .undef (ar tVarKind (ar tName (ar tVal (ar tState tState))))
      (cast (by rw [hTyVarKind]) (rep.encVarKind k)) (cast (by rw [hTyName]) (rep.encName v))
      (cast (by rw [hTyVal]) (rep.encVal val)) (cast (by rw [hTyState]) (rep.encState s)) =
      cast (by rw [hTyState]) (rep.holSetKVar (rep.encVarKind k) (rep.encName v) (rep.encVal val) (rep.encState s))
  setVar_const : ∀ v val s,
    M.const nSetVar .undef (ar tName (ar tVal (ar tState tState)))
      (cast (by rw [hTyName]) (rep.encName v)) (cast (by rw [hTyVal]) (rep.encVal val))
      (cast (by rw [hTyState]) (rep.encState s)) =
      cast (by rw [hTyState]) (rep.holSetKVar (rep.encVarKind .Local) (rep.encName v) (rep.encVal val) (rep.encState s))
  emptyLocals_const : ∀ s,
    M.const nEmptyLocals .undef (ar tState tState) (cast (by rw [hTyState]) (rep.encState s)) =
      cast (by rw [hTyState]) (rep.holEmptyLocals (rep.encState s))
  decClock_const : ∀ s,
    M.const nDecClock .undef (ar tState tState) (cast (by rw [hTyState]) (rep.encState s)) =
      cast (by rw [hTyState]) (rep.holDecClock (rep.encState s))
  withLocals_const : ∀ locs s,
    M.const nFupdLocals .undef (ar (ar tLocals tLocals) (ar tState tState))
      (M.const nK .undef (ar tLocals (ar tLocals tLocals)) (cast (by rw [hTyLocals]) (rep.encLocals locs)))
      (cast (by rw [hTyState]) (rep.encState s)) =
      cast (by rw [hTyState]) (rep.holWithLocals (rep.encLocals locs) (rep.encState s))
  selLocals_const : ∀ s,
    M.const nSelLocals .undef (ar tState tLocals) (cast (by rw [hTyState]) (rep.encState s)) =
      cast (by rw [hTyLocals]) (rep.encLocals s.locals)
  fupdate_locals_const : ∀ s v val,
    M.const nFupdate .undef (ar tLocals (ar (tPair tName tVal) tLocals))
      (M.const nSelLocals .undef (ar tState tLocals) (cast (by rw [hTyState]) (rep.encState s)))
      (M.const nPair .undef (ar tName (ar tVal (tPair tName tVal)))
        (cast (by rw [hTyName]) (rep.encName v)) (cast (by rw [hTyVal]) (rep.encVal val))) =
      cast (by rw [hTyLocals]) (rep.encLocals (Pancake.insert v val s.locals))
  restoreLocal_const : ∀ s v st,
    M.const nFupdLocals .undef (ar (ar tLocals tLocals) (ar tState tState))
      (M.const nK .undef (ar tLocals (ar tLocals tLocals))
        (M.const nResVar .undef (ar tLocals (ar (tPair tName (tOpt tVal)) tLocals))
          (M.const nSelLocals .undef (ar tState tLocals) (cast (by rw [hTyState]) (rep.encState st)))
          (M.const nPair .undef (ar tName (ar (tOpt tVal) (tPair tName (tOpt tVal))))
            (cast (by rw [hTyName]) (rep.encName v))
            (M.const nFlookup .undef (ar tLocals (ar tName (tOpt tVal)))
              (M.const nSelLocals .undef (ar tState tLocals) (cast (by rw [hTyState]) (rep.encState s)))
              (cast (by rw [hTyName]) (rep.encName v))))))
      (cast (by rw [hTyState]) (rep.encState st)) =
      cast (by rw [hTyState]) (rep.holRestoreLocal (rep.encState s) (rep.encName v) (rep.encState st))
  memStores_const : ∀ a val s,
    M.const nMemStores .undef (ar tWord (ar (tList tWordLab) (ar tMemaddrs (ar tMemory (tOpt tMemory)))))
      (cast (by rw [hTyWord]) (rep.encWord a))
      (M.const nFlatten .undef (ar tVal (tList tWordLab)) (cast (by rw [hTyVal]) (rep.encVal val)))
      (M.const nSelMemaddrs .undef (ar tState tMemaddrs) (cast (by rw [hTyState]) (rep.encState s)))
      (M.const nSelMemory .undef (ar tState tMemory) (cast (by rw [hTyState]) (rep.encState s))) =
      cast (by rw [hTyOption, hTyMemory]) (rep.holMemStores (rep.encWord a) (rep.encVal val) (rep.encState s))
  memStore32_const : ∀ s a val,
    M.const nMemStore32 .undef (ar tMemory (ar tMemaddrs (ar bo (ar tWord (ar tWord32 (tOpt tMemory))))))
      (M.const nSelMemory .undef (ar tState tMemory) (cast (by rw [hTyState]) (rep.encState s)))
      (M.const nSelMemaddrs .undef (ar tState tMemaddrs) (cast (by rw [hTyState]) (rep.encState s)))
      (M.const nSelBe .undef (ar tState bo) (cast (by rw [hTyState]) (rep.encState s)))
      (cast (by rw [hTyWord]) (rep.encWord a))
      (M.const nW2w .undef (ar tWord tWord32) (cast (by rw [hTyWord]) (rep.encWord val))) =
      cast (by rw [hTyOption, hTyMemory]) (rep.holMemStore32 (rep.encState s) (rep.encWord a) (rep.encWord val))
  memStoreByte_const : ∀ s a val,
    M.const nMemStoreByte .undef (ar tMemory (ar tMemaddrs (ar bo (ar tWord (ar tWord8 (tOpt tMemory))))))
      (M.const nSelMemory .undef (ar tState tMemory) (cast (by rw [hTyState]) (rep.encState s)))
      (M.const nSelMemaddrs .undef (ar tState tMemaddrs) (cast (by rw [hTyState]) (rep.encState s)))
      (M.const nSelBe .undef (ar tState bo) (cast (by rw [hTyState]) (rep.encState s)))
      (cast (by rw [hTyWord]) (rep.encWord a))
      (M.const nW2w .undef (ar tWord tWord8) (cast (by rw [hTyWord]) (rep.encWord val))) =
      cast (by rw [hTyOption, hTyMemory]) (rep.holMemStoreByte (rep.encState s) (rep.encWord a) (rep.encWord val))
  withMemory_const : ∀ m s,
    M.const nFupdMemory .undef (ar (ar tMemory tMemory) (ar tState tState))
      (M.const nK .undef (ar tMemory (ar tMemory tMemory)) m)
      (cast (by rw [hTyState]) (rep.encState s)) =
      cast (by rw [hTyState]) (rep.holWithMemory (cast (by rw [hTyMemory]) m) (rep.encState s))
  withFfi_const : ∀ f s,
    M.const nFupdFfi .undef (ar (ar tFfiState tFfiState) (ar tState tState))
      (M.const nK .undef (ar tFfiState (ar tFfiState tFfiState)) f)
      (cast (by rw [hTyState]) (rep.encState s)) =
      cast (by rw [hTyState]) (rep.holWithFfi (cast (by rw [hTyFfi]) f) (rep.encState s))
  clockZero_iff : ∀ s,
    (M.const nSelClock .undef (ar tState tNat) (cast (by rw [hTyState]) (rep.encState s)) =
      M.const nZero .undef tNat) ↔ s.clock = 0
  wordZero_iff : ∀ w,
    (cast (by rw [hTyWord]) (rep.encWord w) =
      M.const nN2w .undef (ar tNat tWord) (M.const nZero .undef tNat)) ↔ w = 0
  shapeOf_const : ∀ val,
    M.const nShapeOf .undef (ar tVal tShape) (cast (by rw [hTyVal]) (rep.encVal val)) =
      cast (by rw [hTyShape]) (rep.encShape (Pan.shapeOf val))
  shapeEq_iff : ∀ s1 s2,
    (cast (by rw [hTyShape]) (rep.encShape s1) = cast (by rw [hTyShape]) (rep.encShape s2)) ↔ s1 = s2
  nameEq_iff : ∀ n1 n2,
    (cast (by rw [hTyName]) (rep.encName n1) = cast (by rw [hTyName]) (rep.encName n2)) ↔ n1 = n2
  sizeLe32_iff : ∀ sh,
    M.const nLe .undef (ar tNat (ar tNat bo))
      (M.const nSizeOfShape .undef (ar tShape tNat) (cast (by rw [hTyShape]) (rep.encShape sh)))
      (M.const nBit2 .undef (ar tNat tNat)
        (M.const nBit1 .undef (ar tNat tNat)
          (M.const nBit1 .undef (ar tNat tNat)
            (M.const nBit1 .undef (ar tNat tNat)
              (M.const nBit1 .undef (ar tNat tNat) (M.const nArithZero .undef tNat)))))) ↔
      Pan.sizeOfShape sh ≤ 32
  flookup_eshapes_const : ∀ s ev,
    M.const nFlookup .undef (ar tEshapes (ar tName (tOpt tShape)))
      (M.const nSelEshapes .undef (ar tState tEshapes) (cast (by rw [hTyState]) (rep.encState s)))
      (cast (by rw [hTyName]) (rep.encName ev)) =
      match lookup ev s.eshapes with
      | none => M.const nNone .undef (tOpt tShape)
      | some sh => M.const nSome .undef (ar tShape (tOpt tShape)) (cast (by rw [hTyShape]) (rep.encShape sh))
  callType_none :
    cast (by rw [hTyOption, hTyPair, hTyOption, hTyPair, hTyVarKind, hTyName, hTyOption, hTyPair, hTyPair, hTyProg])
      (rep.encCallType none) = M.const nNone .undef tCallType
  callType_some : ∀ optT optH,
    cast (by rw [hTyOption, hTyPair, hTyOption, hTyPair, hTyVarKind, hTyName, hTyOption, hTyPair, hTyPair, hTyProg])
      (rep.encCallType (some (optT, optH))) =
      M.const nSome .undef (ar (tPair tCallTarget tCallHandler) tCallType)
        (M.const nPair .undef (ar tCallTarget (ar tCallHandler (tPair tCallTarget tCallHandler)))
          (match optT with
           | none => M.const nNone .undef tCallTarget
           | some tgt => M.const nSome .undef (ar (tPair tVarKind tName) tCallTarget)
               (M.const nPair .undef (ar tVarKind (ar tName (tPair tVarKind tName)))
                 (cast (by rw [hTyVarKind]) (rep.encVarKind tgt.kind))
                 (cast (by rw [hTyName]) (rep.encName tgt.name))))
          (match optH with
           | none => M.const nNone .undef tCallHandler
           | some (expEv, hVar, hdl) => M.const nSome .undef (ar (tPair tName (tPair tName tProg)) tCallHandler)
               (M.const nPair .undef (ar tName (ar (tPair tName tProg) (tPair tName (tPair tName tProg))))
                 (cast (by rw [hTyName]) (rep.encName expEv))
                 (M.const nPair .undef (ar tName (ar tProg (tPair tName tProg)))
                   (cast (by rw [hTyName]) (rep.encName hVar))
                   (cast (by rw [hTyProg]) (rep.encProg hdl))))))
  readBytes_const : ∀ s p l,
    M.const nReadBytes .undef (ar tWord (ar tNat (ar (ar tWord (tOpt tWord8)) (tOpt (tList tWord8)))))
      (cast (by rw [hTyWord]) (rep.encWord p))
      (M.const nW2n .undef (ar tWord tNat) (cast (by rw [hTyWord]) (rep.encWord l)))
      (M.const nMemLoadByte .undef (ar tMemory (ar tMemaddrs (ar bo (ar tWord (tOpt tWord8)))))
        (M.const nSelMemory .undef (ar tState tMemory) (cast (by rw [hTyState]) (rep.encState s)))
        (M.const nSelMemaddrs .undef (ar tState tMemaddrs) (cast (by rw [hTyState]) (rep.encState s)))
        (M.const nSelBe .undef (ar tState bo) (cast (by rw [hTyState]) (rep.encState s)))) =
      cast (by rw [hTyOption, hTyList, hTyWord8]) (rep.holReadBytes (rep.encState s) (rep.encWord p) (rep.encWord l))
  writeBytes_const : ∀ p bs s,
    M.const nWriteBytes .undef (ar tWord (ar (tList tWord8) (ar tMemory (ar tMemaddrs (ar bo tMemory)))))
      (cast (by rw [hTyWord]) (rep.encWord p))
      (cast (by rw [hTyList, hTyWord8]) (rep.encByteList bs))
      (M.const nSelMemory .undef (ar tState tMemory) (cast (by rw [hTyState]) (rep.encState s)))
      (M.const nSelMemaddrs .undef (ar tState tMemaddrs) (cast (by rw [hTyState]) (rep.encState s)))
      (M.const nSelBe .undef (ar tState bo) (cast (by rw [hTyState]) (rep.encState s))) =
      cast (by rw [hTyMemory]) (rep.holWriteBytes (rep.encWord p) (rep.encByteList bs) (rep.encState s))
  callFfi_const : ∀ s fn conf bs,
    M.const nCallFfi .undef (ar tFfiState (ar tFfiName (ar (tList tWord8) (ar (tList tWord8) tFfiResult))))
      (M.const nSelFfi .undef (ar tState tFfiState) (cast (by rw [hTyState]) (rep.encState s)))
      (M.const nFfiExtCall .undef (ar tName tFfiName) (cast (by rw [hTyName]) (rep.encName fn)))
      (cast (by rw [hTyList, hTyWord8]) (rep.encByteList conf))
      (cast (by rw [hTyList, hTyWord8]) (rep.encByteList bs)) =
      cast (by rw [hTyFfiResult]) (rep.holCallFfi (rep.encState s) (rep.encName fn) (rep.encByteList conf) (rep.encByteList bs))
  ffiResCase_return : ∀ f bs bRet bFin,
    (M.const nFfiResCase .undef (ar tFfiResult (ar (ar tFfiState (ar (tList tWord8) tRet)) (ar (ar tFinalEv tRet) tRet))))
      (cast (by rw [hTyFfiResult]) (rep.holFfiReturn f bs)) bRet bFin =
      bRet (cast (by rw [hTyFfi]) f) (cast (by rw [hTyList, hTyWord8]) bs)

private theorem cast_const_app {M : Model} {n : OTName} {dom1 dom2 cod1 cod2 : HolType}
    (hd : dom1 = dom2) (hc : cod1 = cod2) (x : semTy M.var M.op dom1) :
    cast (by rw [hc] : semTy M.var M.op cod1 = semTy M.var M.op cod2)
      ((M.const n .undef (arrowAt 0 dom1 cod1)) x) =
    (M.const n .undef (ar dom2 cod2)) (cast (by rw [hd]) x) := by
  subst hd; subst hc; rfl

private theorem cast_none_eq {M : Model} (A : PanSemArticleModel M) {a b : HolType} (h : a = b) :
    cast (by rw [A.hTyOption, h] : semTy M.var M.op (A.rep.tyOption a) = semTy M.var M.op (tOpt b))
      (A.rep.noneV (a := a)) = M.const nNone .undef (tOpt b) := by
  subst h; rw [A.none_const]

private theorem cast_some_eq {M : Model} (A : PanSemArticleModel M) {a b : HolType} (h : a = b)
    (x : semTy M.var M.op a) :
    cast (by rw [A.hTyOption, h] : semTy M.var M.op (A.rep.tyOption a) = semTy M.var M.op (tOpt b))
      (A.rep.someV x) =
      M.const nSome .undef (ar b (tOpt b)) (cast (by rw [h]) x) := by
  subst h; rw [A.some_const]; rfl

private theorem cast_pair_eq {M : Model} (A : PanSemArticleModel M) {a a' b b' : HolType}
    (ha : a = a') (hb : b = b') (x : semTy M.var M.op a) (y : semTy M.var M.op b) :
    cast (by rw [A.hTyPair, ha, hb] : semTy M.var M.op (A.rep.tyPair a b) = semTy M.var M.op (tPair a' b'))
      (A.rep.pair x y) =
      M.const nPair .undef (ar a' (ar b' (tPair a' b'))) (cast (by rw [ha]) x) (cast (by rw [hb]) y) := by
  subst ha; subst hb; rw [A.pair_const]; rfl

private theorem holEval_cast_raw {M : Model} (A : PanSemArticleModel M)
    (p : Pan.Prog) (st : semTy M.var M.op A.rep.tyState) :
    cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState] :
      semTy M.var M.op (A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState) = semTy M.var M.op tRet)
      (A.rep.holEvaluate (A.rep.pair (A.rep.encProg p) st)) =
      M.const nEvaluate .undef (ar (tPair tProg tState) tRet)
        (M.const nPair .undef (ar tProg (ar tState (tPair tProg tState)))
          (cast (by rw [A.hTyProg]) (A.rep.encProg p))
          (cast (by rw [A.hTyState]) st)) := by
  rw [A.rep.holEvaluate_eq]
  have hd : A.rep.tyPair A.rep.tyProg A.rep.tyState = tPair tProg tState := by
    rw [A.hTyPair, A.hTyProg, A.hTyState]
  have hc : A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState = tRet := by
    rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState]
  have h1 := cast_const_app (M := M) (n := holPanSemEvaluateName) hd hc (A.rep.pair (A.rep.encProg p) st)
  rw [cast_pair_eq A A.hTyProg A.hTyState] at h1
  exact h1

private theorem holEval_cast_eq {M : Model} (A : PanSemArticleModel M)
    (p : Pan.Prog) (s : PanState) {pHol : semTy M.var M.op tProg} {rhs : semTy M.var M.op tRet}
    (hp : cast (by rw [A.hTyProg]) (A.rep.encProg p) = pHol)
    (h : M.const nEvaluate .undef (ar (tPair tProg tState) tRet)
      (M.const nPair .undef (ar tProg (ar tState (tPair tProg tState)))
        pHol (cast (by rw [A.hTyState]) (A.rep.encState s))) = rhs) :
    A.rep.holEvaluate (A.rep.pair (A.rep.encProg p) (A.rep.encState s)) =
      cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState]) rhs := by
  have h1 : cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState] :
      semTy M.var M.op (A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState) = semTy M.var M.op tRet)
      (A.rep.holEvaluate (A.rep.pair (A.rep.encProg p) (A.rep.encState s))) = rhs := by
    rw [holEval_cast_raw A p (A.rep.encState s), hp]; exact h
  have h2 := congrArg (cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState] :
    semTy M.var M.op tRet = semTy M.var M.op (A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState))) h1
  simpa using h2

private theorem pair_ret_cast_raw {M : Model} (A : PanSemArticleModel M)
    (r : Option PanResult) (st : semTy M.var M.op A.rep.tyState) :
    cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState] :
      semTy M.var M.op tRet = semTy M.var M.op (A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState))
      (M.const nPair .undef (ar (tOpt tResult) (ar tState tRet))
        (match r with
         | none => M.const nNone .undef (tOpt tResult)
         | some res => M.const nSome .undef (ar tResult (tOpt tResult)) (cast (by rw [A.hTyResult]) (A.rep.encResult res)))
        (cast (by rw [A.hTyState]) st)) =
      A.rep.pair (A.rep.encOptRes r) st := by
  have ha : A.rep.tyOption A.rep.tyResult = tOpt tResult := by rw [A.hTyOption, A.hTyResult]
  have h1 := cast_pair_eq A ha A.hTyState (A.rep.encOptRes r) st
  have hOpt : cast (by rw [ha]) (A.rep.encOptRes r) =
      match r with
      | none => M.const nNone .undef (tOpt tResult)
      | some res => M.const nSome .undef (ar tResult (tOpt tResult)) (cast (by rw [A.hTyResult]) (A.rep.encResult res)) := by
    cases r with
    | none => exact cast_none_eq A A.hTyResult
    | some res => exact cast_some_eq A A.hTyResult (A.rep.encResult res)
  rw [hOpt] at h1
  have h2 := congrArg (cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState] :
    semTy M.var M.op tRet = semTy M.var M.op (A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState))) h1.symm
  simpa using h2

private theorem pair_ret_cast {M : Model} (A : PanSemArticleModel M)
    (r : Option PanResult) (s : PanState) :
    cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState] :
      semTy M.var M.op tRet = semTy M.var M.op (A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState))
      (M.const nPair .undef (ar (tOpt tResult) (ar tState tRet))
        (match r with
         | none => M.const nNone .undef (tOpt tResult)
         | some res => M.const nSome .undef (ar tResult (tOpt tResult)) (cast (by rw [A.hTyResult]) (A.rep.encResult res)))
        (cast (by rw [A.hTyState]) (A.rep.encState s))) =
      A.rep.pair (A.rep.encOptRes r) (A.rep.encState s) :=
  pair_ret_cast_raw A r (A.rep.encState s)

private theorem holEval_rec_eq {M : Model} (A : PanSemArticleModel M)
    (p : Pan.Prog) (st : semTy M.var M.op A.rep.tyState) (r : Option PanResult) (st1 : PanState) :
    A.rep.holEvaluate (A.rep.pair (A.rep.encProg p) st) = A.rep.pair (A.rep.encOptRes r) (A.rep.encState st1) →
    M.const nEvaluate .undef (ar (tPair tProg tState) tRet)
      (M.const nPair .undef (ar tProg (ar tState (tPair tProg tState)))
        (cast (by rw [A.hTyProg]) (A.rep.encProg p))
        (cast (by rw [A.hTyState]) st)) =
      M.const nPair .undef (ar (tOpt tResult) (ar tState tRet))
        (match r with
         | none => M.const nNone .undef (tOpt tResult)
         | some res => M.const nSome .undef (ar tResult (tOpt tResult)) (cast (by rw [A.hTyResult]) (A.rep.encResult res)))
        (cast (by rw [A.hTyState]) (A.rep.encState st1)) := by
  intro hrec
  have h0 := congrArg (cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState] :
    semTy M.var M.op (A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState) = semTy M.var M.op tRet)) hrec
  rw [holEval_cast_raw A p st] at h0
  rw [h0, ← pair_ret_cast A r st1, cast_cast]
  exact cast_eq _ _

private theorem holEval_cast_symm {M : Model} (A : PanSemArticleModel M)
    (p : Pan.Prog) (st : semTy M.var M.op A.rep.tyState) :
    cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState] :
      semTy M.var M.op tRet = semTy M.var M.op (A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState))
      (M.const nEvaluate .undef (ar (tPair tProg tState) tRet)
        (M.const nPair .undef (ar tProg (ar tState (tPair tProg tState)))
          (cast (by rw [A.hTyProg]) (A.rep.encProg p))
          (cast (by rw [A.hTyState]) st))) =
      A.rep.holEvaluate (A.rep.pair (A.rep.encProg p) st) := by
  rw [← holEval_cast_raw A p st]; simp

private theorem opt_val_none {M : Model} (A : PanSemArticleModel M) :
    cast (by rw [A.hTyOption, A.hTyVal] :
      semTy M.var M.op (A.rep.tyOption A.rep.tyVal) = semTy M.var M.op (tOpt tVal))
      (A.rep.noneV (a := A.rep.tyVal)) = M.const nNone .undef (tOpt tVal) :=
  cast_none_eq A A.hTyVal

private theorem opt_val_some {M : Model} (A : PanSemArticleModel M) (v : Pan.Value) :
    cast (by rw [A.hTyOption, A.hTyVal] :
      semTy M.var M.op (A.rep.tyOption A.rep.tyVal) = semTy M.var M.op (tOpt tVal))
      (A.rep.someV (A.rep.encVal v)) =
      M.const nSome .undef (ar tVal (tOpt tVal)) (cast (by rw [A.hTyVal]) (A.rep.encVal v)) :=
  cast_some_eq A A.hTyVal (A.rep.encVal v)

private theorem opt_mem_none {M : Model} (A : PanSemArticleModel M) :
    cast (by rw [A.hTyOption, A.hTyMemory] :
      semTy M.var M.op (A.rep.tyOption A.rep.tyMemory) = semTy M.var M.op (tOpt tMemory))
      (A.rep.noneV (a := A.rep.tyMemory)) = M.const nNone .undef (tOpt tMemory) :=
  cast_none_eq A A.hTyMemory

private theorem opt_mem_some {M : Model} (A : PanSemArticleModel M) (m : List (Word × WordLab)) :
    cast (by rw [A.hTyOption, A.hTyMemory] :
      semTy M.var M.op (A.rep.tyOption A.rep.tyMemory) = semTy M.var M.op (tOpt tMemory))
      (A.rep.someV (A.rep.encMemory m)) =
      M.const nSome .undef (ar tMemory (tOpt tMemory)) (cast (by rw [A.hTyMemory]) (A.rep.encMemory m)) :=
  cast_some_eq A A.hTyMemory (A.rep.encMemory m)

private theorem opt_vals_none {M : Model} (A : PanSemArticleModel M) :
    cast (by rw [A.hTyOption, A.hTyList, A.hTyVal] :
      semTy M.var M.op (A.rep.tyOption (A.rep.tyList A.rep.tyVal)) = semTy M.var M.op (tOpt (tList tVal)))
      (A.rep.noneV (a := A.rep.tyList A.rep.tyVal)) = M.const nNone .undef (tOpt (tList tVal)) :=
  cast_none_eq A (by rw [A.hTyList, A.hTyVal])

private theorem opt_vals_some {M : Model} (A : PanSemArticleModel M) (vs : List Pan.Value) :
    cast (by rw [A.hTyOption, A.hTyList, A.hTyVal] :
      semTy M.var M.op (A.rep.tyOption (A.rep.tyList A.rep.tyVal)) = semTy M.var M.op (tOpt (tList tVal)))
      (A.rep.someV (A.rep.encValList vs)) =
      M.const nSome .undef (ar (tList tVal) (tOpt (tList tVal))) (cast (by rw [A.hTyList, A.hTyVal]) (A.rep.encValList vs)) :=
  cast_some_eq A (by rw [A.hTyList, A.hTyVal]) (A.rep.encValList vs)

private theorem opt_code_none {M : Model} (A : PanSemArticleModel M) :
    cast (by rw [A.hTyOption, A.hTyPair, A.hTyProg, A.hTyLocals] :
      semTy M.var M.op (A.rep.tyOption (A.rep.tyPair A.rep.tyProg A.rep.tyLocals)) =
        semTy M.var M.op (tOpt (tPair tProg tLocals)))
      (A.rep.noneV (a := A.rep.tyPair A.rep.tyProg A.rep.tyLocals)) = M.const nNone .undef (tOpt (tPair tProg tLocals)) :=
  cast_none_eq A (by rw [A.hTyPair, A.hTyProg, A.hTyLocals])

private theorem opt_code_some {M : Model} (A : PanSemArticleModel M)
    (body : Pan.Prog) (locs : List (Name × Pan.Value)) :
    cast (by rw [A.hTyOption, A.hTyPair, A.hTyProg, A.hTyLocals] :
      semTy M.var M.op (A.rep.tyOption (A.rep.tyPair A.rep.tyProg A.rep.tyLocals)) =
        semTy M.var M.op (tOpt (tPair tProg tLocals)))
      (A.rep.someV (A.rep.pair (A.rep.encProg body) (A.rep.encLocals locs))) =
      M.const nSome .undef (ar (tPair tProg tLocals) (tOpt (tPair tProg tLocals)))
        (M.const nPair .undef (ar tProg (ar tLocals (tPair tProg tLocals)))
          (cast (by rw [A.hTyProg]) (A.rep.encProg body))
          (cast (by rw [A.hTyLocals]) (A.rep.encLocals locs))) := by
  have h1 := cast_some_eq A (by rw [A.hTyPair, A.hTyProg, A.hTyLocals]) (A.rep.pair (A.rep.encProg body) (A.rep.encLocals locs))
  rw [cast_pair_eq A A.hTyProg A.hTyLocals] at h1
  exact h1

private theorem opt_bytes_none {M : Model} (A : PanSemArticleModel M) :
    cast (by rw [A.hTyOption, A.hTyList, A.hTyWord8] :
      semTy M.var M.op (A.rep.tyOption (A.rep.tyList A.rep.tyWord8)) = semTy M.var M.op (tOpt (tList tWord8)))
      (A.rep.noneV (a := A.rep.tyList A.rep.tyWord8)) = M.const nNone .undef (tOpt (tList tWord8)) :=
  cast_none_eq A (by rw [A.hTyList, A.hTyWord8])

private theorem opt_bytes_some {M : Model} (A : PanSemArticleModel M) (bs : List Word8) :
    cast (by rw [A.hTyOption, A.hTyList, A.hTyWord8] :
      semTy M.var M.op (A.rep.tyOption (A.rep.tyList A.rep.tyWord8)) = semTy M.var M.op (tOpt (tList tWord8)))
      (A.rep.someV (A.rep.encByteList bs)) =
      M.const nSome .undef (ar (tList tWord8) (tOpt (tList tWord8)))
        (cast (by rw [A.hTyList, A.hTyWord8]) (A.rep.encByteList bs)) :=
  cast_some_eq A (by rw [A.hTyList, A.hTyWord8]) (A.rep.encByteList bs)

private theorem holds_fa1 {M : Model} (hStd : StdBase M) {a1 : HolType}
    {l r : TTerm [a1] tRet} (h : Holds M (tFa a1 (tEq tRet l r)).tm) (x1 : semTy M.var M.op a1) :
    denote M (envWith a1 x1 (envNil M)) l.wt = denote M (envWith a1 x1 (envNil M)) r.wt := by
  have d := holds_to_denote (tFa a1 (tEq tRet l r)) h
  rw [denote_tFa hStd] at d
  have d1 := d x1; rwa [denote_tEq] at d1

private theorem holds_fa2 {M : Model} (hStd : StdBase M) {a1 a2 : HolType}
    {l r : TTerm [a2, a1] tRet} (h : Holds M (tFa a1 (tFa a2 (tEq tRet l r))).tm)
    (x1 : semTy M.var M.op a1) (x2 : semTy M.var M.op a2) :
    denote M (envWith a2 x2 (envWith a1 x1 (envNil M))) l.wt =
      denote M (envWith a2 x2 (envWith a1 x1 (envNil M))) r.wt := by
  have d := holds_to_denote (tFa a1 (tFa a2 (tEq tRet l r))) h
  rw [denote_tFa hStd] at d; have d1 := d x1
  rw [denote_tFa hStd] at d1; have d2 := d1 x2; rwa [denote_tEq] at d2

private theorem holds_fa3 {M : Model} (hStd : StdBase M) {a1 a2 a3 : HolType}
    {l r : TTerm [a3, a2, a1] tRet} (h : Holds M (tFa a1 (tFa a2 (tFa a3 (tEq tRet l r)))).tm)
    (x1 : semTy M.var M.op a1) (x2 : semTy M.var M.op a2) (x3 : semTy M.var M.op a3) :
    denote M (envWith a3 x3 (envWith a2 x2 (envWith a1 x1 (envNil M)))) l.wt =
      denote M (envWith a3 x3 (envWith a2 x2 (envWith a1 x1 (envNil M)))) r.wt := by
  have d := holds_to_denote (tFa a1 (tFa a2 (tFa a3 (tEq tRet l r)))) h
  rw [denote_tFa hStd] at d; have d1 := d x1
  rw [denote_tFa hStd] at d1; have d2 := d1 x2
  rw [denote_tFa hStd] at d2; have d3 := d2 x3; rwa [denote_tEq] at d3

private theorem holds_fa4 {M : Model} (hStd : StdBase M) {a1 a2 a3 a4 : HolType}
    {l r : TTerm [a4, a3, a2, a1] tRet}
    (h : Holds M (tFa a1 (tFa a2 (tFa a3 (tFa a4 (tEq tRet l r))))).tm)
    (x1 : semTy M.var M.op a1) (x2 : semTy M.var M.op a2)
    (x3 : semTy M.var M.op a3) (x4 : semTy M.var M.op a4) :
    denote M (envWith a4 x4 (envWith a3 x3 (envWith a2 x2 (envWith a1 x1 (envNil M))))) l.wt =
      denote M (envWith a4 x4 (envWith a3 x3 (envWith a2 x2 (envWith a1 x1 (envNil M))))) r.wt := by
  have d := holds_to_denote (tFa a1 (tFa a2 (tFa a3 (tFa a4 (tEq tRet l r))))) h
  rw [denote_tFa hStd] at d; have d1 := d x1
  rw [denote_tFa hStd] at d1; have d2 := d1 x2
  rw [denote_tFa hStd] at d2; have d3 := d2 x3
  rw [denote_tFa hStd] at d3; have d4 := d3 x4; rwa [denote_tEq] at d4

private theorem holds_fa5 {M : Model} (hStd : StdBase M) {a1 a2 a3 a4 a5 : HolType}
    {l r : TTerm [a5, a4, a3, a2, a1] tRet}
    (h : Holds M (tFa a1 (tFa a2 (tFa a3 (tFa a4 (tFa a5 (tEq tRet l r)))))).tm)
    (x1 : semTy M.var M.op a1) (x2 : semTy M.var M.op a2) (x3 : semTy M.var M.op a3)
    (x4 : semTy M.var M.op a4) (x5 : semTy M.var M.op a5) :
    denote M (envWith a5 x5 (envWith a4 x4 (envWith a3 x3 (envWith a2 x2 (envWith a1 x1 (envNil M)))))) l.wt =
      denote M (envWith a5 x5 (envWith a4 x4 (envWith a3 x3 (envWith a2 x2 (envWith a1 x1 (envNil M)))))) r.wt := by
  have d := holds_to_denote (tFa a1 (tFa a2 (tFa a3 (tFa a4 (tFa a5 (tEq tRet l r)))))) h
  rw [denote_tFa hStd] at d; have d1 := d x1
  rw [denote_tFa hStd] at d1; have d2 := d1 x2
  rw [denote_tFa hStd] at d2; have d3 := d2 x3
  rw [denote_tFa hStd] at d3; have d4 := d3 x4
  rw [denote_tFa hStd] at d4; have d5 := d4 x5; rwa [denote_tEq] at d5

private theorem holds_fa6 {M : Model} (hStd : StdBase M) {a1 a2 a3 a4 a5 a6 : HolType}
    {l r : TTerm [a6, a5, a4, a3, a2, a1] tRet}
    (h : Holds M (tFa a1 (tFa a2 (tFa a3 (tFa a4 (tFa a5 (tFa a6 (tEq tRet l r))))))).tm)
    (x1 : semTy M.var M.op a1) (x2 : semTy M.var M.op a2) (x3 : semTy M.var M.op a3)
    (x4 : semTy M.var M.op a4) (x5 : semTy M.var M.op a5) (x6 : semTy M.var M.op a6) :
    denote M (envWith a6 x6 (envWith a5 x5 (envWith a4 x4 (envWith a3 x3 (envWith a2 x2 (envWith a1 x1 (envNil M))))))) l.wt =
      denote M (envWith a6 x6 (envWith a5 x5 (envWith a4 x4 (envWith a3 x3 (envWith a2 x2 (envWith a1 x1 (envNil M))))))) r.wt := by
  have d := holds_to_denote (tFa a1 (tFa a2 (tFa a3 (tFa a4 (tFa a5 (tFa a6 (tEq tRet l r))))))) h
  rw [denote_tFa hStd] at d; have d1 := d x1
  rw [denote_tFa hStd] at d1; have d2 := d1 x2
  rw [denote_tFa hStd] at d2; have d3 := d2 x3
  rw [denote_tFa hStd] at d3; have d4 := d3 x4
  rw [denote_tFa hStd] at d4; have d5 := d4 x5
  rw [denote_tFa hStd] at d5; have d6 := d5 x6; rwa [denote_tEq] at d6

/-! ### Layer-by-layer `denote` evaluation combinators (linear-time, never unfolds unused branches!) -/

private theorem eval_optCase_none {M : Model} (A : PanSemArticleModel M) {Γ : List HolType} {a b : HolType}
    (ρ : Env M.var M.op Γ) {o : TTerm Γ (tOpt a)} {n : TTerm Γ b} {s : TTerm Γ (ar a b)}
    (ho : denote M ρ o.wt = M.const nNone .undef (tOpt a)) :
    denote M ρ (mkOptCase o n s).wt = denote M ρ n.wt := by
  simp only [mkOptCase, tAp, tCn, denote]; erw [ho, A.optCase_none]

private theorem eval_optCase_some {M : Model} (A : PanSemArticleModel M) {Γ : List HolType} {a b : HolType}
    (ρ : Env M.var M.op Γ) {o : TTerm Γ (tOpt a)} {n : TTerm Γ b} {body : TTerm (a :: Γ) b}
    {v : semTy M.var M.op a}
    (ho : denote M ρ o.wt = M.const nSome .undef (ar a (tOpt a)) v) :
    denote M ρ (mkOptCase o n (tLm a body)).wt = denote M (envWith a v ρ) body.wt := by
  simp only [mkOptCase, tAp, tCn, tLm, denote]; erw [ho, A.optCase_some]

private theorem eval_pairCase {M : Model} (A : PanSemArticleModel M) {Γ : List HolType} {a b c : HolType}
    (ρ : Env M.var M.op Γ) {p : TTerm Γ (tPair a b)} {body : TTerm (b :: a :: Γ) c}
    {x : semTy M.var M.op a} {y : semTy M.var M.op b}
    (hp : denote M ρ p.wt = M.const nPair .undef (ar a (ar b (tPair a b))) x y) :
    denote M ρ (mkPairCase p (tLm a (tLm b body))).wt = denote M (envWith b y (envWith a x ρ)) body.wt := by
  simp only [mkPairCase, tAp, tCn, tLm, denote]; erw [hp, A.pairCase_ok]

private theorem eval_pairCase_mkPair {M : Model} (A : PanSemArticleModel M) {Γ : List HolType} {a b c : HolType}
    (ρ : Env M.var M.op Γ) {x : TTerm Γ a} {y : TTerm Γ b} {body : TTerm (b :: a :: Γ) c} :
    denote M ρ (mkPairCase (mkPair x y) (tLm a (tLm b body))).wt =
      denote M (envWith b (denote M ρ y.wt) (envWith a (denote M ρ x.wt) ρ)) body.wt :=
  eval_pairCase A ρ rfl

private theorem eval_let {M : Model} (A : PanSemArticleModel M) {Γ : List HolType} {a b : HolType}
    (ρ : Env M.var M.op Γ) {body : TTerm (a :: Γ) b} {e : TTerm Γ a} {v : semTy M.var M.op a}
    (he : denote M ρ e.wt = v) :
    denote M ρ (mkLet (tLm a body) e).wt = denote M (envWith a v ρ) body.wt := by
  simp only [mkLet, tAp, tCn, tLm, denote]; erw [he, A.let_ok]

private theorem eval_let_uncurry {M : Model} (A : PanSemArticleModel M) {Γ : List HolType} {a b c : HolType}
    (ρ : Env M.var M.op Γ) {body : TTerm (b :: a :: Γ) c} {e : TTerm Γ (tPair a b)}
    {x : semTy M.var M.op a} {y : semTy M.var M.op b}
    (he : denote M ρ e.wt = M.const nPair .undef (ar a (ar b (tPair a b))) x y) :
    denote M ρ (mkLet (mkUncurry (tLm a (tLm b body))) e).wt = denote M (envWith b y (envWith a x ρ)) body.wt := by
  simp only [mkLet, mkUncurry, tAp, tCn, tLm, denote]; erw [he, A.let_ok, A.uncurry_ok]

private theorem eval_cond_true {M : Model} (A : PanSemArticleModel M) {Γ : List HolType} {a : HolType}
    (ρ : Env M.var M.op Γ) {c : TTerm Γ bo} {t e : TTerm Γ a} (hc : denote M ρ c.wt) :
    denote M ρ (mkCond c t e).wt = denote M ρ t.wt := by
  simp only [mkCond, tAp, tCn, denote]; exact A.cond_true _ _ _ _ hc

private theorem eval_cond_false {M : Model} (A : PanSemArticleModel M) {Γ : List HolType} {a : HolType}
    (ρ : Env M.var M.op Γ) {c : TTerm Γ bo} {t e : TTerm Γ a} (hc : ¬ denote M ρ c.wt) :
    denote M ρ (mkCond c t e).wt = denote M ρ e.wt := by
  simp only [mkCond, tAp, tCn, denote]; exact A.cond_false _ _ _ _ hc

private theorem eval_vCase_val {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {v : TTerm Γ tVal} {bW : TTerm (tWordLab :: Γ) tRet}
    {bS : TTerm Γ (ar (tList tVal) tRet)} {wl : WordLab}
    (hv : denote M ρ v.wt = cast (by rw [A.hTyVal]) (A.rep.encVal (.Val wl))) :
    denote M ρ (mkVCase v (tLm tWordLab bW) bS).wt =
      denote M (envWith tWordLab (cast (by rw [A.hTyWordLab]) (A.rep.encWordLab wl)) ρ) bW.wt := by
  simp only [mkVCase, tAp, tCn, tLm, denote]; erw [hv, A.vCase_val]

private theorem eval_vCase_struct {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {v : TTerm Γ tVal} {bW : TTerm Γ (ar tWordLab tRet)}
    {bS : TTerm (tList tVal :: Γ) tRet} {vs : List Pan.Value}
    (hv : denote M ρ v.wt = cast (by rw [A.hTyVal]) (A.rep.encVal (.Struct vs))) :
    denote M ρ (mkVCase v bW (tLm (tList tVal) bS)).wt =
      denote M (envWith (tList tVal) (cast (by rw [A.hTyList, A.hTyVal]) (A.rep.encValList vs)) ρ) bS.wt := by
  simp only [mkVCase, tAp, tCn, tLm, denote]; erw [hv, A.vCase_struct]

private theorem eval_wlCase_word {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {wl : TTerm Γ tWordLab} {bW : TTerm (tWord :: Γ) tRet} {w : Word}
    (hwl : denote M ρ wl.wt = cast (by rw [A.hTyWordLab]) (A.rep.encWordLab (.Word w))) :
    denote M ρ (mkWlCase wl (tLm tWord bW)).wt =
      denote M (envWith tWord (cast (by rw [A.hTyWord]) (A.rep.encWord w)) ρ) bW.wt := by
  simp only [mkWlCase, tAp, tCn, tLm, denote]; erw [hwl, A.wlCase_word]

private theorem eval_mkErr {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {st : TTerm Γ tState} {s : PanState}
    (hs : denote M ρ st.wt = cast (by rw [A.hTyState]) (A.rep.encState s)) :
    cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState]) (denote M ρ (mkErr st).wt) =
      A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState s) := by
  simp only [mkErr, mkPair, mkSomeR, tAp, tCn, denote]
  erw [hs, ← A.enc_ResError]
  exact pair_ret_cast A (some .Error) s

private theorem eval_mkTimeout {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {st : TTerm Γ tState} {s : PanState}
    (hs : denote M ρ st.wt = cast (by rw [A.hTyState]) (A.rep.encState s)) :
    cast (by rw [A.hTyPair, A.hTyOption, A.hTyResult, A.hTyState]) (denote M ρ (mkTimeout st).wt) =
      A.rep.pair (A.rep.someV (A.rep.encResult .TimeOut)) (A.rep.holEmptyLocals (A.rep.encState s)) := by
  simp only [mkTimeout, mkPair, mkSomeR, tAp, tCn, denote]
  erw [hs, A.emptyLocals_const, ← A.enc_ResTimeOut]
  exact pair_ret_cast_raw A (some .TimeOut) _

private theorem eval_panEval {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {st : TTerm Γ tState} {ex : TTerm Γ tExp} {s : PanState} {e : Pan.Exp}
    (hs : denote M ρ st.wt = cast (by rw [A.hTyState]) (A.rep.encState s))
    (he : denote M ρ ex.wt = cast (by rw [A.hTyExp]) (A.rep.encExp e)) :
    denote M ρ (mkEval st ex).wt =
      match Pan.eval s e with
      | none => M.const nNone .undef (tOpt tVal)
      | some v => M.const nSome .undef (ar tVal (tOpt tVal)) (cast (by rw [A.hTyVal]) (A.rep.encVal v)) := by
  simp only [mkEval, tAp, tCn, denote]
  erw [hs, he, A.eval_const, A.rep.eval_ok]
  cases Pan.eval s e with
  | none => exact opt_val_none A
  | some v => exact opt_val_some A v

private theorem eval_resCase_err {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {r : TTerm Γ tResult} {bErr bTo bBrk bCnt : TTerm Γ tRet}
    {bRet : TTerm Γ (ar tVal tRet)} {bExc : TTerm Γ (ar tName (ar tVal tRet))}
    {bFfi : TTerm Γ (ar tFinalEv tRet)}
    (hr : denote M ρ r.wt = cast (by rw [A.hTyResult]) (A.rep.encResult .Error)) :
    denote M ρ (mkResCase r bErr bTo bBrk bCnt bRet bExc bFfi).wt = denote M ρ bErr.wt := by
  simp only [mkResCase, tAp, tCn, denote]
  erw [hr, A.resCase_ok _ _ _ _ _ _ _ _ (fun _ h => by cases h)]

private theorem eval_resCase_to {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {r : TTerm Γ tResult} {bErr bTo bBrk bCnt : TTerm Γ tRet}
    {bRet : TTerm Γ (ar tVal tRet)} {bExc : TTerm Γ (ar tName (ar tVal tRet))}
    {bFfi : TTerm Γ (ar tFinalEv tRet)}
    (hr : denote M ρ r.wt = cast (by rw [A.hTyResult]) (A.rep.encResult .TimeOut)) :
    denote M ρ (mkResCase r bErr bTo bBrk bCnt bRet bExc bFfi).wt = denote M ρ bTo.wt := by
  simp only [mkResCase, tAp, tCn, denote]
  erw [hr, A.resCase_ok _ _ _ _ _ _ _ _ (fun _ h => by cases h)]

private theorem eval_resCase_brk {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {r : TTerm Γ tResult} {bErr bTo bBrk bCnt : TTerm Γ tRet}
    {bRet : TTerm Γ (ar tVal tRet)} {bExc : TTerm Γ (ar tName (ar tVal tRet))}
    {bFfi : TTerm Γ (ar tFinalEv tRet)}
    (hr : denote M ρ r.wt = cast (by rw [A.hTyResult]) (A.rep.encResult .Break)) :
    denote M ρ (mkResCase r bErr bTo bBrk bCnt bRet bExc bFfi).wt = denote M ρ bBrk.wt := by
  simp only [mkResCase, tAp, tCn, denote]
  erw [hr, A.resCase_ok _ _ _ _ _ _ _ _ (fun _ h => by cases h)]

private theorem eval_resCase_cnt {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {r : TTerm Γ tResult} {bErr bTo bBrk bCnt : TTerm Γ tRet}
    {bRet : TTerm Γ (ar tVal tRet)} {bExc : TTerm Γ (ar tName (ar tVal tRet))}
    {bFfi : TTerm Γ (ar tFinalEv tRet)}
    (hr : denote M ρ r.wt = cast (by rw [A.hTyResult]) (A.rep.encResult .Continue)) :
    denote M ρ (mkResCase r bErr bTo bBrk bCnt bRet bExc bFfi).wt = denote M ρ bCnt.wt := by
  simp only [mkResCase, tAp, tCn, denote]
  erw [hr, A.resCase_ok _ _ _ _ _ _ _ _ (fun _ h => by cases h)]

private theorem eval_resCase_ret {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {r : TTerm Γ tResult} {bErr bTo bBrk bCnt : TTerm Γ tRet}
    {bRet : TTerm (tVal :: Γ) tRet} {bExc : TTerm Γ (ar tName (ar tVal tRet))}
    {bFfi : TTerm Γ (ar tFinalEv tRet)} {rv : Pan.Value}
    (hr : denote M ρ r.wt = cast (by rw [A.hTyResult]) (A.rep.encResult (.Return rv))) :
    denote M ρ (mkResCase r bErr bTo bBrk bCnt (tLm tVal bRet) bExc bFfi).wt =
      denote M (envWith tVal (cast (by rw [A.hTyVal]) (A.rep.encVal rv)) ρ) bRet.wt := by
  simp only [mkResCase, tAp, tCn, tLm, denote]
  erw [hr, A.resCase_ok _ _ _ _ _ _ _ _ (fun _ h => by cases h)]

private theorem eval_resCase_exc {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {r : TTerm Γ tResult} {bErr bTo bBrk bCnt : TTerm Γ tRet}
    {bRet : TTerm Γ (ar tVal tRet)} {bExc : TTerm (tVal :: tName :: Γ) tRet}
    {bFfi : TTerm Γ (ar tFinalEv tRet)} {ev : Name} {evVal : Pan.Value}
    (hr : denote M ρ r.wt = cast (by rw [A.hTyResult]) (A.rep.encResult (.Exception ev evVal))) :
    denote M ρ (mkResCase r bErr bTo bBrk bCnt bRet (tLm tName (tLm tVal bExc)) bFfi).wt =
      denote M (envWith tVal (cast (by rw [A.hTyVal]) (A.rep.encVal evVal))
        (envWith tName (cast (by rw [A.hTyName]) (A.rep.encName ev)) ρ)) bExc.wt := by
  simp only [mkResCase, tAp, tCn, tLm, denote]
  erw [hr, A.resCase_ok _ _ _ _ _ _ _ _ (fun _ h => by cases h)]

private theorem eval_resCase_ffi {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {r : TTerm Γ tResult} {bErr bTo bBrk bCnt : TTerm Γ tRet}
    {bRet : TTerm Γ (ar tVal tRet)} {bExc : TTerm Γ (ar tName (ar tVal tRet))}
    {bFfi : TTerm (tFinalEv :: Γ) tRet} {ev : FinalEvent}
    (hr : denote M ρ r.wt = cast (by rw [A.hTyResult]) (A.rep.encResult (.FinalFFI ev))) :
    ∃ fev : semTy M.var M.op tFinalEv,
      cast (by rw [A.hTyResult]) (A.rep.encResult (.FinalFFI ev)) = M.const nFinalFfiR .undef (ar tFinalEv tResult) fev ∧
      denote M ρ (mkResCase r bErr bTo bBrk bCnt bRet bExc (tLm tFinalEv bFfi)).wt =
        denote M (envWith tFinalEv fev ρ) bFfi.wt := by
  simp only [mkResCase, tAp, tCn, tLm, denote]
  obtain ⟨fev, hfev, hrc⟩ := A.resCase_finalFfi ev _ _ _ _ _ _ _
  exact ⟨fev, hfev, by erw [hr, hrc]⟩

private theorem eval_resCase_ffi0_cast {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    {ρ : Env M.var M.op Γ} {bErr bTo bBrk bCnt : TTerm (tResult :: Γ) tRet}
    {bRet : TTerm (tResult :: Γ) (ar tVal tRet)} {bExc : TTerm (tResult :: Γ) (ar tName (ar tVal tRet))}
    {bFfi : TTerm (tFinalEv :: tResult :: Γ) tRet} {ev : FinalEvent}
    {hcast : semTy M.var M.op tRet =
      semTy M.var M.op (A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState)}
    {rhs : semTy M.var M.op (A.rep.tyPair (A.rep.tyOption A.rep.tyResult) A.rep.tyState)}
    (h : ∀ fev : semTy M.var M.op tFinalEv,
      cast (by rw [A.hTyResult]) (A.rep.encResult (.FinalFFI ev)) = M.const nFinalFfiR .undef (ar tFinalEv tResult) fev →
      cast hcast (denote M (envWith tFinalEv fev
        (envWith tResult (cast (by rw [A.hTyResult]) (A.rep.encResult (.FinalFFI ev))) ρ)) bFfi.wt) = rhs) :
    cast hcast (denote M (envWith tResult (cast (by rw [A.hTyResult]) (A.rep.encResult (.FinalFFI ev))) ρ)
      (mkResCase (tBv 0) bErr bTo bBrk bCnt bRet bExc (tLm tFinalEv bFfi)).wt) = rhs := by
  obtain ⟨fev, hfev, hrc⟩ := eval_resCase_ffi A
    (envWith tResult (cast (by rw [A.hTyResult]) (A.rep.encResult (.FinalFFI ev))) ρ) (r := tBv 0) rfl
  rw [hrc]; exact h fev hfev

private theorem eval_ffiResCase_ret {M : Model} (A : PanSemArticleModel M) {Γ : List HolType}
    (ρ : Env M.var M.op Γ) {callRes : TTerm Γ tFfiResult}
    {bRet : TTerm (tList tWord8 :: tFfiState :: Γ) tRet} {bFin : TTerm Γ (ar tFinalEv tRet)}
    {f : semTy M.var M.op A.rep.tyFfi} {bs : semTy M.var M.op (A.rep.tyList A.rep.tyWord8)}
    (hc : denote M ρ callRes.wt = cast (by rw [A.hTyFfiResult]) (A.rep.holFfiReturn f bs)) :
    denote M ρ (tAp (tAp (tAp (tCn nFfiResCase
      (ar tFfiResult (ar (ar tFfiState (ar (tList tWord8) tRet)) (ar (ar tFinalEv tRet) tRet))))
      callRes) (tLm tFfiState (tLm (tList tWord8) bRet))) bFin).wt =
      denote M (envWith (tList tWord8) (cast (by rw [A.hTyList, A.hTyWord8]) bs)
        (envWith tFfiState (cast (by rw [A.hTyFfi]) f) ρ)) bRet.wt := by
  simp only [tAp, tCn, tLm, denote]
  erw [hc, A.ffiResCase_return]

local macro "step " e:term : tactic => `(tactic| (rw [$e:term]; rotate_right; exact rfl))
local macro "step_by " e:term " with " t:tactic : tactic => `(tactic| (rw [$e:term]; rotate_right; $t))

/-! ### Standalone per-clause derivations (each compiles independently in < 50 ms!) -/

private theorem derive_eq_Store {M : Model} (hStd : StdBase M) (A : PanSemArticleModel M)
    (h3 : Holds M clause3_Store.tm) (dest src : Pan.Exp) (s : PanState) :
    A.rep.holEvaluate (A.rep.pair (A.rep.encProg (.Store dest src)) (A.rep.encState s)) =
      match Pan.eval s dest, Pan.eval s src with
      | some (.Val (.Word addr)), some val =>
          match Pan.memStores addr (Pan.flatten val) s.memaddrs s.memory with
          | some mem' => A.rep.pair A.rep.noneV (A.rep.holWithMemory (A.rep.encMemory mem') (A.rep.encState s))
          | none => A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState s)
      | _, _ => A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState s) := by
  have d := holds_fa3 hStd h3
    (cast (by erw [A.hTyExp]) (A.rep.encExp src))
    (cast (by erw [A.hTyState]) (A.rep.encState s))
    (cast (by erw [A.hTyExp]) (A.rep.encExp dest))
  rw [holEval_cast_eq A (.Store dest src) s (A.enc_Store _ _) d]
  try dsimp only
  rw [eval_pairCase_mkPair A]
  cases hd : Pan.eval s dest with
  | none =>
    step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hd]; exact opt_val_none A)
    exact eval_mkErr A _ rfl
  | some dv =>
    step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hd]; exact opt_val_some A _)
    cases dv with
    | Struct vs =>
      step eval_vCase_struct A; exact eval_mkErr A _ rfl
    | Val wl =>
      step eval_vCase_val A
      cases wl with
      | Word addr =>
        cases hs : Pan.eval s src with
        | none =>
          step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hs]; exact opt_val_none A)
          exact eval_mkErr A _ rfl
        | some val =>
          step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hs]; exact opt_val_some A _)
          step eval_wlCase_word A
          try dsimp only
          cases hms : Pan.memStores addr (Pan.flatten val) s.memaddrs s.memory with
          | none =>
            step_by eval_optCase_none A with
              (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.memStores_const, A.rep.memStores_ok, hms]; exact opt_mem_none A)
            exact eval_mkErr A _ rfl
          | some m' =>
            step_by eval_optCase_some A with
              (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.memStores_const, A.rep.memStores_ok, hms]; exact opt_mem_some A m')
            simp only [mkPair, mkNoneR, mkWithMemory, mkK, tAp, tCn, tBv, denote, envGet, envWith]
            erw [A.withMemory_const]; simp only [cast_cast, cast_eq]
            exact pair_ret_cast_raw A none _

private theorem derive_eq_Store32 {M : Model} (hStd : StdBase M) (A : PanSemArticleModel M)
    (h4 : Holds M clause4_Store32.tm) (dest src : Pan.Exp) (s : PanState) :
    A.rep.holEvaluate (A.rep.pair (A.rep.encProg (.Store32 dest src)) (A.rep.encState s)) =
      match Pan.eval s dest >>= Pan.asWord, Pan.eval s src >>= Pan.asWord with
      | some addr, some val =>
          match memStore32 s.memaddrs s.memory s.be addr val with
          | some mem' => A.rep.pair A.rep.noneV (A.rep.holWithMemory (A.rep.encMemory mem') (A.rep.encState s))
          | none => A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState s)
      | _, _ => A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState s) := by
  have d := holds_fa3 hStd h4
    (cast (by erw [A.hTyExp]) (A.rep.encExp src))
    (cast (by erw [A.hTyState]) (A.rep.encState s))
    (cast (by erw [A.hTyExp]) (A.rep.encExp dest))
  rw [holEval_cast_eq A (.Store32 dest src) s (A.enc_Store32 _ _) d]
  try dsimp only
  rw [eval_pairCase_mkPair A]
  cases hd : Pan.eval s dest with
  | none =>
    simp only [bind, Option.bind]
    step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hd]; exact opt_val_none A)
    exact eval_mkErr A _ rfl
  | some dv =>
    step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hd]; exact opt_val_some A _)
    cases dv with
    | Struct vs =>
      simp only [bind, Option.bind, Pan.asWord]
      step eval_vCase_struct A; exact eval_mkErr A _ rfl
    | Val wl =>
      step eval_vCase_val A
      cases wl with
      | Word addr =>
        cases hs : Pan.eval s src with
        | none =>
          simp only [bind, Option.bind, Pan.asWord]
          step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hs]; exact opt_val_none A)
          exact eval_mkErr A _ rfl
        | some sv =>
          step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hs]; exact opt_val_some A _)
          cases sv with
          | Struct vs =>
            simp only [bind, Option.bind, Pan.asWord]
            step eval_vCase_struct A; exact eval_mkErr A _ rfl
          | Val wlv =>
            step eval_vCase_val A
            cases wlv with
            | Word wval =>
              simp only [bind, Option.bind, Pan.asWord]
              step eval_wlCase_word A
              step eval_wlCase_word A
              try dsimp only
              cases hms : memStore32 s.memaddrs s.memory s.be addr wval with
              | none =>
                step_by eval_optCase_none A with
                  (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.memStore32_const, A.rep.memStore32_ok, hms]; exact opt_mem_none A)
                exact eval_mkErr A _ rfl
              | some m' =>
                step_by eval_optCase_some A with
                  (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.memStore32_const, A.rep.memStore32_ok, hms]; exact opt_mem_some A m')
                simp only [mkPair, mkNoneR, mkWithMemory, mkK, tAp, tCn, tBv, denote, envGet, envWith]
                erw [A.withMemory_const]; simp only [cast_cast, cast_eq]
                exact pair_ret_cast_raw A none _

private theorem derive_eq_StoreByte {M : Model} (hStd : StdBase M) (A : PanSemArticleModel M)
    (h5 : Holds M clause5_StoreByte.tm) (dest src : Pan.Exp) (s : PanState) :
    A.rep.holEvaluate (A.rep.pair (A.rep.encProg (.StoreByte dest src)) (A.rep.encState s)) =
      match Pan.eval s dest >>= Pan.asWord, Pan.eval s src >>= Pan.asWord with
      | some addr, some val =>
          match memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 val.toNat) with
          | some mem' => A.rep.pair A.rep.noneV (A.rep.holWithMemory (A.rep.encMemory mem') (A.rep.encState s))
          | none => A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState s)
      | _, _ => A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState s) := by
  have d := holds_fa3 hStd h5
    (cast (by erw [A.hTyExp]) (A.rep.encExp src))
    (cast (by erw [A.hTyState]) (A.rep.encState s))
    (cast (by erw [A.hTyExp]) (A.rep.encExp dest))
  rw [holEval_cast_eq A (.StoreByte dest src) s (A.enc_StoreByte _ _) d]
  try dsimp only
  rw [eval_pairCase_mkPair A]
  cases hd : Pan.eval s dest with
  | none =>
    simp only [bind, Option.bind]
    step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hd]; exact opt_val_none A)
    exact eval_mkErr A _ rfl
  | some dv =>
    step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hd]; exact opt_val_some A _)
    cases dv with
    | Struct vs =>
      simp only [bind, Option.bind, Pan.asWord]
      step eval_vCase_struct A; exact eval_mkErr A _ rfl
    | Val wl =>
      step eval_vCase_val A
      cases wl with
      | Word addr =>
        cases hs : Pan.eval s src with
        | none =>
          simp only [bind, Option.bind, Pan.asWord]
          step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hs]; exact opt_val_none A)
          exact eval_mkErr A _ rfl
        | some sv =>
          step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hs]; exact opt_val_some A _)
          cases sv with
          | Struct vs =>
            simp only [bind, Option.bind, Pan.asWord]
            step eval_vCase_struct A; exact eval_mkErr A _ rfl
          | Val wlv =>
            step eval_vCase_val A
            cases wlv with
            | Word wval =>
              simp only [bind, Option.bind, Pan.asWord]
              step eval_wlCase_word A
              step eval_wlCase_word A
              try dsimp only
              cases hms : memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 wval.toNat) with
              | none =>
                step_by eval_optCase_none A with
                  (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.memStoreByte_const, A.rep.memStoreByte_ok, hms]; exact opt_mem_none A)
                exact eval_mkErr A _ rfl
              | some m' =>
                step_by eval_optCase_some A with
                  (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.memStoreByte_const, A.rep.memStoreByte_ok, hms]; exact opt_mem_some A m')
                simp only [mkPair, mkNoneR, mkWithMemory, mkK, tAp, tCn, tBv, denote, envGet, envWith]
                erw [A.withMemory_const]; simp only [cast_cast, cast_eq]
                exact pair_ret_cast_raw A none _

private theorem derive_eq_Call_step {M : Model} (hStd : StdBase M) (A : PanSemArticleModel M)
    (h17 : Holds M clause17_Call.tm) :
    ∀ ret fn args s vals body newLocals cr st,
      Pan.evalList s args = some vals →
      Pan.lookupCode s.code fn vals = some (body, newLocals) →
      s.clock ≠ 0 →
      A.rep.holEvaluate (A.rep.pair (A.rep.encProg body) (A.rep.holWithLocals (A.rep.encLocals newLocals) (A.rep.holDecClock (A.rep.encState s)))) =
        A.rep.pair (A.rep.encOptRes cr) (A.rep.encState st) →
      A.rep.holEvaluate (A.rep.pair (A.rep.encProg (.Call ret fn args)) (A.rep.encState s)) =
        match cr with
        | none | some .Break | some .Continue => A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState st)
        | some (.Return rv) =>
            match ret with
            | none => A.rep.pair (A.rep.someV (A.rep.encResult (.Return rv))) (A.rep.holEmptyLocals (A.rep.encState st))
            | some (none, _) => A.rep.pair A.rep.noneV (A.rep.holWithLocals (A.rep.encLocals s.locals) (A.rep.encState st))
            | some (some tgt, _) =>
                if Pan.isValidValue s tgt.kind tgt.name rv = true then
                  A.rep.pair A.rep.noneV (A.rep.holSetKVar (A.rep.encVarKind tgt.kind) (A.rep.encName tgt.name)
                    (A.rep.encVal rv) (A.rep.holWithLocals (A.rep.encLocals s.locals) (A.rep.encState st)))
                else A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState st)
        | some (.Exception ev evVal) =>
            match ret with
            | none | some (_, none) =>
                A.rep.pair (A.rep.someV (A.rep.encResult (.Exception ev evVal))) (A.rep.holEmptyLocals (A.rep.encState st))
            | some (_, some (expEv, hVar, handler)) =>
                if ev = expEv then
                  match lookup ev s.eshapes with
                  | some sh =>
                      if Pan.shapeOf evVal = sh ∧ Pan.isValidValue s .Local hVar evVal = true then
                        A.rep.holEvaluate (A.rep.pair (A.rep.encProg handler)
                          (A.rep.holSetKVar (A.rep.encVarKind .Local) (A.rep.encName hVar) (A.rep.encVal evVal)
                            (A.rep.holWithLocals (A.rep.encLocals s.locals) (A.rep.encState st))))
                      else A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState st)
                  | none => A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState st)
                else A.rep.pair (A.rep.someV (A.rep.encResult (.Exception ev evVal))) (A.rep.holEmptyLocals (A.rep.encState st))
        | some res => A.rep.pair (A.rep.someV (A.rep.encResult res)) (A.rep.holEmptyLocals (A.rep.encState st)) := by
  intro ret fn args s vals body newLocals cr st h1' h2' hcz hrec
  have d := holds_fa4 hStd h17
    (cast (by erw [A.hTyState]) (A.rep.encState s))
    (cast (by erw [A.hTyName]) (A.rep.encName fn))
    (cast (by erw [A.hTyOption, A.hTyPair, A.hTyOption, A.hTyPair, A.hTyVarKind, A.hTyName, A.hTyOption, A.hTyPair, A.hTyPair, A.hTyProg]) (A.rep.encCallType ret))
    (cast (by erw [A.hTyList, A.hTyExp]) (A.rep.encExpList args))
  rw [holEval_cast_eq A (.Call ret fn args) s (A.enc_Call _ _ _) d]
  try dsimp only
  step_by eval_optCase_some A with
    (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.optMmap_eval_const, A.rep.evalList_ok, h1']; exact opt_vals_some A vals)
  try dsimp only
  step_by eval_optCase_some A with
    (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.lookupCode_const, A.rep.lookupCode_ok, h2']; exact opt_code_some A body newLocals)
  step eval_pairCase A
  try dsimp only
  step_by eval_cond_false A with
    (rw [denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro h0; exact hcz ((A.clockZero_iff s).mp h0))
  have hrec' : A.rep.holEvaluate (A.rep.pair (A.rep.encProg body)
      (A.rep.holWithLocals (A.rep.encLocals newLocals) (A.rep.encState (Pan.decClock s)))) =
      A.rep.pair (A.rep.encOptRes cr) (A.rep.encState st) := by
    simpa [A.rep.decClock_ok] using hrec
  step_by eval_let A with
    (simp only [mkEv, mkPair, mkWithLocals, mkK, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.decClock_const, A.rep.decClock_ok, A.withLocals_const]; erw [holEval_rec_eq A body _ cr st hrec'])
  step eval_pairCase A
  cases cr with
  | none =>
    step eval_optCase_none A; exact eval_mkErr A _ rfl
  | some res =>
    step eval_optCase_some A
    try dsimp only
    cases res with
    | Error =>
      step eval_resCase_err A
      simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
      erw [A.emptyLocals_const, ← A.enc_ResError]; exact pair_ret_cast_raw A (some .Error) _
    | TimeOut =>
      step eval_resCase_to A
      simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
      erw [A.emptyLocals_const, ← A.enc_ResTimeOut]; exact pair_ret_cast_raw A (some .TimeOut) _
    | Break =>
      step eval_resCase_brk A; exact eval_mkErr A _ rfl
    | Continue =>
      step eval_resCase_cnt A; exact eval_mkErr A _ rfl
    | FinalFFI ev =>
      apply eval_resCase_ffi0_cast A; intro fev hfev
      simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
      erw [← hfev, A.emptyLocals_const]; exact pair_ret_cast_raw A (some (.FinalFFI ev)) _
    | Return rv =>
      step eval_resCase_ret A
      try dsimp only
      cases ret with
      | none =>
        step_by eval_optCase_none A with (exact A.callType_none)
        simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
        erw [← A.enc_ResReturn, A.emptyLocals_const]; exact pair_ret_cast_raw A (some (.Return rv)) _
      | some rp =>
        obtain ⟨optT, optH⟩ := rp
        step_by eval_optCase_some A with (exact A.callType_some optT optH)
        step eval_pairCase A
        try dsimp only
        cases optT with
        | none =>
          step eval_optCase_none A
          simp only [mkPair, mkNoneR, mkWithLocals, mkK, tAp, tCn, tBv, denote, envGet, envWith]
          erw [A.selLocals_const, A.withLocals_const]; exact pair_ret_cast_raw A none _
        | some tgt =>
          step eval_optCase_some A
          step eval_pairCase A
          try dsimp only
          by_cases hv : Pan.isValidValue s tgt.kind tgt.name rv = true
          · rw [ite_eq_left hv]
            step_by eval_cond_true A with
              (simp only [tAp, tCn, tBv, denote, envGet, envWith]; exact (A.isValid_const s tgt.kind tgt.name rv).mpr ((A.rep.isValid_ok s tgt.kind tgt.name rv).mpr hv))
            simp only [mkPair, mkNoneR, mkWithLocals, mkK, tAp, tCn, tBv, denote, envGet, envWith]
            erw [A.selLocals_const, A.withLocals_const, A.rep.withLocals_ok, A.setKVar_const, ← A.rep.withLocals_ok]
            exact pair_ret_cast_raw A none _
          · rw [ite_eq_right hv]
            step_by eval_cond_false A with
              (simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro h'; exact hv ((A.rep.isValid_ok s tgt.kind tgt.name rv).mp ((A.isValid_const s tgt.kind tgt.name rv).mp h')))
            exact eval_mkErr A _ rfl
    | Exception ev evVal =>
      step eval_resCase_exc A
      try dsimp only
      cases ret with
      | none =>
        step_by eval_optCase_none A with (exact A.callType_none)
        simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
        erw [← A.enc_ResException, A.emptyLocals_const]; exact pair_ret_cast_raw A (some (.Exception ev evVal)) _
      | some rp =>
        obtain ⟨optT, optH⟩ := rp
        step_by eval_optCase_some A with (exact A.callType_some optT optH)
        step eval_pairCase A
        try dsimp only
        cases optH with
        | none =>
          step eval_optCase_none A
          simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
          erw [← A.enc_ResException, A.emptyLocals_const]; exact pair_ret_cast_raw A (some (.Exception ev evVal)) _
        | some hdl =>
          obtain ⟨expEv, hVar, handler⟩ := hdl
          step eval_optCase_some A
          step eval_pairCase A
          step eval_pairCase A
          try dsimp only
          by_cases hev : ev = expEv
          · rw [ite_eq_left hev]
            step_by eval_cond_true A with (rw [denote_tEq]; exact (A.nameEq_iff ev expEv).mpr hev)
            cases hl : lookup ev s.eshapes with
            | none =>
              step_by eval_optCase_none A with
                (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.flookup_eshapes_const, hl])
              exact eval_mkErr A _ rfl
            | some sh =>
              step_by eval_optCase_some A with
                (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.flookup_eshapes_const, hl])
              try dsimp only
              by_cases hok : Pan.shapeOf evVal = sh ∧ Pan.isValidValue s .Local hVar evVal = true
              · rw [ite_eq_left hok]
                step_by eval_cond_true A with (
                  rw [denote_tAnd hStd, denote_tEq]
                  simp only [tAp, tCn, tBv, denote, envGet, envWith]
                  erw [A.shapeOf_const, ← A.enc_Local]
                  exact ⟨(A.shapeEq_iff _ _).mpr hok.1, (A.isValid_const s .Local hVar evVal).mpr ((A.rep.isValid_ok s .Local hVar evVal).mpr hok.2)⟩)
                simp only [mkEv, mkPair, mkWithLocals, mkK, tAp, tCn, tBv, denote, envGet, envWith]
                erw [A.selLocals_const, A.withLocals_const, A.rep.withLocals_ok, A.setVar_const, ← A.rep.withLocals_ok]
                erw [holEval_cast_symm A handler _]
              · rw [ite_eq_right hok]
                step_by eval_cond_false A with (
                  rw [denote_tAnd hStd, denote_tEq]
                  simp only [tAp, tCn, tBv, denote, envGet, envWith]
                  erw [A.shapeOf_const, ← A.enc_Local]
                  rintro ⟨h1'', h2''⟩
                  exact hok ⟨(A.shapeEq_iff _ _).mp h1'', (A.rep.isValid_ok s .Local hVar evVal).mp ((A.isValid_const s .Local hVar evVal).mp h2'')⟩)
                exact eval_mkErr A _ rfl
          · rw [ite_eq_right hev]
            step_by eval_cond_false A with (rw [denote_tEq]; intro h'; exact hev ((A.nameEq_iff ev expEv).mp h'))
            simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
            erw [← A.enc_ResException, A.emptyLocals_const]; exact pair_ret_cast_raw A (some (.Exception ev evVal)) _

private theorem derive_eq_DecCall_step_ret {M : Model} (hStd : StdBase M) (A : PanSemArticleModel M)
    (h18 : Holds M clause18_DecCall.tm)
    (retVar : Name) (sh : Pan.Shape) (fn : Name) (args : List Pan.Exp) (cont : Pan.Prog) (s : PanState)
    (vals : List Pan.Value) (body : Pan.Prog) (newLocals : List (Name × Pan.Value))
    (rv : Pan.Value) (st : PanState) (rk : Option PanResult) (stk : PanState)
    (h1' : Pan.evalList s args = some vals)
    (h2' : Pan.lookupCode s.code fn vals = some (body, newLocals))
    (hcz : s.clock ≠ 0)
    (hrec1 : A.rep.holEvaluate (A.rep.pair (A.rep.encProg body) (A.rep.holWithLocals (A.rep.encLocals newLocals) (A.rep.holDecClock (A.rep.encState s)))) =
      A.rep.pair (A.rep.someV (A.rep.encResult (.Return rv))) (A.rep.encState st))
    (hsh : Pan.shapeOf rv = sh)
    (hrec2 : A.rep.holEvaluate (A.rep.pair (A.rep.encProg cont)
      (A.rep.holSetKVar (A.rep.encVarKind .Local) (A.rep.encName retVar) (A.rep.encVal rv)
        (A.rep.holWithLocals (A.rep.encLocals s.locals) (A.rep.encState st)))) =
      A.rep.pair (A.rep.encOptRes rk) (A.rep.encState stk)) :
    A.rep.holEvaluate (A.rep.pair (A.rep.encProg (.DecCall retVar sh fn args cont)) (A.rep.encState s)) =
      A.rep.pair (A.rep.encOptRes rk) (A.rep.holRestoreLocal (A.rep.encState s) (A.rep.encName retVar) (A.rep.encState stk)) := by
  have d := holds_fa6 hStd h18
    (cast (by erw [A.hTyShape]) (A.rep.encShape sh))
    (cast (by erw [A.hTyState]) (A.rep.encState s))
    (cast (by erw [A.hTyName]) (A.rep.encName retVar))
    (cast (by erw [A.hTyProg]) (A.rep.encProg cont))
    (cast (by erw [A.hTyName]) (A.rep.encName fn))
    (cast (by erw [A.hTyList, A.hTyExp]) (A.rep.encExpList args))
  rw [holEval_cast_eq A (.DecCall retVar sh fn args cont) s (A.enc_DecCall _ _ _ _ _) d]
  try dsimp only
  step_by eval_optCase_some A with
    (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.optMmap_eval_const, A.rep.evalList_ok, h1']; exact opt_vals_some A vals)
  try dsimp only
  step_by eval_optCase_some A with
    (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.lookupCode_const, A.rep.lookupCode_ok, h2']; exact opt_code_some A body newLocals)
  step eval_pairCase A
  try dsimp only
  step_by eval_cond_false A with
    (rw [denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro h0; exact hcz ((A.clockZero_iff s).mp h0))
  have hrec1' : A.rep.holEvaluate (A.rep.pair (A.rep.encProg body)
      (A.rep.holWithLocals (A.rep.encLocals newLocals) (A.rep.encState (Pan.decClock s)))) =
      A.rep.pair (A.rep.encOptRes (some (.Return rv))) (A.rep.encState st) := by
    simpa [A.rep.decClock_ok, PanSemRep.encOptRes] using hrec1
  step_by eval_let A with
    (simp only [mkEv, mkPair, mkWithLocals, mkK, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.decClock_const, A.rep.decClock_ok, A.withLocals_const]; erw [holEval_rec_eq A body _ (some (.Return rv)) st hrec1'])
  step eval_pairCase A
  step eval_optCase_some A
  try dsimp only
  step eval_resCase_ret A
  try dsimp only
  step_by eval_cond_true A with
    (rw [denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.shapeOf_const]; exact (A.shapeEq_iff _ _).mpr hsh)
  step_by eval_let_uncurry A with (
    simp only [mkEv, mkPair, mkWithLocals, mkK, tAp, tCn, tBv, denote, envGet, envWith]
    erw [A.selLocals_const, A.withLocals_const, A.rep.withLocals_ok, A.setVar_const, ← A.rep.withLocals_ok]
    erw [holEval_rec_eq A cont _ rk stk hrec2])
  try dsimp only
  simp only [mkPair, mkWithLocals, mkK, tAp, tCn, tBv, denote, envGet, envWith]
  erw [A.restoreLocal_const]; exact pair_ret_cast_raw A rk _

private theorem derive_eq_DecCall_step_other {M : Model} (hStd : StdBase M) (A : PanSemArticleModel M)
    (h18 : Holds M clause18_DecCall.tm) :
    ∀ retVar sh fn args cont s vals body newLocals cr st,
      Pan.evalList s args = some vals →
      Pan.lookupCode s.code fn vals = some (body, newLocals) →
      s.clock ≠ 0 →
      A.rep.holEvaluate (A.rep.pair (A.rep.encProg body) (A.rep.holWithLocals (A.rep.encLocals newLocals) (A.rep.holDecClock (A.rep.encState s)))) =
        A.rep.pair (A.rep.encOptRes cr) (A.rep.encState st) →
      (∀ rv, cr = some (.Return rv) → Pan.shapeOf rv ≠ sh) →
      A.rep.holEvaluate (A.rep.pair (A.rep.encProg (.DecCall retVar sh fn args cont)) (A.rep.encState s)) =
        match cr with
        | none | some .Break | some .Continue | some (.Return _) =>
            A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState st)
        | some res => A.rep.pair (A.rep.someV (A.rep.encResult res)) (A.rep.holEmptyLocals (A.rep.encState st)) := by
  intro retVar sh fn args cont s vals body newLocals cr st h1' h2' hcz hrec1 hne
  have d := holds_fa6 hStd h18
    (cast (by erw [A.hTyShape]) (A.rep.encShape sh))
    (cast (by erw [A.hTyState]) (A.rep.encState s))
    (cast (by erw [A.hTyName]) (A.rep.encName retVar))
    (cast (by erw [A.hTyProg]) (A.rep.encProg cont))
    (cast (by erw [A.hTyName]) (A.rep.encName fn))
    (cast (by erw [A.hTyList, A.hTyExp]) (A.rep.encExpList args))
  rw [holEval_cast_eq A (.DecCall retVar sh fn args cont) s (A.enc_DecCall _ _ _ _ _) d]
  try dsimp only
  step_by eval_optCase_some A with
    (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.optMmap_eval_const, A.rep.evalList_ok, h1']; exact opt_vals_some A vals)
  try dsimp only
  step_by eval_optCase_some A with
    (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.lookupCode_const, A.rep.lookupCode_ok, h2']; exact opt_code_some A body newLocals)
  step eval_pairCase A
  try dsimp only
  step_by eval_cond_false A with
    (rw [denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro h0; exact hcz ((A.clockZero_iff s).mp h0))
  have hrec1' : A.rep.holEvaluate (A.rep.pair (A.rep.encProg body)
      (A.rep.holWithLocals (A.rep.encLocals newLocals) (A.rep.encState (Pan.decClock s)))) =
      A.rep.pair (A.rep.encOptRes cr) (A.rep.encState st) := by
    simpa [A.rep.decClock_ok] using hrec1
  step_by eval_let A with
    (simp only [mkEv, mkPair, mkWithLocals, mkK, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.decClock_const, A.rep.decClock_ok, A.withLocals_const]; erw [holEval_rec_eq A body _ cr st hrec1'])
  step eval_pairCase A
  cases cr with
  | none =>
    step eval_optCase_none A; exact eval_mkErr A _ rfl
  | some res =>
    step eval_optCase_some A
    try dsimp only
    cases res with
    | Error =>
      step eval_resCase_err A
      simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
      erw [A.emptyLocals_const, ← A.enc_ResError]; exact pair_ret_cast_raw A (some .Error) _
    | TimeOut =>
      step eval_resCase_to A
      simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
      erw [A.emptyLocals_const, ← A.enc_ResTimeOut]; exact pair_ret_cast_raw A (some .TimeOut) _
    | Break =>
      step eval_resCase_brk A; exact eval_mkErr A _ rfl
    | Continue =>
      step eval_resCase_cnt A; exact eval_mkErr A _ rfl
    | Exception ev evVal =>
      step eval_resCase_exc A
      simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
      erw [← A.enc_ResException, A.emptyLocals_const]; exact pair_ret_cast_raw A (some (.Exception ev evVal)) _
    | FinalFFI ev =>
      apply eval_resCase_ffi0_cast A; intro fev hfev
      simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
      erw [← hfev, A.emptyLocals_const]; exact pair_ret_cast_raw A (some (.FinalFFI ev)) _
    | Return rv =>
      step eval_resCase_ret A
      try dsimp only
      step_by eval_cond_false A with
        (rw [denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.shapeOf_const]; intro h'; exact hne rv rfl ((A.shapeEq_iff _ _).mp h'))
      exact eval_mkErr A _ rfl

private theorem derive_eq_ExtCall {M : Model} (hStd : StdBase M) (A : PanSemArticleModel M)
    (h19 : Holds M clause19_ExtCall.tm)
    (fn : Name) (p1 l1 p2 l2 : Pan.Exp) (s : PanState) :
    A.rep.holEvaluate (A.rep.pair (A.rep.encProg (.ExtCall fn p1 l1 p2 l2)) (A.rep.encState s)) =
      match Pan.eval s p1 >>= Pan.asWord, Pan.eval s l1 >>= Pan.asWord,
        Pan.eval s p2 >>= Pan.asWord, Pan.eval s l2 >>= Pan.asWord with
      | some cp, some cl, some ap, some al =>
          match readBytes s.memaddrs s.memory s.be cp cl.toNat,
            readBytes s.memaddrs s.memory s.be ap al.toNat with
          | some conf, some bs =>
              let o := deterministicOracle s.ffi fn conf bs
              A.rep.pair A.rep.noneV (A.rep.holWithMemory
                (A.rep.holWriteBytes (A.rep.encWord ap) (A.rep.encByteList o.bytes) (A.rep.encState s))
                (A.rep.holWithFfi (A.rep.encFfi (o.counter, s.io_events ++ [o.event])) (A.rep.encState s)))
          | _, _ => A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState s)
      | _, _, _, _ => A.rep.pair (A.rep.someV (A.rep.encResult .Error)) (A.rep.encState s) := by
  have d := holds_fa6 hStd h19
    (cast (by erw [A.hTyState]) (A.rep.encState s))
    (cast (by erw [A.hTyExp]) (A.rep.encExp p2))
    (cast (by erw [A.hTyExp]) (A.rep.encExp p1))
    (cast (by erw [A.hTyExp]) (A.rep.encExp l2))
    (cast (by erw [A.hTyExp]) (A.rep.encExp l1))
    (cast (by erw [A.hTyName]) (A.rep.encName fn))
  rw [holEval_cast_eq A (.ExtCall fn p1 l1 p2 l2) s (A.enc_ExtCall _ _ _ _ _) d]
  try dsimp only
  rw [eval_pairCase_mkPair A]
  cases hp1 : Pan.eval s p1 with
  | none =>
    simp only [bind, Option.bind]
    step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hp1]; exact opt_val_none A)
    exact eval_mkErr A _ rfl
  | some vp1 =>
    step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hp1]; exact opt_val_some A _)
    cases vp1 with
    | Struct vs =>
      simp only [bind, Option.bind, Pan.asWord]
      step eval_vCase_struct A; exact eval_mkErr A _ rfl
    | Val wlp1 =>
      step eval_vCase_val A
      step eval_pairCase A
      cases wlp1 with
      | Word cp =>
        cases hl1 : Pan.eval s l1 with
        | none =>
          simp only [bind, Option.bind, Pan.asWord]
          step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hl1]; exact opt_val_none A)
          exact eval_mkErr A _ rfl
        | some vl1 =>
          step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hl1]; exact opt_val_some A _)
          cases vl1 with
          | Struct vs =>
            simp only [bind, Option.bind, Pan.asWord]
            step eval_vCase_struct A; exact eval_mkErr A _ rfl
          | Val wll1 =>
            step eval_vCase_val A
            step eval_pairCase A
            cases wll1 with
            | Word cl =>
              cases hp2 : Pan.eval s p2 with
              | none =>
                simp only [bind, Option.bind, Pan.asWord]
                step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hp2]; exact opt_val_none A)
                exact eval_mkErr A _ rfl
              | some vp2 =>
                step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hp2]; exact opt_val_some A _)
                cases vp2 with
                | Struct vs =>
                  simp only [bind, Option.bind, Pan.asWord]
                  step eval_vCase_struct A; exact eval_mkErr A _ rfl
                | Val wlp2 =>
                  step eval_vCase_val A
                  cases wlp2 with
                  | Word ap =>
                    cases hl2 : Pan.eval s l2 with
                    | none =>
                      simp only [bind, Option.bind, Pan.asWord]
                      step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hl2]; exact opt_val_none A)
                      exact eval_mkErr A _ rfl
                    | some vl2 =>
                      step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, hl2]; exact opt_val_some A _)
                      cases vl2 with
                      | Struct vs =>
                        simp only [bind, Option.bind, Pan.asWord]
                        step eval_vCase_struct A; exact eval_mkErr A _ rfl
                      | Val wll2 =>
                        step eval_vCase_val A
                        cases wll2 with
                        | Word al =>
                          simp only [bind, Option.bind, Pan.asWord]
                          step eval_wlCase_word A
                          step eval_wlCase_word A
                          step eval_wlCase_word A
                          step eval_wlCase_word A
                          try dsimp only
                          rw [eval_pairCase_mkPair A]
                          cases hr1 : readBytes s.memaddrs s.memory s.be cp cl.toNat with
                          | none =>
                            step_by eval_optCase_none A with
                              (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.readBytes_const, A.rep.readBytes_ok, hr1]; exact opt_bytes_none A)
                            exact eval_mkErr A _ rfl
                          | some conf =>
                            step_by eval_optCase_some A with
                              (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.readBytes_const, A.rep.readBytes_ok, hr1]; exact opt_bytes_some A conf)
                            cases hr2 : readBytes s.memaddrs s.memory s.be ap al.toNat with
                            | none =>
                              step_by eval_optCase_none A with
                                (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.readBytes_const, A.rep.readBytes_ok, hr2]; exact opt_bytes_none A)
                              exact eval_mkErr A _ rfl
                            | some bs =>
                              step_by eval_optCase_some A with
                                (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.readBytes_const, A.rep.readBytes_ok, hr2]; exact opt_bytes_some A bs)
                              try dsimp only
                              step_by eval_ffiResCase_ret A with
                                (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.callFfi_const, A.rep.deterministicFfi_ok])
                              try dsimp only
                              step_by eval_let A with
                                (simp only [tAp, tCn, tBv, denote, envGet, envWith]; exact A.writeBytes_const ap _ s)
                              simp only [mkPair, mkNoneR, mkWithMemory, mkWithFfi, mkK, tAp, tCn, tBv, denote, envGet, envWith]
                              erw [A.withFfi_const]
                              rw [cast_cast, cast_eq, A.rep.withFfi_ok]
                              erw [A.withMemory_const]
                              rw [cast_cast, cast_eq, ← A.rep.withFfi_ok]
                              exact pair_ret_cast_raw A none _

/-- **Main Semantic Derivation (`panEvaluateEquations_of_article_export`)**:
From a verified `panSem.ot.art.xz` export `[139]` passing `checkPanSemEvaluateExact th = true`
and holding in a `StdBase M` model `M` (`Holds M (forgetAll th.concl)` + `AndStdTy`), derives
ALL 27 fields of `PanEvaluateEquations M A.rep` with ZERO assumptions on `HOL4.panSem.evaluate`! -/
theorem panEvaluateEquations_of_article_export {M : Model} (hStd : StdBase M)
    (A : PanSemArticleModel M) {th : Thm}
    (hchk : checkPanSemEvaluateExact th = true)
    (hand : AndStdTy (forgetAll th.concl))
    (hConcl : Holds M (forgetAll th.concl)) :
    PanEvaluateEquations M A.rep := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    exact_clauses_hold hStd hchk hand hConcl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    derive_eq_Store hStd A h3, derive_eq_Store32 hStd A h4, derive_eq_StoreByte hStd A h5,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    derive_eq_Call_step hStd A h17,
    ?_, ?_,
    derive_eq_DecCall_step_ret hStd A h18, derive_eq_DecCall_step_other hStd A h18,
    derive_eq_ExtCall hStd A h19⟩
  · -- eq_Skip
    intro s
    rw [holEval_cast_eq A .Skip s A.enc_Skip (holds_fa1 hStd h0 _)]
    exact pair_ret_cast A none s
  · -- eq_Annot
    intro cat txt s
    rw [holEval_cast_eq A (.Annot cat txt) s (A.enc_Annot _ _) (holds_fa3 hStd h16 _ _ _)]
    exact pair_ret_cast A none s
  · -- eq_Break
    intro s
    rw [holEval_cast_eq A .Break s A.enc_Break (holds_fa1 hStd h10 _)]
    simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
    erw [← A.enc_ResBreak]; exact pair_ret_cast A (some .Break) s
  · -- eq_Continue
    intro s
    rw [holEval_cast_eq A .Continue s A.enc_Continue (holds_fa1 hStd h11 _)]
    simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
    erw [← A.enc_ResContinue]; exact pair_ret_cast A (some .Continue) s
  · -- eq_Tick
    intro s
    rw [holEval_cast_eq A .Tick s A.enc_Tick (holds_fa1 hStd h15 _)]
    by_cases hcz : s.clock = 0
    · rw [ite_eq_left hcz]
      step_by eval_cond_true A with (rw [denote_tEq]; exact (A.clockZero_iff s).mpr hcz)
      exact eval_mkTimeout A _ rfl
    · rw [ite_eq_right hcz]
      step_by eval_cond_false A with (rw [denote_tEq]; intro h'; exact hcz ((A.clockZero_iff s).mp h'))
      simp only [mkPair, mkNoneR, tAp, tCn, tBv, denote, envGet, envWith]
      erw [A.decClock_const]; exact pair_ret_cast_raw A none _
  · -- eq_Dec_err
    intro v sh e body s he
    rw [holEval_cast_eq A (.Dec v sh e body) s (A.enc_Dec _ _ _ _) (holds_fa5 hStd h1 _ _ _ _ _)]
    try dsimp only
    step_by eval_optCase_none A with (rw [eval_panEval A _ rfl rfl, he])
    exact eval_mkErr A _ rfl
  · -- eq_Dec_step
    intro v sh e body s val r st he hrec
    rw [holEval_cast_eq A (.Dec v sh e body) s (A.enc_Dec _ _ _ _) (holds_fa5 hStd h1 _ _ _ _ _)]
    try dsimp only
    step_by eval_optCase_some A with (rw [eval_panEval A _ rfl rfl, he])
    try dsimp only
    step_by eval_let_uncurry A with (
      simp only [mkEv, mkPair, mkWithLocals, mkK, tAp, tCn, tBv, denote, envGet, envWith]
      erw [A.fupdate_locals_const, A.withLocals_const]
      erw [holEval_rec_eq A body _ r st hrec])
    try dsimp only
    simp only [mkPair, mkWithLocals, mkK, tAp, tCn, tBv, denote, envGet, envWith]
    erw [A.restoreLocal_const]; exact pair_ret_cast_raw A r _
  · -- eq_Assign
    intro kind v src s
    rw [holEval_cast_eq A (.Assign kind v src) s (A.enc_Assign _ _ _) (holds_fa4 hStd h2 _ _ _ _)]
    try dsimp only
    cases hpe : Pan.eval s src with
    | none =>
      step_by eval_optCase_none A with (rw [eval_panEval A _ rfl rfl, hpe])
      exact eval_mkErr A _ rfl
    | some val =>
      step_by eval_optCase_some A with (rw [eval_panEval A _ rfl rfl, hpe])
      try dsimp only
      by_cases hv : Pan.isValidValue s kind v val = true
      · rw [ite_eq_left hv]
        step_by eval_cond_true A with
          (simp only [tAp, tCn, tBv, denote, envGet, envWith]; exact (A.isValid_const s kind v val).mpr ((A.rep.isValid_ok s kind v val).mpr hv))
        simp only [mkPair, mkNoneR, tAp, tCn, tBv, denote, envGet, envWith]
        erw [A.setKVar_const]; exact pair_ret_cast_raw A none _
      · rw [ite_eq_right hv]
        step_by eval_cond_false A with
          (simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro h'; exact hv ((A.rep.isValid_ok s kind v val).mp ((A.isValid_const s kind v val).mp h')))
        exact eval_mkErr A _ rfl
  · -- eq_Seq
    intro p1 p2 s r1 st1 hrec
    rw [holEval_cast_eq A (.Seq p1 p2) s (A.enc_Seq _ _) (holds_fa3 hStd h8 _ _ _)]
    step_by eval_let_uncurry A with (exact holEval_rec_eq A p1 (A.rep.encState s) r1 st1 hrec)
    cases r1 with
    | none =>
      step_by eval_cond_true A with (rw [denote_tEq]; rfl)
      simp only [tBv, envWith]
      erw [holEval_cast_symm A p2 (A.rep.encState st1)]
    | some res =>
      step_by eval_cond_false A with (rw [denote_tEq]; intro he; exact A.none_ne_some res he.symm)
      exact pair_ret_cast A (some res) st1
  · -- eq_If
    intro cond t e s
    rw [holEval_cast_eq A (.If cond t e) s (A.enc_If _ _ _) (holds_fa4 hStd h9 _ _ _ _)]
    try dsimp only
    cases hc : Pan.eval s cond with
    | none =>
      step_by eval_optCase_none A with (rw [eval_panEval A _ rfl rfl, hc])
      exact eval_mkErr A _ rfl
    | some v =>
      step_by eval_optCase_some A with (rw [eval_panEval A _ rfl rfl, hc])
      cases v with
      | Struct vs =>
        step eval_vCase_struct A; exact eval_mkErr A _ rfl
      | Val wl =>
        step eval_vCase_val A
        cases wl with
        | Word w =>
          step eval_wlCase_word A
          try dsimp only
          have hEvStep : ∀ {Γ} (pT : TTerm Γ tProg) (sT : TTerm Γ tState) (ρ : Env M.var M.op Γ),
              denote M ρ (mkEv pT sT).wt =
                M.const nEvaluate .undef (ar (tPair tProg tState) tRet)
                  (M.const nPair .undef (ar tProg (ar tState (tPair tProg tState)))
                    (denote M ρ pT.wt) (denote M ρ sT.wt)) := by
            intro _ _ _ _; simp only [mkEv, mkPair, tAp, tCn, denote]; rfl
          rw [hEvStep]
          by_cases hw : (w != 0) = true
          · have hne : w ≠ 0 := by simpa [bne_iff_ne] using hw
            rw [ite_eq_left hw]
            step_by eval_cond_true A with
              (rw [denote_tNot hStd, denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro hz; exact hne ((A.wordZero_iff w).mp hz))
            exact holEval_cast_symm A t (A.rep.encState s)
          · have hz : w = 0 := by simpa [bne_iff_ne] using hw
            rw [ite_eq_right hw]
            step_by eval_cond_false A with
              (rw [denote_tNot hStd, denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro hne; exact hne ((A.wordZero_iff w).mpr hz))
            exact holEval_cast_symm A e (A.rep.encState s)
  · -- eq_While_err
    intro cond body s hne
    rw [holEval_cast_eq A (.While cond body) s (A.enc_While _ _) (holds_fa3 hStd h12 _ _ _)]
    try dsimp only
    cases hc : Pan.eval s cond with
    | none =>
      step_by eval_optCase_none A with (rw [eval_panEval A _ rfl rfl, hc])
      exact eval_mkErr A _ rfl
    | some v =>
      step_by eval_optCase_some A with (rw [eval_panEval A _ rfl rfl, hc])
      cases v with
      | Struct vs =>
        step eval_vCase_struct A; exact eval_mkErr A _ rfl
      | Val wl => cases wl with | Word w => exact absurd hc (hne w)
  · -- eq_While_stop
    intro cond body s hz
    rw [holEval_cast_eq A (.While cond body) s (A.enc_While _ _) (holds_fa3 hStd h12 _ _ _)]
    try dsimp only
    step_by eval_optCase_some A with (rw [eval_panEval A _ rfl rfl, hz])
    step eval_vCase_val A
    step eval_wlCase_word A
    try dsimp only
    step_by eval_cond_false A with
      (rw [denote_tNot hStd, denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro hne; exact hne ((A.wordZero_iff 0).mpr rfl))
    exact pair_ret_cast A none s
  · -- eq_While_timeout
    intro cond body s w hw hne hcz
    rw [holEval_cast_eq A (.While cond body) s (A.enc_While _ _) (holds_fa3 hStd h12 _ _ _)]
    try dsimp only
    step_by eval_optCase_some A with (rw [eval_panEval A _ rfl rfl, hw])
    step eval_vCase_val A
    step eval_wlCase_word A
    try dsimp only
    step_by eval_cond_true A with
      (rw [denote_tNot hStd, denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro h0; exact hne ((A.wordZero_iff w).mp h0))
    step_by eval_cond_true A with
      (rw [denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; exact (A.clockZero_iff s).mpr hcz)
    exact eval_mkTimeout A _ rfl
  · -- eq_While_step
    intro cond body s w r1 st1 hw hne hcz hrec
    rw [holEval_cast_eq A (.While cond body) s (A.enc_While _ _) (holds_fa3 hStd h12 _ _ _)]
    try dsimp only
    step_by eval_optCase_some A with (rw [eval_panEval A _ rfl rfl, hw])
    step eval_vCase_val A
    step eval_wlCase_word A
    try dsimp only
    step_by eval_cond_true A with
      (rw [denote_tNot hStd, denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro h0; exact hne ((A.wordZero_iff w).mp h0))
    step_by eval_cond_false A with
      (rw [denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; intro h0; exact hcz ((A.clockZero_iff s).mp h0))
    step_by eval_let_uncurry A with (
      simp only [mkEv, mkPair, tAp, tCn, tBv, denote, envGet, envWith]
      erw [A.decClock_const]
      erw [holEval_rec_eq A body (A.rep.holDecClock (A.rep.encState s)) r1 st1 hrec])
    try dsimp only
    cases r1 with
    | none =>
      step eval_optCase_none A
      simp only [mkEv, mkPair, tAp, tCn, tBv, denote, envGet, envWith]
      erw [← A.enc_While]; erw [holEval_cast_symm A (.While cond body) (A.rep.encState st1)]
    | some res =>
      step eval_optCase_some A
      try dsimp only
      cases res with
      | FinalFFI ev =>
        apply eval_resCase_ffi0_cast A; intro _ _
        simp only [mkPair, tAp, tCn, tBv, denote, envGet, envWith]
        exact pair_ret_cast A (some (.FinalFFI ev)) st1
      | Error => step eval_resCase_err A; exact pair_ret_cast A (some .Error) st1
      | TimeOut => step eval_resCase_to A; exact pair_ret_cast A (some .TimeOut) st1
      | Break => step eval_resCase_brk A; exact pair_ret_cast A none st1
      | Continue =>
        step eval_resCase_cnt A
        simp only [mkEv, mkPair, tAp, tCn, tBv, denote, envGet, envWith]
        erw [← A.enc_While]; erw [holEval_cast_symm A (.While cond body) (A.rep.encState st1)]
      | Return rv => step eval_resCase_ret A; exact pair_ret_cast A (some (.Return rv)) st1
      | Exception ev v => step eval_resCase_exc A; exact pair_ret_cast A (some (.Exception ev v)) st1
  · -- eq_Return
    intro e s
    rw [holEval_cast_eq A (.Return e) s (A.enc_Return _) (holds_fa2 hStd h13 _ _)]
    try dsimp only
    cases he : Pan.eval s e with
    | none =>
      step_by eval_optCase_none A with (rw [eval_panEval A _ rfl rfl, he])
      exact eval_mkErr A _ rfl
    | some val =>
      step_by eval_optCase_some A with (rw [eval_panEval A _ rfl rfl, he])
      try dsimp only
      by_cases hsz : Pan.sizeOfShape (Pan.shapeOf val) ≤ 32
      · rw [ite_eq_left hsz]
        step_by eval_cond_true A with
          (simp only [mk32, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.shapeOf_const]; exact (A.sizeLe32_iff _).mpr hsz)
        simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
        erw [← A.enc_ResReturn, A.emptyLocals_const]; exact pair_ret_cast_raw A (some (.Return val)) _
      · rw [ite_eq_right hsz]
        step_by eval_cond_false A with
          (simp only [mk32, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.shapeOf_const]; intro h'; exact hsz ((A.sizeLe32_iff _).mp h'))
        exact eval_mkErr A _ rfl
  · -- eq_Raise
    intro ev e s
    rw [holEval_cast_eq A (.Raise ev e) s (A.enc_Raise _ _) (holds_fa3 hStd h14 _ _ _)]
    try dsimp only
    rw [eval_pairCase_mkPair A]
    cases hl : lookup ev s.eshapes with
    | none =>
      step_by eval_optCase_none A with
        (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.flookup_eshapes_const, hl])
      exact eval_mkErr A _ rfl
    | some sh =>
      step_by eval_optCase_some A with
        (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.flookup_eshapes_const, hl])
      cases he : Pan.eval s e with
      | none =>
        step_by eval_optCase_none A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, he]; exact opt_val_none A)
        exact eval_mkErr A _ rfl
      | some val =>
        step_by eval_optCase_some A with (simp only [mkEval, tAp, tCn, tBv, denote, envGet, envWith]; erw [A.eval_const, A.rep.eval_ok, he]; exact opt_val_some A _)
        try dsimp only
        by_cases hok : Pan.shapeOf val = sh ∧ Pan.sizeOfShape (Pan.shapeOf val) ≤ 32
        · rw [ite_eq_left hok]
          step_by eval_cond_true A with (
            rw [denote_tAnd hStd, denote_tEq]
            simp only [mk32, tAp, tCn, tBv, denote, envGet, envWith]
            erw [A.shapeOf_const]
            exact ⟨(A.shapeEq_iff _ _).mpr hok.1, (A.sizeLe32_iff _).mpr hok.2⟩)
          simp only [mkPair, mkSomeR, tAp, tCn, tBv, denote, envGet, envWith]
          erw [← A.enc_ResException, A.emptyLocals_const]; exact pair_ret_cast_raw A (some (.Exception ev val)) _
        · rw [ite_eq_right hok]
          step_by eval_cond_false A with (
            rw [denote_tAnd hStd, denote_tEq]
            simp only [mk32, tAp, tCn, tBv, denote, envGet, envWith]
            erw [A.shapeOf_const]
            rintro ⟨h1', h2'⟩; exact hok ⟨(A.shapeEq_iff _ _).mp h1', (A.sizeLe32_iff _).mp h2'⟩)
          exact eval_mkErr A _ rfl
  · -- eq_Call_err
    intro ret fn args s herr
    rw [holEval_cast_eq A (.Call ret fn args) s (A.enc_Call _ _ _) (holds_fa4 hStd h17 _ _ _ _)]
    try dsimp only
    rcases herr with h1' | ⟨vals, h1', h2'⟩
    · step_by eval_optCase_none A with
        (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.optMmap_eval_const, A.rep.evalList_ok, h1']; exact opt_vals_none A)
      exact eval_mkErr A _ rfl
    · step_by eval_optCase_some A with
        (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.optMmap_eval_const, A.rep.evalList_ok, h1']; exact opt_vals_some A vals)
      try dsimp only
      step_by eval_optCase_none A with
        (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.lookupCode_const, A.rep.lookupCode_ok, h2']; exact opt_code_none A)
      exact eval_mkErr A _ rfl
  · -- eq_Call_timeout
    intro ret fn args s vals body newLocals h1' h2' hcz
    rw [holEval_cast_eq A (.Call ret fn args) s (A.enc_Call _ _ _) (holds_fa4 hStd h17 _ _ _ _)]
    try dsimp only
    step_by eval_optCase_some A with
      (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.optMmap_eval_const, A.rep.evalList_ok, h1']; exact opt_vals_some A vals)
    try dsimp only
    step_by eval_optCase_some A with
      (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.lookupCode_const, A.rep.lookupCode_ok, h2']; exact opt_code_some A body newLocals)
    step eval_pairCase A
    try dsimp only
    step_by eval_cond_true A with
      (rw [denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; exact (A.clockZero_iff s).mpr hcz)
    exact eval_mkTimeout A _ rfl
  · -- eq_DecCall_err
    intro retVar sh fn args cont s herr
    rw [holEval_cast_eq A (.DecCall retVar sh fn args cont) s (A.enc_DecCall _ _ _ _ _) (holds_fa6 hStd h18 _ _ _ _ _ _)]
    try dsimp only
    rcases herr with h1' | ⟨vals, h1', h2'⟩
    · step_by eval_optCase_none A with
        (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.optMmap_eval_const, A.rep.evalList_ok, h1']; exact opt_vals_none A)
      exact eval_mkErr A _ rfl
    · step_by eval_optCase_some A with
        (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.optMmap_eval_const, A.rep.evalList_ok, h1']; exact opt_vals_some A vals)
      try dsimp only
      step_by eval_optCase_none A with
        (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.lookupCode_const, A.rep.lookupCode_ok, h2']; exact opt_code_none A)
      exact eval_mkErr A _ rfl
  · -- eq_DecCall_timeout
    intro retVar sh fn args cont s vals body newLocals h1' h2' hcz
    rw [holEval_cast_eq A (.DecCall retVar sh fn args cont) s (A.enc_DecCall _ _ _ _ _) (holds_fa6 hStd h18 _ _ _ _ _ _)]
    try dsimp only
    step_by eval_optCase_some A with
      (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.optMmap_eval_const, A.rep.evalList_ok, h1']; exact opt_vals_some A vals)
    try dsimp only
    step_by eval_optCase_some A with
      (simp only [tAp, tCn, tBv, denote, envGet, envWith]; erw [A.lookupCode_const, A.rep.lookupCode_ok, h2']; exact opt_code_some A body newLocals)
    step eval_pairCase A
    try dsimp only
    step_by eval_cond_true A with
      (rw [denote_tEq]; simp only [tAp, tCn, tBv, denote, envGet, envWith]; exact (A.clockZero_iff s).mpr hcz)
    exact eval_mkTimeout A _ rfl

/-! ## 6. End-to-End Linked-Article Port Theorem (`linked_article_pan_evaluate_port`) -/

/-- **End-to-end concrete linked-article port theorem**:
Given any OpenTheory article closure `arts` (such as `articles/pancake/ORDER`, all 101 articles)
verified by `checkText` and linked by `linkFastSem` with `noBaseRedefB Dx = true`, assuming ONLY
`Sat` of `residualOpenF Dx u` in `M := linkModel (eLD Dx) V`, whenever `panSem.ot.art` exports a
theorem `th` passing `checkPanSemEvaluateExact th = true` (checked live by `panzk-art --check-port`
on export `[139]`), EVERY `noShMem` Pancake execution agrees bi-directionally with
`HOL4.panSem.evaluate` in `linkModel (eLD Dx) V` — with **ZERO** abstract `PanEvaluateEquations`
assumption! -/
theorem linked_article_pan_evaluate_port
    {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (hlink : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hnb : noBaseRedefB Dx = true) (V : NeVar)
    (hRes : Sat ((residualOpenF Dx u).map fun a => forgetAx a.ax) (linkModel (eLD Dx) V))
    {panArt : String × Report} (hpanMem : panArt ∈ arts)
    {th : Thm} (hth : th ∈ panArt.2.exports)
    (hExact : checkPanSemEvaluateExact th = true)
    (A : PanSemArticleModel (linkModel (eLD Dx) V))
    (hInj : ∀ r1 s1 r2 s2,
      A.rep.pair (A.rep.encOptRes r1) (A.rep.encState s1) =
      A.rep.pair (A.rep.encOptRes r2) (A.rep.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (p : Pan.Prog) (s : PanState) (hNoSh : noShMem p) (hCode : noShMemCode s.code) (hWF : StateWF s)
    (r : Option PanResult) (s1 : PanState) :
    Pan.evaluate p s = .ok (r, s1) ↔
      A.rep.holEvaluate (A.rep.pair (A.rep.encProg p) (A.rep.encState s)) =
        A.rep.pair (A.rep.encOptRes r) (A.rep.encState s1) := by
  obtain ⟨hwf, hSat, hInst⟩ := linkFastSem_residual_sound hchk hlink V hRes
  have hNoBase : NoBaseRedef (eLD Dx) := noBaseRedefB_sound Dx hnb
  have hStd : StdBase (linkModel (eLD Dx) V) := stdBase_linkModel hwf hNoBase V
  have hNil : th.hyps = [] := by
    unfold checkPanSemEvaluateExact at hExact
    cases hEmpty : th.hyps.isEmpty
    · simp [hEmpty] at hExact
    · exact List.isEmpty_iff.mp hEmpty
  have hConcl : Holds (linkModel (eLD Dx) V) (forgetAll th.concl) := by
    have hseq := (hSat panArt hpanMem th hth).2.1.1 (linkModel (eLD Dx) V).fvar _ List.mem_cons_self
    simp only [forgetThm, hNil, List.map_nil] at hseq
    have hset : (linkModel (eLD Dx) V).setFvar (linkModel (eLD Dx) V).fvar = linkModel (eLD Dx) V := by
      cases linkModel (eLD Dx) V; rfl
    rw [hset] at hseq
    exact hseq fun _ hm => absurd hm List.not_mem_nil
  have hAnd : AndStdTy (forgetAll th.concl) :=
    andStdTy_of_instSigTm hNoBase _ (forgetAll_idem _) (hInst panArt hpanMem th hth).1
  have hEqs : PanEvaluateEquations (linkModel (eLD Dx) V) A.rep :=
    panEvaluateEquations_of_article_export hStd A hExact hAnd hConcl
  exact pan_evaluate_port (linkModel (eLD Dx) V) A.rep hEqs hInj p s hNoSh hCode hWF r s1

end PanZk.HolMeta.PanSemArticleBridge

/--
info: 'PanZk.HolMeta.PanSemArticleBridge.panEvaluateEquations_of_article_export' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.PanSemArticleBridge.panEvaluateEquations_of_article_export

/--
info: 'PanZk.HolMeta.PanSemArticleBridge.linked_article_pan_evaluate_port' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.PanSemArticleBridge.linked_article_pan_evaluate_port
