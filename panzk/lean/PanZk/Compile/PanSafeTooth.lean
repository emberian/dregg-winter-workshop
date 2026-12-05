import PanZk.Compile.Artifact
import PanZk.Compile.PanTooth
import Dsig.Tooth

/-! # Teeth of the static check

On `f() { z = 1; return 7; }`, where `z` is never declared: panLang fails at the assignment, and
the translation drops it (`compile` turns an assignment to an unmapped variable into `Skip`), so
the descriptor of the translated body says the call returns `7`.

* `tooth_pan_safe_scope`: `safeProgNoScope`, the check without the clause that an assigned
  variable is in scope at the shape of the value, accepts the program; `PanSafe` rejects it; and
  every hypothesis of `pan_sound_strong` but `PanSafe` holds (the entry body, the honest witness
  for a statement with `ok` set, a ready state holding the input) while the panLang call fails.
  So `pan_sound_strong` is false with the weakened check.
* `tooth_pan_front_unchecked`: `panFrontUnchecked`, the front end before the check was added,
  accepts a vector for `f() { if (load 0) { z = 1; } return 7; }` whose run from memory `[0]`
  returns `7`, while `panFront` rejects it. From memory `[1]` every hypothesis of
  `pan_sound_strong` but `PanSafe` holds for the accepted body (a satisfied statement with `ok`
  set, a ready state holding that memory), while the panLang call fails: the old front end
  passed a body for which the conclusion that `emitted_pan_sound_decode_strong` draws from
  `pan_sound_strong` is false.
* `tooth_pan_safe_shape` and `tooth_pan_safe_field`: an assignment that changes a variable's
  shape but not its size, and a field of a loaded structure whose other field lies outside memory, each fail in
  panLang while the translated call returns; each is rejected by one clause of the check (the
  shape test of an assignment, `memFree` under a field), with every other condition met. They
  show the failure the translation hides; they do not build a descriptor. -/

namespace PanZk.Compile.Proc.SafeTooth

open PanZk.Pancake
open PanZk.Pancake.Compile
open PanZk.Compile.Proc.Tooth
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-- `safeProg` without the clause that an assigned variable is in scope at the shape of the
value. -/
def safeProgNoScope (Γ : ShapeEnv) : Pan.Prog → Bool
  | .Skip | .Annot _ _ | .Break | .Continue | .Tick => true
  | .Dec v _ e body =>
      match typeExp Γ e with
      | some sh => safeProgNoScope (insert v sh Γ) body
      | none => false
  | .Assign .Local _ e => (typeExp Γ e).isSome
  | .Store d e => isOne (typeExp Γ d) && (typeExp Γ e).isSome
  | .Seq a b => safeProgNoScope Γ a && safeProgNoScope Γ b
  | .If c a b => isOne (typeExp Γ c) && safeProgNoScope Γ a && safeProgNoScope Γ b
  | .While c b => isOne (typeExp Γ c) && safeProgNoScope Γ b
  | .Return e =>
      match typeExp Γ e with
      | some sh => decide (Pan.sizeOfShape sh ≤ 32)
      | none => false
  | _ => false

/-- `PanSafe` with the weakened check. -/
def PanSafeNoScope (code : List (Name × Pan.Function)) (start : Name) : Prop :=
  ∃ fn, lookup start code = some fn ∧ fn.params = [] ∧ safeProgNoScope [] fn.body = true

def progZ : Pan.Prog := .Seq (.Assign .Local "z" (.Const 1#64)) (.Return (.Const 7#64))

def codeZ : List (Name × Pan.Function) := [("f", ⟨[], progZ⟩)]

def bodyZ : Stmt := .seq .skip (.ret (.const 7#64))

theorem panEntry_codeZ : panEntry codeZ "f" 1 = some bodyZ := by
  simp [panEntry, panEntryProg, compileToCrep, compileFunction, codeZ, progZ, lookup, genList,
    Pan.sizeOfShape]
  rw [compile, compile, compile]
  simp [compileExp, Pan.sizeOfShape_one]
  rfl

theorem bodyZ_wf : bodyZ.WF L0 [] := ⟨trivial, trivial⟩

theorem bodyZ_boundsWord : bodyZ.BoundsWord := ⟨trivial, trivial⟩

theorem bodyZ_cost : regionCost (entryRegion L0 bodyZ) ≤ 2 ^ 24 := by
  decide +kernel

theorem execEntry_bodyZ : execEntry L0 bodyZ (stAt 1 true false 0) = stAt 0 true true 7 := by
  rfl

/-- A ready state with clock `1` and no memory. -/
def stateZ : PanState :=
  { locals := [], globals := [], eshapes := [], memaddrs := [], memory := [], sh_memaddrs := [],
    clock := 1, be := false, base_addr := 0, top_addr := 0, code := codeZ, ffi := 0,
    io_events := [] }

theorem ready_stateZ : PanReady codeZ stateZ := by
  refine ⟨rfl, rfl, ?_, by decide, ?_⟩
  · intro item hitem
    simp only [codeZ, List.mem_singleton] at hitem
    subst hitem
    rfl
  · intro e
    simp [stateZ, lookup, progEids, progEvents, codeZ, progZ, expIds, nub]

theorem holds_stateZ : Holds L0 (stAt 1 true false 0) stateZ := ⟨rfl, rfl, rfl⟩

theorem pan_stateZ_error :
    Pan.evaluate (.Call none "f" []) stateZ = .ok (some .Error, Pan.decClock stateZ) := by
  rw [pan_evaluate_call]
  simp only [Pan.evalList, Pan.lookupCode, stateZ, codeZ, lookup]
  simp [allDistinct, progZ, pan_evaluate_seq]
  rw [Pan.evaluate]
  simp [Pan.eval, Pan.isValidValue, Pan.lookupKVar, lookup, panCallRet, Pan.fixClock,
    Pan.decClock]
  rfl

#tooth tooth_pan_safe_scope :
    PanSafeNoScope codeZ "f" ∧ ¬ PanSafe codeZ "f" ∧
      panEntry codeZ "f" 1 = some bodyZ ∧ 1 < 2 ^ 64 ∧ bodyZ.WF L0 [] ∧
      regionCost (entryRegion L0 bodyZ) ≤ 2 ^ 24 ∧
      Sat (panDescriptor L0 bodyZ) (panStatement L0 bodyZ (stAt 1 true false 0) (stAt 0 true true 7))
        (regionWitness (entryRegion L0 bodyZ) (encodeP L0 (stAt 1 true false 0))) ∧
      (stAt 1 true false 0).m.Shaped L0 ∧ (stAt 1 true false 0).run = true ∧
      (stAt 0 true true 7).m.Shaped L0 ∧ (stAt 0 true true 7).m.ok = true ∧
      PanReady codeZ stateZ ∧ Holds L0 (stAt 1 true false 0) stateZ ∧
      Pan.evaluate (.Call none "f" []) stateZ = .ok (some .Error, Pan.decClock stateZ) ∧
      ¬ ∃ v s1, Pan.evaluate (.Call none "f" []) stateZ = .ok (some (.Return v), s1) := by
  refine ⟨⟨_, rfl, rfl, by simp [progZ, safeProgNoScope, typeExp, Pan.sizeOfShape_one]⟩, ?_,
    panEntry_codeZ, by decide, bodyZ_wf, bodyZ_cost, ?_, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ready_stateZ,
    holds_stateZ, pan_stateZ_error, ?_⟩
  · rw [← panSafeB_iff]
    simp [panSafeB, codeZ, progZ, lookup, safeProg, typeExp]
  · have hc := compileRegion_complete (entryRegion L0 bodyZ)
      (entryRegion_isWord L0 bodyZ bodyZ_wf bodyZ_boundsWord) bodyZ_cost
      (encodeP L0 (stAt 1 true false 0)) (encodeP_lt L0 _)
    rw [entryRegion_eval L0 bodyZ _ ⟨rfl, rfl⟩ bodyZ_wf bodyZ_boundsWord, execEntry_bodyZ] at hc
    exact hc
  · rintro ⟨v, s1, h⟩
    rw [pan_stateZ_error] at h
    simp at h

/-! ## The front end before the check -/

end PanZk.Compile.Proc.SafeTooth

namespace PanZk.Compile.SafeTooth

open PanZk.Pancake
open PanZk.Pancake.Compile
open PanZk.Compile.Proc
open PanZk.Compile.Proc.Tooth
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-- `panFront` without the `panSafeB` check, as it was before the check was added. -/
def panFrontUnchecked (prog : Pan.Prog) (initial : PanState) (expectedResult : Option PanResult)
    (expectedFinal : PanState) : Except String (Proc.Stmt × Word × MSt) := do
  let .Call none start [] := prog | throw "not a call of a parameterless entry function"
  unless initial.locals.isEmpty do throw "the entry call must start with no locals"
  unless initial.code.all (fun item => localisedProg item.2.body) do
    throw "a function body names a global variable"
  unless decide ((progEvents initial.code).length < 2 ^ 64) do
    throw "the program has 2^64 or more exception names"
  unless eshapesB initial.code initial do
    throw "the state's exception shapes do not name exactly the program's exceptions"
  let some body := Proc.panEntry initial.code start initial.clock
    | throw "entry function is not parameterless or is outside the compiled fragment"
  let some (base, m) := MSt.ofCrep (Proc.crepOf initial initial.code)
    | throw "memory is not word cells at consecutive word addresses, or the clock is not a word"
  let L := panLayout body base m
  unless body.wfB L [] do throw "body reads an undeclared slot or shifts by 64 or more"
  let (result, final) ← Pan.evaluate prog initial
  unless renderedPanResult result == renderedPanResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodePanState final) == Sexp.render (encodePanState expectedFinal) do
    throw "final state differs from the vector"
  let some (.Return v) := result
    | throw s!"panLang ends with {renderedPanResult result}: there is no statement to prove"
  let sOut := Proc.execEntry L body (panInput body m)
  unless decide ((Pan.flatten v).head? = some (.Word sOut.rv)) do
    throw "the entry function returns a value that is not a single word"
  return (body, base, m)

/-- `if (load 0) { z = 1; } return 7;`, where `z` is never declared. -/
def progI : Pan.Prog :=
  .Seq (.If (.Load .One (.Const 0#64)) (.Assign .Local "z" (.Const 1#64)) .Skip)
    (.Return (.Const 7#64))

def codeI : List (Name × Pan.Function) := [("f", ⟨[], progI⟩)]

def bodyI : Stmt := .seq (.ite (.load (.const 0#64)) .skip .skip) (.ret (.const 7#64))

/-- A ready state with clock `1` and the one memory cell `0` holding `c`. -/
def stateI (c : Word) : PanState :=
  { locals := [], globals := [], eshapes := [], memaddrs := [0#64], memory := [(0#64, .Word c)],
    sh_memaddrs := [], clock := 1, be := false, base_addr := 0, top_addr := 0, code := codeI,
    ffi := 0, io_events := [] }

def mI (c : Word) : MSt := ⟨[], [c], 1, true⟩

def LI : Layout := ⟨0, 1, 0⟩

theorem panEntry_codeI : panEntry codeI "f" 1 = some bodyI := by
  simp [panEntry, panEntryProg, compileToCrep, compileFunction, codeI, progI, lookup, genList,
    Pan.sizeOfShape]
  rw [compile, compile, compile, compile, compile]
  simp [compileExp, loadShape, Pan.sizeOfShape_one]
  rfl

theorem ofCrep_stateI (c : Word) :
    MSt.ofCrep (Proc.crepOf (stateI c) codeI) = some (0#64, mI c) := by
  simp [MSt.ofCrep, Proc.crepOf, stateI, mI, localsFrom, addrsFrom, memFrom, wordOf]

theorem layout_I (c : Word) : panLayout bodyI 0#64 (mI c) = LI := rfl

theorem pan_stateI (c : Word) :
    Pan.evaluate (.Call none "f" []) (stateI c) =
      if c != 0 then .ok (some .Error, Pan.decClock (stateI c))
      else .ok (some (.Return (.Val (.Word 7#64))), Pan.emptyLocals (Pan.decClock (stateI c))) := by
  rw [pan_evaluate_call]
  simp only [Pan.evalList, Pan.lookupCode, stateI, codeI, lookup]
  simp [allDistinct, progI, pan_evaluate_seq, pan_evaluate_if]
  simp [Pan.eval, Pan.memLoad, memLoadWord, lookup]
  by_cases hc : c = 0
  · subst hc
    simp [Pan.evaluate, Pan.eval, lookup, Pan.sizeOfShape_one, Pan.shapeOf_val, panCallRet, Pan.fixClock,
      Pan.decClock, Pan.emptyLocals, Pan.valWord]
  · simp [hc, lookup, Pan.valWord, Pan.decClock]
    have hc' : ¬ c = 0#64 := hc
    simp only [hc', ite_false]
    rw [Pan.evaluate]
    simp [Pan.eval, Pan.isValidValue, Pan.lookupKVar, lookup, panCallRet, Pan.fixClock,
      Pan.decClock]
    rfl

theorem front_facts :
    (stateI 0).locals.isEmpty = true ∧
      ((stateI 0).code.all fun item => localisedProg item.snd.body) = true ∧
      decide ((progEvents (stateI 0).code).length < 2 ^ 64) = true ∧
      eshapesB (stateI 0).code (stateI 0) = true ∧
      panEntry (stateI 0).code "f" (stateI 0).clock = some bodyI ∧
      MSt.ofCrep (crepOf (stateI 0) (stateI 0).code) = some (0#64, mI 0) ∧
      Proc.Stmt.wfB (panLayout bodyI 0#64 (mI 0)) [] bodyI = true :=
  ⟨rfl, by decide, by decide, by decide, panEntry_codeI, ofCrep_stateI 0, by decide⟩

theorem front_unchecked_accepts :
    panFrontUnchecked (.Call none "f" []) (stateI 0) (some (.Return (.Val (.Word 7#64))))
        (Pan.emptyLocals (Pan.decClock (stateI 0))) = .ok (bodyI, 0#64, mI 0) := by
  have hev := pan_stateI 0
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hev
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := front_facts
  simp only [panFrontUnchecked, h1, h2, h3, h4, h5, h6, h7, hev, ite_true, bind, Except.bind,
    beq_self_eq_true]
  have h8 : decide ((Pan.flatten (.Val (.Word 7#64))).head? =
      some (WordLab.Word (execEntry (panLayout bodyI 0#64 (mI 0)) bodyI
        (panInput bodyI (mI 0))).rv)) = true := by
    have hrv : (execEntry (panLayout bodyI 0#64 (mI 0)) bodyI (panInput bodyI (mI 0))).rv = 7#64 :=
      rfl
    simp only [Pan.flatten_val, List.head?_cons, Option.some.injEq, WordLab.Word.injEq,
      decide_eq_true_eq]
    exact hrv.symm
  simp only [h8, ite_true]
  rfl

theorem front_rejects :
    ∃ e, panFront (.Call none "f" []) (stateI 0) (some (.Return (.Val (.Word 7#64))))
        (Pan.emptyLocals (Pan.decClock (stateI 0))) = .error e := by
  have hs : Proc.panSafeB (stateI 0).code "f" = false := by
    simp [Proc.panSafeB, stateI, codeI, progI, lookup, safeProg, typeExp, isOne, memFree]
  obtain ⟨h1, h2, h3, h4, -⟩ := front_facts
  simp only [panFront, h1, h2, h3, h4, hs, ite_true, Bool.false_eq_true, ite_false]
  exact ⟨_, rfl⟩

theorem bodyI_wf : bodyI.WF LI [] := by
  simp [bodyI, Stmt.WF, expWF, LI]

theorem bodyI_boundsWord : bodyI.BoundsWord := ⟨⟨trivial, trivial⟩, trivial⟩

theorem bodyI_cost : regionCost (entryRegion LI bodyI) ≤ 2 ^ 24 := by
  decide +kernel

theorem execEntry_bodyI_one :
    execEntry LI bodyI (panInput bodyI (mI 1)) = ⟨⟨[], [1], 0, true⟩, true, 7, false, false⟩ := by
  rfl

/-- What the old front end accepted is unsound: it accepts a vector whose run from memory `[0]`
returns `7`; from memory `[1]` the descriptor of the accepted body is satisfied for a statement
with `ok` set, while the panLang call from a ready state holding that memory fails. `panFront`
rejects the vector. -/
#tooth tooth_pan_front_unchecked :
    panFrontUnchecked (.Call none "f" []) (stateI 0) (some (.Return (.Val (.Word 7#64))))
        (Pan.emptyLocals (Pan.decClock (stateI 0))) = .ok (bodyI, 0#64, mI 0) ∧
      (∃ e, panFront (.Call none "f" []) (stateI 0) (some (.Return (.Val (.Word 7#64))))
        (Pan.emptyLocals (Pan.decClock (stateI 0))) = .error e) ∧
      panLayout bodyI 0#64 (mI 0) = LI ∧
      Sat (panDescriptor LI bodyI)
        (panStatement LI bodyI (panInput bodyI (mI 1)) (execEntry LI bodyI (panInput bodyI (mI 1))))
        (regionWitness (entryRegion LI bodyI) (encodeP LI (panInput bodyI (mI 1)))) ∧
      (panInput bodyI (mI 1)).m.Shaped LI ∧ (panInput bodyI (mI 1)).run = true ∧
      (execEntry LI bodyI (panInput bodyI (mI 1))).m.Shaped LI ∧
      (execEntry LI bodyI (panInput bodyI (mI 1))).m.ok = true ∧
      PanReady codeI (stateI 1) ∧ Holds LI (panInput bodyI (mI 1)) (stateI 1) ∧
      ¬ ∃ v s1, Pan.evaluate (.Call none "f" []) (stateI 1) = .ok (some (.Return v), s1) := by
  refine ⟨front_unchecked_accepts, front_rejects, rfl, ?_, ⟨rfl, rfl⟩, rfl,
    by rw [execEntry_bodyI_one]; exact ⟨rfl, rfl⟩, by rw [execEntry_bodyI_one], ?_,
    ⟨rfl, rfl, rfl⟩, ?_⟩
  · have hc := compileRegion_complete (entryRegion LI bodyI)
      (entryRegion_isWord LI bodyI bodyI_wf bodyI_boundsWord) bodyI_cost
      (encodeP LI (panInput bodyI (mI 1))) (encodeP_lt LI _)
    rw [entryRegion_eval LI bodyI _ ⟨rfl, rfl⟩ bodyI_wf bodyI_boundsWord] at hc
    exact hc
  · refine ⟨rfl, rfl, ?_, by decide, ?_⟩
    · intro item hitem
      simp only [codeI, List.mem_singleton] at hitem
      subst hitem
      rfl
    · intro e
      simp [stateI, lookup, progEids, progEvents, codeI, progI, expIds, nub]
  · rintro ⟨v, s1, h⟩
    rw [pan_stateI] at h
    simp at h

/-! ## The shape clause and the field clause

Two more programs that fail in panLang while the translated program returns, each rejected by a
single clause of the check: every other condition of the clause holds. -/

/-- `var x = 0; x = {1}; return x;`: the assignment changes the shape of `x` but not its size,
so the translation's own length test does not catch it. -/
def progS : Pan.Prog :=
  .Dec "x" .One (.Const 0#64)
    (.Seq (.Assign .Local "x" (.Struct [.Const 1#64])) (.Return (.Var .Local "x")))

def codeS : List (Name × Pan.Function) := [("f", ⟨[], progS⟩)]

def stateS : PanState :=
  { locals := [], globals := [], eshapes := [], memaddrs := [], memory := [], sh_memaddrs := [],
    clock := 1, be := false, base_addr := 0, top_addr := 0, code := codeS, ffi := 0,
    io_events := [] }

theorem pan_stateS_error : ∃ s1, Pan.evaluate (.Call none "f" []) stateS = .ok (some .Error, s1) := by
  rw [pan_evaluate_call]
  simp only [Pan.evalList, Pan.lookupCode, stateS, codeS, lookup]
  simp [allDistinct, progS, pan_evaluate_dec, pan_evaluate_seq, Pan.eval, Pan.valWord]
  rw [Pan.evaluate]
  simp [Pan.eval, Pan.evalList, Pan.isValidValue, Pan.lookupKVar, lookup, Pan.shapeOf_val,
    Pan.shapeOf_struct, Pan.shapeEq, Pan.valWord, panCallRet, PanZk.Pancake.insert]

theorem crep_evaluate_return (e : Crep.Exp) (t : CrepState) :
    Crep.evaluate (.Return e) t = match Crep.eval t e with
      | some r => .ok (some (.Return r), Crep.emptyLocals t)
      | none => .ok (some .Error, t) := by
  rw [Crep.evaluate]
  cases Crep.eval t e <;> rfl

theorem crep_stateS_returns :
    ∃ w t1, Crep.evaluate (.Call none "f" []) (crepOf stateS codeS) = .ok (some (.Return w), t1) := by
  rw [evaluate_call]
  simp [Crep.evalList, Crep.lookupCode, crepOf, stateS, compileToCrep, compileFunction, codeS,
    lookup, genList, Pan.sizeOfShape, allDistinct, progS]
  rw [compile]
  simp [compileExp, genList, Pan.sizeOfShape_one, nestedDecs]
  rw [compile, compile, compile]
  simp [compileExp, lookup, PanZk.Pancake.insert, makeVarMap, withShape, genList,
    Pan.sizeOfShape_one, Pan.sizeOfShape_comb_cons, Pan.sizeOfShape_comb_nil, nestedSeq]
  simp [PanZk.Pancake.Compile.evaluate_dec, PanZk.Pancake.Compile.evaluate_seq, Crep.eval,
    PanZk.Pancake.Compile.evaluate_skip, PanZk.Pancake.insert, crepCallRet,
    PanZk.Pancake.Compile.evaluate_assign, lookup, distinctLists, varExp]
  simp [crep_evaluate_return, Crep.eval, lookup, Crep.fixClock]

#tooth tooth_pan_safe_shape :
    typeExp [("x", .One)] (.Struct [.Const 1#64]) = some (.Comb [.One]) ∧
      lookup "x" ([("x", .One)] : ShapeEnv) = some .One ∧
      Pan.shapeEq (.Comb [.One]) .One = false ∧
      Pan.sizeOfShape (.Comb [.One]) = Pan.sizeOfShape .One ∧
      ¬ PanSafe codeS "f" ∧
      (∃ s1, Pan.evaluate (.Call none "f" []) stateS = .ok (some .Error, s1)) ∧
      ∃ w t1, Crep.evaluate (.Call none "f" []) (crepOf stateS codeS) = .ok (some (.Return w), t1) := by
  refine ⟨by simp [typeExp, typeExps], by simp [lookup], by simp [Pan.shapeEq],
    by simp [Pan.sizeOfShape_comb_cons, Pan.sizeOfShape_comb_nil], ?_, pan_stateS_error,
    crep_stateS_returns⟩
  rw [← panSafeB_iff]
  simp [panSafeB, codeS, progS, lookup, safeProg, typeExp, typeExps, PanZk.Pancake.insert,
    Pan.shapeEq]

/-- `return (load {1, 1} 0).0;` with memory only at `0`: panLang loads both words and fails at
`8`; the translation loads only the field it keeps. -/
def loadF : Pan.Exp := .Load (.Comb [.One, .One]) (.Const 0#64)

def progF : Pan.Prog := .Return (.Field 0 loadF)

def codeF : List (Name × Pan.Function) := [("f", ⟨[], progF⟩)]

def stateF : PanState :=
  { locals := [], globals := [], eshapes := [], memaddrs := [0#64], memory := [(0#64, .Word 5#64)],
    sh_memaddrs := [], clock := 1, be := false, base_addr := 0, top_addr := 0, code := codeF,
    ffi := 0, io_events := [] }

theorem pan_stateF_error : ∃ s1, Pan.evaluate (.Call none "f" []) stateF = .ok (some .Error, s1) := by
  rw [pan_evaluate_call]
  simp only [Pan.evalList, Pan.lookupCode, stateF, codeF, lookup]
  simp [allDistinct, progF]
  rw [Pan.evaluate]
  simp [Pan.eval, loadF, Pan.memLoad, Pan.memLoad.memLoadList, memLoadWord, lookup, Pan.valWord,
    Pan.sizeOfShape_one, panCallRet, Pan.decClock]

theorem crep_stateF_returns :
    ∃ w t1, Crep.evaluate (.Call none "f" []) (crepOf stateF codeF) = .ok (some (.Return w), t1) := by
  rw [evaluate_call]
  simp [Crep.evalList, Crep.lookupCode, crepOf, stateF, compileToCrep, compileFunction, codeF,
    lookup, genList, Pan.sizeOfShape, allDistinct, progF]
  rw [compile]
  simp [compileExp, loadF, loadShape, compField, Pan.sizeOfShape_one, Pan.sizeOfShape_comb_cons,
    Pan.sizeOfShape_comb_nil]
  rw [Crep.evaluate]
  simp [Crep.eval, memLoadWord, lookup, crepCallRet, Crep.decClock]

#tooth tooth_pan_safe_field :
    typeExp [] loadF = some (.Comb [.One, .One]) ∧ memFree loadF = false ∧
      ([Pan.Shape.One, .One])[0]? = some .One ∧
      ¬ PanSafe codeF "f" ∧
      (∃ s1, Pan.evaluate (.Call none "f" []) stateF = .ok (some .Error, s1)) ∧
      ∃ w t1, Crep.evaluate (.Call none "f" []) (crepOf stateF codeF) = .ok (some (.Return w), t1) := by
  refine ⟨by simp [typeExp, loadF, isOne, Pan.sizeOfShape_comb_cons, Pan.sizeOfShape_one],
    by simp [memFree, loadF, Pan.sizeOfShape_comb_cons, Pan.sizeOfShape_one], rfl, ?_,
    pan_stateF_error, crep_stateF_returns⟩
  rw [← panSafeB_iff]
  simp [panSafeB, codeF, progF, loadF, lookup, safeProg, typeExp, isOne, memFree,
    Pan.sizeOfShape_comb_cons, Pan.sizeOfShape_one]

end PanZk.Compile.SafeTooth
