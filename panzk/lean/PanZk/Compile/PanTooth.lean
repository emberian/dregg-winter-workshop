import PanZk.Compile.PanCorrect
import PanZk.Pancake.CompileProof.CallSetup
import Dsig.Tooth

/-! # Teeth of the panLang theorems

On the panLang program `f() { return 7; }`:

* `tooth_pan_wrong_return_unsat`: no witness satisfies the statement claiming that the call
  returns `8`.
* `tooth_pan_needs_ok`: from clock `0` the statement whose final `ok` is `0` is satisfied by
  the honest witness, while the panLang call times out; so `pan_sound` is false without its
  hypothesis `sOut.m.ok = true`. -/

namespace PanZk.Compile.Proc.Tooth

open PanZk.Pancake
open PanZk.Pancake.Compile
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

def code7 : List (Name × Pan.Function) := [("f", ⟨[], .Return (.Const 7#64)⟩)]

def body7 : Stmt := .ret (.const 7#64)

def L0 : Layout := ⟨0, 0, 0⟩

theorem compile_ret7 (ctxt : Context) :
    compile ctxt (.Return (.Const 7#64)) = .Return (.Const 7#64) := by
  rw [compile]
  simp [compileExp, Pan.sizeOfShape_one]

theorem panEntry_code7 : panEntry code7 "f" 0 = some body7 := by
  simp [panEntry, panEntryProg, compileToCrep, compileFunction, code7, lookup, genList,
    Pan.sizeOfShape]
  rw [compile_ret7]
  rfl

theorem body7_wf : body7.WF L0 [] := trivial

theorem body7_boundsWord : body7.BoundsWord := trivial

theorem body7_cost : regionCost (entryRegion L0 body7) ≤ 2 ^ 24 := by
  decide +kernel

/-- The state with clock `c` and no variables or cells. -/
def stAt (c : Word) (ok ret : Bool) (rv : Word) : St := ⟨⟨[], [], c, ok⟩, ret, rv, false, false⟩

theorem execEntry_body7 : execEntry L0 body7 (stAt 1 true false 0) = stAt 0 true true 7 := by
  rfl

/-- The statement that the call returns `8` is unsatisfiable. -/
#tooth tooth_pan_wrong_return_unsat :
    ∀ wit : TableAssignment,
      ¬ Sat (panDescriptor L0 body7) (panStatement L0 body7 (stAt 1 true false 0) (stAt 0 true true 8)) wit := by
  intro wit hsat
  have hreg := compileRegion_sound (entryRegion L0 body7)
    (entryRegion_isWord L0 body7 body7_wf body7_boundsWord) body7_cost _ (encodeP_lt L0 _) _
    (encodeP_lt L0 _) wit hsat
  rw [entryRegion_eval L0 body7 _ ⟨rfl, rfl⟩ body7_wf body7_boundsWord, execEntry_body7] at hreg
  have e := encodeP_inj (L := L0) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hreg
  have := congrArg St.rv e
  simp [stAt] at this

theorem execEntry_body7_timeout :
    execEntry L0 body7 (stAt 0 true false 0) = stAt (0 - 1) false true 7 := by
  rfl

/-- The panLang call from clock `0` times out. -/
theorem pan_body7_timeout (s : PanState) (hcode : s.code = code7) (hclock : s.clock = 0) :
    ∃ s1, Pan.evaluate (.Call none "f" []) s = .ok (some .TimeOut, s1) := by
  rw [pan_evaluate_call]
  simp [Pan.evalList, Pan.lookupCode, hcode, code7, lookup, hclock, allDistinct]

/-- Without `sOut.m.ok = true`, `pan_sound` would conclude that a timed-out call returned. -/
#tooth tooth_pan_needs_ok :
    (∃ wit : TableAssignment, Sat (panDescriptor L0 body7)
        (panStatement L0 body7 (stAt 0 true false 0) (stAt (0 - 1) false true 7)) wit) ∧
    (stAt (0 - 1) false true 7).m.ok = false ∧
    ∀ s : PanState, s.code = code7 → s.clock = 0 →
      ∃ s1, Pan.evaluate (.Call none "f" []) s = .ok (some .TimeOut, s1) := by
  refine ⟨⟨regionWitness (entryRegion L0 body7) (encodeP L0 (stAt 0 true false 0)), ?_⟩, rfl,
    fun s h1 h2 => pan_body7_timeout s h1 h2⟩
  have hc := compileRegion_complete (entryRegion L0 body7)
    (entryRegion_isWord L0 body7 body7_wf body7_boundsWord) body7_cost
    (encodeP L0 (stAt 0 true false 0)) (encodeP_lt L0 _)
  rw [entryRegion_eval L0 body7 _ ⟨rfl, rfl⟩ body7_wf body7_boundsWord,
    execEntry_body7_timeout] at hc
  exact hc

end PanZk.Compile.Proc.Tooth
