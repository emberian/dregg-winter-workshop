import PanZk.Compile.Correct
import Dsig.Tooth

/-! # Teeth of the compiler

* `tooth_wrong_final_value_unsat`: for a concrete program and input, the statement claiming a wrong
  final value has no satisfying witness at all.
* `tooth_no_exit_check`: the unrolled semantics without the test after the last copy of a loop
  accepts a run that crepLang times out on. The real `mexec` rejects it, which is what
  `mexec_sound` needs. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Ir

set_option autoImplicit false

def toothLayout : Layout := ⟨1, 0, 0⟩

def toothAmbient : CrepState :=
  { locals := [], globals := [], memaddrs := [], memory := [], sh_memaddrs := [], clock := 0,
    be := false, base_addr := 0, top_addr := 0, code := [], ffi := 0, io_events := [] }

/-- `x0 := 5`. -/
def setFive : FStmt := .assign 0 (.const 5)

def stateWith (v : Word) (clock : Word) : MSt := ⟨[v], [], clock, true⟩

theorem setFive_size : (compile toothLayout setFive).gates.length ≤ 2 ^ 24 := by
  decide +kernel

/-- No witness satisfies the claim that `x0 := 5` leaves `6` in `x0`. -/
#tooth tooth_wrong_final_value_unsat :
    ∀ wit : TableAssignment,
      ¬ Sat (compileDescriptor toothLayout setFive)
        (statementOf toothLayout setFive (stateWith 0 0) (stateWith 6 0)) wit := by
  intro wit hsat
  have h := compile_sound toothLayout toothAmbient setFive (stateWith 0 0) (stateWith 6 0)
    ⟨by decide, trivial⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ setFive_size wit hsat
  have h' := mexec_sound toothLayout toothAmbient setFive (stateWith 0 0) ⟨by decide, trivial⟩
    ⟨rfl, rfl⟩ rfl
  rw [h] at h'
  have e := congrArg (fun r => match r with
    | .ok (_, cs) => cs.locals
    | .error _ => []) h'
  simp [MSt.toCrep, stateWith, localsFrom, mexec, FExp.eval, setFive] at e

/-- `mloop` without the test after the last copy. -/
def mloopNoExit (L : Layout) (c : FExp) (body : Bool → MSt → MSt) : Nat → Bool → MSt → MSt
  | 0, _, s => s
  | n + 1, en, s =>
    let r := c.eval L s
    let live := en && r.1 != 0
    let s1 : MSt :=
      { s with
        ok := s.ok && (!en || r.2) && (!live || s.clock != 0)
        clock := if live then s.clock - 1 else s.clock }
    mloopNoExit L c body n live (body live s1)

/-- `while 1 { }` unrolled once. -/
def spin : FStmt := .while 1 (.const 1) .skip

/-- From clock 2, crepLang times out on `while 1 { }`. One unrolled copy without the exit test
reports success with clock 1; `mexec` reports failure. -/
#tooth tooth_no_exit_check :
    (mloopNoExit toothLayout (.const 1) (mexec toothLayout .skip) 1 true (stateWith 0 2)).ok = true ∧
    (mexec toothLayout spin true (stateWith 0 2)).ok = false ∧
    ∃ cs, Crep.evaluate spin.toCrep ((stateWith 0 2).toCrep toothAmbient 0) =
      .ok (some .TimeOut, cs) := by
  refine ⟨by decide, by decide, ?_⟩
  simp [spin, FStmt.toCrep, FExp.toCrep, MSt.toCrep, stateWith, toothAmbient, evaluate_while,
    evaluate_skip, Crep.eval, Crep.decClock, Crep.fixClock]

end PanZk.Compile
