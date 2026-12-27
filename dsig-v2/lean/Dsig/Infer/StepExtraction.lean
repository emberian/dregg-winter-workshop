import Dsig.Spine.UniformZkStep

/-! # Checking a disclosed inference trace

Use the dispute verifier at every instruction of the pinned integer program.
The trace length and both kinds of output are checked on the same array.
This path requires the register trace. It makes no assumption about decoding
a binary proof into registers. -/

namespace Dsig.Infer

open Dsig.Spine.UniformZkStep (input output)

set_option autoImplicit false

/-- Replay instruction `k` on the prefix ending just before its outputs. -/
def checkInstruction (p : Prog) (ins : List Int) (t : Array Int) (k : Nat) : Bool :=
  match p.code.toList[k]? with
  | none => false
  | some i => decide ((runStep p.tables ins.toArray (t.extract 0 (p.base k), p.read k) i).1 =
      t.extract 0 (p.base (k + 1)))

theorem holdsAt_of_check {p : Prog} {ins : List Int} {t : Array Int} {k : Nat}
    (h : checkInstruction p ins t k = true) : p.HoldsAt ins t k := by
  intro i hi
  simpa only [checkInstruction, hi, decide_eq_true_eq] using h

def checkStepTrace (s : Step) (c : StepClaim) (t : Array Int) : Bool :=
  decide (t.size = s.prog.base s.prog.code.size) &&
    (List.range s.prog.code.size).all (checkInstruction s.prog (input s c) t) &&
    decide (output s t = (c.stateOut, c.token))

/-- The trace can be chosen by the prover. Instruction replay pins it to the
model's run, including registers that do not occur among the outputs. -/
theorem step_of_checked_trace {s : Step} {c : StepClaim} {t : Array Int}
    (h : checkStepTrace s c t = true) : c.holds s := by
  simp only [checkStepTrace, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨size, rows⟩, out⟩ := h
  rw [trace_of_holds s.prog (input s c) t size (fun k hk => holdsAt_of_check (rows k hk))] at out
  exact out

theorem session_of_checked_traces (s : Step) (invT : Int) (prompt : List Nat) (draws : List Int)
    (cs : List StepClaim) (len : cs.length = prompt.length + draws.length - 1)
    (links : checkLinks invT prompt draws cs 0 [] 0 = true)
    (traces : ∀ c ∈ cs, ∃ t, checkStepTrace s c t = true) :
    BlockClaim.holds s ⟨invT, prompt, draws, sampledFrom prompt.length cs 0⟩ := by
  apply checked_session s invT prompt draws cs len links
  intro c hc
  obtain ⟨_, ht⟩ := traces c hc
  exact step_of_checked_trace ht

/-- A forged intermediate with matching reported outputs, a wrong token,
a wrong state and a trailing register all fail independently. -/
example :
    let s : Step := ⟨⟨#[], #[.input 0 9, .const 2, .mul 0 1], #[0, 2]⟩,
      [("draw", 1)], [("state:x", 1), ("tok", 1)], true, none⟩
    let c : StepClaim := ⟨1, 0, 0, 3, [], [("state:x", [3])], 6⟩
    checkStepTrace s c #[3, 2, 6] = true ∧
    checkStepTrace s c #[3, 4, 6] = false ∧
    checkStepTrace s {c with token := 7} #[3, 2, 6] = false ∧
    checkStepTrace s {c with stateOut := []} #[3, 2, 6] = false ∧
    checkStepTrace s c #[3, 2, 6, 0] = false := by decide +kernel

#assert_std_axioms holdsAt_of_check step_of_checked_trace session_of_checked_traces

end Dsig.Infer
