import RvLift.Isa.Exec

/-!
# What one step does, per instruction class

The rewrite lemmas a lifter uses: for a running machine whose pc is aligned and whose
fetched word decodes to an instruction of a class, the next state is described
completely — the pc, every register, memory, input, output and status.

* `Effect s s' rd v pc'`: `s'` is `s` with `rd := v` (dropped when `rd = x0`) and the pc
  at `pc'`; memory, input, output and status unchanged.
* `step_rtype` … `step_mulw`, `step_load`, `step_lui`, `step_auipc`: `Effect s (step s) rd
  value (s.pc + 4)` with the manual's value.
* `step_jal`, `step_jalr`: link `pc + 4` into `rd` and jump, for an aligned target.
* `step_branch`: no register changes, pc at the target when the condition holds.
* `step_store`: memory is the store's, everything else as `Effect s · 0 0 (s.pc + 4)`.
* `step_x_zero`: no step changes `x0`.
-/

namespace RvLift.Isa

def Effect (s s' : State) (rd : Reg) (v : Word) (pc' : Word) : Prop :=
  s'.pc = pc' ∧ (∀ r, s'.reg r = if r = rd ∧ r ≠ 0 then v else s.reg r) ∧
    s'.mem = s.mem ∧ s'.input = s.input ∧ s'.output = s.output ∧ s'.status = s.status

theorem reg_setReg (s : State) (rd r : Reg) (v : Word) :
    (s.setReg rd v).reg r = if r = rd ∧ r ≠ 0 then v else s.reg r := by
  simp only [State.setReg, State.reg]
  by_cases h0 : rd = 0
  · subst h0; by_cases hr : r = 0 <;> simp [hr]
  · by_cases hr : r = rd
    · subst hr; simp [h0]
    · simp [h0, hr]

theorem effect_setReg (s : State) (rd : Reg) (v pc' : Word) :
    Effect s ((s.setReg rd v).setPc pc') rd v pc' := by
  refine ⟨rfl, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · exact reg_setReg s rd r v
  all_goals simp only [State.setReg, State.setPc]; split <;> rfl

theorem effect_setReg_nextPc (s : State) (rd : Reg) (v : Word) :
    Effect s ((s.setReg rd v).nextPc) rd v (s.pc + 4) := by
  have : (s.setReg rd v).nextPc = (s.setReg rd v).setPc (s.pc + 4) := by
    simp only [State.setReg, State.nextPc, State.setPc]; split <;> rfl
  rw [this]; exact effect_setReg s rd v _

/-- Fetch and decode at a running machine's aligned pc. -/
def Fetched (s : State) (i : Instr) : Prop :=
  s.status = .running ∧ aligned4 s.pc = true ∧ decode (fetch s) = some i

theorem step_of_fetched {s : State} {i : Instr} (h : Fetched s i) : step s = exec i s := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [step, h1, h2, h3, ite_true]

theorem step_rtype {s : State} {op rd rs1 rs2} (h : Fetched s (.rtype op rd rs1 rs2)) :
    Effect s (step s) rd (op.eval (s.reg rs1) (s.reg rs2)) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_itype {s : State} {op rd rs1 imm} (h : Fetched s (.itype op rd rs1 imm)) :
    Effect s (step s) rd (op.eval (s.reg rs1) imm) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_shiftiop {s : State} {op rd rs1 sh} (h : Fetched s (.shiftiop op rd rs1 sh)) :
    Effect s (step s) rd (op.eval (s.reg rs1) sh) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_rtypew {s : State} {op rd rs1 rs2} (h : Fetched s (.rtypew op rd rs1 rs2)) :
    Effect s (step s) rd (op.eval (s.reg rs1) (s.reg rs2)) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_shiftiwop {s : State} {op rd rs1 sh} (h : Fetched s (.shiftiwop op rd rs1 sh)) :
    Effect s (step s) rd (op.evalW (s.reg rs1) sh) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_addiw {s : State} {rd rs1 imm} (h : Fetched s (.addiw rd rs1 imm)) :
    Effect s (step s) rd (addiwEval (s.reg rs1) imm) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_lui {s : State} {rd imm} (h : Fetched s (.utype .lui rd imm)) :
    Effect s (step s) rd (uimm imm) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_auipc {s : State} {rd imm} (h : Fetched s (.utype .auipc rd imm)) :
    Effect s (step s) rd (s.pc + uimm imm) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_mul {s : State} {op rd rs1 rs2} (h : Fetched s (.mul op rd rs1 rs2)) :
    Effect s (step s) rd (op.eval (s.reg rs1) (s.reg rs2)) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_mulw {s : State} {op rd rs1 rs2} (h : Fetched s (.mulw op rd rs1 rs2)) :
    Effect s (step s) rd (op.eval (s.reg rs1) (s.reg rs2)) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_load {s : State} {op rd rs1 imm} (h : Fetched s (.load op rd rs1 imm)) :
    Effect s (step s) rd (op.load s.mem (s.reg rs1 + imm.signExtend 64)) (s.pc + 4) := by
  rw [step_of_fetched h]; exact effect_setReg_nextPc ..

theorem step_fence {s : State} (h : Fetched s .fence) : Effect s (step s) 0 0 (s.pc + 4) := by
  rw [step_of_fetched h]
  have := effect_setReg_nextPc s 0 0
  simpa [State.setReg, exec] using this

theorem step_jal {s : State} {rd imm} (h : Fetched s (.jal rd imm))
    (ht : aligned4 (s.pc + imm.signExtend 64) = true) :
    Effect s (step s) rd (s.pc + 4) (s.pc + imm.signExtend 64) := by
  rw [step_of_fetched h]
  simp only [exec, ht, ite_true]
  exact effect_setReg ..

theorem step_jalr {s : State} {rd rs1 imm} (h : Fetched s (.jalr rd rs1 imm))
    (ht : aligned4 ((s.reg rs1 + imm.signExtend 64) &&& ~~~1) = true) :
    Effect s (step s) rd (s.pc + 4) ((s.reg rs1 + imm.signExtend 64) &&& ~~~1) := by
  rw [step_of_fetched h]
  simp only [exec, ht, ite_true]
  exact effect_setReg ..

theorem step_branch {s : State} {op rs1 rs2 imm} (h : Fetched s (.branch op rs1 rs2 imm))
    (ht : op.cond (s.reg rs1) (s.reg rs2) = true → aligned4 (s.pc + imm.signExtend 64) = true) :
    Effect s (step s) 0 0
      (if op.cond (s.reg rs1) (s.reg rs2) then s.pc + imm.signExtend 64 else s.pc + 4) := by
  rw [step_of_fetched h]
  have e := effect_setReg s 0 0
  simp only [State.setReg, ite_true] at e
  simp only [exec, jumpTo]
  by_cases hc : op.cond (s.reg rs1) (s.reg rs2) = true
  · simp only [hc, ht hc, ite_true]; exact e _
  · simp only [hc, Bool.false_eq_true, ite_false]; exact e _

theorem step_store {s : State} {op rs1 rs2 imm} (h : Fetched s (.store op rs1 rs2 imm)) :
    (step s).mem = op.store s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) ∧
    Effect s { step s with mem := s.mem } 0 0 (s.pc + 4) := by
  rw [step_of_fetched h]
  refine ⟨rfl, rfl, fun r => ?_, rfl, rfl, rfl, rfl⟩
  simp [State.reg, exec, State.nextPc]

theorem step_exit {s : State} (h : Fetched s .ecall) (h7 : s.reg ABI.regA7 = ABI.callExit) :
    step s = { s with status := .halted (s.reg ABI.regA0) } := by
  rw [step_of_fetched h]; simp only [exec, ecallExec, h7, ite_true]

theorem step_write {s : State} (h : Fetched s .ecall) (h7 : s.reg ABI.regA7 = ABI.callWrite)
    (h0 : s.reg ABI.regA0 = 1) :
    step s = { s with
      output := (s.output ++ s.mem.readBytes (s.reg ABI.regA1) (s.reg ABI.regA2).toNat)
      pc := s.pc + 4 } := by
  rw [step_of_fetched h]
  simp only [exec, ecallExec, h7, h0, ite_true]
  have : ¬ ABI.callWrite = ABI.callExit := by decide
  simp only [this, ite_false]; rfl

theorem step_marker {s : State} (h : Fetched s .ecall) (h7 : s.reg ABI.regA7 = ABI.callMarker) :
    Effect s (step s) 0 0 (s.pc + 4) := by
  rw [step_of_fetched h]
  have e := effect_setReg_nextPc s 0 0
  simp only [State.setReg, ite_true] at e
  have h1 : ¬ ABI.callMarker = ABI.callExit := by decide
  have h2 : ¬ ABI.callMarker = ABI.callWrite := by decide
  have h3 : ¬ ABI.callMarker = ABI.callRead := by decide
  simp only [exec, ecallExec, h7, h1, h2, h3, ite_true, ite_false]
  exact e

theorem setReg_x_zero (s : State) (r : Reg) (v : Word) : (s.setReg r v).x 0 = s.x 0 := by
  simp only [State.setReg]
  split
  · rfl
  · rename_i h; simp only [show (0 : Reg) ≠ r from fun e => h e.symm, ite_false]

theorem exec_x_zero (i : Instr) (s : State) : (exec i s).x 0 = s.x 0 := by
  cases i <;> simp only [exec, jumpTo, ecallExec] <;> (repeat' split) <;>
    simp only [State.nextPc, State.setPc, State.stop, setReg_x_zero]

/-- `x0` is never written: every step leaves it as it was. -/
theorem step_x_zero (s : State) : (step s).x 0 = s.x 0 := by
  simp only [step]
  split
  · split
    · split
      · exact exec_x_zero _ _
      · rfl
    · rfl
  · rfl

theorem run_x_zero (fuel : Nat) (s : State) : (run fuel s).2.x 0 = s.x 0 := by
  suffices ∀ n k s, (runFrom n k s).2.x 0 = s.x 0 from this fuel 0 s
  intro n
  induction n with
  | zero => intro k s; rfl
  | succ n ih =>
    intro k s
    simp only [runFrom]
    split
    · rw [ih, step_x_zero]
    · rfl

end RvLift.Isa
