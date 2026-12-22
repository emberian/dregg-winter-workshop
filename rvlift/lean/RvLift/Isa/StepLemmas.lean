import RvLift.Isa.Exec

/-!
# What one step does, per instruction class

The rewrite lemmas a lifter uses: for a running machine whose pc is aligned and whose
fetched word decodes to an instruction of a class, the next state is described
completely — the pc, every register, memory, input, output and status.

* `Effect s s' rd v pc'`: `s'` is `s` with `rd := v` (dropped when `rd = x0`) and the pc
  at `pc'`; memory, input, output and status unchanged.
* `step_rtype`, `step_itype`, `step_addiw`, `step_load`: `Effect s (step s) rd value (s.pc + len)`
  with the manual's value; `step_branch`: no register changes, pc at the target when the
  condition holds (the lifter's lazy sums, `RvLift.Arx.lazy_ok`). Every step is its table
  entry's run (`step_of_fetched`, `exec`).
* `Sem.run_x_zero`: no meaning writes `x0`; so no step changes it (`step_x_zero`).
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

theorem effect_setReg_nextPc (s : State) (rd : Reg) (v len : Word) :
    Effect s ((s.setReg rd v).nextPc len) rd v (s.pc + len) := by
  have : (s.setReg rd v).nextPc len = (s.setReg rd v).setPc (s.pc + len) := by
    simp only [State.setReg, State.nextPc, State.setPc]; split <;> rfl
  rw [this]; exact effect_setReg s rd v _

/-- A running machine whose pc is even is about to execute `i`, an instruction of `len` bytes. -/
def FetchedLen (s : State) (i : Instr) (len : Word) : Prop :=
  s.status = .running ∧ aligned2 s.pc = true ∧ decodeAt s = some (i, len)

theorem step_of_fetchedLen {s : State} {i : Instr} {len : Word} (h : FetchedLen s i len) :
    step s = execLen len i s := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [step, h1, h2, h3, ite_true]

/-- Fetch and decode of a 32-bit instruction at a running machine's 4-byte aligned pc. -/
def Fetched (s : State) (i : Instr) : Prop :=
  s.status = .running ∧ aligned4 s.pc = true ∧ decode (fetch s) = some i

theorem Fetched.len {s : State} {i : Instr} (h : Fetched s i) : FetchedLen s i 4 :=
  ⟨h.1, aligned2_of_aligned4 h.2.1, decodeAt_of_decode h.2.2⟩

theorem step_of_fetched {s : State} {i : Instr} (h : Fetched s i) : step s = exec i s :=
  step_of_fetchedLen h.len

theorem step_rtype {s : State} {op rd rs1 rs2} {len : Word} (h : FetchedLen s (.rtype op rd rs1 rs2) len) :
    Effect s (step s) rd (op.eval (s.reg rs1) (s.reg rs2)) (s.pc + len) := by
  rw [step_of_fetchedLen h]; exact effect_setReg_nextPc ..

theorem step_itype {s : State} {op rd rs1 imm} {len : Word} (h : FetchedLen s (.itype op rd rs1 imm) len) :
    Effect s (step s) rd (op.eval (s.reg rs1) imm) (s.pc + len) := by
  rw [step_of_fetchedLen h]; exact effect_setReg_nextPc ..

theorem step_addiw {s : State} {rd rs1 imm} {len : Word} (h : FetchedLen s (.addiw rd rs1 imm) len) :
    Effect s (step s) rd (addiwEval (s.reg rs1) imm) (s.pc + len) := by
  rw [step_of_fetchedLen h]; exact effect_setReg_nextPc ..

theorem step_load {s : State} {op rd rs1 imm} {len : Word} (h : FetchedLen s (.load op rd rs1 imm) len) :
    Effect s (step s) rd (op.load s.mem (s.reg rs1 + imm.signExtend 64)) (s.pc + len) := by
  rw [step_of_fetchedLen h]; exact effect_setReg_nextPc ..

theorem step_branch {s : State} {op rs1 rs2 imm} {len : Word} (h : FetchedLen s (.branch op rs1 rs2 imm) len)
    (ht : op.cond (s.reg rs1) (s.reg rs2) = true → aligned2 (s.pc + imm.signExtend 64) = true) :
    Effect s (step s) 0 0
      (if op.cond (s.reg rs1) (s.reg rs2) then s.pc + imm.signExtend 64 else s.pc + len) := by
  rw [step_of_fetchedLen h]
  have e := effect_setReg s 0 0
  simp only [State.setReg, ite_true] at e
  simp only [execLen, semAt, Sem.run, Sem.jumpTo, Sem.apply, Term.eval, Term.eval_pcPlus]
  by_cases hc : op.cond (s.reg rs1) (s.reg rs2) = true
  · simp only [hc, ht hc, ite_true]; exact e _
  · simp only [hc, Bool.false_eq_true, ite_false]; exact e _

theorem step_exit {s : State} {len : Word} (h : FetchedLen s .ecall len) (h7 : s.reg ABI.regA7 = ABI.callExit) :
    step s = { s with status := .halted (s.reg ABI.regA0) } := by
  rw [step_of_fetchedLen h]; simp only [execLen, semAt, Sem.run, ecallExec, h7, ite_true]

theorem step_write {s : State} {len : Word} (h : FetchedLen s .ecall len) (h7 : s.reg ABI.regA7 = ABI.callWrite)
    (h0 : s.reg ABI.regA0 = 1) :
    step s = { s with
      output := (s.output ++ s.mem.readBytes (s.reg ABI.regA1) (s.reg ABI.regA2).toNat)
      pc := s.pc + 4 } := by
  rw [step_of_fetchedLen h]
  simp only [execLen, semAt, Sem.run, ecallExec, h7, h0, ite_true]
  have : ¬ ABI.callWrite = ABI.callExit := by decide
  simp only [this, ite_false]; rfl

theorem step_marker {s : State} {len : Word} (h : FetchedLen s .ecall len) (h7 : s.reg ABI.regA7 = ABI.callMarker) :
    Effect s (step s) 0 0 (s.pc + 4) := by
  rw [step_of_fetchedLen h]
  have e := effect_setReg_nextPc s 0 0 4
  simp only [State.setReg, ite_true] at e
  have h1 : ¬ ABI.callMarker = ABI.callExit := by decide
  have h2 : ¬ ABI.callMarker = ABI.callWrite := by decide
  have h3 : ¬ ABI.callMarker = ABI.callRead := by decide
  simp only [execLen, semAt, Sem.run, ecallExec, h7, h1, h2, h3, ite_true, ite_false]
  exact e

theorem setReg_x_zero (s : State) (r : Reg) (v : Word) : (s.setReg r v).x 0 = s.x 0 := by
  simp only [State.setReg]
  split
  · rfl
  · rename_i h; simp only [show (0 : Reg) ≠ r from fun e => h e.symm, ite_false]

/-- No meaning writes `x0`: its register write goes through `setReg`, and nothing else
(a store, a jump, a fault, the environment call) touches the registers but `ecallExec`'s
`setReg` of `a0`. -/
theorem Sem.run_x_zero (m : Sem) (s : State) : (m.run s).x 0 = s.x 0 := by
  simp only [Sem.run, Sem.jumpTo, Sem.apply, ecallExec] <;> (repeat' split) <;>
    simp only [State.nextPc, State.setPc, State.stop, setReg_x_zero]

/-- `x0` is never written: every step leaves it as it was. -/
theorem step_x_zero (s : State) : (step s).x 0 = s.x 0 := by
  simp only [step]
  split
  · split
    · split
      · exact Sem.run_x_zero _ _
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
