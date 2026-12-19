import SailBridge.Mul

/-!
# The control-flow classes against Sail: AUIPC, JAL, JALR, branches

Sail's `step` sets `nextPC := PC + 4` before executing a 4-byte instruction, a jump or
taken branch overwrites `nextPC` (`jump_to` → `set_next_pc`), and `step` then moves
`nextPC` into `PC`. `PcAgrees σ s` is that pre-execute state: `PC = s.pc`,
`nextPC = s.pc + 4`; the theorems conclude `nextPC = (exec i s).pc`.

Sail's `jump_to` depends on the configuration: a target with bit 1 set traps unless the
compressed extension Zca is enabled, and JALR first updates the Zicfilp landing-pad
state. RvLift.Isa is RV64IM (IALIGN = 32, no landing pads), so the theorems assume
`ZcaOff σ` and `LandingPadsOff σ`; `zcaOff_of_misa` and `landingPadsOff_of_mseccfg`
discharge them from `misa.C = 0` and, in machine mode, `mseccfg.MLPE = 0`.
-/

open Sail LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

def PcAgrees (σ : SState) (s : State) : Prop :=
  σ.regs.get? Register.PC = some s.pc ∧ σ.regs.get? Register.nextPC = some (s.pc + 4)

def ZcaOff (σ : SState) : Prop := currentlyEnabled .Ext_Zca σ = .ok false σ
def LandingPadsOff (σ : SState) : Prop := currentlyEnabled .Ext_Zicfilp σ = .ok false σ

theorem zcaOff_of_misa (σ : SState) (m : BitVec 64) (hm : σ.regs.get? Register.misa = some m)
    (hc : _get_Misa_C m = 0#1) : ZcaOff σ := by
  simp [ZcaOff, currentlyEnabled, hartSupports, PreSail.readReg, hm, hc, bind, EStateM.bind, pure,
    EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, LeanRV64D.Functions.not,
    LeanRV64D.Functions.xlen]

theorem landingPadsOff_of_mseccfg (σ : SState) (c : BitVec 64)
    (hp : σ.regs.get? Register.cur_privilege = some Privilege.Machine)
    (hc : σ.regs.get? Register.mseccfg = some c) (hl : _get_Seccfg_MLPE c = 0#1) :
    LandingPadsOff σ := by
  simp [LandingPadsOff, currentlyEnabled, hartSupports, get_xLPE, PreSail.readReg, hp, hc, hl,
    bind, EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
    LeanRV64D.Functions.not, LeanRV64D.Functions.xlen, bool_bit_backwards]
  done

theorem readReg_eq {σ : SState} {r : Register} {v : RegisterType r} (h : σ.regs.get? r = some v) :
    (PreSail.readReg r : SailM (RegisterType r)) σ = .ok v σ := by
  simp [PreSail.readReg, h, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
    EStateM.pure]

theorem nextPC_ne_xreg : ∀ j, Register.nextPC ≠ xreg j := by decide
theorem PC_ne_xreg : ∀ j, Register.PC ≠ xreg j := by decide

/-- Sail retires into a state holding `t`'s registers with `nextPC = t.pc`, memory unchanged. -/
def RetiresPc (run : SailM ExecutionResult) (σ : SState) (t : State) : Prop :=
  ∃ σ', run σ = .ok RETIRE_SUCCESS σ' ∧ Agrees σ' t ∧
    σ'.regs.get? Register.nextPC = some t.pc ∧ σ'.mem = σ.mem

/-- The classes that do not touch the pc continue at `pc + 4`, which is Sail's `nextPC`. -/
theorem retiresPc_of_retires {run : SailM ExecutionResult} {σ : SState} {s t : State}
    (hr : Retires run σ t) (hpc : PcAgrees σ s) (ht : t.pc = s.pc + 4) : RetiresPc run σ t := by
  obtain ⟨σ', h1, h2, h3, h4⟩ := hr
  exact ⟨σ', h1, h2, by rw [h4 _ nextPC_ne_xreg, hpc.2, ht], h3⟩

theorem execute_AUIPC_eq (σ : SState) (s : State) (h : Agrees σ s) (hpc : PcAgrees σ s) (rd : Reg)
    (imm : BitVec 20) :
    execute_UTYPE imm (.Regidx (rbits rd)) .AUIPC σ =
      .ok RETIRE_SUCCESS (setX σ rd (s.pc + uimm imm)) := by
  simp [execute_UTYPE, uimm, get_arch_pc, readReg_eq hpc.1, wX_bits_eq, bind, EStateM.bind, pure,
    EStateM.pure]
  rfl

theorem auipc_agrees (σ : SState) (s : State) (h : Agrees σ s) (hpc : PcAgrees σ s) (rd : Reg)
    (imm : BitVec 20) :
    RetiresPc (execute_UTYPE imm (.Regidx (rbits rd)) .AUIPC) σ (exec (.utype .auipc rd imm) s) :=
  retiresPc_of_retires ⟨_, execute_AUIPC_eq σ s h hpc rd imm, retire_agrees h rd _ _ rfl⟩ hpc
    (by simp [exec, sem, Sem.run, Sem.apply, State.setReg, State.nextPc]; split <;> rfl)

theorem access_aligned {t : BitVec 64} (ht : aligned4 t = true) :
    Sail.BitVec.access t 0 = 0#1 ∧ Sail.BitVec.access t 1 = 0#1 := by
  have h2 : t.toNat % 4 = 0 := by
    simp only [aligned4, beq_iff_eq] at ht
    have := congrArg BitVec.toNat ht
    simpa [BitVec.extractLsb'_toNat] using this
  constructor <;> simp only [Sail.BitVec.access] <;>
    rw [getElem!_pos _ _ (by decide)] <;> simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit]
  · rw [show (t.toNat % 2 == 1) = false by rw [beq_eq_false_iff_ne]; omega]; rfl
  · rw [show (t.toNat >>> 1 % 2 == 1) = false by
      rw [beq_eq_false_iff_ne, Nat.shiftRight_eq_div_pow]; omega]; rfl

/-- Sail's `jump_to` an aligned target, with Zca off: `nextPC := target`, retire. -/
theorem jump_to_eq (σ : SState) (t : BitVec 64) (hz : ZcaOff σ) (ht : aligned4 t = true) :
    jump_to t σ = .ok RETIRE_SUCCESS { σ with regs := σ.regs.insert Register.nextPC t } := by
  obtain ⟨h0, h1⟩ := access_aligned ht
  simp only [ZcaOff] at hz
  simp [jump_to, ext_control_check_pc, SailME.run, PreSail.PreSailME.run, h0, h1, assert,
    bit_to_bool, bool_bit_backwards, PreSail.assert, ExceptT.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.mk, bind, ExceptT.bind, ExceptT.bindCont,
    EStateM.bind, pure, ExceptT.pure, EStateM.pure, hz, set_next_pc, PreSail.writeReg, modify,
    modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, Functor.map, ExceptT.map, EStateM.map,
    redirect_callback]

/-- Writing a Sail register that is not an integer register keeps the agreement. -/
theorem agrees_insert_other {σ : SState} {s : State} (h : Agrees σ s) {r : Register}
    (hr : ∀ j, r ≠ xreg j) (v : RegisterType r) :
    Agrees { σ with regs := σ.regs.insert r v } s := by
  intro j hj
  have := h j hj
  simp only [getX] at this ⊢
  rw [Std.ExtDHashMap.get?_insert]
  have : (r == xreg j) = false := by simpa using hr j
  simp [this, *]

/-- The state after a jump to `t` that links `rd`. -/
def jumpState (σ : SState) (rd : Reg) (link t : BitVec 64) : SState :=
  setX { σ with regs := σ.regs.insert Register.nextPC t } rd link

theorem jumpState_agrees {σ : SState} {s : State} (h : Agrees σ s) (rd : Reg) (link t : BitVec 64)
    (u : State) (hu : u.x = (s.setReg rd link).x) (hpc : u.pc = t) :
    Agrees (jumpState σ rd link t) u ∧
      (jumpState σ rd link t).regs.get? Register.nextPC = some u.pc ∧
      (jumpState σ rd link t).mem = σ.mem := by
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · rw [hu]; exact agrees_setX _ s (agrees_insert_other h nextPC_ne_xreg _) rd link j hj
  · rw [jumpState, setX_other _ _ _ _ nextPC_ne_xreg, hpc]; simp
  · simp only [jumpState, setX]; split <;> rfl

theorem jal_agrees (σ : SState) (s : State) (h : Agrees σ s) (hpc : PcAgrees σ s) (hz : ZcaOff σ)
    (rd : Reg) (imm : BitVec 21) (ht : aligned4 (s.pc + imm.signExtend 64) = true) :
    RetiresPc (execute_JAL imm (.Regidx (rbits rd))) σ (exec (.jal rd imm) s) := by
  have hj := jump_to_eq σ (s.pc + imm.signExtend 64) hz ht
  refine ⟨jumpState σ rd (s.pc + 4) (s.pc + imm.signExtend 64), ?_,
    jumpState_agrees h rd _ _ _
      (by simp only [exec, sem, Sem.run, Sem.jumpTo, Sem.apply, Term.eval_pcPlus, ht, ite_true]
          rfl)
      (by simp only [exec, sem, Sem.run, Sem.jumpTo, Sem.apply, Term.eval_pcPlus, ht, ite_true]
          rfl)⟩
  simp only [execute_JAL, get_next_pc, readReg_eq hpc.2, readReg_eq hpc.1, bind, EStateM.bind,
    pure, EStateM.pure, sign_extend, Sail.BitVec.signExtend, hj, RETIRE_SUCCESS, wX_bits_eq]
  rfl

theorem update_zero (t : BitVec 64) : Sail.BitVec.update t 0 0#1 = t &&& ~~~1 := by
  have e1 : ~~~((BitVec.allOnes 1).zeroExtend 64 <<< 0) = (~~~1 : BitVec 64) := by decide
  have e2 : ((0#1).zeroExtend 64 <<< 0) = (0 : BitVec 64) := by decide
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange', e1, e2, BitVec.and_comm]
  exact BitVec.or_zero

theorem update_elp_state_eq (σ : SState) (hl : LandingPadsOff σ) (rs1 : regidx) :
    update_elp_state rs1 σ = .ok () σ := by
  simp only [LandingPadsOff] at hl
  simp [update_elp_state, hl, bind, EStateM.bind, pure, EStateM.pure]

theorem jalr_agrees (σ : SState) (s : State) (h : Agrees σ s) (hpc : PcAgrees σ s) (hz : ZcaOff σ)
    (hl : LandingPadsOff σ) (rd rs1 : Reg) (imm : BitVec 12)
    (ht : aligned4 ((s.reg rs1 + imm.signExtend 64) &&& ~~~1) = true) :
    RetiresPc (execute_JALR imm (.Regidx (rbits rs1)) (.Regidx (rbits rd))) σ (exec (.jalr rd rs1 imm) s) := by
  have hj := jump_to_eq σ ((s.reg rs1 + imm.signExtend 64) &&& ~~~1) hz ht
  refine ⟨jumpState σ rd (s.pc + 4) ((s.reg rs1 + imm.signExtend 64) &&& ~~~1), ?_,
    jumpState_agrees h rd _ _ _
      (by simp only [exec, sem, Sem.run, Sem.jumpTo, Sem.apply, Term.eval, Term.eval_pcPlus,
        Term.eval_addr, Op2.eval, ROp.eval, ht, ite_true]; rfl)
      (by simp only [exec, sem, Sem.run, Sem.jumpTo, Sem.apply, Term.eval, Term.eval_pcPlus,
        Term.eval_addr, Op2.eval, ROp.eval, ht, ite_true]; rfl)⟩
  simp only [execute_JALR, update_elp_state_eq σ hl, get_next_pc, readReg_eq hpc.2,
    rX_bits_eq σ s h, bind, EStateM.bind, pure, EStateM.pure, sign_extend, Sail.BitVec.signExtend,
    update_zero, hj, RETIRE_SUCCESS, wX_bits_eq]
  rfl

def sailBOp : BOp → bop
  | .beq => .BEQ | .bne => .BNE | .blt => .BLT | .bge => .BGE | .bltu => .BLTU | .bgeu => .BGEU

theorem branch_agrees (σ : SState) (s : State) (h : Agrees σ s) (hpc : PcAgrees σ s) (hz : ZcaOff σ)
    (op : BOp) (rs1 rs2 : Reg) (imm : BitVec 13)
    (ht : op.cond (s.reg rs1) (s.reg rs2) = true → aligned4 (s.pc + imm.signExtend 64) = true) :
    RetiresPc (execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (sailBOp op)) σ
      (exec (.branch op rs1 rs2 imm) s) := by
  unfold RetiresPc
  by_cases hcond : op.cond (s.reg rs1) (s.reg rs2) = true
  · have hj := jump_to_eq σ (s.pc + imm.signExtend 64) hz (ht hcond)
    refine ⟨{ σ with regs := σ.regs.insert Register.nextPC (s.pc + imm.signExtend 64) }, ?_,
      ?_, ?_, rfl⟩
    · cases op <;> simp [BOp.cond, BitVec.slt, BitVec.ult] at hcond <;>
        simp [execute_BTYPE, sailBOp, rX_bits_eq σ s h, bind, EStateM.bind, pure, EStateM.pure,
          readReg_eq hpc.1, sign_extend, Sail.BitVec.signExtend, hj, zopz0zI_s, zopz0zKzJ_s,
          zopz0zI_u, zopz0zKzJ_u, BitVec.toNatInt, hcond]
    · simp only [exec, sem, Sem.run, Sem.jumpTo, Sem.apply, Term.eval, Term.eval_pcPlus, hcond,
        ht hcond, ite_true]
      exact agrees_insert_other h nextPC_ne_xreg _
    · simp only [exec, sem, Sem.run, Sem.jumpTo, Sem.apply, Term.eval, Term.eval_pcPlus, hcond,
        ht hcond, ite_true, State.setPc]; simp
  · refine ⟨σ, ?_, ?_, ?_, rfl⟩
    · cases op <;> simp [BOp.cond, BitVec.slt, BitVec.ult] at hcond <;>
        simp [execute_BTYPE, sailBOp, rX_bits_eq σ s h, bind, EStateM.bind, pure, EStateM.pure,
          zopz0zI_s, zopz0zKzJ_s, zopz0zI_u, zopz0zKzJ_u, BitVec.toNatInt, hcond]
      all_goals (rw [if_neg (by omega)]; rfl)
    · simp only [exec, sem, Sem.run, Sem.apply, Term.eval, hcond, Bool.false_eq_true, ite_false]
      exact h
    · simp only [exec, sem, Sem.run, Sem.apply, Term.eval, hcond, Bool.false_eq_true, ite_false,
        State.nextPc]; exact hpc.2

end RvLift.SailBridge
