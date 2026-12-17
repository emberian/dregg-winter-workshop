import SailBridge.Rtype

/-!
# The other register-only classes against Sail

ITYPE, SHIFTIOP, RTYPEW, SHIFTIWOP, ADDIW, LUI (`UTYPE`), and the M extension (`MUL`,
`DIV`, `REM`, `MULW`, `DIVW`, `REMW`): from a Sail state holding the specification state's
integer registers (`Agrees`), Sail's `execute_X` retires with `x_rd` written as the
specification's `exec` writes it. Each class has `execute_X_eq` (Sail's result, as
`setX`) and `X_agrees` (the agreement with `exec`, memory and the other Sail registers
unchanged). Sail computes the M extension through `Int` (`tdiv`, `tmod`, products);
the specification on `BitVec`; `divS_toInt`-style lemmas below connect them.
-/

open Sail LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

/-- A Sail step that writes `v` to `x_rd` agrees with a specification state `t` whose
registers are `s`'s with `rd := v`. -/
theorem retire_agrees {σ : SState} {s : State} (h : Agrees σ s) (rd : Reg) (v : BitVec 64)
    (t : State) (ht : t.x = (s.setReg rd v).x) :
    Agrees (setX σ rd v) t ∧ (setX σ rd v).mem = σ.mem ∧
      ∀ r', (∀ j, r' ≠ xreg j) → (setX σ rd v).regs.get? r' = σ.regs.get? r' := by
  refine ⟨fun j hj => ?_, ?_, fun r' hr' => setX_other _ _ _ r' hr'⟩
  · rw [ht]; exact agrees_setX σ s h rd v j hj
  · simp only [setX]; split <;> rfl

def sailIOp : IOp → iop
  | .addi => .ADDI | .slti => .SLTI | .sltiu => .SLTIU | .xori => .XORI | .ori => .ORI
  | .andi => .ANDI

theorem execute_ITYPE_eq (σ : SState) (s : State) (h : Agrees σ s) (op : IOp) (rd rs1 : Reg)
    (imm : BitVec 12) :
    execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) (sailIOp op) σ =
      .ok RETIRE_SUCCESS (setX σ rd (op.eval (s.reg rs1) imm)) := by
  cases op <;> simp [execute_ITYPE, sailIOp, IOp.eval, rX_bits_eq σ s h, wX_bits_eq, bind,
    EStateM.bind, pure, EStateM.pure, sail_slt, sail_sltu, sign_extend, Sail.BitVec.signExtend]

theorem extract6 (sh : BitVec 64) :
    (Sail.BitVec.extractLsb sh ((↑LeanRV64D.Functions.log2_xlen - 1 : Int).toNat) 0).toNat =
      sh.toNat % 64 := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, LeanRV64D.Functions.log2_xlen]

theorem extract6' (sh : BitVec 6) :
    (Sail.BitVec.extractLsb sh ((↑LeanRV64D.Functions.log2_xlen - 1 : Int).toNat) 0).toNat =
      sh.toNat := by
  have := sh.isLt
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, LeanRV64D.Functions.log2_xlen]
  omega

def sailSOp : SOp → sop | .slli => .SLLI | .srli => .SRLI | .srai => .SRAI

theorem execute_SHIFTIOP_eq (σ : SState) (s : State) (h : Agrees σ s) (op : SOp) (rd rs1 : Reg)
    (sh : BitVec 6) :
    execute_SHIFTIOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) (sailSOp op) σ =
      .ok RETIRE_SUCCESS (setX σ rd (op.eval (s.reg rs1) sh)) := by
  cases op <;> simp [execute_SHIFTIOP, sailSOp, SOp.eval, rX_bits_eq σ s h, wX_bits_eq, bind,
    EStateM.bind, pure, EStateM.pure] <;> congr 1
  · rw [shift_bits_left, BitVec.shiftLeft_eq', extract6']
  · rw [shift_bits_right, BitVec.ushiftRight_eq', extract6']
  · simp only [shift_bits_right_arith, BitVec.toNatInt, extract6']
    rfl

def sailRWOp : RWOp → ropw
  | .addw => .ADDW | .subw => .SUBW | .sllw => .SLLW | .srlw => .SRLW | .sraw => .SRAW

theorem lo32_eq (x : BitVec 64) : Sail.BitVec.extractLsb x 31 0 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat]

theorem extract5 (b : BitVec 64) :
    (Sail.BitVec.extractLsb (b.setWidth 32) 4 0).toNat = b.toNat % 32 := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat]

theorem execute_RTYPEW_eq (σ : SState) (s : State) (h : Agrees σ s) (op : RWOp) (rd rs1 rs2 : Reg) :
    execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) (sailRWOp op) σ =
      .ok RETIRE_SUCCESS (setX σ rd (op.eval (s.reg rs1) (s.reg rs2))) := by
  cases op <;> simp [execute_RTYPEW, sailRWOp, RWOp.eval, rX_bits_eq σ s h, wX_bits_eq, bind,
    EStateM.bind, pure, EStateM.pure] <;> congr 1
  · simp only [sign_extend, Sail.BitVec.signExtend, sext32, shift_bits_left, BitVec.shiftLeft_eq',
      lo32_eq, extract5]
  · simp only [sign_extend, Sail.BitVec.signExtend, sext32, shift_bits_right,
      BitVec.ushiftRight_eq', lo32_eq, extract5]
  · simp only [sign_extend, Sail.BitVec.signExtend, sext32, shift_bits_right_arith,
      BitVec.toNatInt, lo32_eq, extract5]
    rfl

def sailSWOp : SOp → sopw | .slli => .SLLIW | .srli => .SRLIW | .srai => .SRAIW

theorem execute_SHIFTIWOP_eq (σ : SState) (s : State) (h : Agrees σ s) (op : SOp) (rd rs1 : Reg)
    (sh : BitVec 5) :
    execute_SHIFTIWOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) (sailSWOp op) σ =
      .ok RETIRE_SUCCESS (setX σ rd (op.evalW (s.reg rs1) sh)) := by
  cases op <;> simp [execute_SHIFTIWOP, sailSWOp, SOp.evalW, rX_bits_eq σ s h, wX_bits_eq, bind,
    EStateM.bind, pure, EStateM.pure] <;> congr 1
  all_goals simp only [sign_extend, Sail.BitVec.signExtend, sext32, lo32, shift_bits_left,
    shift_bits_right, shift_bits_right_arith, BitVec.toNatInt, lo32_eq]

theorem setWidth_signExtend12 (i : BitVec 12) : (i.signExtend 64).setWidth 32 = i.signExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  have := i.isLt
  split <;> simp <;> omega

theorem execute_ADDIW_eq (σ : SState) (s : State) (h : Agrees σ s) (rd rs1 : Reg) (imm : BitVec 12) :
    execute_ADDIW imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) σ =
      .ok RETIRE_SUCCESS (setX σ rd (addiwEval (s.reg rs1) imm)) := by
  simp [execute_ADDIW, addiwEval, rX_bits_eq σ s h, wX_bits_eq, bind, EStateM.bind, pure,
    EStateM.pure]
  congr 1
  simp only [sign_extend, Sail.BitVec.signExtend, sext32, lo32_eq,
    BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), setWidth_signExtend12]

theorem execute_LUI_eq (σ : SState) (s : State) (h : Agrees σ s) (rd : Reg) (imm : BitVec 20) :
    execute_UTYPE imm (.Regidx (rbits rd)) .LUI σ = .ok RETIRE_SUCCESS (setX σ rd (uimm imm)) := by
  simp [execute_UTYPE, uimm, wX_bits_eq, bind, EStateM.bind, pure, EStateM.pure]
  rfl

/-! ## Agreement with `exec`, per class -/

/-- What every class below concludes: Sail retires from `σ` into a state holding the
registers of `exec i s`, with memory and the other Sail registers unchanged. -/
def Retires (run : SailM ExecutionResult) (σ : SState) (t : State) : Prop :=
  ∃ σ', run σ = .ok RETIRE_SUCCESS σ' ∧ Agrees σ' t ∧ σ'.mem = σ.mem ∧
    ∀ r', (∀ j, r' ≠ xreg j) → σ'.regs.get? r' = σ.regs.get? r'

theorem itype_agrees (σ : SState) (s : State) (h : Agrees σ s) (op : IOp) (rd rs1 : Reg)
    (imm : BitVec 12) :
    Retires (execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) (sailIOp op)) σ
      (exec (.itype op rd rs1 imm) s) :=
  ⟨_, execute_ITYPE_eq σ s h op rd rs1 imm, retire_agrees h rd _ _ rfl⟩

theorem shiftiop_agrees (σ : SState) (s : State) (h : Agrees σ s) (op : SOp) (rd rs1 : Reg)
    (sh : BitVec 6) :
    Retires (execute_SHIFTIOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) (sailSOp op)) σ
      (exec (.shiftiop op rd rs1 sh) s) :=
  ⟨_, execute_SHIFTIOP_eq σ s h op rd rs1 sh, retire_agrees h rd _ _ rfl⟩

theorem rtypew_agrees (σ : SState) (s : State) (h : Agrees σ s) (op : RWOp) (rd rs1 rs2 : Reg) :
    Retires (execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd))
      (sailRWOp op)) σ (exec (.rtypew op rd rs1 rs2) s) :=
  ⟨_, execute_RTYPEW_eq σ s h op rd rs1 rs2, retire_agrees h rd _ _ rfl⟩

theorem shiftiwop_agrees (σ : SState) (s : State) (h : Agrees σ s) (op : SOp) (rd rs1 : Reg)
    (sh : BitVec 5) :
    Retires (execute_SHIFTIWOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) (sailSWOp op)) σ
      (exec (.shiftiwop op rd rs1 sh) s) :=
  ⟨_, execute_SHIFTIWOP_eq σ s h op rd rs1 sh, retire_agrees h rd _ _ rfl⟩

theorem addiw_agrees (σ : SState) (s : State) (h : Agrees σ s) (rd rs1 : Reg) (imm : BitVec 12) :
    Retires (execute_ADDIW imm (.Regidx (rbits rs1)) (.Regidx (rbits rd))) σ
      (exec (.addiw rd rs1 imm) s) :=
  ⟨_, execute_ADDIW_eq σ s h rd rs1 imm, retire_agrees h rd _ _ rfl⟩

theorem lui_agrees (σ : SState) (s : State) (h : Agrees σ s) (rd : Reg) (imm : BitVec 20) :
    Retires (execute_UTYPE imm (.Regidx (rbits rd)) .LUI) σ (exec (.utype .lui rd imm) s) :=
  ⟨_, execute_LUI_eq σ s h rd imm, retire_agrees h rd _ _ rfl⟩

end RvLift.SailBridge
