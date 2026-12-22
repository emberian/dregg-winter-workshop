import SailBridge.Alu
import SailBridge.Free

/-!
# The pc against Sail

Sail's `step` sets `nextPC := PC + 4` before executing a 32-bit instruction and `PC + 2` before a
compressed one, a jump or taken branch overwrites `nextPC` (`jump_to` → `set_next_pc`), and `step`
then moves `nextPC` into `PC`. `PcAgrees σ s len` is that pre-execute state: `PC = s.pc`,
`nextPC = s.pc + len`; `RetiresPc` concludes `nextPC = (execLen len i s).pc`.

Sail's `jump_to` asserts that a target's bit 0 is clear, and traps on bit 1 only when the
compressed extension Zca is disabled. This model's configuration supports Zca, so it is enabled
exactly when `misa.C = 1`: `ZcaOn σ`, from `zcaOn_of_misa`, a fact of a region (`misa` is a
constant of a guest that never writes it). JALR also updates the Zicfilp landing-pad state;
the configuration does not support Zicfilp, and `landingPadsOff` proves it off for every state.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

def PcAgrees (σ : SState) (s : State) (len : Word) : Prop :=
  σ.regs.get? Register.PC = some s.pc ∧ σ.regs.get? Register.nextPC = some (s.pc + len)

/-- Compressed instructions are enabled in `σ`. -/
def ZcaOn (σ : SState) : Prop := seq (currentlyEnabled .Ext_Zca) σ = .ok true σ
def LandingPadsOff (σ : SState) : Prop := seq (currentlyEnabled .Ext_Zicfilp) σ = .ok false σ

theorem zcaOn_of_misa {σ : SState} {m : BitVec 64} (h : σ.regs.get? Register.misa = some m)
    (hC : _get_Misa_C m = 1#1) : ZcaOn σ := by
  simp [ZcaOn, currentlyEnabled, hartSupports, andM, toBool, Sail.ArchSem.FreeM.bind, seq_bind, seq_freeBind, seq_pure, bind,
    EStateM.bind, pure, EStateM.pure, readReg_eq h, hC, LeanRV64D.not]

theorem landingPadsOff (σ : SState) : LandingPadsOff σ := by
  simp [LandingPadsOff, currentlyEnabled, hartSupports, andM, toBool, Sail.ArchSem.FreeM.bind, seq_bind, seq_freeBind, seq_pure,
    bind, EStateM.bind, pure, EStateM.pure]

theorem nextPC_ne_xreg : ∀ j, Register.nextPC ≠ xreg j := by decide
theorem PC_ne_xreg : ∀ j, Register.PC ≠ xreg j := by decide

/-- Every Sail register but `nextPC` and the integer registers is the same in `σ'` as in `σ`: what
a region states about its CSRs survives an instruction. -/
def Frame (σ σ' : SState) : Prop :=
  ∀ r : Register, r ≠ Register.nextPC → (∀ j, r ≠ xreg j) → σ'.regs.get? r = σ.regs.get? r

theorem frame_insert_nextPC (σ : SState) (t : BitVec 64) :
    Frame σ { σ with regs := σ.regs.insert Register.nextPC t } := by
  intro r hr _
  have : (Register.nextPC == r) = false := by simpa using Ne.symm hr
  simp [Std.ExtDHashMap.get?_insert, this]

/-- Sail retires into a state holding `t`'s registers with `nextPC = t.pc`, memory and every other
Sail register unchanged. -/
def RetiresPc (run : SailM ExecutionResult) (σ : SState) (t : State) : Prop :=
  ∃ σ', seq run σ = .ok RETIRE_SUCCESS σ' ∧ Agrees σ' t ∧
    σ'.regs.get? Register.nextPC = some t.pc ∧ σ'.mem = σ.mem ∧ Frame σ σ'

/-- The classes that do not touch the pc continue at `pc + len`, which is Sail's `nextPC`. -/
theorem retiresPc_of_retires {run : SailM ExecutionResult} {σ : SState} {s t : State} {len : Word}
    (hr : Retires run σ t) (hpc : PcAgrees σ s len) (ht : t.pc = s.pc + len) : RetiresPc run σ t := by
  obtain ⟨σ', h1, h2, h3, h4⟩ := hr
  exact ⟨σ', h1, h2, by rw [h4 _ nextPC_ne_xreg, hpc.2, ht], h3, fun r _ hx => h4 r hx⟩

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

theorem access_even {t : BitVec 64} (ht : aligned2 t = true) : Sail.BitVec.access t 0 = 0#1 := by
  have h2 : t.toNat % 2 = 0 := by
    simp only [aligned2, beq_iff_eq] at ht
    have := congrArg BitVec.toNat ht
    simpa [BitVec.extractLsb'_toNat] using this
  simp only [Sail.BitVec.access]
  rw [getElem!_pos _ _ (by decide)]
  simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit]
  rw [show (t.toNat % 2 == 1) = false by rw [beq_eq_false_iff_ne]; omega]; rfl

/-- Sail's `jump_to` an even target, with Zca on: `nextPC := target`, retire. -/
theorem jump_to_eq (σ : SState) (t : BitVec 64) (hz : ZcaOn σ) (ht : aligned2 t = true) :
    seq (jump_to t) σ = .ok (.Retire_Success ()) { σ with regs := σ.regs.insert Register.nextPC t } := by
  have h0 := access_even ht
  simp only [ZcaOn] at hz
  cases h1 : bit_to_bool (Sail.BitVec.access t 1) <;>
  simp [jump_to, ext_control_check_pc, SailME.run, Sail.ArchSem.PreSail.PreSailME.run, h0, h1,
    sail_assert, Sail.ArchSem.PreSail.sail_assert, bool_bit_backwards, andM, toBool,
    hz, LeanRV64D.not, liftM, monadLift, MonadLift.monadLift,
    Sail.ArchSem.PreSail.instMonadLiftPreSailMPreSailME, Sail.ArchSem.PreSail.instMonadLiftPreSailMPreSailME.lift,
    bind, Sail.ArchSem.FreeM.bind, pure, set_next_pc, writeReg, Sail.ArchSem.PreSail.writeReg, seq_bind, seq_freeBind, seq_pure, seq_impure_regWrite,
    writeReg_eq, EStateM.bind, EStateM.pure, redirect_callback, sail_branch_announce, RETIRE_SUCCESS,
    Free.bind_assoc, Free.run_bind_lift]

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
      (jumpState σ rd link t).mem = σ.mem ∧ Frame σ (jumpState σ rd link t) := by
  refine ⟨fun j hj => ?_, ?_, ?_, fun r hr hx => ?_⟩
  · rw [hu]; exact agrees_setX _ s (agrees_insert_other h nextPC_ne_xreg _) rd link j hj
  · rw [jumpState, setX_other _ _ _ _ nextPC_ne_xreg, hpc]; simp
  · simp only [jumpState, setX]; split <;> rfl
  · rw [jumpState, setX_other _ _ _ _ hx]; exact frame_insert_nextPC σ t r hr hx

theorem update_zero (t : BitVec 64) : Sail.BitVec.update t 0 0#1 = t &&& ~~~1 := by
  have e1 : ~~~((BitVec.allOnes 1).zeroExtend 64 <<< 0) = (~~~1 : BitVec 64) := by decide
  have e2 : ((0#1).zeroExtend 64 <<< 0) = (0 : BitVec 64) := by decide
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange', e1, e2, BitVec.and_comm]
  exact BitVec.or_zero

theorem update_elp_state_eq (σ : SState) (hl : LandingPadsOff σ) (rs1 : regidx) :
    seq (update_elp_state rs1) σ = .ok () σ := by
  simp only [LandingPadsOff] at hl
  simp [update_elp_state, seq_freeBind, seq_ite, seq_pure, hl, bind, EStateM.bind, pure, EStateM.pure]

end RvLift.SailBridge
