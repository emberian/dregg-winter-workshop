import LeanRV64D.InstsEnd
import RvLift.Isa.Exec

/-!
# RvLift.Isa against the Sail RISC-V model (LeanRV64D)

The register-register ALU class (Sail `RTYPE`: ADD SUB SLL SLT SLTU XOR SRL SRA OR AND):
`execute_RTYPE` of the Lean export of the official Sail model and `RvLift.Isa.exec` of
`.rtype` agree on the integer registers, for every Sail state whose `x1 … x31` hold the
specification state's registers. Sail's `execute` leaves the pc to its `step` (which sets
`nextPC := PC + 4` before executing a non-control-flow instruction), so the pc is not part
of this statement.
-/

open Sail LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

abbrev SState := PreSail.SequentialState RegisterType trivialChoiceSource

/-- Sail's register for `x1 … x31` (`x0` has none: Sail reads it as zero). -/
def xreg : Fin 32 → Register
  | ⟨0, _⟩ => .x1
  | ⟨1, _⟩ => .x1
  | ⟨2, _⟩ => .x2
  | ⟨3, _⟩ => .x3
  | ⟨4, _⟩ => .x4
  | ⟨5, _⟩ => .x5
  | ⟨6, _⟩ => .x6
  | ⟨7, _⟩ => .x7
  | ⟨8, _⟩ => .x8
  | ⟨9, _⟩ => .x9
  | ⟨10, _⟩ => .x10
  | ⟨11, _⟩ => .x11
  | ⟨12, _⟩ => .x12
  | ⟨13, _⟩ => .x13
  | ⟨14, _⟩ => .x14
  | ⟨15, _⟩ => .x15
  | ⟨16, _⟩ => .x16
  | ⟨17, _⟩ => .x17
  | ⟨18, _⟩ => .x18
  | ⟨19, _⟩ => .x19
  | ⟨20, _⟩ => .x20
  | ⟨21, _⟩ => .x21
  | ⟨22, _⟩ => .x22
  | ⟨23, _⟩ => .x23
  | ⟨24, _⟩ => .x24
  | ⟨25, _⟩ => .x25
  | ⟨26, _⟩ => .x26
  | ⟨27, _⟩ => .x27
  | ⟨28, _⟩ => .x28
  | ⟨29, _⟩ => .x29
  | ⟨30, _⟩ => .x30
  | ⟨31, _⟩ => .x31
  | ⟨_ + 32, h⟩ => absurd h (by omega)

/-- Split a goal over `j : Fin 32` into its 32 values. -/
macro "fin32_cases " j:ident : tactic =>
  `(tactic| (rcases $j:ident with ⟨_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n, hn⟩; rotate_left 32; (exact absurd hn (by omega))))

theorem xreg_type (j : Fin 32) : RegisterType (xreg j) = BitVec 64 := by
  fin32_cases j
  all_goals rfl

/-- The value of `x_j` in a Sail state, if present. -/
def getX (σ : SState) (j : Fin 32) : Option (BitVec 64) :=
  (σ.regs.get? (xreg j)).map (cast (xreg_type j))

/-- `σ` holds the integer registers of `s`. -/
def Agrees (σ : SState) (s : State) : Prop := ∀ j : Fin 32, j ≠ 0 → getX σ j = some (s.x j)

theorem xreg_beq : ∀ j k : Fin 32, j ≠ 0 → k ≠ 0 → (xreg k == xreg j) = decide (k = j) := by
  decide

theorem rX_bits_eq (σ : SState) (s : State) (h : Agrees σ s) (r : Reg) :
    rX_bits (regidx.Regidx (rbits r)) σ = EStateM.Result.ok (s.reg r) σ := by
  match r with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    have hk := h ⟨1, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 1 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨2, _⟩ =>
    have hk := h ⟨2, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 2 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨3, _⟩ =>
    have hk := h ⟨3, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 3 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨4, _⟩ =>
    have hk := h ⟨4, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 4 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨5, _⟩ =>
    have hk := h ⟨5, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 5 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨6, _⟩ =>
    have hk := h ⟨6, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 6 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨7, _⟩ =>
    have hk := h ⟨7, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 7 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨8, _⟩ =>
    have hk := h ⟨8, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 8 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨9, _⟩ =>
    have hk := h ⟨9, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 9 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨10, _⟩ =>
    have hk := h ⟨10, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 10 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨11, _⟩ =>
    have hk := h ⟨11, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 11 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨12, _⟩ =>
    have hk := h ⟨12, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 12 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨13, _⟩ =>
    have hk := h ⟨13, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 13 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨14, _⟩ =>
    have hk := h ⟨14, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 14 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨15, _⟩ =>
    have hk := h ⟨15, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 15 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨16, _⟩ =>
    have hk := h ⟨16, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 16 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨17, _⟩ =>
    have hk := h ⟨17, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 17 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨18, _⟩ =>
    have hk := h ⟨18, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 18 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨19, _⟩ =>
    have hk := h ⟨19, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 19 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨20, _⟩ =>
    have hk := h ⟨20, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 20 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨21, _⟩ =>
    have hk := h ⟨21, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 21 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨22, _⟩ =>
    have hk := h ⟨22, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 22 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨23, _⟩ =>
    have hk := h ⟨23, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 23 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨24, _⟩ =>
    have hk := h ⟨24, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 24 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨25, _⟩ =>
    have hk := h ⟨25, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 25 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨26, _⟩ =>
    have hk := h ⟨26, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 26 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨27, _⟩ =>
    have hk := h ⟨27, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 27 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨28, _⟩ =>
    have hk := h ⟨28, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 28 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨29, _⟩ =>
    have hk := h ⟨29, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 29 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨30, _⟩ =>
    have hk := h ⟨30, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 30 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨31, _⟩ =>
    have hk := h ⟨31, by decide⟩ (by decide)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    have hc' : v = s.x 31 := hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, PreSail.readReg, hv, hc',
      regval_from_reg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
      EStateM.pure]
  | ⟨_ + 32, h⟩ => exact absurd h (by omega)

/-- Sail's state after writing `x_r` (nothing for `x0`). -/
def setX (σ : SState) (r : Reg) (v : BitVec 64) : SState :=
  if r = 0 then σ else { σ with regs := σ.regs.insert (xreg r) (cast (xreg_type r).symm v) }

theorem wX_bits_eq (σ : SState) (r : Reg) (v : BitVec 64) :
    wX_bits (regidx.Regidx (rbits r)) v σ = EStateM.Result.ok () (setX σ r v) := by
  match r with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨2, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨3, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨4, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨5, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨6, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨7, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨8, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨9, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨10, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨11, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨12, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨13, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨14, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨15, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨16, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨17, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨18, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨19, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨20, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨21, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨22, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨23, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨24, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨25, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨26, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨27, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨28, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨29, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨30, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨31, _⟩ =>
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, PreSail.writeReg, regval_into_reg,
      xreg_write_callback, reg_name_forwards, encdec_reg_forwards_matches, get_config_use_abi_names,
      xreg_full_write_callback, LeanRV64D.Functions.not, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  | ⟨_ + 32, h⟩ => exact absurd h (by omega)

/-- Writing `x_r` in Sail and in the specification keeps the two in agreement. -/
theorem agrees_setX (σ : SState) (s : State) (h : Agrees σ s) (r : Reg) (v : BitVec 64) :
    Agrees (setX σ r v) (s.setReg r v) := by
  intro j hj
  simp only [setX, State.setReg]
  by_cases hr : r = 0
  · simp only [hr, ite_true]; exact h j hj
  · simp only [hr, ite_false, getX]
    rw [Std.ExtDHashMap.get?_insert]
    have hb := xreg_beq j r hj hr
    by_cases hjr : r = j
    · subst hjr
      simp
    · have hjr' : ¬ j = r := fun e => hjr e.symm
      have := h j hj
      simp only [getX] at this
      simp [hb, hjr, hjr', this]

/-- A register write in Sail changes no other register and not memory. -/
theorem setX_other (σ : SState) (r : Reg) (v : BitVec 64) (r' : Register)
    (hr' : ∀ j, r' ≠ xreg j) : (setX σ r v).regs.get? r' = σ.regs.get? r' := by
  simp only [setX]
  split
  · rfl
  · simp only
    rw [Std.ExtDHashMap.get?_insert]
    have : (xreg r == r') = false := by simpa using (hr' r).symm
    simp [this]

def sailROp : ROp → rop
  | .add => .ADD | .sub => .SUB | .sll => .SLL | .slt => .SLT | .sltu => .SLTU
  | .xor => .XOR | .srl => .SRL | .sra => .SRA | .or => .OR | .and => .AND

theorem sail_slt (a b : BitVec 64) :
    zero_extend (m := 64) (bool_to_bit (zopz0zI_s a b)) = Isa.bit (a.slt b) := by
  have : zopz0zI_s a b = a.slt b := by
    simp only [zopz0zI_s, BitVec.slt]
  rw [this]; cases a.slt b <;> rfl

theorem sail_sltu (a b : BitVec 64) :
    zero_extend (m := 64) (bool_to_bit (zopz0zI_u a b)) = Isa.bit (a.ult b) := by
  have : zopz0zI_u a b = a.ult b := by
    simp only [zopz0zI_u, BitVec.ult, BitVec.toNatInt]
    simp
  rw [this]; cases a.ult b <;> rfl

theorem execute_RTYPE_eq (σ : SState) (s : State) (h : Agrees σ s) (op : ROp) (rd rs1 rs2 : Reg) :
    execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) (sailROp op) σ =
      .ok RETIRE_SUCCESS (setX σ rd (op.eval (s.reg rs1) (s.reg rs2))) := by
  cases op <;> simp [execute_RTYPE, sailROp, ROp.eval, rX_bits_eq σ s h, wX_bits_eq, bind,
    EStateM.bind, pure, EStateM.pure, sail_slt, sail_sltu]
  all_goals rfl

/-- The register-register ALU class against Sail: from a Sail state holding `s`'s integer
registers, `execute_RTYPE` retires and leaves a state that holds the integer registers of
`exec (.rtype op rd rs1 rs2) s`, with the same memory and every other Sail register as it
was. -/
theorem rtype_agrees (σ : SState) (s : State) (h : Agrees σ s) (op : ROp) (rd rs1 rs2 : Reg) :
    ∃ σ', execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd))
        (sailROp op) σ = .ok RETIRE_SUCCESS σ' ∧
      Agrees σ' (exec (.rtype op rd rs1 rs2) s) ∧ σ'.mem = σ.mem ∧
      ∀ r', (∀ j, r' ≠ xreg j) → σ'.regs.get? r' = σ.regs.get? r' := by
  refine ⟨_, execute_RTYPE_eq σ s h op rd rs1 rs2, agrees_setX σ s h rd _, ?_,
    fun r' hr' => setX_other _ _ _ r' hr'⟩
  simp only [setX]; split <;> rfl

end RvLift.SailBridge

