import LeanRV64D.InstsEnd
import RvLift.Isa.Exec

/-!
# RvLift.Isa against the Sail RISC-V model (LeanRV64D)

The registers: `Agrees` says that a Sail state's `x1 … x31` hold the specification state's.
Under it Sail's `rX_bits` reads what `State.reg` does (`rX_bits_eq`), and its `wX_bits` writes
one register and keeps the rest (`wX_bits_eq`, `agrees_setX`), a write to `x0` changing
nothing. `seq` runs a term of the export's free monad on such a state. The instruction
classes are derived over these in the `Derive*` modules.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

/-- The model's state under lean-sail's sequential interpreter of the ArchSem effects
(`Sail.ArchSem.interpretSailEffects`): registers, byte memory, cycle count, output. -/
abbrev SState := Sail.ArchSem.SequentialState RegisterType

/-- A Sail action, run by the sequential interpreter. The model's `SailM` is the free monad
of ArchSem's instruction effects; every statement about a Sail run in this bridge is about
its sequential interpretation. -/
abbrev seq {α : Type} (m : SailM α) : EStateM (Sail.Error exception) SState α :=
  Sail.ArchSem.interpretSailEffects m

theorem seq_pure {α : Type} (a : α) : seq (Sail.ArchSem.FreeM.pure a : SailM α) = pure a := rfl

/-- The interpreter is a monad morphism. -/
theorem seq_freeBind {α β : Type} (x : SailM α) (f : α → SailM β) :
    seq (Sail.ArchSem.FreeM.bind x f) = seq x >>= fun a => seq (f a) := by
  induction x with
  | pure a => exact (pure_bind _ _).symm
  | impure op cont ih =>
    simp only [seq, Sail.ArchSem.interpretSailEffects, Sail.ArchSem.FreeM.bind,
      Sail.ArchSem.FreeM.liftM, bind_assoc] at ih ⊢
    congr 1; funext r; exact ih r

theorem seq_bind {α β : Type} (x : SailM α) (f : α → SailM β) :
    seq (x >>= f) = seq x >>= fun a => seq (f a) := seq_freeBind x f

theorem seq_ite {α : Type} (P : Prop) [Decidable P] (a b : SailM α) :
    seq (if P then a else b) = if P then seq a else seq b := by
  split <;> rfl

theorem readReg_eq {σ : SState} {r : Register} {v : RegisterType r} (h : σ.regs.get? r = some v) :
    seq (readReg r) σ = .ok v σ := by
  simp [seq, Sail.ArchSem.interpretSailEffects, readReg, Sail.ArchSem.PreSail.readReg,
    Sail.ArchSem.FreeM.liftM, Sail.ArchSem.interpretInstructionEffect, h, bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]

theorem writeReg_eq (σ : SState) (r : Register) (v : RegisterType r) :
    seq (writeReg r v) σ = .ok () { σ with regs := σ.regs.insert r v } := by
  simp [seq, Sail.ArchSem.interpretSailEffects, writeReg, Sail.ArchSem.PreSail.writeReg,
    Sail.ArchSem.FreeM.liftM, Sail.ArchSem.interpretInstructionEffect, bind, EStateM.bind,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure]

/-- A register-write effect, interpreted: the register is updated and the continuation runs. -/
theorem seq_impure_regWrite {α : Type} (r : Register) (v : RegisterType r) {k}
    (σ : SState) :
    seq (Sail.ArchSem.FreeM.impure (α := α) (.inl (.ok (.regWrite r none v))) k) σ =
      seq (k ()) { σ with regs := σ.regs.insert r v } := by
  simp [seq, Sail.ArchSem.interpretSailEffects, Sail.ArchSem.FreeM.liftM,
    Sail.ArchSem.interpretInstructionEffect, bind, EStateM.bind, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet]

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
    seq (rX_bits (regidx.Regidx (rbits r))) σ = EStateM.Result.ok (s.reg r) σ := by
  fin32_cases r
  · rfl
  all_goals
    rename_i hn
    have hk := h ⟨_, hn⟩ fun e => Nat.succ_ne_zero _ (congrArg Fin.val e)
    simp only [getX, xreg, Option.map_eq_some_iff] at hk
    obtain ⟨v, hv, hc⟩ := hk
    replace hc := show v = _ from hc
    subst hc
    simp [rX_bits, rX, State.reg, rbits, BitVec.toNatInt, readReg_eq hv, regval_from_reg,
      bind, EStateM.bind, seq_freeBind, seq_pure, pure, EStateM.pure]

/-- Sail's state after writing `x_r` (nothing for `x0`). -/
def setX (σ : SState) (r : Reg) (v : BitVec 64) : SState :=
  if r = 0 then σ else { σ with regs := σ.regs.insert (xreg r) (cast (xreg_type r).symm v) }

theorem wX_bits_eq (σ : SState) (r : Reg) (v : BitVec 64) :
    seq (wX_bits (regidx.Regidx (rbits r)) v) σ = EStateM.Result.ok () (setX σ r v) := by
  fin32_cases r
  · rfl
  all_goals
    simp [wX_bits, wX, setX, xreg, rbits, BitVec.toNatInt, seq_freeBind, seq_pure,
      writeReg_eq, regval_into_reg, xreg_write_callback, bind, EStateM.bind, pure,
      EStateM.pure] <;> rfl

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

end RvLift.SailBridge
