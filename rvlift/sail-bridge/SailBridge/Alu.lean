import SailBridge.Rtype

/-!
# A retiring register write against Sail

`Retires run σ t`: Sail's run retires from `σ` into a state holding the integer registers of
the specification state `t`, with memory and the other Sail registers unchanged.
`retire_agrees` is the step every class that writes one integer register uses. The ALU
classes and control flow get their agreement from `derive_sem` (`SailBridge.DeriveRun`);
the M extension's is in `SailBridge.Mul`.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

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

theorem lo32_eq (x : BitVec 64) : Sail.BitVec.extractLsb x 31 0 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat]

/-- Sail retires from `σ` into a state holding the registers of `t`, with memory and the
other Sail registers unchanged. -/
def Retires (run : SailM ExecutionResult) (σ : SState) (t : State) : Prop :=
  ∃ σ', seq run σ = .ok RETIRE_SUCCESS σ' ∧ Agrees σ' t ∧ σ'.mem = σ.mem ∧
    ∀ r', (∀ j, r' ≠ xreg j) → σ'.regs.get? r' = σ.regs.get? r'

end RvLift.SailBridge
