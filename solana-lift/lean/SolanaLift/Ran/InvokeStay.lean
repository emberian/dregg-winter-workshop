-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvLeaf
import Svm.Proof.Exec.Regions

/-!
# What an invocation is made of leaves the registers alone

Each step of a call that invokes another program but the last keeps the caller's registers, its program counter and its frames (`Regs`).
-/

namespace Svm.Sys
open Svm

set_option autoImplicit false

/-- The registers, the program counter and the frames are these. -/
def Regs (pc : Nat) (fr : List Frame) (rg : Vector U64 16) : SysState → Prop := fun s => s.vm.pc = pc ∧ s.vm.frames = fr ∧ s.vm.reg = rg

variable (pc : Nat) (fr : List Frame) (rg : Vector U64 16)

@[inv] theorem modifyCtx_stay (f : InvokeCtx → InvokeCtx) : Inv (Regs pc fr rg) (modifyCtx f) := by
  unfold modifyCtx
  exact Inv.modify fun s hs => hs
@[inv] theorem setMem_stay (m : Memory) : Inv (Regs pc fr rg) (setMem m) := by
  unfold setMem
  exact Inv.modify fun s hs => hs

derive_inv_for (Regs pc fr rg) stay charge
derive_inv_for (Regs pc fr rg) stay getCtx
derive_inv_for (Regs pc fr rg) stay getMem
derive_inv_for (Regs pc fr rg) stay checkAlign
derive_inv_for (Regs pc fr rg) stay finishTranslate
derive_inv_for (Regs pc fr rg) stay ld
derive_inv_for (Regs pc fr rg) stay touchSt
derive_inv_for (Regs pc fr rg) stay st
derive_inv_for (Regs pc fr rg) stay sliceLd
derive_inv_for (Regs pc fr rg) stay sliceSt
derive_inv_for (Regs pc fr rg) stay translateMut
derive_inv_for (Regs pc fr rg) stay readBytes
derive_inv_for (Regs pc fr rg) stay readSlice
derive_inv_for (Regs pc fr rg) stay writeBytes
derive_inv_for (Regs pc fr rg) stay writeSlice
derive_inv_for (Regs pc fr rg) stay readSliceDescs
derive_inv_for (Regs pc fr rg) stay readDescBytes
derive_inv_for (Regs pc fr rg) stay pubkeyOf
derive_inv_for (Regs pc fr rg) stay readPubkey
derive_inv_for (Regs pc fr rg) stay liftTxn
derive_inv_for (Regs pc fr rg) stay loadU64
derive_inv_for (Regs pc fr rg) stay storeU64
derive_inv_for (Regs pc fr rg) stay translateInstruction
derive_inv_for (Regs pc fr rg) stay translateSigners
derive_inv_for (Regs pc fr rg) stay readSerialized
derive_inv_for (Regs pc fr rg) stay writeSerialized
derive_inv_for (Regs pc fr rg) stay zeroSerialized
derive_inv_for (Regs pc fr rg) stay translateCallerAccount
derive_inv_for (Regs pc fr rg) stay translateAccounts
derive_inv_for (Regs pc fr rg) stay updateCalleeAccount
derive_inv_for (Regs pc fr rg) stay updateCallerAccount
derive_inv_for (Regs pc fr rg) stay updateCallerRegion
end Svm.Sys

