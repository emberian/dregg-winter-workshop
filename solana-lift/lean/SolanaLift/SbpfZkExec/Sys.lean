-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.SysMem
import SolanaLift.SbpfZkExec.SysText
import SolanaLift.SbpfZkExec.SysVars

/-!
# The built-in syscalls of the word machine are the reference handler's

`builtinSys_refines`: where `builtinSys` continues, `solanaBuiltinSyscallHandler` continues in a
related state.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

theorem ite_some {α : Type} {p : Prop} [Decidable p] {a b : Option α} {x : α}
    (h : (if p then a else b) = some x) : (p ∧ a = some x) ∨ (¬ p ∧ b = some x) := by
  by_cases hp : p
  · exact .inl ⟨hp, by simpa only [hp, ↓reduceIte] using h⟩
  · exact .inr ⟨hp, by simpa only [hp, ↓reduceIte] using h⟩

theorem builtinSys_refines {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {sc : SbpfWordSem.SysCfg}
    {c : SvmSyscalls.SyscallCfg} (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c) :
    SysRel cfg ro (SbpfWordSem.builtinSys cfg sc ro) (SvmSyscalls.solanaBuiltinSyscallHandler c) := by
  intro h s s' st hrel hs
  unfold SbpfWordSem.builtinSys at hs
  rcases ite_some hs with ⟨-, hs⟩ | ⟨-, hs⟩
  · cases hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact logText_refines hok hgaps hframe hrel hs
  rcases ite_some hs with ⟨rfl | rfl, hs⟩ | ⟨-, hs⟩
  · exact log64_refines hok hrel hs
  · exact logUnits_refines hok hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact memcpy_refines hok hgaps hframe hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact memmove_refines hok hgaps hframe hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact memset_refines hok hgaps hframe hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact memcmp_refines hok hgaps hframe hsc hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact logKey_refines hok hgaps hframe hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact logData_refines hok hgaps hframe hsc hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact stackHeight_refines hok hsc hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact setRet_refines hok hgaps hframe hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact getRet_refines hok hgaps hframe hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact hash_refines hok hgaps hframe hsc hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact rent_refines hok hgaps hframe hsc hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact clock_refines hok hgaps hframe hsc hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact getVar_refines hok hgaps hframe hsc hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact createPda_refines hok hgaps hframe hsc hrel hs
  rcases ite_some hs with ⟨rfl, hs⟩ | ⟨-, hs⟩
  · exact findPda_refines hok hgaps hframe hsc hrel hs
  cases hs

end SolanaLift.SbpfZkExec
