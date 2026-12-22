-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.Step
import SolanaLift.SbpfZkExec.Decode
import SolanaLift.SbpfZkExec.Init
import SolanaLift.SbpfZkExec.Sys

/-!
# The word machine refines trjitt's on every verified program

`verified_run_refines`: for a text `Trjitt.Sbpf.verifyProgramWithConfig` accepts, a run of
`PanZk.Zkvm.SbpfWordSem` on the text's slot words is a run of `Trjitt.Sbpf.runFuel` on the
verified program. `verified_builtin_run_refines` is the same with the built-in syscalls on both
sides, from the initial state `initSt`.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

/-- The configuration of a verified program, from the verifier's arguments. -/
theorem cfgRel_of_verify {cfg : SbpfWordSem.Cfg} {text : ByteArray} {entry : Nat}
    {tcfg : Sbpf.AgaveConfig} {prog : Sbpf.VerifiedProgram}
    (hv : Sbpf.verifyProgramWithConfig (ver cfg.ver) text entry tcfg = .ok prog)
    (hslots : cfg.numSlots.toNat = text.size / 8)
    (htext : tcfg.textVaddr.toBitVec = cfg.textVaddr)
    (hdepth : tcfg.maxCallDepth = SbpfWordSem.maxCallDepth)
    (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize)
    (hgaps : tcfg.enableStackFrameGaps = cfg.gaps) : CfgRel cfg prog := by
  obtain ⟨h1, h2, h3, h4⟩ := verify_facts hv hslots
  exact ⟨h1, h2, h3, by rw [h4, htext], by rw [h4, hdepth], by rw [h4, hframe],
    by rw [h4, hgaps]⟩

/-- A clean run of the word machine on the slot words of a verified text is a clean run of the
reference machine on the verified program, in as many steps, ending in related states. -/
theorem verified_run_refines {cfg : SbpfWordSem.Cfg} {text : ByteArray} {entry : Nat}
    {tcfg : Sbpf.AgaveConfig} {prog : Sbpf.VerifiedProgram} {ro : SbpfWordSem.Bytes}
    {sys : SbpfWordSem.Sys} {tsys : Sbpf.SyscallHandler} (hok : CfgOk cfg)
    (hv : Sbpf.verifyProgramWithConfig (ver cfg.ver) text entry tcfg = .ok prog)
    (hslots : cfg.numSlots.toNat = text.size / 8)
    (htext : tcfg.textVaddr.toBitVec = cfg.textVaddr)
    (hdepth : tcfg.maxCallDepth = SbpfWordSem.maxCallDepth)
    (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize)
    (hgaps : tcfg.enableStackFrameGaps = cfg.gaps) (hsys : SysRel cfg ro sys tsys)
    {fuel : Nat} {s s' : SbpfWordSem.St} {st : Sbpf.VmState} (hrel : StRel cfg ro s st)
    (hrun : SbpfWordSem.run cfg (slotWord text) ro sys fuel s = some s') :
    ∃ st', Sbpf.runFuel prog tsys fuel st = .halt .ok st' ∧ StRel cfg ro s' st' := by
  have hcfg := cfgRel_of_verify hv hslots htext hdepth hframe hgaps
  exact run_refines hok hcfg (progOk_of_verify hv hslots hok.numSlots) hsys fuel s s' st hrel hrun

/-- A clean run of a verified program with the built-in syscalls: started from the word machine's
image of the reference state `st`, it is a run of the reference machine with its own handler from
`st`, in as many steps, ending in related states. -/
theorem verified_builtin_run_refines {cfg : SbpfWordSem.Cfg} {text : ByteArray} {entry : Nat}
    {prog : Sbpf.VerifiedProgram} {sc : SbpfWordSem.SysCfg} {c : SvmSyscalls.SyscallCfg}
    (hok : CfgOk cfg)
    (hv : Sbpf.verifyProgramWithConfig (ver cfg.ver) text entry c.vm = .ok prog)
    (hslots : cfg.numSlots.toNat = text.size / 8)
    (htext : c.vm.textVaddr.toBitVec = cfg.textVaddr)
    (hdepth : c.vm.maxCallDepth = SbpfWordSem.maxCallDepth)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize)
    (hgaps : c.vm.enableStackFrameGaps = cfg.gaps) (hsc : SysCfgRel sc c)
    {st : Sbpf.VmState} (hmem : MemLayout cfg st.mem) (hregs : st.regs.size = 11)
    (hpc : st.pc < 2 ^ 64) (hcu : st.cu.toInt = cfg.budget.toNat) (hframes : st.frames = #[])
    {fuel : Nat} {s' : SbpfWordSem.St}
    (hrun : SbpfWordSem.run cfg (slotWord text) (guestRo st.mem)
      (SbpfWordSem.builtinSys cfg sc (guestRo st.mem)) fuel (initSt cfg.gaps st) = some s') :
    ∃ st', Sbpf.runFuel prog (SvmSyscalls.solanaBuiltinSyscallHandler c) fuel st = .halt .ok st' ∧
      StRel cfg (guestRo st.mem) s' st' :=
  verified_run_refines hok hv hslots htext hdepth hframe hgaps
    (builtinSys_refines hok hgaps hframe hsc) (initSt_rel hok hmem hregs hpc hcu hframes) hrun

end SolanaLift.SbpfZkExec

#trjitt_verify_axioms SolanaLift.SbpfZkExec.step_refines
#trjitt_verify_axioms SolanaLift.SbpfZkExec.run_refines
#trjitt_verify_axioms SolanaLift.SbpfZkExec.builtinSys_refines
#trjitt_verify_axioms SolanaLift.SbpfZkExec.verified_run_refines
#trjitt_verify_axioms SolanaLift.SbpfZkExec.verified_builtin_run_refines
