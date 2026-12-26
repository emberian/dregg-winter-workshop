-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Meter
import Trjitt.SkewSpan

/-! The fast graph uses Kind's handover-enabled trees. Plain misses carry
no state and cannot be resumed. A resumable guard must branch to a checked
handover leaf, with all stale slots materialized and no outstanding frame. -/
namespace SolanaLift.Cfg
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile.Kind
open Trjitt.SkewSpan Trjitt.SkewSpan.KindHandoverStitch

set_option autoImplicit false

def continuation (s : VmState) : Nat × Nat × Array UInt64 × Int64 :=
  (s.pc, s.frames.size, s.regs, s.cu)

def stitched (p : VerifiedProgram) (L : Lims) (sys : SyscallHandler) (g : HGraph) (f n : Nat) :=
  Skew.stitchSkew (kindFastSkew p L sys g f n) (sbpfBaseSkew p sys)
    (kindHandoverInterface p L sys g f n)

/-- The crossing consumes no abstract step. The prefix length used by the
continuation is the length of the actual fast leg. -/
theorem cross_sound {P : VerifiedProgram} {L : Lims} {S : CallSpec} {sys : SyscallHandler}
    (hS : Obeys sys S) {G : HGraph} {A : Array KSt} {B : Nat} (hc : FollowsH P L S G A B)
    {p : VmState} (hp : Starts P L p) {f n : Nat} (hf : f * B < 2^62) (hu : 0 ≤ p.cu.toInt)
    {hs : HandoverState}
    (h : hrun P.version sys G f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId =
      some (.handover hs)) :
    ∃ (c : (kindHandoverInterface P L sys G f n).Cross)
      (leg : (kindFastSkew P L sys G f n).B.Run
        ((kindFastSkew P L sys G f n).realizeAt ⟨p,hp,hu⟩)
        ((kindFastSkew P L sys G f n).observeAt ((kindHandoverInterface P L sys G f n).src c))),
      c.1.1 = p ∧ c.1.2.2 = hs ∧
      continuation c.1.2.1 = (hs.pc, 0, hs.regs, hs.units.toInt64) ∧
      c.1.2.1.mem = hs.mem ∧ c.1.2.1.returnData = hs.returnData ∧
      c.1.2.1.returnProgramId = hs.returnProgramId ∧
      ∀ e, runFuel P sys (leg.1.1 + e) p = runFuel P sys e c.1.2.1 := by
  obtain ⟨k,q,steps,lt,hm,tail⟩ := hc.sound hS hp hf hu h trivial
  let c : (kindHandoverInterface P L sys G f n).Cross := ⟨(p,q,hs),lt,hm⟩
  refine ⟨c, (⟨k, steps_to_iter steps⟩, KindFastRun.eval p (.handover hs) h trivial),
    rfl, rfl, ?_, hm.mem, hm.returnData, hm.returnProgramId, tail⟩
  change continuation q = _
  simp [continuation, hm.pc, hm.frames, hm.regs, hm.cu]

#assert_std_axioms cross_sound
end SolanaLift.Cfg
