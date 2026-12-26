-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Prepay

namespace SolanaLift.Cfg
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile.Kind
open Trjitt.SkewSpan Trjitt.SkewSpan.KindHandoverStitch
set_option autoImplicit false

/-- Resume from the state at the cut, using only the static schedule. -/
def resume (book : SbpfCfgBook) (sys : SyscallHandler) (fuel : Nat) (q : VmState) :=
  enter book sys fuel q (selectRows book q.pc)

theorem resume_eq (book : SbpfCfgBook) (sys : SyscallHandler) (fuel : Nat) (q : VmState) :
    resume book sys fuel q = runFuel book.program sys fuel q := enter_eq ..

/-- A witnessed crossing in the stitched component. The zero-length base
leg ends exactly at the cut, and every suffix can start there. The hot
graph can no longer be entered after the crossing. -/
theorem stitch_resume {P : VerifiedProgram} {L : Lims} {S : CallSpec} {sys : SyscallHandler}
    (hS : Obeys sys S) {G : HGraph} {A : Array KSt} {B : Nat} (hc : FollowsH P L S G A B)
    {p : VmState} (hp : Starts P L p) {f n : Nat} (hf : f * B < 2^62) (hu : 0 ≤ p.cu.toInt)
    {hs : HandoverState}
    (h : hrun P.version sys G f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId =
      some (.handover hs)) :
    ∃ (q : VmState) (k : Nat),
      MatchesHandover q hs ∧
      Nonempty ((stitched P L sys G f n).B.Run
        ((stitched P L sys G f n).realizeAt (.inl ⟨p,hp,hu⟩))
        ((stitched P L sys G f n).observeAt (.inr (.inl q)))) ∧
      continuation q = (hs.pc, 0, hs.regs, hs.units.toInt64) ∧
      ∀ e, resume (compile P (some G)) sys e q = runFuel P sys (k + e) p := by
  obtain ⟨c,leg,_,same,hbus,_,_,_,tail⟩ := cross_sound hS hc hp hf hu h
  refine ⟨c.1.2.1,leg.1.1, same ▸ c.2.2, ⟨?_⟩, hbus, fun e => ?_⟩
  · exact ⟨c,leg,(sbpfBaseSkew P sys).B.stay (.inl c.1.2.1)⟩
  · rw [resume_eq, tail]; rfl

#assert_std_axioms resume_eq stitch_resume
end SolanaLift.Cfg
