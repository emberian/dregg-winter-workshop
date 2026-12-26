-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Meter
import SolanaLift.Cfg.PocketMem
import Trjitt.Decompile.Residual
import Trjitt.SvmSyscalls
import Dsig.Compiler.SlabMemory
import PanZk.Zkvm.SbpfCallRecord

/-! Residual instruction dispatcher. Hash and external calls are requested
from the installed handler. The routing decision alone authorizes no
external return value. -/
namespace SolanaLift.Cfg
open Trjitt.Sbpf Trjitt.Decompile Trjitt.SvmSyscalls
open Dsig.Compiler.SlabMemory
set_option autoImplicit false

inductive Service where
  | inlineBytes | span | sha256 | keccak256 | blake3 | external
  deriving DecidableEq, Repr

def service (k : UInt32) (n : UInt64) : Service :=
  if k == SYS_SOL_MEMCPY || k == SYS_SOL_MEMMOVE || k == SYS_SOL_MEMSET || k == SYS_SOL_MEMCMP then
    if n ≤ 32 then .inlineBytes else .span
  else if k == SYS_SOL_SHA256 then .sha256
  else if k == 0xd7793abb then .keccak256
  else if k == 0x174c5122 then .blake3
  else .external

/-- One aligned interior run. Byte heads and tails are handled separately.
This batch is only usable for cells with the same source timestamp. -/
def span (base : BitVec 64) (n src time gap rd wr : Nat) (fill : Bool) : SpanPorts :=
  ⟨⟨n, [.key base 3], time, [if fill then .word wr else .run wr], src, gap⟩, [.run rd]⟩

theorem span_fields (base : BitVec 64) (n src time gap rd wr : Nat) (fill : Bool)
    (w : Nat → BitVec 64) (i : Nat) :
    let p := span base n src time gap rd wr fill
    p.span.key.map (BField.val w i) = [base + BitVec.ofNat 64 (i <<< 3)] ∧
    p.rd.map (BField.val w i) = [w (rd+i)] ∧
    p.span.wr.map (BField.val w i) = [if fill then w wr else w (wr+i)] := by
  cases fill <;> exact ⟨rfl,rfl,rfl⟩

def record (k : UInt32) (s : VmState) (spent cost result : UInt64)
    (reads writes : List PanZk.Zkvm.SbpfWordSem.Chunk) : PanZk.Zkvm.SbpfWordSem.CallRecord :=
  {hash := k.toBitVec
   args := ([1,2,3,4,5] : List Reg).map fun r => (s.getReg r).toBitVec
   spent := spent.toBitVec, units := cost.toBitVec, reads, writes, r0 := result.toBitVec}

/-- Fetch only inside the image. Even a jump into the second half of
LDDW and an out-of-image PC take the reference machine's fault path. -/
def R_univ (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState) : StepOutcome :=
  if s.pc < p.numSlots then lower p p.insns[s.pc]! sys s else lower p none sys s

theorem universal_step (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState) :
    R_univ p sys s = stepInsn p sys s := by
  unfold R_univ
  split
  · rw [lower_eq, fetch_eq]
  · rename_i hn
    rw [lower_eq]
    simp only [fetched, stepInsn, Nat.le_of_not_lt hn, ↓reduceIte]

/-- The resumed handler sees the CU after the opcode debit. If no unit
is available the call has no observable yield. -/
theorem syscall_boundary (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (k : UInt32) (lt : s.pc < p.numSlots) (fetch : p.insns[s.pc]! = some (.callSyscall k)) :
    R_univ p sys s =
      if s.cu ≤ 0 then .halt .outOfCompute s else
      match sys k {s with pc := s.pc+1, cu := s.cu-1} with
      | .cont t => .cont t
      | .halt c t => .halt c {t with pc := s.pc} := by
  rw [universal_step]
  simp only [stepInsn, Nat.not_le.mpr lt, fetch, ↓reduceIte, Insn.slots]
  split <;> first | rfl | (split <;> rfl)

/-- Growth is a host transition. It must be requested before translating
the access. Never treat the reserved tail as already mapped. -/
def grow (r : MemRegion) (original reserved target : Nat) : Option MemRegion :=
  if r.writable && original ≤ r.data.size && r.data.size ≤ target &&
      target ≤ reserved && target ≤ original + 10240 then
    some {r with data := r.data ++ zeroByteArray (target - r.data.size)}
  else none

theorem grow_size {r t : MemRegion} {original reserved target : Nat}
    (h : grow r original reserved target = some t) :
    t.data.size = target ∧ target ≤ original + 10240 ∧ target ≤ reserved ∧
    t.data = r.data ++ zeroByteArray (target - r.data.size) := by
  unfold grow at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    cases h
    refine ⟨?_,ok.2,ok.1.2,rfl⟩
    simp only [ByteArray.size_append, zeroByteArray_size]
    omega
  · contradiction

#assert_std_axioms span_fields universal_step syscall_boundary grow_size
end SolanaLift.Cfg
