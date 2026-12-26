-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.PocketLog

/-! Frame-relative stack addressing for contiguous frames. On versions with
manual r10 arithmetic the frame-pointer equality must be re-established at
each entry. Input and extension windows are left entirely unconstrained. -/
namespace SolanaLift.Cfg.Pocket
open Trjitt.Sbpf Trjitt.Ir.SlotSpec Trjitt.Emit.MemAndCallSim
set_option autoImplicit false

theorem frame_offset (s : VmState) (w : MemWidth) (d : UInt64)
    (baseEq : s.mem.stack.vaddr = 0x200000000)
    (size : s.mem.stack.data.size = 64 * 4096)
    (depth : s.frames.size < 64)
    (fp : (s.getReg 10).toNat = 0x200000000 + (s.frames.size+1) * 4096)
    (lo : w.bytes.toNat ≤ d.toNat) (hi : d.toNat ≤ 4096) :
    s.mem.stack.offsetOf (s.getReg 10 - d) w.bytes =
      some ((s.frames.size+1)*4096 - d.toNat) := by
  have le : d ≤ s.getReg 10 := UInt64.le_iff_toNat_le.mpr (by omega)
  have sub := uint64_sub_toNat_of_le le
  have start : s.mem.stack.vaddr.toNat = 8589934592 := by rw [baseEq]; rfl
  have ge : s.mem.stack.vaddr ≤ s.getReg 10 - d := UInt64.le_iff_toNat_le.mpr (by omega)
  simp only [MemRegion.offsetOf, ge, ↓reduceIte, uint64_sub_toNat_of_le ge]
  split
  · congr 1
    omega
  · omega

def mappedWrites (cfg : AgaveConfig) : List Write → GuestMem → Option GuestMem
  | [], m => some m
  | x :: xs, m =>
    (m.storeWithCfg cfg x.width x.addr x.value).bind (mappedWrites cfg xs)

theorem contiguous (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) (xs : List Write) :
    mappedWrites cfg xs = writes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext m
    rw [mappedWrites, writes, ih]
    simp only [GuestMem.storeWithCfg, hg, Bool.not_false, ↓reduceIte]

theorem forward_frame (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false)
    (s : VmState) (w : MemWidth) (d v : UInt64) (xs : List Write) (n : GuestMem)
    (baseEq : s.mem.stack.vaddr = 0x200000000)
    (size : s.mem.stack.data.size = 64 * 4096)
    (depth : s.frames.size < 64)
    (fp : (s.getReg 10).toNat = 0x200000000 + (s.frames.size+1) * 4096)
    (lo : w.bytes.toNat ≤ d.toNat) (hi : d.toNat ≤ 4096)
    (hw : s.mem.stack.writable = true) (hd : ∀ x ∈ xs, x.dynamic)
    (h : mappedWrites cfg xs s.mem = some n) :
    let off := (s.frames.size+1)*4096 - d.toNat
    let addr := s.getReg 10 - d
    let dirty := {s.mem.stack with data := writeBytesLE s.mem.stack.data off w v}
    (s.mem.storeWithCfg cfg w addr v).bind (mappedWrites cfg xs) = some (flush n dirty) ∧
    (flush n dirty).loadWithCfg cfg w addr = some (maskWidth w v) := by
  have hm : canonical s.mem.stack := ⟨baseEq, by rw [size]; decide⟩
  rw [contiguous cfg hg] at h
  simp only [contiguous cfg hg, GuestMem.storeWithCfg, GuestMem.loadWithCfg, hg,
    Bool.not_false, ↓reduceIte]
  exact forwarded _ _ _ _ _ _ _ hm hw (frame_offset s w d baseEq size depth fp lo hi) hd h

theorem fresh_stack : canonical ⟨0x200000000, zeroByteArray (64 * 4096), true⟩ :=
  ⟨rfl, by simp only [zeroByteArray_size]; decide⟩

#assert_std_axioms frame_offset contiguous forward_frame fresh_stack
end SolanaLift.Cfg.Pocket
