-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.PocketMem

namespace SolanaLift.Cfg.Pocket
open Trjitt.Sbpf Trjitt.Ir.SlotSpec Trjitt.Emit.MemAndCallSim
set_option autoImplicit false

structure Write where
  width : MemWidth
  addr : UInt64
  value : UInt64

def Write.dynamic (x : Write) := tag x.addr = 3 ∨ tag x.addr = 4

def writes : List Write → GuestMem → Option GuestMem
  | [], m => some m
  | x :: xs, m => (m.store x.width x.addr x.value).bind (writes xs)

def canonical (s : MemRegion) := s.vaddr = 0x200000000 ∧ s.data.size ≤ 2^32

/-- A single flush suffices at the end of the entire dynamic segment.
Failure to locate or write any of its destinations is preserved as well. -/
theorem flush_last (xs : List Write) (m : GuestMem) (s : MemRegion)
    (hm : canonical m.stack) (hs : canonical s) (hd : ∀ x ∈ xs, x.dynamic) :
    writes xs (flush m s) = (writes xs m).map (fun n => flush n s) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    have hx := hd x (by simp)
    rw [writes, writes, commute _ _ _ _ _ (no_alias hm.1 hm.2 hx _) (no_alias hs.1 hs.2 hx _)]
    cases h : m.store x.width x.addr x.value with
    | none => rfl
    | some n =>
      exact ih n (by rw [dynamic_stack _ _ _ _ _ hm.1 hm.2 hx h]; exact hm)
        (fun y hy => hd y (List.mem_cons_of_mem _ hy))

/-- A spill and reload keep the SSA value (truncated to the selected
width), while the dynamic segment runs against the pre-spill memory. -/
theorem forwarded (xs : List Write) (m n : GuestMem) (w : MemWidth) (a v : UInt64)
    (o : Nat) (hm : canonical m.stack) (hw : m.stack.writable = true)
    (ha : m.stack.offsetOf a w.bytes = some o) (hd : ∀ x ∈ xs, x.dynamic)
    (h : writes xs m = some n) :
    let dirty := {m.stack with data := writeBytesLE m.stack.data o w v}
    (m.store w a v).bind (writes xs) = some (flush n dirty) ∧
    (flush n dirty).load w a = some (maskWidth w v) := by
  let dirty := {m.stack with data := writeBytesLE m.stack.data o w v}
  have hs : canonical dirty := by simpa only [canonical, dirty, writeBytesLE_size] using hm
  have spill : m.store w a v = some (flush m dirty) := by
    simp [GuestMem.store, ha, hw, flush, dirty]
  refine ⟨?_, forward m _ _ _ _ _ ha rfl⟩
  rw [spill, Option.bind_some, flush_last xs m dirty hm hs hd, h]
  rfl

namespace Example

def memory : GuestMem :=
  { rodata := ⟨0x100000000, .empty, false⟩
    stack := ⟨0x200000000, zeroByteArray 16, true⟩
    heap := ⟨0x300000000, zeroByteArray 16, true⟩
    input := ⟨0x400000000, zeroByteArray 8, false⟩
    extRegions := #[⟨0x400001000, zeroByteArray 16, true⟩] }

def heap (v : UInt64) : Write := ⟨.b4,0x300000007,v⟩
def account (v : UInt64) : Write := ⟨.b2,0x400001007,v⟩

theorem heap_dynamic (v : UInt64) : (heap v).dynamic := by
  left; change tag 0x300000007 = 3; decide +kernel
theorem account_dynamic (v : UInt64) : (account v).dynamic := by
  right; change tag 0x400001007 = 4; decide +kernel

theorem mixed_flush (x y : UInt64) :
    let dirty := {memory.stack with data := writeBytesLE memory.stack.data 7 .b8 0x100ff}
    writes [heap x, account y] (flush memory dirty) =
      (writes [heap x, account y] memory).map (fun n => flush n dirty) := by
  intro dirty
  apply flush_last
  · exact ⟨rfl,by simp only [memory, zeroByteArray_size]; decide⟩
  · exact ⟨rfl,by simp only [dirty, memory, writeBytesLE_size, zeroByteArray_size]; decide⟩
  · simp only [List.forall_mem_cons, heap_dynamic, account_dynamic, List.not_mem_nil]
    simp

/- All three stores straddle an aligned word boundary. The account is
a separate writable window after a read-only input region and a gap. -/
set_option maxRecDepth 8192 in
theorem mixed_values :
    ((memory.store .b8 0x200000007 0x100ff).bind (writes [heap 0x12345678, account 0xabcd])).map
      (fun m => (m.load .b8 0x200000007, m.load .b4 0x300000007, m.load .b2 0x400001007)) =
        some (some 0x100ff, some 0x12345678, some 0xabcd) := by decide +kernel

end Example
#assert_std_axioms flush_last forwarded Example.mixed_flush Example.mixed_values
end SolanaLift.Cfg.Pocket
