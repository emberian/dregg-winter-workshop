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

#assert_std_axioms flush_last forwarded
end SolanaLift.Cfg.Pocket
