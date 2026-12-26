-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Frame
import SolanaLift.Cfg.Meter
import SolanaLift.Refine.Mem
import Svm.Spec.Syscall.Ctx

/-! A fast segment can stop with prepaid instructions and a deferred stack spill.
Its observation is a full native VM state. A fallback can therefore retain its
current frames, account mappings, growth counter and invocation context. -/

namespace SolanaLift.Cfg.Receiver
open SolanaLift.Refine
open Dsig.Piop.MemTwist
set_option autoImplicit false

/-- A stack store at r10 minus a positive byte displacement. -/
structure Spill where
  width : Trjitt.Sbpf.MemWidth
  distance : UInt64
  value : UInt64

namespace Spill

def addr (s : Spill) (v : Svm.VmState) := v.getReg 10 - s.distance

def off (s : Spill) (v : Svm.VmState) :=
  (v.getReg 10).toNat - Svm.stackRegionStart.toNat - s.distance.toNat

/-- Keep the whole store in the current 4096-byte frame. Check r10 afresh at
each observation, including after any program-managed frame movement. -/
def Valid (s : Spill) (v : Svm.VmState) : Prop :=
  s.width.bytes.toNat ≤ s.distance.toNat ∧ s.distance.toNat ≤ Svm.stackFrameSize ∧
  Svm.stackRegionStart.toNat + Svm.stackFrameSize ≤ (v.getReg 10).toNat ∧
  (v.getReg 10).toNat ≤ Svm.stackRegionStart.toNat + v.mem.stack.size ∧
  v.mem.stack.size ≤ Svm.stackMax

theorem valid_frame (s : Spill) (v : Svm.VmState)
    (fp : (v.getReg 10).toNat = Svm.stackRegionStart.toNat +
      (v.frames.length + 1) * Svm.stackFrameSize)
    (depth : v.frames.length < Svm.maxCallDepth) (size : v.mem.stack.size = Svm.stackMax)
    (lo : s.width.bytes.toNat ≤ s.distance.toNat) (hi : s.distance.toNat ≤ Svm.stackFrameSize) :
    s.Valid v := by
  refine ⟨lo, hi, ?_, ?_, Nat.le_of_eq size⟩ <;>
    simp only [Svm.stackFrameSize, Svm.maxCallDepth, Svm.stackMax] at * <;> omega

theorem fits {s : Spill} {v : Svm.VmState} (h : s.Valid v) :
    s.off v + s.width.bytes.toNat ≤ v.mem.stack.size := by
  obtain ⟨_, _, _, _, _⟩ := h
  unfold off
  omega

theorem translated {s : Spill} {v : Svm.VmState} (h : s.Valid v)
    (p : Svm.Program) (mapped : p.vasAdjust = true) (write : Bool) :
    v.mem.translate p.memCfg (s.addr v) (memSz s.width).bytes write =
      some ⟨.stack, s.off v⟩ := by
  have fit := fits h
  obtain ⟨_, _, _, _, small⟩ := h
  have sub : s.distance ≤ v.getReg 10 := UInt64.le_iff_toNat_le.mpr (by omega)
  have va : (s.addr v).toNat = 2 * 2^32 + 0 + s.off v := by
    rw [addr, UInt64.toNat_sub_of_le _ _ sub, off]
    have : Svm.stackRegionStart.toNat = 2 * 2^32 := by decide
    omega
  obtain ⟨tag, low⟩ := split_addr (size := v.mem.stack.size) va (memSz_pos s.width)
    (by omega) (Nat.le_trans small (by decide))
  apply translate_stack p.memCfg v.mem write (by simp [Svm.Program.memCfg, Svm.Program.stackGaps, mapped])
    tag (by simpa using low)
  rw [memSz_bytes]
  exact fit

/-- The destination offset is fixed at the cut, even when the account
buffers and their growth counter change while the spill is deferred. -/
def install (s : Spill) (v : Svm.VmState) (m : Svm.Memory) : Svm.Memory :=
  {m with stack := Svm.storeLE64 m.stack (s.off v) s.value (memSz s.width).bytes}

theorem commute_store (s : Spill) (v : Svm.VmState) (m : Svm.Memory)
    (l : Svm.Loc) (n : Nat) (val : UInt64) (apart : l.region ≠ .stack) :
    (s.install v m).store l n val = s.install v (m.store l n val) := by
  rcases l with ⟨r, o⟩
  cases r <;> first | rfl | exact False.elim (apart rfl)

theorem commute_grow (s : Spill) (v : Svm.VmState) (m : Svm.Memory)
    (cfg : Svm.MemCfg) (a : UInt64) (n : Nat) :
    (s.install v m).growForWrite cfg a n = s.install v (m.growForWrite cfg a n) := by
  simp only [install, Svm.Memory.growForWrite, Svm.Memory.inputIdx]
  repeat' first | rfl | split
  all_goals
    rename_i bound
    first | exact ite_eq_left bound | exact ite_eq_right bound

private theorem tag_eq (a : UInt64) : (a >>> 32).toNat = Pocket.tag a := by
  rw [UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow, Pocket.tag]

theorem translate_install (s : Spill) (v : Svm.VmState) (m : Svm.Memory)
    (cfg : Svm.MemCfg) {x : Pocket.Write} (dyn : x.dynamic) (n : Nat) (wr : Bool) :
    (s.install v m).translate cfg x.addr n wr = m.translate cfg x.addr n wr := by
  rcases dyn with h | h <;>
    simp only [Svm.Memory.translate, tag_eq x.addr, h, install, Svm.Memory.inputIdx] <;> rfl

/-- The native analogue of Pocket.writes, including account growth before
translating an otherwise out-of-range store. -/
def writes (cfg : Svm.MemCfg) : List Pocket.Write → Svm.Memory → Option Svm.Memory
  | [], m => some m
  | x :: xs, m =>
    let n := (memSz x.width).bytes
    let m' := m.growForWrite cfg x.addr n
    (m'.translate cfg x.addr n true).bind fun l =>
      writes cfg xs (m'.store l n x.value)

private theorem dynamic_apart {x : Pocket.Write} (dyn : x.dynamic) (cfg : Svm.MemCfg)
    (m : Svm.Memory) {l : Svm.Loc}
    (tr : m.translate cfg x.addr (memSz x.width).bytes true = some l) : l.region ≠ .stack := by
  rcases dyn with h | h <;> simp only [Svm.Memory.translate, tag_eq x.addr, h] at tr
  all_goals repeat' first | split at tr | contradiction
  all_goals
    cases tr
    intro eq
    cases eq

/-- Delay the spill across the entire list. Failing stores are preserved.
No transaction rollback or restart is part of this equation. -/
theorem flush_last (s : Spill) (v : Svm.VmState) (m : Svm.Memory) (cfg : Svm.MemCfg)
    (xs : List Pocket.Write) (dyn : ∀ x ∈ xs, x.dynamic) :
    writes cfg xs (s.install v m) = (writes cfg xs m).map (s.install v) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    have hx := dyn x (by simp)
    simp only [writes, commute_grow,
      translate_install s v (m.growForWrite cfg x.addr (memSz x.width).bytes) cfg hx]
    cases tr : (m.growForWrite cfg x.addr (memSz x.width).bytes).translate cfg x.addr
        (memSz x.width).bytes true with
    | none => rfl
    | some l =>
      simp only [Option.bind_some]
      rw [commute_store s v _ l _ _ (dynamic_apart hx cfg _ tr)]
      exact ih _ (fun y hy => dyn y (List.mem_cons_of_mem _ hy))

theorem reload {s : Spill} {v : Svm.VmState} (h : s.Valid v) :
    (s.install v v.mem).load ⟨.stack, s.off v⟩ (memSz s.width).bytes =
      Trjitt.Emit.MemAndCallSim.maskWidth s.width s.value := by
  let reg : Trjitt.Sbpf.MemRegion := ⟨Svm.stackRegionStart, v.mem.stack, true⟩
  have read := Trjitt.Emit.MemAndCallSim.readRegionBytes_writeBytesLE reg
    (s.off v) s.width s.value (fits h)
  rw [read_window {reg with data := Trjitt.Sbpf.writeBytesLE reg.data (s.off v) s.width s.value}
    s.width (s.off v) (s.install v v.mem).stack (s.off v)
    (by intro i _; simp only [reg, install, writeBytesLE_eq])] at read
  exact read

/-- A dirty spill may straddle two cells. Only the bytes selected by the
mask change, and all the old words are reads of the pre-flush stack. -/
theorem twist {s : Spill} {v : Svm.VmState} (h : s.Valid v) :
    let old := fun k => (Pocket.cell v.mem.stack k).toBitVec
    let ws := Pocket.ops v.mem.stack (s.off v) s.width s.value
    Reads old [] ws ∧ ∀ k, k % 8 = 0 →
      val old ws k = (Pocket.cell (s.install v v.mem).stack k).toBitVec := by
  refine ⟨Pocket.ports_valid .., fun k hk => ?_⟩
  simp only [install, ← writeBytesLE_eq]
  exact Pocket.store_cells _ _ _ _ (fits h) k hk

end Spill

/-- Svm counts in naturals. As in SkewMeter, the stored balance omits
the suffix credit. Neither a stack spill nor a refund consumes a VM step. -/
structure Cut where
  raw : Svm.VmState
  ctx : Svm.InvokeCtx
  dirty : Option Spill := none
  pot : Nat := 0

namespace Cut

def Valid (c : Cut) : Prop := ∀ s, c.dirty = some s → s.Valid c.raw

def clean (v : Svm.VmState) (x : Svm.InvokeCtx) : Cut := {raw := v, ctx := x}

def observe (c : Cut) : Svm.VmState :=
  let m := match c.dirty with
    | none => c.raw.mem
    | some s => s.install c.raw c.raw.mem
  {c.raw with mem := m, cu := c.raw.cu + c.pot}

def sync (c : Cut) : Cut := clean c.observe c.ctx

@[simp] theorem clean_observe (v : Svm.VmState) (x : Svm.InvokeCtx) :
    (clean v x).observe = v := rfl

@[simp] theorem clean_ctx (v : Svm.VmState) (x : Svm.InvokeCtx) :
    (clean v x).ctx = x := rfl

@[simp] theorem clean_valid (v : Svm.VmState) (x : Svm.InvokeCtx) :
    (clean v x).Valid := by
  intro s hs
  cases hs

theorem reserve (v : Svm.VmState) (x : Svm.InvokeCtx) (n : Nat) (paid : n ≤ v.cu) :
    (Cut.mk {v with cu := v.cu - n} x none n).sync = clean v x := by
  simp only [sync, observe, Nat.sub_add_cancel paid] <;> rfl

/-- The signed fast-path meter is a faithful representation while the
architectural balance fits in a nonnegative Int64. -/
def meter (c : Cut) : SkewMeter := ⟨Int64.ofNat c.raw.cu, c.pot⟩

theorem meter_sync (c : Cut) (small : c.observe.cu < 2^63) :
    SkewMeter.reserve (Int64.ofNat c.observe.cu) c.pot = some c.meter ∧
    c.meter.settle = c.sync.meter ∧ c.meter.settle.balance.toInt = (c.observe.cu : Int) := by
  have cu : c.observe.cu = c.raw.cu + c.pot := rfl
  have paid : (c.pot : Int) ≤ (Int64.ofNat c.observe.cu).toInt := by
    rw [Int64.toInt_ofNat_of_lt small]
    omega
  have ok : SkewMeter.reserve (Int64.ofNat c.observe.cu) c.pot = some c.meter := by
    rw [SkewMeter.reserve, ite_eq_left paid, cu, Int64.ofNat_add, Int64.add_sub_cancel] <;> rfl
  have units := (SkewMeter.reserve_ok _ _ _ ok).1
  refine ⟨ok, ?_, ?_⟩
  · rw [SkewMeter.settle, units] <;> rfl
  · change c.meter.units.toInt = _
    rw [units, Int64.toInt_ofNat_of_lt small]

/-- A single observation writes up to two aligned stack cells, then settles
the meter. No step of the VM or invocation of a handler occurs here. -/
def k_flush (c : Cut) : Nat :=
  match c.dirty with
  | none => 1
  | some s => 1 + (Pocket.ops c.raw.mem.stack (s.off c.raw) s.width s.value).length

theorem flush_bound (c : Cut) : c.k_flush ≤ 3 := by
  unfold k_flush
  split
  · decide
  · unfold Pocket.ops
    dsimp only
    split <;> simp

/-- Implementation of the observation using the runtime's own translation,
growth and store functions. This deliberately has no syscall handler argument. -/
def flush (p : Svm.Program) (c : Cut) : Option Cut :=
  let finish := fun m => clean {c.raw with mem := m, cu := c.raw.cu + c.pot} c.ctx
  match c.dirty with
  | none => some (finish c.raw.mem)
  | some s =>
    let a := s.addr c.raw
    let n := (memSz s.width).bytes
    let m := c.raw.mem.growForWrite p.memCfg a n
    (m.translate p.memCfg a n true).map fun l => finish (m.store l n s.value)

theorem flush_eq (p : Svm.Program) (mapped : p.vasAdjust = true)
    {c : Cut} (h : c.Valid) : flush p c = some c.sync := by
  cases e : c.dirty with
  | none => simp only [flush, sync, observe, e]
  | some s =>
    have tr := Spill.translated (h s e) p mapped true
    simp only [flush, sync, observe, e, growForWrite_of_translate tr, tr] <;> rfl

theorem silent (c : Cut) :
    c.sync.ctx = c.ctx ∧ c.observe.pc = c.raw.pc ∧ c.observe.reg = c.raw.reg ∧
    c.observe.frames = c.raw.frames ∧ c.observe.cu = c.raw.cu + c.pot ∧
    c.observe.mem.input = c.raw.mem.input ∧ c.observe.mem.resizeDelta = c.raw.mem.resizeDelta ∧
    c.observe.mem.rodata = c.raw.mem.rodata ∧ c.observe.mem.heap = c.raw.mem.heap ∧
    c.observe.mem.stack.size = c.raw.mem.stack.size := by
  cases e : c.dirty <;> simp [sync, observe, e, Spill.install, Svm.storeLE64]

/-- All residual executions, including those about to yield to a CPI handler,
start at the observed state. The crossing itself uses no instruction fuel. -/
theorem resume (p : Svm.Program) (mapped : p.vasAdjust = true)
    {c : Cut} (h : c.Valid) (sys : Svm.SyscallHandler Svm.InvokeCtx) (fuel : Nat) :
    (flush p c).map (fun z => Svm.runFuel p sys fuel z.raw z.ctx) =
      some (Svm.runFuel p sys fuel c.observe c.ctx) := by
  rw [flush_eq p mapped h]
  rfl

#assert_std_axioms Spill.valid_frame Spill.translated Spill.commute_store Spill.commute_grow
  Spill.flush_last Spill.reload Spill.twist clean_observe clean_valid reserve meter_sync flush_bound flush_eq silent resume

end Cut
end SolanaLift.Cfg.Receiver
