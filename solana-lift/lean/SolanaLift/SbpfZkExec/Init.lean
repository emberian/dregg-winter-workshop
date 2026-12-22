-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.SysBase

/-!
# A related initial state and syscall configuration

`initSt` is the word machine's state for a reference state that has consumed no units and holds no
call frames; `initSt_rel` relates the two when the guest memory is laid out as the configuration
says (`MemLayout`).
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

/-- The bytes of a guest memory at their addresses, stack, heap and input. -/
def guestBytes (gaps : Bool) (m : Sbpf.GuestMem) : SbpfWordSem.Bytes := fun a =>
  if a.toNat < SbpfWordSem.heapBase.toNat then
    let off := a.toNat - SbpfWordSem.stackBase.toNat
    (m.stack.data.get! (if gaps then off / (2 * SbpfWordSem.frameSize) * SbpfWordSem.frameSize +
      off % SbpfWordSem.frameSize else off)).toBitVec
  else if a.toNat < SbpfWordSem.inputBase.toNat then
    (m.heap.data.get! (a.toNat - SbpfWordSem.heapBase.toNat)).toBitVec
  else (m.input.data.get! (a.toNat - SbpfWordSem.inputBase.toNat)).toBitVec

/-- The read-only bytes of a guest memory at their addresses. -/
def guestRo (m : Sbpf.GuestMem) : SbpfWordSem.Bytes := fun a =>
  (m.rodata.data.get! (a - m.rodata.vaddr.toBitVec).toNat).toBitVec

/-- The four regions of a guest memory are placed and sized as a configuration says, the three
writable ones are writable, and there are no further regions. -/
structure MemLayout (cfg : SbpfWordSem.Cfg) (m : Sbpf.GuestMem) : Prop where
  stack_vaddr : m.stack.vaddr.toBitVec = SbpfWordSem.stackBase
  stack_size : m.stack.data.size = cfg.stackLen.toNat
  stack_writable : m.stack.writable = true
  heap_vaddr : m.heap.vaddr.toBitVec = SbpfWordSem.heapBase
  heap_size : m.heap.data.size = cfg.heapLen.toNat
  heap_writable : m.heap.writable = true
  input_vaddr : m.input.vaddr.toBitVec = SbpfWordSem.inputBase
  input_size : m.input.data.size = cfg.inputLen.toNat
  input_writable : m.input.writable = true
  ro_vaddr : m.rodata.vaddr.toBitVec = cfg.roVaddr
  ro_size : m.rodata.data.size = cfg.roLen.toNat
  ext : m.extRegions = #[]

theorem add_ofNat_toNat (b : Word) (i : Nat) (h : b.toNat + i < 2 ^ 64) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem guest_memRel {cfg : SbpfWordSem.Cfg} {m : Sbpf.GuestMem} (hok : CfgOk cfg)
    (h : MemLayout cfg m) : MemRel cfg (guestBytes cfg.gaps m) (guestRo m) m := by
  have hsb : SbpfWordSem.stackBase.toNat = 0x200000000 := rfl
  have hhb : SbpfWordSem.heapBase.toNat = 0x300000000 := rfl
  have hib : SbpfWordSem.inputBase.toNat = 0x400000000 := rfl
  have hfs : SbpfWordSem.frameSize = 4096 := rfl
  have hst := hok.stack
  have hhp := hok.heap
  have hin := hok.input
  have hro := hok.ro
  refine { h with stack_bytes := ?_, heap_bytes := ?_, input_bytes := ?_, ro_bytes := ?_ }
  · intro i hi
    rw [h.stack_size] at hi
    cases hg : cfg.gaps with
    | false =>
      simp only [hg, Bool.false_eq_true, ↓reduceIte] at hst
      have e : (stackVaddr false i).toNat = 0x200000000 + i := by
        rw [stackVaddr, add_ofNat_toNat _ _ (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)]
        rfl
      have h1 : 0x200000000 + i < 0x300000000 := by omega
      simp only [guestBytes, e, hhb, hsb, h1, ↓reduceIte, Bool.false_eq_true, Nat.add_sub_cancel_left]
    | true =>
      have hfr := hok.stack_frames hg
      simp only [hg, ↓reduceIte, hfs] at hst hfr
      have e : (stackVaddr true i).toNat = 0x200000000 + (i / 4096 * 8192 + i % 4096) := by
        rw [stackVaddr, add_ofNat_toNat _ _ (by simp only [↓reduceIte, hfs]; omega)]
        rfl
      have h1 : 0x200000000 + (i / 4096 * 8192 + i % 4096) < 0x300000000 := by omega
      have h2 : (i / 4096 * 8192 + i % 4096) / (2 * 4096) * 4096 +
          (i / 4096 * 8192 + i % 4096) % 4096 = i := by omega
      simp only [guestBytes, e, hhb, hsb, h1, ↓reduceIte, Nat.add_sub_cancel_left, hfs, h2]
  · intro i hi
    rw [h.heap_size] at hi
    have e := add_ofNat_toNat SbpfWordSem.heapBase i (by omega)
    have h1 : ¬ 0x300000000 + i < 0x300000000 := by omega
    have h2 : 0x300000000 + i < 0x400000000 := by omega
    simp only [guestBytes, e, hhb, hib, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
  · intro i hi
    rw [h.input_size] at hi
    have e := add_ofNat_toNat SbpfWordSem.inputBase i (by omega)
    have h1 : ¬ 0x400000000 + i < 0x300000000 := by omega
    have h2 : ¬ 0x400000000 + i < 0x400000000 := by omega
    simp only [guestBytes, e, hhb, hib, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
  · intro i hi
    rw [h.ro_size] at hi
    have hi' : i < 2 ^ 64 := by have := cfg.roLen.isLt; omega
    have e : (cfg.roVaddr + BitVec.ofNat 64 i - m.rodata.vaddr.toBitVec).toNat = i := by
      rw [h.ro_vaddr, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hi']
    simp only [guestRo, e]

/-- The word machine's state for a reference state that has consumed nothing and called nothing. -/
def initSt (gaps : Bool) (st : Sbpf.VmState) : SbpfWordSem.St where
  regs i := (st.regs[i]!).toBitVec
  pc := BitVec.ofNat 64 st.pc
  cu := 0#64
  frames := []
  mem := guestBytes gaps st.mem
  retData := byteList st.returnData
  retProg := byteList st.returnProgramId

theorem initSt_rel {cfg : SbpfWordSem.Cfg} {st : Sbpf.VmState} (hok : CfgOk cfg)
    (hmem : MemLayout cfg st.mem) (hregs : st.regs.size = 11) (hpc : st.pc < 2 ^ 64)
    (hcu : st.cu.toInt = cfg.budget.toNat) (hframes : st.frames = #[]) :
    StRel cfg (guestRo st.mem) (initSt cfg.gaps st) st where
  regs_size := hregs
  regs _ _ := rfl
  pc := by rw [initSt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpc]
  cu_le := Nat.zero_le _
  cu := by rw [hcu]; simp [initSt]
  frames := by rw [hframes]; trivial
  mem := guest_memRel hok hmem
  retData := rfl
  retProg := rfl

/-! ## A related syscall configuration -/

/-- The byte array of a byte list. -/
def ofByteList (l : SbpfWordSem.ByteList) : ByteArray := ⟨(l.map UInt8.ofBitVec).toArray⟩

theorem ofByteList_byteList (b : ByteArray) : ofByteList (byteList b) = b := by
  apply byteList_inj.mp
  simp [ofByteList, byteList, byteArray_toList, Function.comp_def]

/-- The word machine's syscall configuration for a reference one. -/
def sysCfgOf (c : SvmSyscalls.SyscallCfg) : SbpfWordSem.SysCfg where
  checkAligned := c.checkAligned
  inputHostBase := c.inputHostBase
  paramAddrRestrict := c.paramAddrRestrict
  stackHeight := c.stackHeight.toUInt64.toBitVec
  sysvars := c.sysvars.map fun kd => (byteList kd.1, byteList kd.2)
  sha256 l := byteList (SvmSyscalls.sha256 (ofByteList l))
  onCurve l := c.crypto.onCurve (ofByteList l)

/-- It is related when the address derivations hash with SHA-256, as `Crypto`'s default does. -/
theorem sysCfgOf_rel {c : SvmSyscalls.SyscallCfg}
    (hsha : ∀ msg, c.crypto.sha256 msg = SvmSyscalls.sha256 msg) : SysCfgRel (sysCfgOf c) c where
  checkAligned := rfl
  inputHostBase := rfl
  paramAddrRestrict := rfl
  stackHeight := rfl
  sysvars := rfl
  sha256_builtin msg := by simp only [sysCfgOf, ofByteList_byteList]
  sha256_crypto msg := by simp only [hsha, sysCfgOf, ofByteList_byteList]
  onCurve h := by simp only [sysCfgOf, ofByteList_byteList]

end SolanaLift.SbpfZkExec
