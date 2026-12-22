-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.Rel
import PanZk.Zkvm.SbpfWordMem

/-!
# The word machine's loads and stores are trjitt's

Under `MemRel`, an access `SbpfWordSem.load` or `SbpfWordSem.store` serves is served by
`GuestMem.loadWithCfg` or `GuestMem.storeWithCfg` with the same value, and a store keeps the
memories related. Both stack layouts are covered: contiguous, and with a guard frame after every
frame.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

/-! ## Bytes of a region -/

theorem or_shl (a b i : Nat) (hb : b < 2 ^ i) : b ||| a <<< i = b + a * 2 ^ i := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]; omega

theorem readU16LE_toNat (b : ByteArray) (off : Nat) :
    (Sbpf.readU16LE b off).toNat = (b.get! off).toNat + 256 * (b.get! (off+1)).toNat := by
  unfold Sbpf.readU16LE
  have h0 := (b.get! off).toNat_lt
  have h1 := (b.get! (off+1)).toNat_lt
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16]
  rw [show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    or_shl _ _ _ (by omega)]
  omega

theorem readU32LE_toNat (b : ByteArray) (off : Nat) :
    (Sbpf.readU32LE b off).toNat = (b.get! off).toNat + 256 * ((b.get! (off+1)).toNat +
      256 * ((b.get! (off+2)).toNat + 256 * (b.get! (off+3)).toNat)) := by
  unfold Sbpf.readU32LE
  have h0 := (b.get! off).toNat_lt
  have h1 := (b.get! (off+1)).toNat_lt
  have h2 := (b.get! (off+2)).toNat_lt
  have h3 := (b.get! (off+3)).toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  rw [show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (24 : UInt32).toNat % 32 = 24 from rfl,
    Nat.mod_eq_of_lt (a := (b.get! (off+1)).toNat <<< 8) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (a := (b.get! (off+2)).toNat <<< 16) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (a := (b.get! (off+3)).toNat <<< 24) (by rw [Nat.shiftLeft_eq]; omega),
    or_shl _ _ 8 (by omega), or_shl _ _ 16 (by omega), or_shl _ _ 24 (by omega)]
  omega

theorem readU64LE_toNat (b : ByteArray) (off : Nat) :
    (Sbpf.readU64LE b off).toNat =
      (Sbpf.readU32LE b off).toNat + 2 ^ 32 * (Sbpf.readU32LE b (off + 4)).toNat := by
  unfold Sbpf.readU64LE
  have h0 := (Sbpf.readU32LE b off).toNat_lt
  have h1 := (Sbpf.readU32LE b (off+4)).toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
  rw [show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), or_shl _ _ 32 (by omega)]
  omega

/-- The value trjitt reads at offset `off` of a region's bytes. -/
def readOff (b : ByteArray) (w : Sbpf.MemWidth) (off : Nat) : UInt64 :=
  match w with
  | .b1 => (b.get! off).toUInt64
  | .b2 => (Sbpf.readU16LE b off).toUInt64
  | .b4 => (Sbpf.readU32LE b off).toUInt64
  | .b8 => Sbpf.readU64LE b off

theorem width_bytes (w : SbpfWordSem.MemWidth) : (width w).bytes.toNat = w.bytes := by
  cases w <;> rfl

theorem bytes_pos (w : SbpfWordSem.MemWidth) : 0 < w.bytes := by cases w <;> decide

theorem bytes_le (w : SbpfWordSem.MemWidth) : w.bytes ≤ 8 := by cases w <;> decide

/-- A region read is the word machine's read when the bytes agree. -/
theorem readOff_eq (b : ByteArray) (w : SbpfWordSem.MemWidth) (off : Nat) (mem : SbpfWordSem.Bytes)
    (va : Word)
    (h : ∀ k, k < w.bytes → (b.get! (off + k)).toBitVec = mem (va + BitVec.ofNat 64 k)) :
    readOff b (width w) off = UInt64.ofBitVec (SbpfWordSem.readLE mem va w.bytes) := by
  apply UInt64.toNat_inj.mp
  have h' : ∀ k, k < w.bytes → (mem (va + BitVec.ofNat 64 k)).toNat = (b.get! (off + k)).toNat :=
    fun k hk => by rw [← h k hk]; rfl
  have e0 := h' 0 (bytes_pos w)
  simp only [Nat.add_zero, BitVec.add_zero] at e0
  show _ = (SbpfWordSem.readLE mem va w.bytes).toNat
  cases w
  · rw [show SbpfWordSem.MemWidth.b1.bytes = 0 + 1 from rfl,
      SbpfWordSem.readLE_toNat_succ _ _ _ (by decide)]
    simp only [SbpfWordSem.readLE, readOff, width, UInt8.toNat_toUInt64, e0, BitVec.toNat_ofNat]
    omega
  · have e1 := h' 1 (by decide)
    rw [show SbpfWordSem.MemWidth.b2.bytes = 1 + 1 from rfl,
      SbpfWordSem.readLE_toNat_succ _ _ _ (by decide),
      SbpfWordSem.readLE_toNat_succ _ _ _ (by decide)]
    simp only [SbpfWordSem.readLE, readOff, width, UInt16.toNat_toUInt64, readU16LE_toNat, e0, e1,
      BitVec.toNat_ofNat]
    omega
  · have e1 := h' 1 (by decide); have e2 := h' 2 (by decide); have e3 := h' 3 (by decide)
    rw [show SbpfWordSem.MemWidth.b4.bytes = 3 + 1 from rfl]
    iterate 4 rw [SbpfWordSem.readLE_toNat_succ _ _ _ (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, SbpfWordSem.readLE, readOff, width,
      UInt32.toNat_toUInt64, readU32LE_toNat, e0, e1, e2, e3, BitVec.toNat_ofNat]
    omega
  · have e1 := h' 1 (by decide); have e2 := h' 2 (by decide); have e3 := h' 3 (by decide)
    have e4 := h' 4 (by decide); have e5 := h' 5 (by decide); have e6 := h' 6 (by decide)
    have e7 := h' 7 (by decide)
    rw [show SbpfWordSem.MemWidth.b8.bytes = 7 + 1 from rfl]
    iterate 8 rw [SbpfWordSem.readLE_toNat_succ _ _ _ (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, SbpfWordSem.readLE, readOff, width,
      readU64LE_toNat, readU32LE_toNat, e0, e1, e2, e3, e4, e5, e6, e7, BitVec.toNat_ofNat,
      Nat.add_assoc, Nat.reduceAdd]
    omega

theorem get!_set! (b : ByteArray) (i k : Nat) (v : UInt8) :
    (b.set! i v).get! k = if i = k ∧ i < b.size then v else b.get! k := by
  rcases b with ⟨a⟩
  simp only [ByteArray.set!, ByteArray.get!, ByteArray.size]
  simp [Array.set!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split <;> split <;> simp_all <;> omega

theorem low_byte (v : UInt64) : (v &&& 0xFF).toUInt8.toBitVec = v.toBitVec.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  show (v &&& 0xFF).toUInt8.toNat = _
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, Nat.mod_mod]
  rfl

/-- Byte `i` after trjitt's little-endian write. -/
theorem writeBytesLE_get! (b : ByteArray) (off : Nat) (w : SbpfWordSem.MemWidth) (val : UInt64)
    (hfit : off + w.bytes ≤ b.size) (i : Nat) :
    ((Sbpf.writeBytesLE b off (width w) val).get! i).toBitVec =
      if off ≤ i ∧ i < off + w.bytes then (val.toBitVec >>> (8 * (i - off))).setWidth 8
      else (b.get! i).toBitVec := by
  by_cases hi : off ≤ i ∧ i < off + w.bytes
  · obtain ⟨k, rfl⟩ : ∃ k, i = off + k := ⟨i - off, by omega⟩
    have hk : k < w.bytes := by omega
    simp only [hi, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
      have := bytes_le w
      omega
    cases w <;> simp only [SbpfWordSem.MemWidth.bytes] at hk hfit <;>
      simp only [width, Sbpf.writeBytesLE, get!_set!, ByteArray.size_set!] <;>
      rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (exfalso; omega)
        | (repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
           rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
           exact low_byte _)
  · simp only [hi, ↓reduceIte]
    congr 1
    cases w <;> simp only [SbpfWordSem.MemWidth.bytes] at hi hfit <;>
      simp only [width, Sbpf.writeBytesLE, get!_set!, ByteArray.size_set!] <;>
      repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-! ## Addresses -/

/-- A flat region's translation is `inRegion`, for a slice of any length. -/
theorem offsetOf_eq_len {r : Sbpf.MemRegion} {base : Word} {len : Nat}
    (hv : r.vaddr.toBitVec = base) (hs : r.data.size = len) (va n : UInt64) :
    r.offsetOf va n =
      if SbpfWordSem.inRegion base len va.toBitVec n.toNat then some (va.toBitVec - base).toNat
      else none := by
  subst hv hs
  unfold Sbpf.MemRegion.offsetOf SbpfWordSem.inRegion
  have e : (va - r.vaddr).toNat = (va.toBitVec - r.vaddr.toBitVec).toNat := rfl
  have e' : (va ≥ r.vaddr) = (r.vaddr.toBitVec ≤ va.toBitVec) := rfl
  simp only [e, e', Bool.and_eq_true, decide_eq_true_eq]
  split <;> split <;> simp_all

theorem offsetOf_eq {r : Sbpf.MemRegion} {base : Word} {len : Nat} (hv : r.vaddr.toBitVec = base)
    (hs : r.data.size = len) (w : SbpfWordSem.MemWidth) (va : UInt64) :
    r.offsetOf va (width w).bytes =
      if SbpfWordSem.inRegion base len va.toBitVec w.bytes then some (va.toBitVec - base).toNat
      else none := by
  rw [offsetOf_eq_len hv hs, width_bytes]

/-- The offset in the stack's storage of the byte `off` past the stack's base. -/
def physOff (off : Nat) : Nat :=
  off / SbpfWordSem.frameSize / 2 * SbpfWordSem.frameSize + off % SbpfWordSem.frameSize

theorem offsetOfGapped_eq {cfg : SbpfWordSem.Cfg} {r : Sbpf.MemRegion}
    (hg : cfg.gaps = true) (hv : r.vaddr.toBitVec = SbpfWordSem.stackBase)
    (hs : r.data.size = cfg.stackLen.toNat) (w : SbpfWordSem.MemWidth) (va : UInt64) :
    r.offsetOfGapped SbpfWordSem.frameSize va (width w).bytes =
      if SbpfWordSem.inStack cfg va.toBitVec w.bytes then
        some (physOff (va.toBitVec - SbpfWordSem.stackBase).toNat)
      else none := by
  unfold Sbpf.MemRegion.offsetOfGapped SbpfWordSem.inStack physOff
  rw [← hv, ← hs]
  have e : (va - r.vaddr).toNat = (va.toBitVec - r.vaddr.toBitVec).toNat := rfl
  have e' : (va ≥ r.vaddr) = (r.vaddr.toBitVec ≤ va.toBitVec) := rfl
  have e0 : (SbpfWordSem.frameSize == 0) = false := rfl
  simp only [width_bytes, e, e', e0, hg, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  generalize (va.toBitVec - r.vaddr.toBitVec).toNat = o
  by_cases h1 : r.vaddr.toBitVec ≤ va.toBitVec
  · by_cases h2 : o / SbpfWordSem.frameSize % 2 = 1 ∨
        o % SbpfWordSem.frameSize + w.bytes > SbpfWordSem.frameSize
    · have h3 : ¬ (o / SbpfWordSem.frameSize % 2 = 0 ∧
        o % SbpfWordSem.frameSize + w.bytes ≤ SbpfWordSem.frameSize) := by omega
      simp only [h1, h2, h3, ↓reduceIte, true_and, false_and]
    · have h3 : o / SbpfWordSem.frameSize % 2 = 0 ∧
        o % SbpfWordSem.frameSize + w.bytes ≤ SbpfWordSem.frameSize := by omega
      simp only [h1, h2, ↓reduceIte, true_and]
      simp only [h3, and_self, true_and]
  · simp only [h1, ↓reduceIte, false_and]

/-- `inRegion` in numbers. -/
theorem inRegion_iff {base : Word} {len n : Nat} {va : Word} :
    SbpfWordSem.inRegion base len va n = true ↔
      base.toNat ≤ va.toNat ∧ va.toNat - base.toNat + n ≤ len := by
  simp only [SbpfWordSem.inRegion, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def]
  constructor
  · rintro ⟨h1, h2⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
    exact ⟨h1, h2⟩

/-- An access outside the gapped stack's 4 GiB window is no gap fault. -/
theorem isStackGapFault_false {tcfg : Sbpf.AgaveConfig} {r : Sbpf.MemRegion} {va len : UInt64}
    (h : r.vaddr.toNat ≤ va.toNat → 2 * r.data.size ≤ va.toNat - r.vaddr.toNat) :
    r.isStackGapFault tcfg va len = false := by
  unfold Sbpf.MemRegion.isStackGapFault
  split
  · rfl
  · split
    · rename_i hge
      have := h (UInt64.le_iff_toNat_le.mp hge)
      simp only [UInt64.toNat_sub_of_le _ _ hge, Nat.not_lt.mpr this, ↓reduceIte]
    · rfl

theorem stackBase_toNat : SbpfWordSem.stackBase.toNat = 2 ^ 33 := rfl
theorem heapBase_toNat : SbpfWordSem.heapBase.toNat = 2 ^ 33 + 2 ^ 32 := rfl
theorem inputBase_toNat : SbpfWordSem.inputBase.toNat = 2 ^ 34 := rfl

/-- The offset in the stack's storage of a served address. -/
def stackOff (gaps : Bool) (va : Word) : Nat :=
  if gaps then physOff (va - SbpfWordSem.stackBase).toNat else (va - SbpfWordSem.stackBase).toNat

/-- A served stack access: it lies in the stack's 4 GiB window, its bytes lie in the storage from
`stackOff` on, and consecutive bytes of the access are consecutive bytes of the storage. -/
theorem inStack_spec {cfg : SbpfWordSem.Cfg} (hok : CfgOk cfg) {va : Word} {n : Nat}
    (hn : 0 < n) (h : SbpfWordSem.inStack cfg va n = true) :
    2 ^ 33 ≤ va.toNat ∧ va.toNat + n ≤ 2 ^ 33 + 2 ^ 32 ∧
      stackOff cfg.gaps va + n ≤ cfg.stackLen.toNat ∧
      ∀ i, i < cfg.stackLen.toNat →
        (stackOff cfg.gaps va ≤ i ∧ i < stackOff cfg.gaps va + n →
          (stackVaddr cfg.gaps i).toNat = va.toNat + (i - stackOff cfg.gaps va)) ∧
        (¬ (stackOff cfg.gaps va ≤ i ∧ i < stackOff cfg.gaps va + n) →
          (stackVaddr cfg.gaps i).toNat < va.toNat ∨ va.toNat + n ≤ (stackVaddr cfg.gaps i).toNat) := by
  have hs := hok.stack
  cases hg : cfg.gaps
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, Nat.one_mul] at hs
    simp only [SbpfWordSem.inStack, hg, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨h1, h2⟩ := inRegion_iff.mp h
    have e : (va - SbpfWordSem.stackBase).toNat = va.toNat - SbpfWordSem.stackBase.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)
    simp only [stackOff, stackVaddr, Bool.false_eq_true, ↓reduceIte, e, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    rw [stackBase_toNat] at *
    refine ⟨h1, by omega, by omega, fun i hi => ⟨fun _ => by omega, fun _ => by omega⟩⟩
  · have hf := hok.stack_frames hg
    simp only [hg, ↓reduceIte] at hs
    simp only [SbpfWordSem.inStack, hg, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
    have e : (va - SbpfWordSem.stackBase).toNat = va.toNat - SbpfWordSem.stackBase.toNat :=
      BitVec.toNat_sub_of_le h1
    have h1' := BitVec.le_def.mp h1
    simp only [stackOff, stackVaddr, physOff, ↓reduceIte, e, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [e] at h2 h3 h4
    simp only [stackBase_toNat, SbpfWordSem.frameSize] at *
    refine ⟨h1', by omega, by omega, fun i hi => ⟨fun _ => by omega, fun _ => by omega⟩⟩

/-- Every byte of the stack's storage has its address in the stack's window. -/
theorem stackVaddr_range {cfg : SbpfWordSem.Cfg} (hok : CfgOk cfg) {i : Nat}
    (hi : i < cfg.stackLen.toNat) :
    2 ^ 33 ≤ (stackVaddr cfg.gaps i).toNat ∧ (stackVaddr cfg.gaps i).toNat < 2 ^ 33 + 2 ^ 32 := by
  have hs := hok.stack
  cases hg : cfg.gaps
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, Nat.one_mul] at hs
    simp only [stackVaddr, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
      stackBase_toNat]
    omega
  · have hf := hok.stack_frames hg
    simp only [hg, ↓reduceIte] at hs
    simp only [stackVaddr, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, stackBase_toNat,
      SbpfWordSem.frameSize] at *
    omega

/-- An access outside the stack's window is no gap fault. -/
theorem gapFault_false {cfg : SbpfWordSem.Cfg} {mem ro : SbpfWordSem.Bytes} {m : Sbpf.GuestMem}
    {tcfg : Sbpf.AgaveConfig} (hok : CfgOk cfg) (hgaps : tcfg.enableStackFrameGaps = cfg.gaps)
    (hrel : MemRel cfg mem ro m) {va len : UInt64}
    (h : va.toNat < 2 ^ 33 ∨ 2 ^ 33 + 2 ^ 32 ≤ va.toNat) :
    m.stack.isStackGapFault tcfg va len = false := by
  cases hg : cfg.gaps
  · simp [Sbpf.MemRegion.isStackGapFault, hgaps, hg]
  · have hs := hok.stack
    simp only [hg, ↓reduceIte] at hs
    apply isStackGapFault_false
    have hv : m.stack.vaddr.toNat = 2 ^ 33 := by
      rw [← stackBase_toNat, ← hrel.stack_vaddr]; rfl
    rw [hv, hrel.stack_size]
    omega

/-! ## The reference accesses as a choice of region -/

section choice
variable {cfg : SbpfWordSem.Cfg} {mem ro : SbpfWordSem.Bytes} {m : Sbpf.GuestMem}
  {tcfg : Sbpf.AgaveConfig} (hgaps : tcfg.enableStackFrameGaps = cfg.gaps)
  (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize) (hrel : MemRel cfg mem ro m)
  (w : SbpfWordSem.MemWidth) (va : UInt64)
include hgaps hframe hrel

theorem loadWithCfg_eq : m.loadWithCfg tcfg (width w) va =
    if SbpfWordSem.inStack cfg va.toBitVec w.bytes then
      some (readOff m.stack.data (width w) (stackOff cfg.gaps va.toBitVec))
    else if m.stack.isStackGapFault tcfg va (width w).bytes then none
    else if SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec w.bytes then
      some (readOff m.input.data (width w) (va.toBitVec - SbpfWordSem.inputBase).toNat)
    else if SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec w.bytes then
      some (readOff m.heap.data (width w) (va.toBitVec - SbpfWordSem.heapBase).toNat)
    else if SbpfWordSem.inRegion cfg.roVaddr cfg.roLen.toNat va.toBitVec w.bytes then
      some (readOff m.rodata.data (width w) (va.toBitVec - cfg.roVaddr).toNat)
    else none := by
  have hx : m.extRegions.isEmpty = true := by rw [hrel.ext]; rfl
  cases hg : cfg.gaps
  · have hgf : m.stack.isStackGapFault tcfg va (width w).bytes = false := by
      simp [Sbpf.MemRegion.isStackGapFault, hgaps, hg]
    have hst : SbpfWordSem.inStack cfg va.toBitVec w.bytes =
        SbpfWordSem.inRegion SbpfWordSem.stackBase cfg.stackLen.toNat va.toBitVec w.bytes := by
      simp [SbpfWordSem.inStack, hg]
    simp only [Sbpf.GuestMem.loadWithCfg, hgaps, hg, Bool.not_false, ↓reduceIte,
      Sbpf.GuestMem.load, offsetOf_eq hrel.stack_vaddr hrel.stack_size,
      offsetOf_eq hrel.input_vaddr hrel.input_size, offsetOf_eq hrel.heap_vaddr hrel.heap_size,
      offsetOf_eq hrel.ro_vaddr hrel.ro_size, hgf, hst, hx, stackOff, Bool.false_eq_true]
    cases SbpfWordSem.inRegion SbpfWordSem.stackBase cfg.stackLen.toNat va.toBitVec w.bytes <;>
    cases SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec w.bytes <;>
    cases SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec w.bytes <;>
    cases SbpfWordSem.inRegion cfg.roVaddr cfg.roLen.toNat va.toBitVec w.bytes <;>
    cases w <;> rfl
  · simp only [Sbpf.GuestMem.loadWithCfg, hgaps, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hframe, offsetOfGapped_eq hg hrel.stack_vaddr hrel.stack_size,
      offsetOf_eq hrel.input_vaddr hrel.input_size, offsetOf_eq hrel.heap_vaddr hrel.heap_size,
      offsetOf_eq hrel.ro_vaddr hrel.ro_size, hx, stackOff]
    cases SbpfWordSem.inStack cfg va.toBitVec w.bytes <;>
    cases m.stack.isStackGapFault tcfg va (width w).bytes <;>
    cases SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec w.bytes <;>
    cases SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec w.bytes <;>
    cases SbpfWordSem.inRegion cfg.roVaddr cfg.roLen.toNat va.toBitVec w.bytes <;>
    cases w <;> rfl

theorem storeWithCfg_eq (val : UInt64) : m.storeWithCfg tcfg (width w) va val =
    if SbpfWordSem.inStack cfg va.toBitVec w.bytes then
      some { m with stack := { m.stack with
        data := Sbpf.writeBytesLE m.stack.data (stackOff cfg.gaps va.toBitVec) (width w) val } }
    else if m.stack.isStackGapFault tcfg va (width w).bytes then none
    else if SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec w.bytes then
      some { m with input := { m.input with
        data := Sbpf.writeBytesLE m.input.data (va.toBitVec - SbpfWordSem.inputBase).toNat
          (width w) val } }
    else if SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec w.bytes then
      some { m with heap := { m.heap with
        data := Sbpf.writeBytesLE m.heap.data (va.toBitVec - SbpfWordSem.heapBase).toNat
          (width w) val } }
    else none := by
  have hx : m.extRegions.isEmpty = true := by rw [hrel.ext]; rfl
  cases hg : cfg.gaps
  · have hgf : m.stack.isStackGapFault tcfg va (width w).bytes = false := by
      simp [Sbpf.MemRegion.isStackGapFault, hgaps, hg]
    have hst : SbpfWordSem.inStack cfg va.toBitVec w.bytes =
        SbpfWordSem.inRegion SbpfWordSem.stackBase cfg.stackLen.toNat va.toBitVec w.bytes := by
      simp [SbpfWordSem.inStack, hg]
    simp only [Sbpf.GuestMem.storeWithCfg, hgaps, hg, Bool.not_false, ↓reduceIte,
      Sbpf.GuestMem.store, offsetOf_eq hrel.stack_vaddr hrel.stack_size,
      offsetOf_eq hrel.input_vaddr hrel.input_size, offsetOf_eq hrel.heap_vaddr hrel.heap_size,
      hgf, hst, hx, stackOff, Bool.false_eq_true, hrel.stack_writable, hrel.input_writable,
      hrel.heap_writable]
    cases SbpfWordSem.inRegion SbpfWordSem.stackBase cfg.stackLen.toNat va.toBitVec w.bytes <;>
    cases SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec w.bytes <;>
    cases SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec w.bytes <;> rfl
  · simp only [Sbpf.GuestMem.storeWithCfg, hgaps, hg, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hframe, offsetOfGapped_eq hg hrel.stack_vaddr hrel.stack_size,
      offsetOf_eq hrel.input_vaddr hrel.input_size, offsetOf_eq hrel.heap_vaddr hrel.heap_size,
      hx, stackOff, hrel.stack_writable, hrel.input_writable, hrel.heap_writable]
    cases SbpfWordSem.inStack cfg va.toBitVec w.bytes <;>
    cases m.stack.isStackGapFault tcfg va (width w).bytes <;>
    cases SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec w.bytes <;>
    cases SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec w.bytes <;> rfl

end choice

/-! ## Loads -/

/-- Byte `k` of a flat region's access. -/
theorem region_addr (base va : Word) (k : Nat) :
    base + BitVec.ofNat 64 ((va - base).toNat + k) = va + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have := base.isLt
  have := va.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

theorem region_read {b : ByteArray} {base : Word} {len : Nat} {mem : SbpfWordSem.Bytes}
    (hs : b.size = len)
    (hb : ∀ i, i < b.size → (b.get! i).toBitVec = mem (base + BitVec.ofNat 64 i))
    (w : SbpfWordSem.MemWidth) {va : Word}
    (h : SbpfWordSem.inRegion base len va w.bytes = true) :
    readOff b (width w) (va - base).toNat =
      UInt64.ofBitVec (SbpfWordSem.readLE mem va w.bytes) := by
  simp only [SbpfWordSem.inRegion, Bool.and_eq_true, decide_eq_true_eq] at h
  exact readOff_eq b w _ mem va fun k hk => by rw [hb _ (by omega), region_addr]

/-- **Loads.** A load the word machine serves is trjitt's, with the same value. -/
theorem load_refines {cfg : SbpfWordSem.Cfg} {mem ro : SbpfWordSem.Bytes} {m : Sbpf.GuestMem}
    {tcfg : Sbpf.AgaveConfig} (hok : CfgOk cfg) (hgaps : tcfg.enableStackFrameGaps = cfg.gaps)
    (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize) (hrel : MemRel cfg mem ro m)
    (w : SbpfWordSem.MemWidth) (va : UInt64) (v : Word)
    (h : SbpfWordSem.load cfg mem ro w va.toBitVec = some v) :
    m.loadWithCfg tcfg (width w) va = some (UInt64.ofBitVec v) := by
  have hpos := bytes_pos w
  have hva : va.toBitVec.toNat = va.toNat := rfl
  rw [loadWithCfg_eq hgaps hframe hrel]
  unfold SbpfWordSem.load SbpfWordSem.ramOk SbpfWordSem.roOk at h
  cases hst : SbpfWordSem.inStack cfg va.toBitVec w.bytes
  · simp only [hst, Bool.false_or, Bool.or_eq_true] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hin : SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec w.bytes
    · cases hhp : SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec w.bytes
      · cases hro : SbpfWordSem.inRegion cfg.roVaddr cfg.roLen.toNat va.toBitVec w.bytes
        · simp [hin, hhp, hro] at h
        · simp only [hin, hhp, hro, Bool.false_eq_true, or_self, ↓reduceIte, Option.some.injEq] at h
          have hr := inRegion_iff.mp hro
          have hl := hok.ro
          rw [stackBase_toNat] at hl
          rw [gapFault_false hok hgaps hrel (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [region_read hrel.ro_size hrel.ro_bytes w hro, h]
      · simp only [hin, hhp, or_true, ↓reduceIte, Option.some.injEq] at h
        have hr := inRegion_iff.mp hhp
        rw [heapBase_toNat] at hr
        rw [gapFault_false hok hgaps hrel (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [region_read hrel.heap_size hrel.heap_bytes w hhp, h]
    · simp only [hin, true_or, ↓reduceIte, Option.some.injEq] at h
      have hr := inRegion_iff.mp hin
      rw [inputBase_toNat] at hr
      rw [gapFault_false hok hgaps hrel (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [region_read hrel.input_size hrel.input_bytes w hin, h]
  · simp only [hst, Bool.true_or, ↓reduceIte, Option.some.injEq] at h
    simp only [↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := inStack_spec hok hpos hst
    rw [← h]
    congr 1
    apply readOff_eq
    intro k hk
    rw [hrel.stack_bytes _ (by rw [hrel.stack_size]; omega)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [(h4 _ (by omega)).1 (by omega), BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-! ## Stores -/

/-- An address before `va` or from `va + n` on is not in `[va, va + n)`. -/
theorem far {a va : Word} {n : Nat} (hn : va.toNat + n ≤ 2 ^ 64)
    (h : a.toNat < va.toNat ∨ va.toNat + n ≤ a.toNat) : n ≤ (a - va).toNat := by
  have := a.isLt
  rw [BitVec.toNat_sub]
  omega

/-- The bytes of the written region: `f` places the region's bytes at their addresses. -/
theorem bytes_written {b : ByteArray} {mem : SbpfWordSem.Bytes} {f : Nat → Word}
    (hb : ∀ i, i < b.size → (b.get! i).toBitVec = mem (f i))
    (w : SbpfWordSem.MemWidth) {off : Nat} {va : Word} (val : UInt64)
    (hva : va.toNat + w.bytes ≤ 2 ^ 64) (hfit : off + w.bytes ≤ b.size)
    (hf : ∀ i, i < b.size →
      (off ≤ i ∧ i < off + w.bytes → (f i).toNat = va.toNat + (i - off)) ∧
      (¬ (off ≤ i ∧ i < off + w.bytes) →
        (f i).toNat < va.toNat ∨ va.toNat + w.bytes ≤ (f i).toNat)) :
    ∀ i, i < (Sbpf.writeBytesLE b off (width w) val).size →
      ((Sbpf.writeBytesLE b off (width w) val).get! i).toBitVec =
        SbpfWordSem.writeLE mem va w.bytes val.toBitVec (f i) := by
  intro i hi
  rw [Sbpf.writeBytesLE_size] at hi
  rw [writeBytesLE_get! b off w val hfit]
  by_cases hc : off ≤ i ∧ i < off + w.bytes
  · have e : f i = va + BitVec.ofNat 64 (i - off) := by
      apply BitVec.eq_of_toNat_eq
      rw [(hf i hi).1 hc, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e, SbpfWordSem.writeLE_at _ _ _ _ _ (by omega) (by omega)]
    simp only [hc, and_self, ↓reduceIte]
  · rw [SbpfWordSem.writeLE_of_ge _ _ _ _ _ (far hva ((hf i hi).2 hc)), ← hb i hi]
    simp only [hc, ↓reduceIte]

/-- The bytes of a region the write does not reach. -/
theorem bytes_kept {b : ByteArray} {mem : SbpfWordSem.Bytes} {f : Nat → Word}
    (hb : ∀ i, i < b.size → (b.get! i).toBitVec = mem (f i)) {va : Word} {n : Nat} (v : Word)
    (hva : va.toNat + n ≤ 2 ^ 64)
    (hf : ∀ i, i < b.size → (f i).toNat < va.toNat ∨ va.toNat + n ≤ (f i).toNat) :
    ∀ i, i < b.size → (b.get! i).toBitVec = SbpfWordSem.writeLE mem va n v (f i) := by
  intro i hi
  rw [SbpfWordSem.writeLE_of_ge _ _ _ _ _ (far hva (hf i hi)), hb i hi]

theorem flat_toNat {base : Word} {i : Nat} (h : base.toNat + i < 2 ^ 64) :
    (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **Stores.** A store the word machine serves is trjitt's, and the memories stay related. -/
theorem store_refines {cfg : SbpfWordSem.Cfg} {mem ro mem' : SbpfWordSem.Bytes}
    {m : Sbpf.GuestMem} {tcfg : Sbpf.AgaveConfig} (hok : CfgOk cfg)
    (hgaps : tcfg.enableStackFrameGaps = cfg.gaps)
    (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize) (hrel : MemRel cfg mem ro m)
    (w : SbpfWordSem.MemWidth) (va val : UInt64)
    (h : SbpfWordSem.store cfg mem w va.toBitVec val.toBitVec = some mem') :
    ∃ m', m.storeWithCfg tcfg (width w) va val = some m' ∧ MemRel cfg mem' ro m' := by
  have hpos := bytes_pos w
  have hva : va.toBitVec.toNat = va.toNat := rfl
  have hheap := hok.heap
  have hinput := hok.input
  have hS : ∀ i, i < m.stack.data.size → 2 ^ 33 ≤ (stackVaddr cfg.gaps i).toNat ∧
      (stackVaddr cfg.gaps i).toNat < 2 ^ 33 + 2 ^ 32 :=
    fun i hi => stackVaddr_range hok (by rw [← hrel.stack_size]; exact hi)
  have hH : ∀ i, i < m.heap.data.size →
      (SbpfWordSem.heapBase + BitVec.ofNat 64 i).toNat = 2 ^ 33 + 2 ^ 32 + i ∧ i < 2 ^ 32 := by
    intro i hi
    rw [hrel.heap_size] at hi
    exact ⟨flat_toNat (by rw [heapBase_toNat]; omega), by omega⟩
  have hI : ∀ i, i < m.input.data.size →
      (SbpfWordSem.inputBase + BitVec.ofNat 64 i).toNat = 2 ^ 34 + i := by
    intro i hi
    rw [hrel.input_size] at hi
    exact flat_toNat (by rw [inputBase_toNat]; omega)
  rw [storeWithCfg_eq hgaps hframe hrel]
  unfold SbpfWordSem.store SbpfWordSem.ramOk at h
  cases hst : SbpfWordSem.inStack cfg va.toBitVec w.bytes
  · simp only [hst, Bool.false_or, Bool.or_eq_true] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hin : SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec w.bytes
    · cases hhp : SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec w.bytes
      · simp [hin, hhp] at h
      · simp only [hin, hhp, or_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hr := inRegion_iff.mp hhp
        have e : (va.toBitVec - SbpfWordSem.heapBase).toNat = va.toNat - (2 ^ 33 + 2 ^ 32) :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hr.1)
        rw [heapBase_toNat] at hr
        rw [gapFault_false hok hgaps hrel (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsz := hrel.heap_size
        exact ⟨_, rfl, { hrel with
          stack_bytes := bytes_kept hrel.stack_bytes _ (by omega)
            fun i hi => by have := hS i hi; omega
          input_bytes := bytes_kept hrel.input_bytes _ (by omega)
            fun i hi => by have := hI i hi; omega
          heap_size := by rw [← hsz]; exact Sbpf.writeBytesLE_size _ _ _ _
          heap_bytes := bytes_written hrel.heap_bytes w val (by omega) (by omega)
            fun i hi => by have := hH i hi; rw [e]; omega }⟩
    · simp only [hin, true_or, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hr := inRegion_iff.mp hin
      have e : (va.toBitVec - SbpfWordSem.inputBase).toNat = va.toNat - 2 ^ 34 :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr hr.1)
      rw [inputBase_toNat] at hr
      rw [gapFault_false hok hgaps hrel (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsz := hrel.input_size
      exact ⟨_, rfl, { hrel with
        stack_bytes := bytes_kept hrel.stack_bytes _ (by omega)
          fun i hi => by have := hS i hi; omega
        heap_bytes := bytes_kept hrel.heap_bytes _ (by omega)
          fun i hi => by have := hH i hi; omega
        input_size := by rw [← hsz]; exact Sbpf.writeBytesLE_size _ _ _ _
        input_bytes := bytes_written hrel.input_bytes w val (by omega) (by omega)
          fun i hi => by have := hI i hi; rw [e]; omega }⟩
  · simp only [hst, Bool.true_or, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := inStack_spec hok hpos hst
    have hsz := hrel.stack_size
    rw [← hsz] at h3 h4
    exact ⟨_, rfl, { hrel with
      stack_size := by rw [← hsz]; exact Sbpf.writeBytesLE_size _ _ _ _
      stack_bytes := bytes_written hrel.stack_bytes w val (by omega) h3 h4
      heap_bytes := bytes_kept hrel.heap_bytes _ (by omega)
        fun i hi => by have := hH i hi; omega
      input_bytes := bytes_kept hrel.input_bytes _ (by omega)
        fun i hi => by have := hI i hi; omega }⟩

end SolanaLift.SbpfZkExec
