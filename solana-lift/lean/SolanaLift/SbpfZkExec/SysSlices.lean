-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.SysBase

/-!
# Syscall slices: the word machine's reads and writes are the handler's

A slice the word machine serves (`readSlice`, `writeSlice`, `canWrite`) is resolved by the
reference handler to the same bytes, a write keeps the memories related, and the offsets the
handler compares and aligns are the word machine's.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt
open Trjitt.SvmSyscalls (resolveReadSlice readGuestSlice locateWrite blitGuestSliceFrom
  writeGuestSlice fillGuestSlice canWriteGuestSlice SliceDst)

set_option autoImplicit false

/-! ## Bytes -/

theorem byteList_getElem? (b : ByteArray) (i : Nat) :
    (byteList b)[i]? = if i < b.size then some (b.get! i).toBitVec else none := by
  rcases b with ⟨a⟩
  simp only [byteList, byteArray_toList, List.getElem?_map, Array.getElem?_toList, ByteArray.get!,
    ByteArray.size]
  by_cases h : i < a.size <;> simp [h]

theorem readBytes_getElem? (m : SbpfWordSem.Bytes) (va : Word) (n i : Nat) :
    (SbpfWordSem.readBytes m va n)[i]? =
      if i < n then some (m (va + BitVec.ofNat 64 i)) else none := by
  by_cases h : i < n <;> simp [SbpfWordSem.readBytes, h]

/-- Bytes `off ..` of a buffer are a word-machine read when they agree one by one. -/
theorem slice_eq_readBytes {b : ByteArray} {off n : Nat} {mem : SbpfWordSem.Bytes} {va : Word}
    (hfit : off + n ≤ b.size)
    (h : ∀ k, k < n → (b.get! (off + k)).toBitVec = mem (va + BitVec.ofNat 64 k)) :
    ((byteList b).drop off).take n = SbpfWordSem.readBytes mem va n := by
  apply List.ext_getElem?
  intro i
  rw [readBytes_getElem?, List.getElem?_take, List.getElem?_drop, byteList_getElem?]
  by_cases hi : i < n
  · have h1 : off + i < b.size := by omega
    simp only [hi, h1, ↓reduceIte, h i hi]
  · simp only [hi, ↓reduceIte]

theorem writeBytes_at (m : SbpfWordSem.Bytes) (va : Word) (bs : SbpfWordSem.ByteList) {k : Nat}
    (hk : k < bs.length) (hk64 : k < 2 ^ 64) :
    SbpfWordSem.writeBytes m va bs (va + BitVec.ofNat 64 k) = bs[k] := by
  have e : (va + BitVec.ofNat 64 k - va).toNat = k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  simp only [SbpfWordSem.writeBytes, e, List.getElem?_eq_getElem hk]

theorem writeBytes_of_ge (m : SbpfWordSem.Bytes) (va : Word) (bs : SbpfWordSem.ByteList) {a : Word}
    (h : bs.length ≤ (a - va).toNat) : SbpfWordSem.writeBytes m va bs a = m a := by
  simp only [SbpfWordSem.writeBytes, List.getElem?_eq_none h]

theorem blitBytesSlice_get! (dst src : ByteArray) (dstOff srcOff n : Nat)
    (hs : srcOff + n ≤ src.size) (hd : dstOff + n ≤ dst.size) (i : Nat) (hi : i < dst.size) :
    (SvmSyscalls.blitBytesSlice dst dstOff src srcOff n).get! i =
      if dstOff ≤ i ∧ i < dstOff + n then src.get! (srcOff + (i - dstOff)) else dst.get! i := by
  rcases dst with ⟨d⟩
  rcases src with ⟨s⟩
  simp only [ByteArray.size] at hs hd hi
  have hm : min n (s.size - srcOff) = n := by omega
  have e : (SvmSyscalls.blitBytesSlice ⟨d⟩ dstOff ⟨s⟩ srcOff n) =
      ⟨d.extract 0 dstOff ++ s.extract srcOff (srcOff + n) ++ d.extract (dstOff + n)⟩ := by
    simp only [SvmSyscalls.blitBytesSlice, ByteArray.size, hs, hd, decide_true, Bool.and_self,
      ↓reduceIte, ByteArray.copySlice, hm]
  rw [e]
  simp only [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_append, Array.size_append, Array.size_extract, Array.getElem?_extract]
  by_cases h1 : i < dstOff
  · have c1 : i < min dstOff d.size - 0 + (min (srcOff + n) s.size - srcOff) := by omega
    have c2 : i < min dstOff d.size - 0 := by omega
    have c3 : ¬ (dstOff ≤ i ∧ i < dstOff + n) := by omega
    simp only [c1, c2, c3, ↓reduceIte, Nat.zero_add]
  · by_cases h2 : i < dstOff + n
    · have c1 : i < min dstOff d.size - 0 + (min (srcOff + n) s.size - srcOff) := by omega
      have c2 : ¬ i < min dstOff d.size - 0 := by omega
      have c3 : dstOff ≤ i ∧ i < dstOff + n := by omega
      have c4 : i - (min dstOff d.size - 0) < min (srcOff + n) s.size - srcOff := by omega
      have c5 : i - (min dstOff d.size - 0) = i - dstOff := by omega
      simp only [c1, c2, c3, ↓reduceIte, and_self, c5]
      simp only [c5] at c4
      simp only [c4, ↓reduceIte]
    · have c1 : ¬ i < min dstOff d.size - 0 + (min (srcOff + n) s.size - srcOff) := by omega
      have c3 : ¬ (dstOff ≤ i ∧ i < dstOff + n) := by omega
      have c4 : i - (min dstOff d.size - 0 + (min (srcOff + n) s.size - srcOff)) <
          min d.size d.size - (dstOff + n) := by omega
      have c5 : dstOff + n + (i - (min dstOff d.size - 0 + (min (srcOff + n) s.size - srcOff))) =
          i := by omega
      simp only [c1, c3, c4, c5, ↓reduceIte]

theorem fillBytes_get! (dst : ByteArray) (off n : Nat) (val : UInt8) (hd : off + n ≤ dst.size)
    (i : Nat) :
    (SvmSyscalls.fillBytes dst off n val).get! i =
      if off ≤ i ∧ i < off + n then val else dst.get! i := by
  have go : ∀ (k : Nat) (acc : ByteArray), off + k ≤ acc.size →
      (SvmSyscalls.fillBytesSpec.go off val k acc).get! i =
        if off ≤ i ∧ i < off + k then val else acc.get! i := by
    intro k
    induction k with
    | zero =>
      intro acc _
      have : ¬ (off ≤ i ∧ i < off + 0) := by omega
      simp only [SvmSyscalls.fillBytesSpec.go, this, ↓reduceIte]
    | succ k ih =>
      intro acc h
      rw [SvmSyscalls.fillBytesSpec.go, ih _ (by rw [ByteArray.size_set!]; omega), get!_set!]
      by_cases h1 : off ≤ i ∧ i < off + k
      · have : off ≤ i ∧ i < off + (k + 1) := by omega
        simp only [h1, this, and_self, ↓reduceIte]
      · by_cases h2 : off + k = i
        · have h3 : off ≤ i ∧ i < off + (k + 1) := by omega
          have h4 : i < acc.size := by omega
          simp only [h2, h3, h4, ↓reduceIte, and_self, ite_self]
        · have h3 : ¬ (off ≤ i ∧ i < off + (k + 1)) := by omega
          simp only [h1, h2, h3, ↓reduceIte, false_and]
  exact go n dst hd

/-! ## Where a slice lies -/

theorem stackOffset_eq (cfg : SbpfWordSem.Cfg) (va : Word) :
    SbpfWordSem.stackOffset cfg va = stackOff cfg.gaps va := by
  unfold SbpfWordSem.stackOffset stackOff physOff
  cases cfg.gaps <;> rfl

section slices

variable {cfg : SbpfWordSem.Cfg} {mem ro : SbpfWordSem.Bytes} {m : Sbpf.GuestMem}
  {tcfg : Sbpf.AgaveConfig} (hok : CfgOk cfg) (hgaps : tcfg.enableStackFrameGaps = cfg.gaps)
  (hframe : tcfg.stackFrameSize = SbpfWordSem.frameSize) (hrel : MemRel cfg mem ro m)
  {va n : UInt64}
include hok hgaps hframe hrel

omit hok in
/-- A slice in one stack frame is where the handler puts it. -/
theorem sliceOffset_inStack (h : SbpfWordSem.inStack cfg va.toBitVec n.toNat = true) :
    m.stack.sliceOffset tcfg va n = some (stackOff cfg.gaps va.toBitVec) := by
  unfold Sbpf.MemRegion.sliceOffset
  cases hg : cfg.gaps
  · simp only [SbpfWordSem.inStack, hg, Bool.false_eq_true, ↓reduceIte] at h
    simp only [hgaps, hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte, stackOff,
      offsetOf_eq_len hrel.stack_vaddr hrel.stack_size, h]
  · simp only [SbpfWordSem.inStack, hg, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, ⟨h2, -⟩, h4⟩ := h
    have e : (va - m.stack.vaddr).toNat = (va.toBitVec - SbpfWordSem.stackBase).toNat := by
      rw [← hrel.stack_vaddr]; rfl
    have e' : va ≥ m.stack.vaddr := by
      show m.stack.vaddr.toBitVec ≤ va.toBitVec
      rw [hrel.stack_vaddr]; exact h1
    have e0 : (SbpfWordSem.frameSize != 0) = true := rfl
    simp only [hgaps, hg, hframe, e0, Bool.and_self, ↓reduceIte, e', e, h2, hrel.stack_size, h4,
      stackOff, physOff, Nat.reduceBEq, Bool.false_eq_true]

/-- A slice outside the stack's 4 GiB window is not on the handler's stack. -/
theorem sliceOffset_outside (hn : 0 < n.toNat)
    (h : va.toNat < 2 ^ 33 ∨ 2 ^ 33 + 2 ^ 32 ≤ va.toNat) :
    m.stack.sliceOffset tcfg va n = none := by
  have hs := hok.stack
  have hv : m.stack.vaddr.toNat = 2 ^ 33 := by
    rw [← stackBase_toNat, ← hrel.stack_vaddr]; rfl
  have hsz := hrel.stack_size
  unfold Sbpf.MemRegion.sliceOffset
  cases hg : cfg.gaps
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, Nat.one_mul] at hs
    simp only [hgaps, hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      offsetOf_eq_len hrel.stack_vaddr hrel.stack_size]
    have : ¬ SbpfWordSem.inRegion SbpfWordSem.stackBase cfg.stackLen.toNat va.toBitVec
        n.toNat = true := by
      rw [inRegion_iff, stackBase_toNat]
      show ¬ (_ ≤ va.toNat ∧ va.toNat - _ + _ ≤ _)
      omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
  · simp only [hg, ↓reduceIte] at hs
    have e0 : (SbpfWordSem.frameSize != 0) = true := rfl
    simp only [hgaps, hg, hframe, e0, Bool.and_self, ↓reduceIte]
    split
    · rename_i hge
      rw [UInt64.toNat_sub_of_le _ _ hge, hv]
      have hge' : m.stack.vaddr.toNat ≤ va.toNat := UInt64.le_iff_toNat_le.mp hge
      split
      · rfl
      · have : ¬ (va.toNat - 2 ^ 33) / SbpfWordSem.frameSize / 2 * SbpfWordSem.frameSize +
            (va.toNat - 2 ^ 33) % SbpfWordSem.frameSize + n.toNat ≤ m.stack.data.size := by
          simp only [SbpfWordSem.frameSize]
          omega
        simp only [this, ↓reduceIte]
    · rfl

/-- The region of a served non-empty slice, in the order both machines look: the same region, at
the same offset. -/
theorem slice_cases (hn : 0 < n.toNat)
    (h : SbpfWordSem.ramOk cfg va.toBitVec n.toNat = true ∨
      SbpfWordSem.roOk cfg va.toBitVec n.toNat = true) :
    (SbpfWordSem.inStack cfg va.toBitVec n.toNat = true ∧
      m.stack.sliceOffset tcfg va n = some (stackOff cfg.gaps va.toBitVec)) ∨
    (SbpfWordSem.inStack cfg va.toBitVec n.toNat = false ∧ m.stack.sliceOffset tcfg va n = none ∧
      ((SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec n.toNat = true ∧
          m.input.offsetOf va n = some (va.toBitVec - SbpfWordSem.inputBase).toNat) ∨
        (SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec n.toNat = false ∧
          m.input.offsetOf va n = none ∧
          ((SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec n.toNat = true ∧
              m.heap.offsetOf va n = some (va.toBitVec - SbpfWordSem.heapBase).toNat) ∨
            (SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec n.toNat =
                false ∧ m.heap.offsetOf va n = none ∧
              SbpfWordSem.roOk cfg va.toBitVec n.toNat = true ∧
              m.rodata.offsetOf va n = some (va.toBitVec - cfg.roVaddr).toNat))))) := by
  have hva : va.toBitVec.toNat = va.toNat := rfl
  cases hst : SbpfWordSem.inStack cfg va.toBitVec n.toNat
  · refine .inr ⟨rfl, ?_⟩
    cases hin : SbpfWordSem.inRegion SbpfWordSem.inputBase cfg.inputLen.toNat va.toBitVec n.toNat
    · cases hhp : SbpfWordSem.inRegion SbpfWordSem.heapBase cfg.heapLen.toNat va.toBitVec n.toNat
      · have hro : SbpfWordSem.roOk cfg va.toBitVec n.toNat = true := by
          simpa [SbpfWordSem.ramOk, hst, hin, hhp] using h
        have hr := inRegion_iff.mp hro
        have hl := hok.ro
        rw [stackBase_toNat] at hl
        refine ⟨sliceOffset_outside hok hgaps hframe hrel hn (by omega), .inr ⟨rfl, ?_, .inr
          ⟨rfl, ?_, hro, ?_⟩⟩⟩
        · simp [offsetOf_eq_len hrel.input_vaddr hrel.input_size, hin]
        · simp [offsetOf_eq_len hrel.heap_vaddr hrel.heap_size, hhp]
        · unfold SbpfWordSem.roOk at hro
          simp [offsetOf_eq_len hrel.ro_vaddr hrel.ro_size, hro]
      · have hr := inRegion_iff.mp hhp
        rw [heapBase_toNat] at hr
        refine ⟨sliceOffset_outside hok hgaps hframe hrel hn (by omega), .inr ⟨rfl, ?_, .inl
          ⟨rfl, ?_⟩⟩⟩
        · simp [offsetOf_eq_len hrel.input_vaddr hrel.input_size, hin]
        · simp [offsetOf_eq_len hrel.heap_vaddr hrel.heap_size, hhp]
    · have hr := inRegion_iff.mp hin
      rw [inputBase_toNat] at hr
      refine ⟨sliceOffset_outside hok hgaps hframe hrel hn (by omega), .inl ⟨rfl, ?_⟩⟩
      simp [offsetOf_eq_len hrel.input_vaddr hrel.input_size, hin]
  · exact .inl ⟨rfl, sliceOffset_inStack hgaps hframe hrel hst⟩

omit hgaps hframe in
theorem stack_slice_bytes (hn : 0 < n.toNat)
    (h : SbpfWordSem.inStack cfg va.toBitVec n.toNat = true) :
    stackOff cfg.gaps va.toBitVec + n.toNat ≤ m.stack.data.size ∧
      ∀ k, k < n.toNat → (m.stack.data.get! (stackOff cfg.gaps va.toBitVec + k)).toBitVec =
        mem (va.toBitVec + BitVec.ofNat 64 k) := by
  obtain ⟨h1, h2, h3, h4⟩ := inStack_spec hok hn h
  refine ⟨by rw [hrel.stack_size]; exact h3, fun k hk => ?_⟩
  rw [hrel.stack_bytes _ (by rw [hrel.stack_size]; omega)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [(h4 _ (by omega)).1 (by omega), BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit hok hgaps hframe hrel in
theorem flat_slice_bytes {b : ByteArray} {base : Word} {len : Nat} {f : SbpfWordSem.Bytes}
    (hs : b.size = len)
    (hb : ∀ i, i < b.size → (b.get! i).toBitVec = f (base + BitVec.ofNat 64 i))
    (h : SbpfWordSem.inRegion base len va.toBitVec n.toNat = true) :
    (va.toBitVec - base).toNat + n.toNat ≤ b.size ∧
      ∀ k, k < n.toNat → (b.get! ((va.toBitVec - base).toNat + k)).toBitVec =
        f (va.toBitVec + BitVec.ofNat 64 k) := by
  simp only [SbpfWordSem.inRegion, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨by omega, fun k hk => by rw [hb _ (by omega), region_addr]⟩

/-! ## Reads -/

/-- **A slice the word machine reads** is resolved by the handler, to the same bytes. -/
theorem resolveReadSlice_refines {bs : SbpfWordSem.ByteList}
    (h : SbpfWordSem.readSlice cfg mem ro va.toBitVec n.toNat = some bs) :
    ∃ buf off, resolveReadSlice tcfg m va n = some (buf, off) ∧ off + n.toNat ≤ buf.size ∧
      ((byteList buf).drop off).take n.toNat = bs := by
  unfold SbpfWordSem.readSlice at h
  unfold SvmSyscalls.resolveReadSlice
  by_cases hz : n.toNat = 0
  · have hz' : n = 0 := UInt64.toNat_inj.mp hz
    subst hz'
    cases h
    exact ⟨ByteArray.empty, 0, rfl, Nat.le_refl _, rfl⟩
  · have hz' : (n == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro e; subst e; exact hz rfl
    have hn : 0 < n.toNat := by omega
    simp only [hz, ↓reduceIte] at h
    simp only [hz', Bool.false_eq_true, ↓reduceIte]
    have hs : SbpfWordSem.ramOk cfg va.toBitVec n.toNat = true ∨
        SbpfWordSem.roOk cfg va.toBitVec n.toNat = true := by
      cases h1 : SbpfWordSem.ramOk cfg va.toBitVec n.toNat
      · cases h2 : SbpfWordSem.roOk cfg va.toBitVec n.toNat
        · simp [h1, h2] at h
        · exact .inr rfl
      · exact .inl rfl
    rcases slice_cases hok hgaps hframe hrel hn hs with ⟨a, e⟩ | ⟨a, e, ⟨b, f⟩ | ⟨b, f, ⟨c, g⟩ |
      ⟨c, g, d, k⟩⟩⟩
    · simp only [SbpfWordSem.ramOk, a, Bool.true_or, ↓reduceIte, Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := stack_slice_bytes hok hrel hn a
      exact ⟨_, _, by rw [e], h1, by rw [← h]; exact slice_eq_readBytes h1 h2⟩
    · simp only [SbpfWordSem.ramOk, a, b, Bool.false_or, Bool.true_or, ↓reduceIte,
        Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := flat_slice_bytes hrel.input_size hrel.input_bytes b
      exact ⟨_, _, by rw [e, f], h1, by rw [← h]; exact slice_eq_readBytes h1 h2⟩
    · simp only [SbpfWordSem.ramOk, a, b, c, Bool.false_or, ↓reduceIte, Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := flat_slice_bytes hrel.heap_size hrel.heap_bytes c
      exact ⟨_, _, by rw [e, f, g], h1, by rw [← h]; exact slice_eq_readBytes h1 h2⟩
    · simp only [SbpfWordSem.ramOk, a, b, c, d, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := flat_slice_bytes hrel.ro_size hrel.ro_bytes d
      exact ⟨_, _, by rw [e, f, g, k], h1, by rw [← h]; exact slice_eq_readBytes h1 h2⟩

theorem readGuestSlice_refines {bs : SbpfWordSem.ByteList}
    (h : SbpfWordSem.readSlice cfg mem ro va.toBitVec n.toNat = some bs) :
    ∃ b, readGuestSlice tcfg m va n = some b ∧ byteList b = bs := by
  obtain ⟨buf, off, h1, h2, h3⟩ := resolveReadSlice_refines hok hgaps hframe hrel h
  unfold SvmSyscalls.readGuestSlice
  rw [h1]
  by_cases hz : n = 0
  · subst hz
    refine ⟨ByteArray.empty, rfl, ?_⟩
    rw [← h3]
    simp [byteList, byteArray_toList]
  · have hz' : (n == 0) = false := beq_eq_false_iff_ne.mpr hz
    refine ⟨buf.extract off (off + n.toNat), by simp only [hz', Bool.false_eq_true, ↓reduceIte], ?_⟩
    rw [byteList_extract, Nat.add_sub_cancel_left, h3]

/-! ## Writes -/

/-- **Where a writable slice lies, and what writing it does.** The handler finds the region the
word machine does, at `ramOffset`; replacing the slice's bytes there and in the word machine's
memory keeps the memories related. -/
theorem locateWrite_refines (hn : 0 < n.toNat)
    (h : SbpfWordSem.ramOk cfg va.toBitVec n.toNat = true) :
    ∃ d o, locateWrite tcfg m va n = some (d, o) ∧
      SbpfWordSem.ramOffset cfg va.toBitVec n.toNat = some o ∧
      (d.region m).writable = true ∧ o + n.toNat ≤ (d.region m).data.size ∧
      ∀ (mem' : SbpfWordSem.Bytes) (g : Nat → BitVec 8) (data : ByteArray),
        (∀ k, k < n.toNat → mem' (va.toBitVec + BitVec.ofNat 64 k) = g k) →
        (∀ a, n.toNat ≤ (a - va.toBitVec).toNat → mem' a = mem a) →
        data.size = (d.region m).data.size →
        (∀ i, i < (d.region m).data.size → (data.get! i).toBitVec =
          if o ≤ i ∧ i < o + n.toNat then g (i - o) else ((d.region m).data.get! i).toBitVec) →
        MemRel cfg mem' ro (m.setSlice d data) := by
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
  -- a region the slice does not reach
  have kept : ∀ {mem' : SbpfWordSem.Bytes} {b : ByteArray} {f : Nat → Word},
      va.toNat + n.toNat ≤ 2 ^ 64 →
      (∀ a, n.toNat ≤ (a - va.toBitVec).toNat → mem' a = mem a) →
      (∀ i, i < b.size → (b.get! i).toBitVec = mem (f i)) →
      (∀ i, i < b.size → (f i).toNat < va.toNat ∨ va.toNat + n.toNat ≤ (f i).toNat) →
      ∀ i, i < b.size → (b.get! i).toBitVec = mem' (f i) := by
    intro mem' b f h64 hkeep hb hf i hi
    rw [hkeep _ (far h64 (hf i hi)), hb i hi]
  -- the region the slice lies in
  have written : ∀ {mem' : SbpfWordSem.Bytes} {g : Nat → BitVec 8} {b data : ByteArray}
      {f : Nat → Word} {o : Nat}, va.toNat + n.toNat ≤ 2 ^ 64 →
      (∀ k, k < n.toNat → mem' (va.toBitVec + BitVec.ofNat 64 k) = g k) →
      (∀ a, n.toNat ≤ (a - va.toBitVec).toNat → mem' a = mem a) →
      (∀ i, i < b.size → (b.get! i).toBitVec = mem (f i)) → data.size = b.size →
      (∀ i, i < b.size → (data.get! i).toBitVec =
        if o ≤ i ∧ i < o + n.toNat then g (i - o) else (b.get! i).toBitVec) →
      (∀ i, i < b.size → (o ≤ i ∧ i < o + n.toNat → (f i).toNat = va.toNat + (i - o)) ∧
        (¬ (o ≤ i ∧ i < o + n.toNat) →
          (f i).toNat < va.toNat ∨ va.toNat + n.toNat ≤ (f i).toNat)) →
      ∀ i, i < data.size → (data.get! i).toBitVec = mem' (f i) := by
    intro mem' g b data f o h64 hat hkeep hb hsz hd hf i hi
    rw [hsz] at hi
    rw [hd i hi]
    by_cases hc : o ≤ i ∧ i < o + n.toNat
    · have e : f i = va.toBitVec + BitVec.ofNat 64 (i - o) := by
        apply BitVec.eq_of_toNat_eq
        rw [(hf i hi).1 hc, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      simp only [hc, and_self, ↓reduceIte]
      rw [e, hat _ (by omega)]
    · simp only [hc, ↓reduceIte]
      rw [hkeep _ (far h64 ((hf i hi).2 hc)), hb i hi]
  unfold SvmSyscalls.locateWrite SbpfWordSem.ramOffset
  rcases slice_cases hok hgaps hframe hrel hn (.inl h) with ⟨a, e⟩ | ⟨a, e, ⟨b, f⟩ | ⟨b, f, ⟨c, g⟩ |
    ⟨c, g, d, k⟩⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := inStack_spec hok hn a
    rw [← hrel.stack_size] at h3 h4
    refine ⟨.stack, _, by rw [e], by simp only [a, ↓reduceIte, stackOffset_eq],
      hrel.stack_writable, h3, fun mem' g data hat hkeep hsz hd => ?_⟩
    exact { hrel with
      stack_size := hsz.trans hrel.stack_size
      stack_bytes := written (by omega) hat hkeep hrel.stack_bytes hsz hd h4
      heap_bytes := kept (by omega) hkeep hrel.heap_bytes fun i hi => by have := hH i hi; omega
      input_bytes := kept (by omega) hkeep hrel.input_bytes fun i hi => by
        have := hI i hi; omega }
  · have hr := inRegion_iff.mp b
    have e2 : (va.toBitVec - SbpfWordSem.inputBase).toNat = va.toNat - 2 ^ 34 :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hr.1)
    rw [inputBase_toNat, ← hrel.input_size] at hr
    refine ⟨.input, _, by rw [e, f], by simp only [a, b, Bool.false_eq_true, ↓reduceIte],
      hrel.input_writable, by show _ ≤ m.input.data.size; omega,
      fun mem' g data hat hkeep hsz hd => ?_⟩
    exact { hrel with
      stack_bytes := kept (by rw [hrel.input_size] at hr; omega) hkeep hrel.stack_bytes
        fun i hi => by have := hS i hi; omega
      heap_bytes := kept (by rw [hrel.input_size] at hr; omega) hkeep hrel.heap_bytes
        fun i hi => by have := hH i hi; omega
      input_size := hsz.trans hrel.input_size
      input_bytes := written (by rw [hrel.input_size] at hr; omega) hat hkeep hrel.input_bytes hsz
        hd fun i hi => by have := hI i hi; rw [e2]; omega }
  · have hr := inRegion_iff.mp c
    have e2 : (va.toBitVec - SbpfWordSem.heapBase).toNat = va.toNat - (2 ^ 33 + 2 ^ 32) :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hr.1)
    rw [heapBase_toNat, ← hrel.heap_size] at hr
    refine ⟨.heap, _, by rw [e, f, g], by simp only [a, b, c, Bool.false_eq_true, ↓reduceIte],
      hrel.heap_writable, by show _ ≤ m.heap.data.size; omega,
      fun mem' g data hat hkeep hsz hd => ?_⟩
    exact { hrel with
      stack_bytes := kept (by rw [hrel.heap_size] at hr; omega) hkeep hrel.stack_bytes
        fun i hi => by have := hS i hi; omega
      input_bytes := kept (by rw [hrel.heap_size] at hr; omega) hkeep hrel.input_bytes
        fun i hi => by have := hI i hi; rw [hrel.heap_size] at hr; omega
      heap_size := hsz.trans hrel.heap_size
      heap_bytes := written (by rw [hrel.heap_size] at hr; omega) hat hkeep hrel.heap_bytes hsz
        hd fun i hi => by have := hH i hi; rw [e2]; omega }
  · simp [SbpfWordSem.ramOk, a, b, c] at h

/-- A write of `bs` at a served slice, by any region update that puts `bs` there. -/
theorem writeSlice_refines {bs : SbpfWordSem.ByteList} {mem' : SbpfWordSem.Bytes}
    (hn : 0 < n.toNat) (hlen : bs.length = n.toNat)
    (h : SbpfWordSem.writeSlice cfg mem va.toBitVec bs = some mem') :
    ∃ d o, locateWrite tcfg m va n = some (d, o) ∧ (d.region m).writable = true ∧
      o + n.toNat ≤ (d.region m).data.size ∧
      ∀ data : ByteArray, data.size = (d.region m).data.size →
        (∀ i, i < (d.region m).data.size → (data.get! i).toBitVec =
          if o ≤ i ∧ i < o + n.toNat then bs[i - o]?.getD 0#8
          else ((d.region m).data.get! i).toBitVec) →
        MemRel cfg mem' ro (m.setSlice d data) := by
  have hz : ¬ bs.length = 0 := by omega
  have hlt := n.toNat_lt
  simp only [SbpfWordSem.writeSlice, hz, ↓reduceIte, Option.ite_none_right_eq_some,
    Option.some.injEq] at h
  obtain ⟨hram, rfl⟩ := h
  rw [hlen] at hram
  obtain ⟨d, o, h1, -, h3, h4, h5⟩ := locateWrite_refines hok hgaps hframe hrel hn hram
  refine ⟨d, o, h1, h3, h4, fun data hsz hd => h5 _ (fun k => bs[k]?.getD 0#8) data ?_ ?_ hsz hd⟩
  · intro k hk
    rw [writeBytes_at _ _ _ (by omega) (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  · intro a ha
    exact writeBytes_of_ge _ _ _ (by omega)

omit hok hgaps hframe hrel in
theorem writeSlice_nil {bs : SbpfWordSem.ByteList} {mem' : SbpfWordSem.Bytes} {a : Word}
    (hlen : bs.length = 0) (h : SbpfWordSem.writeSlice cfg mem a bs = some mem') : mem' = mem := by
  simp only [SbpfWordSem.writeSlice, hlen, ↓reduceIte, Option.some.injEq] at h
  exact h.symm

/-- **A write of bytes of a buffer.** -/
theorem blitGuestSliceFrom_refines {src : ByteArray} {off : Nat} {bs : SbpfWordSem.ByteList}
    {mem' : SbpfWordSem.Bytes} (hlen : bs.length = n.toNat) (hsz : off + n.toNat ≤ src.size)
    (hbs : bs = ((byteList src).drop off).take n.toNat)
    (h : SbpfWordSem.writeSlice cfg mem va.toBitVec bs = some mem') :
    ∃ m', blitGuestSliceFrom tcfg m va src off n = some m' ∧ MemRel cfg mem' ro m' := by
  unfold SvmSyscalls.blitGuestSliceFrom
  by_cases hz : n = 0
  · subst hz
    cases writeSlice_nil hlen h
    exact ⟨m, rfl, hrel⟩
  · have hz' : (n == 0) = false := beq_eq_false_iff_ne.mpr hz
    have hn : 0 < n.toNat := Nat.pos_of_ne_zero fun e => hz (UInt64.toNat_inj.mp e)
    obtain ⟨d, o, h1, h2, h3, h4⟩ := writeSlice_refines hok hgaps hframe hrel hn hlen h
    simp only [hz', Bool.false_eq_true, ↓reduceIte, h1, h2]
    refine ⟨_, rfl, h4 _ (SvmSyscalls.blitBytesSlice_size _ _ _ _ _) fun i hi => ?_⟩
    rw [blitBytesSlice_get! _ _ _ _ _ hsz h3 i hi]
    by_cases hc : o ≤ i ∧ i < o + n.toNat
    · have c1 : i - o < n.toNat := by omega
      have c2 : off + (i - o) < src.size := by omega
      simp only [hc, and_self, ↓reduceIte, hbs, List.getElem?_take, List.getElem?_drop,
        byteList_getElem?, c1, c2, Option.getD_some]
    · simp only [hc, ↓reduceIte]

/-- **A write of a whole buffer.** -/
theorem writeGuestSlice_refines {b : ByteArray} {mem' : SbpfWordSem.Bytes}
    (h : SbpfWordSem.writeSlice cfg mem va.toBitVec (byteList b) = some mem') :
    ∃ m', writeGuestSlice tcfg m va b = some m' ∧ MemRel cfg mem' ro m' := by
  unfold SvmSyscalls.writeGuestSlice
  by_cases hz : b.size = 0
  · cases writeSlice_nil ((byteList_length b).trans hz) h
    simp only [hz, BEq.rfl, ↓reduceIte]
    exact ⟨m, rfl, hrel⟩
  · have hlt : b.size < 2 ^ 64 := by
      have h' := h
      simp only [SbpfWordSem.writeSlice, byteList_length, hz, ↓reduceIte,
        Option.ite_none_right_eq_some] at h'
      have hram := h'.1
      simp only [SbpfWordSem.ramOk, Bool.or_eq_true] at hram
      rcases hram with (hr | hr) | hr
      · have := (inStack_spec hok (Nat.pos_of_ne_zero hz) hr).2.1
        omega
      · have := (inRegion_iff.mp hr).2
        have := cfg.inputLen.isLt
        omega
      · have := (inRegion_iff.mp hr).2
        have := cfg.heapLen.isLt
        omega
    have hz' : (b.size == 0) = false := beq_eq_false_iff_ne.mpr hz
    have hge : ¬ b.size ≥ UInt64.size := by
      show ¬ 2 ^ 64 ≤ b.size
      omega
    have e : (UInt64.ofNat b.size).toNat = b.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt hlt
    simp only [hz', Bool.false_eq_true, hge, ↓reduceIte]
    refine blitGuestSliceFrom_refines hok hgaps hframe hrel (bs := byteList b) ?_ ?_ ?_ h
    · rw [byteList_length, e]
    · rw [e]; omega
    · rw [e, List.drop_zero, ← byteList_length, List.take_length]

/-- **A fill.** -/
theorem fillGuestSlice_refines (val : UInt8) {mem' : SbpfWordSem.Bytes}
    (h : SbpfWordSem.writeSlice cfg mem va.toBitVec (List.replicate n.toNat val.toBitVec) =
      some mem') :
    ∃ m', fillGuestSlice tcfg m va n val = some m' ∧ MemRel cfg mem' ro m' := by
  unfold SvmSyscalls.fillGuestSlice
  by_cases hz : n = 0
  · subst hz
    cases writeSlice_nil List.length_replicate h
    exact ⟨m, rfl, hrel⟩
  · have hz' : (n == 0) = false := beq_eq_false_iff_ne.mpr hz
    have hn : 0 < n.toNat := Nat.pos_of_ne_zero fun e => hz (UInt64.toNat_inj.mp e)
    obtain ⟨d, o, h1, h2, h3, h4⟩ :=
      writeSlice_refines hok hgaps hframe hrel hn List.length_replicate h
    simp only [hz', Bool.false_eq_true, ↓reduceIte, h1, h2]
    refine ⟨_, rfl, h4 _ (SvmSyscalls.fillBytes_size _ _ _ _) fun i hi => ?_⟩
    rw [fillBytes_get! _ _ _ _ h3]
    by_cases hc : o ≤ i ∧ i < o + n.toNat
    · have c1 : i - o < n.toNat := by omega
      simp only [hc, and_self, ↓reduceIte, List.getElem?_replicate, c1, Option.getD_some]
    · simp only [hc, ↓reduceIte]

theorem canWriteGuestSlice_refines
    (h : SbpfWordSem.canWrite cfg va.toBitVec n.toNat = true) :
    canWriteGuestSlice tcfg m va n = true := by
  unfold SvmSyscalls.canWriteGuestSlice
  by_cases hz : n = 0
  · subst hz; rfl
  · have hz' : (n == 0) = false := beq_eq_false_iff_ne.mpr hz
    have hn : 0 < n.toNat := Nat.pos_of_ne_zero fun e => hz (UInt64.toNat_inj.mp e)
    have hram : SbpfWordSem.ramOk cfg va.toBitVec n.toNat = true := by
      simp only [SbpfWordSem.canWrite, Bool.or_eq_true, beq_iff_eq] at h
      exact h.resolve_left (by omega)
    obtain ⟨d, o, h1, -, h3, -⟩ := locateWrite_refines hok hgaps hframe hrel hn hram
    simp only [hz', Bool.false_eq_true, ↓reduceIte, h1, h3]

/-- The word machine's offset of a writable slice is the one `locateWrite` finds. -/
theorem ramOffset_refines (hn : 0 < n.toNat) {o : Nat}
    (h : SbpfWordSem.ramOffset cfg va.toBitVec n.toNat = some o) :
    ∃ d, locateWrite tcfg m va n = some (d, o) := by
  have hram : SbpfWordSem.ramOk cfg va.toBitVec n.toNat = true := by
    unfold SbpfWordSem.ramOffset at h
    unfold SbpfWordSem.ramOk
    split at h
    · simp [*]
    · split at h
      · simp [*]
      · split at h
        · simp [*]
        · cases h
  obtain ⟨d, o', h1, h2, -⟩ := locateWrite_refines hok hgaps hframe hrel hn hram
  rw [h] at h2
  cases h2
  exact ⟨d, h1⟩

end slices

/-! ## Alignment -/

theorem readSlice_served {cfg : SbpfWordSem.Cfg} {mem ro : SbpfWordSem.Bytes} {va : Word} {n : Nat}
    {bs : SbpfWordSem.ByteList} (h : SbpfWordSem.readSlice cfg mem ro va n = some bs) :
    (SbpfWordSem.canWrite cfg va n || SbpfWordSem.roOk cfg va n) = true := by
  unfold SbpfWordSem.readSlice at h
  unfold SbpfWordSem.canWrite
  split at h
  · simp [*]
  · split at h
    · simp [*]
    · split at h
      · simp [*]
      · cases h

theorem writeSlice_canWrite {cfg : SbpfWordSem.Cfg} {mem mem' : SbpfWordSem.Bytes} {va : Word}
    {bs : SbpfWordSem.ByteList} (h : SbpfWordSem.writeSlice cfg mem va bs = some mem') :
    SbpfWordSem.canWrite cfg va bs.length = true := by
  unfold SbpfWordSem.writeSlice at h
  unfold SbpfWordSem.canWrite
  split at h
  · simp [*]
  · split at h
    · simp [*]
    · cases h

/-- A served slice the word machine finds aligned, the handler finds aligned. -/
theorem hostAligned_refines {cfg : SbpfWordSem.Cfg} {mem ro : SbpfWordSem.Bytes}
    {m : Sbpf.GuestMem} {sc : SbpfWordSem.SysCfg} {c : SvmSyscalls.SyscallCfg} (hok : CfgOk cfg)
    (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hrel : MemRel cfg mem ro m)
    {va n : UInt64} {al : Nat} (hsc : SysCfgRel sc c)
    (hin : (SbpfWordSem.canWrite cfg va.toBitVec n.toNat ||
      SbpfWordSem.roOk cfg va.toBitVec n.toNat) = true)
    (h : SbpfWordSem.hostAligned cfg sc va.toBitVec n.toNat al = true) :
    SvmSyscalls.hostAligned c m va n al = true := by
  unfold SvmSyscalls.hostAligned
  by_cases hz : n = 0
  · subst hz; simp
  · have hn : 0 < n.toNat := Nat.pos_of_ne_zero fun e => hz (UInt64.toNat_inj.mp e)
    have hz' : (n.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hs : SbpfWordSem.ramOk cfg va.toBitVec n.toNat = true ∨
        SbpfWordSem.roOk cfg va.toBitVec n.toNat = true := by
      simpa only [SbpfWordSem.canWrite, hz', Bool.false_or, Bool.or_eq_true] using hin
    have e : SvmSyscalls.hostOffset c m va n = SbpfWordSem.hostOffset cfg sc va.toBitVec n.toNat := by
      unfold SvmSyscalls.hostOffset SbpfWordSem.hostOffset
      rcases slice_cases hok hgaps hframe hrel hn hs with ⟨a, e⟩ | ⟨a, e, ⟨b, f⟩ | ⟨b, f, ⟨c, g⟩ |
        ⟨c, g, d, k⟩⟩⟩
      · simp only [a, e, ↓reduceIte, stackOffset_eq]
      · simp only [a, b, e, f, ↓reduceIte, Bool.false_eq_true, hsc.inputHostBase]
      · simp only [a, b, c, e, f, g, ↓reduceIte, Bool.false_eq_true]
      · simp only [a, b, c, d, e, f, g, k, ↓reduceIte, Bool.false_eq_true]
        rfl
    simp only [SbpfWordSem.hostAligned, hz', Bool.or_false] at h
    rw [e, hsc.checkAligned]
    simp only [Bool.or_eq_true] at h ⊢
    exact h.elim (fun h => .inl (.inl h)) .inr

end SolanaLift.SbpfZkExec
