-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Run
import SolanaLift.Refine.HashKey
import SolanaLift.Sha256Stream
import Dsig.Tactics.StdAxioms

/-!
# The machine makes the system calls as `Exec` says

`handles_asm`: trjitt's machine under `Refine.asmHandler c`, its built-in handler on the four keys of `sysKeys`, makes
each system call as `Sys` says, on a flat memory (`Flat`), for a configuration without stack gaps: it continues, with
the bytes, `r0` and units `Sys` gives. `Is.handles` is that for the configuration of an assembled program, so
`Exec.run` and `Exec.halts` apply to every program of `SolanaLift.Asm` under it.

On the way: in a flat memory a slice whose bytes are all readable (writable) lies in one region, and trjitt's slice
helpers find it there (`resolve_flat`, `locate_flat`), with the bytes `memOf` shows.
-/

namespace SolanaLift.Asm
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false

/-! ## Slices of a flat memory -/

section slices
variable {g : GuestMem}

theorem reads_nat {m : Mem} {a n : UInt64} (h : m.reads a n) : ∀ k, k < n.toNat → m.rd (a + UInt64.ofNat k) :=
  fun k hk => h _ (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; have := n.toNat_lt; omega)

theorem writes_nat {m : Mem} {a n : UInt64} (h : m.writes a n) : ∀ k, k < n.toNat → m.wr (a + UInt64.ofNat k) :=
  fun k hk => h _ (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; have := n.toNat_lt; omega)

theorem toNat_add_ofNat (a : UInt64) (k : Nat) : (a + UInt64.ofNat k).toNat = (a.toNat + k % 2 ^ 64) % 2 ^ 64 := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']

/-- **Readable bytes lie in one region.** The regions of a flat memory are apart, so `n` bytes from `a` that are all
readable are all in the region of the first. -/
theorem span_rd (F : Flat g) {a : UInt64} {n : Nat} (hn : 0 < n)
    (h : ∀ k, k < n → (memOf g).rd (a + UInt64.ofNat k)) :
    (0x200000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x200000000 + g.stack.data.size) ∨
    (0x400000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x400000000 + g.input.data.size) ∨
    (0x300000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x300000000 + g.heap.data.size) ∨
    a.toNat + n ≤ g.rodata.data.size := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  have := a.toNat_lt
  have at_ : ∀ k, k < n → (memOf g).rd (a + UInt64.ofNat k) → let x := (a.toNat + k % 2 ^ 64) % 2 ^ 64
      (0x200000000 ≤ x ∧ x < 0x200000000 + g.stack.data.size) ∨ (0x400000000 ≤ x ∧ x < 0x400000000 + g.input.data.size) ∨
      (0x300000000 ≤ x ∧ x < 0x300000000 + g.heap.data.size) ∨ x < g.rodata.data.size := fun k _ r => by
    simpa only [memOf, inStack, inInput, inHeap, inRo, toNat_add_ofNat] using r
  have h0 := at_ 0 hn (h 0 hn)
  simp only [Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt this] at h0
  rcases h0 with h0 | h0 | h0 | h0
  · by_cases hb : a.toNat + n ≤ 0x200000000 + g.stack.data.size
    · exact .inl ⟨h0.1, hb⟩
    · have h1 := at_ _ (by omega) (h (0x200000000 + g.stack.data.size - a.toNat) (by omega))
      simp only at h1; omega
  · by_cases hb : a.toNat + n ≤ 0x400000000 + g.input.data.size
    · exact .inr (.inl ⟨h0.1, hb⟩)
    · have h1 := at_ _ (by omega) (h (0x400000000 + g.input.data.size - a.toNat) (by omega))
      simp only at h1; omega
  · by_cases hb : a.toNat + n ≤ 0x300000000 + g.heap.data.size
    · exact .inr (.inr (.inl ⟨h0.1, hb⟩))
    · have h1 := at_ _ (by omega) (h (0x300000000 + g.heap.data.size - a.toNat) (by omega))
      simp only at h1; omega
  · by_cases hb : a.toNat + n ≤ g.rodata.data.size
    · exact .inr (.inr (.inr hb))
    · have h1 := at_ _ (by omega) (h (g.rodata.data.size - a.toNat) (by omega))
      simp only at h1; omega

/-- **Writable bytes lie in one writable region.** -/
theorem span_wr (F : Flat g) {a : UInt64} {n : Nat} (hn : 0 < n)
    (h : ∀ k, k < n → (memOf g).wr (a + UInt64.ofNat k)) :
    (0x200000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x200000000 + g.stack.data.size) ∨
    (0x400000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x400000000 + g.input.data.size) ∨
    (0x300000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x300000000 + g.heap.data.size) := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  have := a.toNat_lt
  have reg := span_rd F hn (fun k hk => by
    have := h k hk
    simp only [memOf] at this ⊢
    rcases this with r | r | r
    · exact .inl r
    · exact .inr (.inl r)
    · exact .inr (.inr (.inl r)))
  have h0 := h 0 hn
  simp only [memOf, inStack, inInput, inHeap, toNat_add_ofNat, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt this] at h0
  rcases reg with r | r | r | r
  · exact .inl r
  · exact .inr (.inl r)
  · exact .inr (.inr r)
  · omega

theorem sliceOffset_flat {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) (r : MemRegion) (a n : UInt64) :
    r.sliceOffset cfg a n = r.offsetOf a n := by
  simp [MemRegion.sliceOffset, hg]

theorem offsetOf_some {r : MemRegion} {a n : UInt64} (h1 : r.vaddr.toNat ≤ a.toNat)
    (h2 : a.toNat - r.vaddr.toNat + n.toNat ≤ r.data.size) : r.offsetOf a n = some (a.toNat - r.vaddr.toNat) := by
  rw [offsetOf_eq, ite_eq_left ⟨h1, h2⟩]

theorem offsetOf_none {r : MemRegion} {a n : UInt64} (h : ¬ (r.vaddr.toNat ≤ a.toNat ∧
    a.toNat - r.vaddr.toNat + n.toNat ≤ r.data.size)) : r.offsetOf a n = none := by
  rw [offsetOf_eq, ite_eq_right h]

theorem byte_stack (F : Flat g) {x : UInt64} (h : 0x200000000 ≤ x.toNat ∧ x.toNat < 0x200000000 + g.stack.data.size) :
    (memOf g).byte x = g.stack.data.get! (x.toNat - 0x200000000) := by
  simp only [memOf, inStack, ite_eq_left h]

theorem byte_input (F : Flat g) {x : UInt64} (h : 0x400000000 ≤ x.toNat ∧ x.toNat < 0x400000000 + g.input.data.size) :
    (memOf g).byte x = g.input.data.get! (x.toNat - 0x400000000) := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  simp only [memOf, inStack, inInput]
  rw [ite_eq_right (by omega), ite_eq_left h]

theorem byte_heap (F : Flat g) {x : UInt64} (h : 0x300000000 ≤ x.toNat ∧ x.toNat < 0x300000000 + g.heap.data.size) :
    (memOf g).byte x = g.heap.data.get! (x.toNat - 0x300000000) := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  simp only [memOf, inStack, inInput, inHeap]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

theorem byte_ro (F : Flat g) {x : UInt64} (h : x.toNat < g.rodata.data.size) :
    (memOf g).byte x = g.rodata.data.get! x.toNat := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  simp only [memOf, inStack, inInput, inHeap, inRo]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

/-- **A readable slice, as trjitt's handlers find it.** -/
theorem resolve_flat {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64}
    (hz : n ≠ 0) (h : (memOf g).reads a n) :
    ∃ buf off, resolveReadSlice cfg g a n = some (buf, off) ∧ off + n.toNat ≤ buf.size ∧
      ∀ i, i < n.toNat → buf.get! (off + i) = (memOf g).byte (a + UInt64.ofNat i) := by
  have hn := Refine.toNat_pos hz
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  have := a.toNat_lt
  have reg := span_rd F hn (reads_nat h)
  have hk : ∀ i, i < n.toNat → (a + UInt64.ofNat i).toNat = a.toNat + i := fun i hi => by
    rw [toNat_add_ofNat]; rcases reg with r | r | r | r <;> omega
  unfold resolveReadSlice
  rw [ite_eq_right (by simpa using hz), sliceOffset_flat hg]
  have vS : g.stack.vaddr.toNat = 0x200000000 := by rw [F.stack]; rfl
  have vI : g.input.vaddr.toNat = 0x400000000 := by rw [F.input]; rfl
  have vH : g.heap.vaddr.toNat = 0x300000000 := by rw [F.heap]; rfl
  have vR : g.rodata.vaddr.toNat = 0 := by rw [F.ro]; rfl
  rcases reg with r | r | r | r
  · have e : g.stack.offsetOf a n = some (a.toNat - g.stack.vaddr.toNat) :=
      offsetOf_some (by rw [vS]; omega) (by rw [vS]; omega)
    rw [e]
    refine ⟨_, _, rfl, by rw [vS]; omega, fun i hi => ?_⟩
    rw [byte_stack F (by rw [hk i hi]; omega), hk i hi, vS]
    exact congrArg _ (by omega)
  · have e1 : g.stack.offsetOf a n = none := offsetOf_none (by rw [vS]; omega)
    have e : g.input.offsetOf a n = some (a.toNat - g.input.vaddr.toNat) :=
      offsetOf_some (by rw [vI]; omega) (by rw [vI]; omega)
    rw [e1, e]
    refine ⟨_, _, rfl, by rw [vI]; omega, fun i hi => ?_⟩
    rw [byte_input F (by rw [hk i hi]; omega), hk i hi, vI]
    exact congrArg _ (by omega)
  · have e1 : g.stack.offsetOf a n = none := offsetOf_none (by rw [vS]; omega)
    have e2 : g.input.offsetOf a n = none := offsetOf_none (by rw [vI]; omega)
    have e : g.heap.offsetOf a n = some (a.toNat - g.heap.vaddr.toNat) :=
      offsetOf_some (by rw [vH]; omega) (by rw [vH]; omega)
    rw [e1, e2, e]
    refine ⟨_, _, rfl, by rw [vH]; omega, fun i hi => ?_⟩
    rw [byte_heap F (by rw [hk i hi]; omega), hk i hi, vH]
    exact congrArg _ (by omega)
  · have e1 : g.stack.offsetOf a n = none := offsetOf_none (by rw [vS]; omega)
    have e2 : g.input.offsetOf a n = none := offsetOf_none (by rw [vI]; omega)
    have e3 : g.heap.offsetOf a n = none := offsetOf_none (by rw [vH]; omega)
    have e : g.rodata.offsetOf a n = some (a.toNat - g.rodata.vaddr.toNat) :=
      offsetOf_some (by rw [vR]; omega) (by rw [vR]; omega)
    rw [e1, e2, e3, e]
    refine ⟨_, _, rfl, by rw [vR]; omega, fun i hi => ?_⟩
    rw [byte_ro F (by rw [hk i hi]; omega), hk i hi, vR]
    exact congrArg _ (by omega)

/-- The bytes of a memory one of whose writable regions is given new bytes of the same size. -/
theorem memOf_setSlice (F : Flat g) (d : SliceDst) (hd : d = .stack ∨ d = .input ∨ d = .heap) (D : ByteArray)
    (hD : D.size = (d.region g).data.size) :
    Flat (g.setSlice d D) ∧ memOf (g.setSlice d D) = { memOf g with byte := (fun x =>
      if (d.region g).vaddr.toNat ≤ x.toNat ∧ x.toNat < (d.region g).vaddr.toNat + (d.region g).data.size then
        D.get! (x.toNat - (d.region g).vaddr.toNat) else (memOf g).byte x) } := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  rcases hd with rfl | rfl | rfl
  · simp only [SliceDst.region] at hD ⊢
    refine ⟨⟨F.ext, F.ro, F.stack, F.heap, F.input, F.roSize, by simp only [GuestMem.setSlice]; omega, F.heapSize,
      F.inputSize, F.stackW, F.heapW, F.inputW⟩, ?_⟩
    simp only [memOf, inStack, inInput, inHeap, inRo, GuestMem.setSlice, hD, F.stack, Mem.mk.injEq, and_true]
    funext x
    by_cases h : 0x200000000 ≤ x.toNat ∧ x.toNat < 0x200000000 + g.stack.data.size
    · simp only [UInt64.reduceToNat, ite_eq_left h]
    · simp only [UInt64.reduceToNat, ite_eq_right h]
  · simp only [SliceDst.region] at hD ⊢
    refine ⟨⟨F.ext, F.ro, F.stack, F.heap, F.input, F.roSize, F.stackSize, F.heapSize,
      by simp only [GuestMem.setSlice]; omega, F.stackW, F.heapW, F.inputW⟩, ?_⟩
    simp only [memOf, inStack, inInput, inHeap, inRo, GuestMem.setSlice, hD, F.input, Mem.mk.injEq, and_true]
    funext x
    by_cases h : 0x400000000 ≤ x.toNat ∧ x.toNat < 0x400000000 + g.input.data.size
    · simp only [UInt64.reduceToNat, ite_eq_left h]
      rw [ite_eq_right (by omega)]
    · simp only [UInt64.reduceToNat, ite_eq_right h]
  · simp only [SliceDst.region] at hD ⊢
    refine ⟨⟨F.ext, F.ro, F.stack, F.heap, F.input, F.roSize, F.stackSize, by simp only [GuestMem.setSlice]; omega,
      F.inputSize, F.stackW, F.heapW, F.inputW⟩, ?_⟩
    simp only [memOf, inStack, inInput, inHeap, inRo, GuestMem.setSlice, hD, F.heap, Mem.mk.injEq, and_true]
    funext x
    by_cases h : 0x300000000 ≤ x.toNat ∧ x.toNat < 0x300000000 + g.heap.data.size
    · simp only [UInt64.reduceToNat, ite_eq_left h]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [UInt64.reduceToNat, ite_eq_right h]

/-- **A writable slice, as trjitt's handlers find it**, and what writing its bytes there leaves. -/
theorem locate_flat {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64}
    (hz : n ≠ 0) (h : (memOf g).writes a n) :
    ∃ d off, locateWrite cfg g a n = some (d, off) ∧ (d.region g).writable = true ∧
      off + n.toNat ≤ (d.region g).data.size ∧
      ∀ D : ByteArray, D.size = (d.region g).data.size →
        (∀ i, i < D.size → ¬ (off ≤ i ∧ i < off + n.toNat) → D.get! i = (d.region g).data.get! i) →
        Flat (g.setSlice d D) ∧ memOf (g.setSlice d D) = { memOf g with byte := (fun x =>
          if (x - a).toNat < n.toNat then D.get! (off + (x - a).toNat) else (memOf g).byte x) } := by
  have hn := Refine.toNat_pos hz
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  have := a.toNat_lt
  have hsub : ∀ x : UInt64, (x - a).toNat = (2 ^ 64 - a.toNat + x.toNat) % 2 ^ 64 := fun x => UInt64.toNat_sub x a
  -- the region `d` at `base`, the slice at `off = a - base`
  have fin : ∀ (d : SliceDst), (d = .stack ∨ d = .input ∨ d = .heap) → (d.region g).writable = true →
      (d.region g).vaddr.toNat ≤ a.toNat → a.toNat + n.toNat ≤ (d.region g).vaddr.toNat + (d.region g).data.size →
      (d.region g).vaddr.toNat + (d.region g).data.size < 2 ^ 64 →
      locateWrite cfg g a n = some (d, a.toNat - (d.region g).vaddr.toNat) →
      ∃ d off, locateWrite cfg g a n = some (d, off) ∧ (d.region g).writable = true ∧
        off + n.toNat ≤ (d.region g).data.size ∧
        ∀ D : ByteArray, D.size = (d.region g).data.size →
          (∀ i, i < D.size → ¬ (off ≤ i ∧ i < off + n.toNat) → D.get! i = (d.region g).data.get! i) →
          Flat (g.setSlice d D) ∧ memOf (g.setSlice d D) = { memOf g with byte := (fun x =>
            if (x - a).toNat < n.toNat then D.get! (off + (x - a).toNat) else (memOf g).byte x) } := by
    intro d hd hw h1 h2 h3 hl
    refine ⟨d, _, hl, hw, by omega, fun D hD hout => ?_⟩
    obtain ⟨F', e⟩ := memOf_setSlice F d hd D hD
    refine ⟨F', e.trans (congrArg (fun b => ({ memOf g with byte := b } : Mem)) (funext fun x => ?_))⟩
    have hx := x.toNat_lt
    by_cases hin : (x - a).toNat < n.toNat
    · rw [ite_eq_left hin, ite_eq_left (by rw [hsub] at hin; omega)]
      congr 1; rw [hsub] at hin ⊢; omega
    · rw [ite_eq_right hin]
      by_cases hr : (d.region g).vaddr.toNat ≤ x.toNat ∧ x.toNat < (d.region g).vaddr.toNat + (d.region g).data.size
      · rw [ite_eq_left hr, hout _ (by omega) (by rw [hsub] at hin; omega)]
        rcases hd with rfl | rfl | rfl
        · simp only [SliceDst.region] at hr ⊢; rw [byte_stack F (by rw [F.stack] at hr; simpa using hr), F.stack]; rfl
        · simp only [SliceDst.region] at hr ⊢; rw [byte_input F (by rw [F.input] at hr; simpa using hr), F.input]; rfl
        · simp only [SliceDst.region] at hr ⊢; rw [byte_heap F (by rw [F.heap] at hr; simpa using hr), F.heap]; rfl
      · rw [ite_eq_right hr]
  rcases span_wr F hn (writes_nat h) with r | r | r
  · have e : g.stack.offsetOf a n = some (a.toNat - g.stack.vaddr.toNat) :=
      offsetOf_some (by rw [F.stack]; simp; omega) (by rw [F.stack]; simp; omega)
    exact fin .stack (.inl rfl) F.stackW (by simp only [SliceDst.region, F.stack]; simp; omega) (by simp only [SliceDst.region, F.stack]; simp; omega)
      (by simp only [SliceDst.region, F.stack]; simp; omega) (by unfold locateWrite; rw [sliceOffset_flat hg, e]; rfl)
  · have e1 : g.stack.offsetOf a n = none := offsetOf_none (by rw [F.stack]; simp; omega)
    have e : g.input.offsetOf a n = some (a.toNat - g.input.vaddr.toNat) :=
      offsetOf_some (by rw [F.input]; simp; omega) (by rw [F.input]; simp; omega)
    exact fin .input (.inr (.inl rfl)) F.inputW (by simp only [SliceDst.region, F.input]; simp; omega) (by simp only [SliceDst.region, F.input]; simp; omega)
      (by simp only [SliceDst.region, F.input]; simp; omega) (by unfold locateWrite; rw [sliceOffset_flat hg, e1, e]; rfl)
  · have e1 : g.stack.offsetOf a n = none := offsetOf_none (by rw [F.stack]; simp; omega)
    have e2 : g.input.offsetOf a n = none := offsetOf_none (by rw [F.input]; simp; omega)
    have e : g.heap.offsetOf a n = some (a.toNat - g.heap.vaddr.toNat) :=
      offsetOf_some (by rw [F.heap]; simp; omega) (by rw [F.heap]; simp; omega)
    exact fin .heap (.inr (.inr rfl)) F.heapW (by simp only [SliceDst.region, F.heap]; simp; omega) (by simp only [SliceDst.region, F.heap]; simp; omega)
      (by simp only [SliceDst.region, F.heap]; simp; omega) (by unfold locateWrite; rw [sliceOffset_flat hg, e1, e2, e]; rfl)

end slices

/-! ## Bytes written -/

theorem put_nil (b : UInt64 → UInt8) (a : UInt64) : putBytes b a [] = b := by
  funext x; simp [putBytes]

theorem St.put_nil (s : St) (a : UInt64) : s.put a [] = s := by
  simp only [St.put, Asm.put_nil]

/-- What a located write leaves, as `putBytes`. -/
theorem byte_put {b : UInt64 → UInt8} {a n : UInt64} {D : ByteArray} {off : Nat} {l : List UInt8}
    (hl : l.length = n.toNat) (hD : ∀ j, j < n.toNat → D.get! (off + j) = l.getD j 0) :
    (fun x => if (x - a).toNat < n.toNat then D.get! (off + (x - a).toNat) else b x) = putBytes b a l := by
  funext x
  simp only [putBytes, hl]
  split
  · rename_i h; rw [hD _ h]
  · rfl

theorem bytesAt_getD (b : UInt64 → UInt8) (a : UInt64) (n j : Nat) (hj : j < n) :
    (bytesAt b a n).getD j 0 = b (a + UInt64.ofNat j) := by
  simp [bytesAt, List.getD_eq_getElem?_getD, hj]

theorem bytesAt_length (b : UInt64 → UInt8) (a : UInt64) (n : Nat) : (bytesAt b a n).length = n := by
  simp [bytesAt]

/-- The state a system call leaves when it writes `l` at `a` and sets `r0`. -/
theorem rel_put {vm : VmState} {s : St} (R : VRel vm s) {m' : GuestMem} (F' : Flat m') {a : UInt64} {l : List UInt8}
    (hm : memOf m' = { s.mem with byte := putBytes s.mem.byte a l }) (c : Int64) :
    VRel ({ vm with cu := c, mem := m' }.setReg 0 0) ((s.put a l).set r0 0) :=
  (show VRel { vm with cu := c, mem := m' } (s.put a l) from ⟨R.size, R.reg, F', hm⟩).set 0 0 (by decide)

/-! ## Units -/

theorem consume_ok {st : VmState} {c : UInt64} (h : (c.toNat : Int) ≤ st.cu.toInt) :
    ∃ s1, consumeCu st c = some s1 ∧ s1 = { st with cu := s1.cu } ∧ s1.cu.toInt = st.cu.toInt - c.toNat := by
  have hcond := BitVec.toInt_eq_toNat_cond st.cu.toBitVec
  have hbv : st.cu.toBitVec.toNat = st.cu.toUInt64.toNat := rfl
  have hcuInt : st.cu.toInt = st.cu.toBitVec.toInt := rfl
  have hle : st.cu.toInt ≤ st.cu.toUInt64.toNat := by rw [hcuInt, hcond, hbv]; split <;> omega
  have h0 : ¬ ((decide (st.cu < 0) || decide (c > st.cu.toUInt64)) = true) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · have := Int64.lt_iff_toInt_lt.mp hl
      rw [show (0 : Int64).toInt = 0 from rfl] at this; omega
    · have := UInt64.lt_iff_toNat_lt.mp hl; omega
  have e : consumeCu st c = some { st with cu := Int64.ofUInt64 (st.cu.toUInt64 - c) } := by
    unfold consumeCu; rw [ite_eq_right h0]
  obtain ⟨e1, -, e3⟩ := Decompile.Contract.consume_some e
  exact ⟨_, e, e1, e3⟩

/-! ## The four calls -/

set_option quotPrecheck false
local notation "sha256FeedSlices" =>
  private_in% Trjitt.SvmSyscalls.handleMainnetSyscall sha256FeedSlices

theorem logUnits_eq (c : SyscallCfg) (j : VmState) : solanaBuiltinSyscallHandler c sysLogUnits j =
    match consumeCu j 100 with
    | none => .halt .outOfCompute { j with cu := -1 }
    | some s1 => .cont (s1.setReg 0 0) := rfl

/-- The units of slice `i`. -/
def sliceUnits (b : UInt64 → UInt8) (a : UInt64) (i : Nat) : Nat := max 10 ((sliceLen b a i).toNat / 2)

theorem word_at {g : GuestMem} {descs : ByteArray} {dOff : Nat} {a : UInt64} {p : Nat}
    (hd : ∀ k, k < 8 → descs.get! (dOff + p + k) = (memOf g).byte (a + UInt64.ofNat (p + k))) :
    readU64LE descs (dOff + p) = get64 (memOf g).byte (a + UInt64.ofNat p) :=
  readU64LE_eq _ _ _ _ fun k hk => by
    rw [hd k hk, UInt64.ofNat_add, UInt64.add_assoc]

/-- **The slices, hashed in turn.** From slice `idx` on, `k` slices whose bytes are readable, with units enough, are
taken into the stream, each charged its units, the memory untouched. -/
theorem feed_flat {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) {vm : VmState} (F : Flat vm.mem)
    {a : UInt64} {descs : ByteArray} {dOff : Nat} (cnt : Nat)
    (hd : ∀ q, q < 16 * cnt → descs.get! (dOff + q) = (memOf vm.mem).byte (a + UInt64.ofNat q)) :
    ∀ k idx (st : VmState) (sha : Sha256State) (M : ByteArray), st.mem = vm.mem → idx + k ≤ cnt →
      Streamed sha M →
      (∀ i, idx ≤ i → i < idx + k →
        (memOf vm.mem).reads (slicePtr (memOf vm.mem).byte a i) (sliceLen (memOf vm.mem).byte a i)) →
      ((((List.range' idx k).map (sliceUnits (memOf vm.mem).byte a)).sum : Nat) : Int) ≤ st.cu.toInt →
      ∃ st' sha' M', sha256FeedSlices cfg descs dOff k idx st sha = .ok (st', sha') ∧ st' = { st with cu := st'.cu } ∧
        st'.cu.toInt = st.cu.toInt - ((List.range' idx k).map (sliceUnits (memOf vm.mem).byte a)).sum ∧
        Streamed sha' M' ∧
        M'.data.toList = M.data.toList ++ (List.range' idx k).flatMap fun i =>
          bytesAt (memOf vm.mem).byte (slicePtr (memOf vm.mem).byte a i) (sliceLen (memOf vm.mem).byte a i).toNat := by
  intro k
  induction k with
  | zero =>
    intro idx st sha M _ _ hS _ _
    rw [Refine.sha256FeedSlices_zero]
    exact ⟨st, sha, M, rfl, rfl, by simp, hS, by simp⟩
  | succ k ih =>
    intro idx st sha M hm hk hS hrd hcu
    have hp : readU64LE descs (dOff + idx * 16) = slicePtr (memOf vm.mem).byte a idx := by
      rw [show idx * 16 = 16 * idx by omega]
      exact word_at fun j hj => by rw [Nat.add_assoc]; exact hd _ (by omega)
    have hl : readU64LE descs (dOff + idx * 16 + 8) = sliceLen (memOf vm.mem).byte a idx := by
      rw [show dOff + idx * 16 + 8 = dOff + (16 * idx + 8) by omega]
      exact word_at fun j hj => by rw [Nat.add_assoc]; exact hd _ (by omega)
    rw [Refine.sha256FeedSlices_succ]
    simp only [hp, hl]
    have hsum : ((List.range' idx (k + 1)).map (sliceUnits (memOf vm.mem).byte a)).sum =
        sliceUnits (memOf vm.mem).byte a idx + ((List.range' (idx + 1) k).map (sliceUnits (memOf vm.mem).byte a)).sum := by
      simp [List.range'_succ]
    rw [hsum] at hcu
    have hsu : ((if sliceLen (memOf vm.mem).byte a idx / 2 ≥ 10 then sliceLen (memOf vm.mem).byte a idx / 2 else 10 :
        UInt64)).toNat = sliceUnits (memOf vm.mem).byte a idx := Refine.hashCost_toNat _
    obtain ⟨s1, e, e1, e3⟩ := consume_ok (st := st)
      (c := if sliceLen (memOf vm.mem).byte a idx / 2 ≥ 10 then sliceLen (memOf vm.mem).byte a idx / 2 else 10)
      (by rw [hsu]; omega)
    rw [e]
    dsimp only
    rw [hsu] at e3
    have hm1 : s1.mem = vm.mem := by rw [e1]; exact hm
    have hflat : (List.range' idx (k + 1)).flatMap (fun i => bytesAt (memOf vm.mem).byte (slicePtr (memOf vm.mem).byte a i)
        (sliceLen (memOf vm.mem).byte a i).toNat) =
        bytesAt (memOf vm.mem).byte (slicePtr (memOf vm.mem).byte a idx) (sliceLen (memOf vm.mem).byte a idx).toNat ++
        (List.range' (idx + 1) k).flatMap (fun i => bytesAt (memOf vm.mem).byte (slicePtr (memOf vm.mem).byte a i)
          (sliceLen (memOf vm.mem).byte a i).toNat) := by
      simp [List.range'_succ]
    by_cases hz : sliceLen (memOf vm.mem).byte a idx = 0
    · rw [if_pos (by simp [hz])]
      obtain ⟨st', sha', M', h1, h2, h3, h4, h5⟩ := ih (idx + 1) s1 sha M hm1 (by omega) hS
        (fun i h1 h2 => hrd i (by omega) (by omega)) (by omega)
      refine ⟨st', sha', M', h1, by rw [h2, e1], by rw [h3, e3]; push_cast; omega, h4, ?_⟩
      rw [h5, hflat, hz]
      simp [bytesAt]
    · rw [if_neg (by simpa using hz)]
      obtain ⟨buf, off, hr, hfit, hb⟩ := resolve_flat hg F hz (hrd idx (by omega) (by omega))
      rw [hm1, hr]
      dsimp only
      have hS' := hS.update buf off (sliceLen (memOf vm.mem).byte a idx).toNat hfit
      obtain ⟨st', sha', M', h1, h2, h3, h4, h5⟩ := ih (idx + 1) s1 _ _ hm1 (by omega) hS'
        (fun i h1 h2 => hrd i (by omega) (by omega)) (by omega)
      refine ⟨st', sha', M', h1, by rw [h2, e1], by rw [h3, e3]; push_cast; omega, h4, ?_⟩
      rw [h5, hflat, ByteArray.data_append, Array.toList_append, List.append_assoc]
      congr 2
      apply List.ext_getElem
      · simp [bytesAt, ByteArray.size_extract]; omega
      · intro j h1 h2
        have hj : j < (sliceLen (memOf vm.mem).byte a idx).toNat := by simpa [bytesAt] using h2
        simp only [bytesAt, List.getElem_map, List.getElem_range]
        rw [← hb j hj]
        have := SolanaLift.get!_extract buf off (off + (sliceLen (memOf vm.mem).byte a idx).toNat) j (by omega) hfit
        rw [← this, SolanaLift.get!_eq _ _ (by rw [ByteArray.size_extract]; omega)]
        rfl


/-! ## Writes and reads of whole slices -/

section writes
variable {g : GuestMem}

/-- **A copy into writable bytes**, as trjitt's `blitGuestSliceFrom` makes it. -/
theorem blit_flat {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64}
    (hw : (memOf g).writes a n) {src : ByteArray} {so : Nat} (hs : so + n.toNat ≤ src.size) :
    ∃ g', blitGuestSliceFrom cfg g a src so n = some g' ∧ Flat g' ∧
      memOf g' = { memOf g with byte := putBytes (memOf g).byte a ((List.range n.toNat).map fun j => src.get! (so + j)) } := by
  by_cases hz : n = 0
  · subst hz
    refine ⟨g, by simp [blitGuestSliceFrom], F, ?_⟩
    simp only [UInt64.toNat_zero, List.range_zero, List.map_nil, put_nil]
  obtain ⟨d, off, hl, hwr, hfit, hD⟩ := locate_flat hg F hz hw
  have e : blitGuestSliceFrom cfg g a src so n =
      some (g.setSlice d (blitBytesSlice (d.region g).data off src so n.toNat)) := by
    unfold blitGuestSliceFrom
    rw [ite_eq_right (by simpa using hz), hl]
    simp only [hwr, ite_true]
  have get := Decompile.Contract.blit_get! (d.region g).data off src so n.toNat hs hfit
  obtain ⟨F', m'⟩ := hD _ (blitBytesSlice_size ..) (fun i _ hi => by rw [get, ite_eq_right hi])
  refine ⟨_, e, F', m'.trans (congrArg (fun b => ({ memOf g with byte := b } : Mem)) (byte_put ?_ ?_))⟩
  · simp
  · intro j hj
    rw [get, ite_eq_left ⟨by omega, by omega⟩]
    simp [List.getD_eq_getElem?_getD, hj]

/-- **A fill of writable bytes**, as trjitt's `fillGuestSlice` makes it. -/
theorem fill_flat {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64}
    (hw : (memOf g).writes a n) (v : UInt8) :
    ∃ g', fillGuestSlice cfg g a n v = some g' ∧ Flat g' ∧
      memOf g' = { memOf g with byte := putBytes (memOf g).byte a (List.replicate n.toNat v) } := by
  by_cases hz : n = 0
  · subst hz
    refine ⟨g, by simp [fillGuestSlice], F, ?_⟩
    simp only [UInt64.toNat_zero, List.replicate_zero, put_nil]
  obtain ⟨d, off, hl, hwr, hfit, hD⟩ := locate_flat hg F hz hw
  have e : fillGuestSlice cfg g a n v = some (g.setSlice d (fillBytes (d.region g).data off n.toNat v)) := by
    unfold fillGuestSlice
    rw [ite_eq_right (by simpa using hz), hl]
    simp only [hwr, ite_true]
  have get := Decompile.Contract.fill_get! (d.region g).data off n.toNat v
  obtain ⟨F', m'⟩ := hD _ (fillBytes_size ..) (fun i _ hi => by rw [get, ite_eq_right (fun h => hi h.1)])
  refine ⟨_, e, F', m'.trans (congrArg (fun b => ({ memOf g with byte := b } : Mem)) (byte_put ?_ ?_))⟩
  · simp
  · intro j hj
    rw [get, ite_eq_left ⟨⟨by omega, by omega⟩, by omega⟩]
    simp [List.getD_eq_getElem?_getD, hj]

theorem canWrite_flat {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64}
    (hw : (memOf g).writes a n) : canWriteGuestSlice cfg g a n = true := by
  by_cases hz : n = 0
  · subst hz; simp [canWriteGuestSlice]
  obtain ⟨d, off, hl, hwr, -⟩ := locate_flat hg F hz hw
  unfold canWriteGuestSlice
  rw [ite_eq_right (by simpa using hz), hl]
  exact hwr

/-- Where trjitt knows a readable slice's host address, below the input region: its offset in its region, the same
as the address modulo 8. -/
theorem fixed_flat {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64}
    (hz : n ≠ 0) (h : (memOf g).reads a n) (hlo : a.toNat < 0x400000000) :
    ∃ o, fixedHostOffset cfg g a n = some o ∧ o % 8 = a.toNat % 8 := by
  have hn := Refine.toNat_pos hz
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  have vS : g.stack.vaddr.toNat = 0x200000000 := by rw [F.stack]; rfl
  have vI : g.input.vaddr.toNat = 0x400000000 := by rw [F.input]; rfl
  have vH : g.heap.vaddr.toNat = 0x300000000 := by rw [F.heap]; rfl
  have vR : g.rodata.vaddr.toNat = 0 := by rw [F.ro]; rfl
  unfold fixedHostOffset
  rw [sliceOffset_flat hg]
  rcases span_rd F hn (reads_nat h) with r | r | r | r
  · rw [offsetOf_some (by rw [vS]; omega) (by rw [vS]; omega)]
    exact ⟨_, rfl, by rw [vS]; omega⟩
  · omega
  · rw [offsetOf_none (by rw [vS]; omega), offsetOf_none (by rw [vI]; omega),
      offsetOf_some (by rw [vH]; omega) (by rw [vH]; omega)]
    exact ⟨_, rfl, by rw [vH]; omega⟩
  · rw [offsetOf_none (by rw [vS]; omega), offsetOf_none (by rw [vI]; omega), offsetOf_none (by rw [vH]; omega),
      offsetOf_some (by rw [vR]; omega) (by rw [vR]; omega)]
    refine ⟨_, rfl, ?_⟩
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    dsimp only
    omega

end writes

/-! ## The handler -/

theorem asm_ne {c : SyscallCfg} {k : UInt32} (hk : k ∈ sysKeys) (hs : k ≠ SYS_SOL_SHA256) (t : VmState) :
    Refine.asmHandler c k t = solanaBuiltinSyscallHandler c k t := by
  unfold Refine.asmHandler Refine.restrict
  rw [ite_eq_left hk, Refine.hashOnFrame_ne hs]

/-- **trjitt's machine makes the four system calls as `Sys` says**, on a flat memory, for a configuration without stack
gaps. -/
theorem handles_asm (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false) : Handles (Refine.asmHandler c) := by
  intro k s t n vm S R hc
  have g1 : vm.getReg 1 = s.reg r1 := R.reg 1 (by decide)
  have g2 : vm.getReg 2 = s.reg r2 := R.reg 2 (by decide)
  have g3 : vm.getReg 3 = s.reg r3 := R.reg 3 (by decide)
  have hm : memOf vm.mem = s.mem := R.mem
  cases S with
  | logUnits s =>
    obtain ⟨s1, e, e1, e3⟩ := consume_ok (st := vm) (c := 100) (by simpa using hc)
    refine ⟨s1.setReg 0 0, ?_, ?_, by rw [e1]; rfl, ?_, by rw [e1]; rfl⟩
    · rw [asm_ne (by decide) (by decide), logUnits_eq, e]
    · rw [e1]; exact (R.of_eq (vm' := { vm with cu := s1.cu }) rfl rfl).set 0 0 (by decide)
    · show s1.cu.toInt = _; rw [e3]; rfl
  | memset s hw =>
    have hcost : (memOpCuCost (vm.getReg 3)).toNat = memUnits (s.reg r3) := by
      rw [Refine.memOpCuCost_toNat, g3]; rfl
    obtain ⟨s1, e, e1, e3⟩ := consume_ok (st := vm) (c := memOpCuCost (vm.getReg 3)) (by rw [hcost]; exact hc)
    obtain ⟨m', ef, F', hm'⟩ := fill_flat hg R.flat (a := s.reg r1) (n := s.reg r3) (by rw [hm]; exact hw)
      (s.reg r2).toUInt8
    refine ⟨({ vm with cu := s1.cu, mem := m' }).setReg 0 0, ?_, rel_put R F' (by rw [hm'] ; simp only [hm]) _, rfl,
      by show s1.cu.toInt = _; rw [e3, hcost], rfl⟩
    rw [asm_ne (by decide) (by decide), Refine.memset_eq, e]
    dsimp only
    have hs1 : s1.mem = vm.mem := by rw [e1]
    rw [hs1, g1, g2, g3, ef, e1]
  | memcpy s hw hrd hov =>
    have hcost : (memOpCuCost (vm.getReg 3)).toNat = memUnits (s.reg r3) := by
      rw [Refine.memOpCuCost_toNat, g3]; rfl
    obtain ⟨s1, e, e1, e3⟩ := consume_ok (st := vm) (c := memOpCuCost (vm.getReg 3)) (by rw [hcost]; exact hc)
    have hs1 : s1.mem = vm.mem := by rw [e1]
    -- the source, as trjitt resolves it
    obtain ⟨buf, so, hres, hfit, hb⟩ : ∃ buf so, resolveReadSlice c.vm vm.mem (s.reg r2) (s.reg r3) = some (buf, so) ∧
        so + (s.reg r3).toNat ≤ buf.size ∧
        ∀ i, i < (s.reg r3).toNat → buf.get! (so + i) = (memOf vm.mem).byte (s.reg r2 + UInt64.ofNat i) := by
      by_cases hz : s.reg r3 = 0
      · exact ⟨ByteArray.empty, 0, by simp [resolveReadSlice, hz], by simp [hz], by simp [hz]⟩
      · exact resolve_flat hg R.flat hz (by rw [hm]; exact hrd)
    obtain ⟨m', eb, F', hm'⟩ := blit_flat hg R.flat (a := s.reg r1) (n := s.reg r3) (by rw [hm]; exact hw) hfit
    have hl : ((List.range (s.reg r3).toNat).map fun j => buf.get! (so + j)) =
        bytesAt s.mem.byte (s.reg r2) (s.reg r3).toNat := by
      apply List.ext_getElem (by simp [bytesAt])
      intro j h1 h2
      simp only [List.getElem_map, List.getElem_range, bytesAt]
      rw [hb j (by simpa using h1), hm]
    have hno : ¬ ((decide (vm.getReg 3 > 0) && decide (absDiffU64 (vm.getReg 1) (vm.getReg 2) < vm.getReg 3)) = true) := by
      rw [g1, g2, g3]
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro h0 hlt
      rcases hov with h | h
      · rw [h] at h0; exact absurd h0 (by decide)
      · exact absurd h (UInt64.not_le.mpr (by simpa [absDiff, absDiffU64] using hlt))
    refine ⟨({ vm with cu := s1.cu, mem := m' }).setReg 0 0, ?_,
      rel_put R F' (by rw [hm', hl]; simp only [hm]) _, rfl, by show s1.cu.toInt = _; rw [e3, hcost], rfl⟩
    rw [asm_ne (by decide) (by decide), Refine.memcpy_eq, e]
    dsimp only
    rw [ite_eq_right hno, hs1, g1, g2, g3, hres]
    dsimp only
    rw [eb, e1]
  | sha256 s hcnt hdr hal hsl hw =>
    have hU : hashUnits s.mem.byte (s.reg r1) (s.reg r2).toNat =
        85 + ((List.range' 0 (s.reg r2).toNat).map (sliceUnits s.mem.byte (s.reg r1))).sum := by
      simp [hashUnits, List.range_eq_range']
      rfl
    rw [hU] at hc
    obtain ⟨s1, e, e1, e3⟩ := consume_ok (st := vm) (c := 85) (by simp; omega)
    have e3' : s1.cu.toInt = vm.cu.toInt - 85 := by rw [e3]; rfl
    have hs1 : s1.mem = vm.mem := by rw [e1]
    have hcnt' : ¬ (vm.getReg 2 > MAX_SHA256_SLICES) := by rw [g2]; exact UInt64.not_lt.mpr hcnt
    have hc2 := UInt64.le_iff_toNat_le.mp hcnt
    have h16 : (s.reg r2 * 16).toNat = 16 * (s.reg r2).toNat := by
      rw [UInt64.toNat_mul]; simp at hc2 ⊢; omega
    obtain ⟨descs, dOff, hres, hd⟩ : ∃ descs dOff,
        resolveReadSlice c.vm vm.mem (s.reg r1) (s.reg r2 * 16) = some (descs, dOff) ∧
        ∀ q, q < 16 * (s.reg r2).toNat → descs.get! (dOff + q) = (memOf vm.mem).byte (s.reg r1 + UInt64.ofNat q) := by
      by_cases hz : s.reg r2 * 16 = 0
      · refine ⟨ByteArray.empty, 0, by simp [resolveReadSlice, hz], fun q hq => ?_⟩
        rw [← h16, hz] at hq; simp at hq
      · obtain ⟨b, o, h1, -, h3⟩ := resolve_flat hg R.flat hz (by rw [hm]; exact hdr)
        exact ⟨b, o, h1, fun q hq => h3 q (by rw [h16]; exact hq)⟩
    have hz2 : s.reg r2 ≠ 0 → s.reg r2 * 16 ≠ 0 := fun h0 h1 => h0 (by
      have := congrArg UInt64.toNat h1
      rw [h16] at this
      apply UInt64.toNat_inj.mp; simp at this ⊢; omega)
    have hfix : s.reg r2 ≠ 0 → ∃ o, fixedHostOffset c.vm vm.mem (s.reg r1) (s.reg r2 * 16) = some o ∧ o % 8 = 0 :=
      fun h0 => by
        obtain ⟨al, lo⟩ := hal h0
        obtain ⟨o, h1, h2⟩ := fixed_flat hg R.flat (hz2 h0) (by rw [hm]; exact hdr)
          (by have := UInt64.lt_iff_toNat_lt.mp lo; simpa using this)
        refine ⟨o, h1, ?_⟩
        rw [h2]
        have := congrArg UInt64.toNat al
        simpa [UInt64.toNat_mod] using this
    have hslot : Refine.descsSlot c.vm vm = true := by
      unfold Refine.descsSlot; rw [g1, g2]
      by_cases h0 : s.reg r2 = 0
      · simp [h0]
      · obtain ⟨o, h1, -⟩ := hfix h0; simp [h1]
    have haligned : hostAligned c vm.mem (s.reg r1) (s.reg r2 * 16) 8 = true := by
      unfold hostAligned
      by_cases h0 : s.reg r2 = 0
      · simp [h0]
      · obtain ⟨o, h1, h2⟩ := hfix h0; rw [hostOffset_of_fixed h1]; simp [h2]
    obtain ⟨st', sha', M', hf, ef1, ef3, hS, hM⟩ := feed_flat hg R.flat (s.reg r2).toNat hd (s.reg r2).toNat 0 s1
      sha256Init ByteArray.empty hs1 (by omega) Streamed.init (fun i _ h => by rw [hm]; exact hsl i (by omega))
      (by rw [e3', hm]; push_cast at hc ⊢; omega)
    have hdig : (sha256Final sha').data.toList =
        Dsig.Sha256.sha256 (hashInput s.mem.byte (s.reg r1) (s.reg r2).toNat) := by
      rw [hS.final_eq, hM, hm]; simp [hashInput, List.range_eq_range']
    have hsz : (sha256Final sha').size = 32 := by
      have := congrArg List.length hdig
      rw [Refine.sha256_length] at this
      simpa using this
    have hst' : st'.mem = vm.mem := by rw [ef1, hs1]
    obtain ⟨m', eb, F', hm'⟩ := blit_flat hg R.flat (a := s.reg r3) (n := 32) (by rw [hm]; exact hw)
      (src := sha256Final sha') (so := 0) (by rw [hsz]; decide)
    have ew : writeGuestSlice c.vm st'.mem (s.reg r3) (sha256Final sha') = some m' := by
      unfold writeGuestSlice
      rw [hst', hsz]
      exact eb
    have hl : ((List.range (32 : UInt64).toNat).map fun j => (sha256Final sha').get! (0 + j)) =
        Dsig.Sha256.sha256 (hashInput s.mem.byte (s.reg r1) (s.reg r2).toNat) := by
      rw [← hdig]
      apply List.ext_getElem (by rw [List.length_map, List.length_range, Array.length_toList]; exact hsz.symm)
      intro j h1 h2
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [SolanaLift.get!_eq _ _ (by rw [Array.length_toList] at h2; exact h2)]
      simp [Array.getElem_toList]
      rfl
    refine ⟨({ vm with cu := st'.cu, mem := m' }).setReg 0 0, ?_,
      rel_put R F' (by rw [hm', hl, hm]) _, rfl, ?_, rfl⟩
    · unfold Refine.asmHandler Refine.restrict Refine.hashOnFrame
      rw [ite_eq_left (by decide), ite_eq_right (fun h => by rw [hslot] at h; exact absurd h.2 (by decide))]
      simp (config := { decide := true }) only [solanaBuiltinSyscallHandler, handleMainnetSyscall, sysSha256,
        SYS_SOL_LOG, SYS_SOL_LOG_64, SYS_SOL_LOG_COMPUTE_UNITS, SYS_SOL_MEMCPY, SYS_SOL_MEMMOVE,
        SYS_SOL_MEMSET, SYS_SOL_MEMCMP, SYS_SOL_LOG_PUBKEY, SYS_SOL_LOG_DATA, SYS_SOL_GET_STACK_HEIGHT,
        SYS_SOL_SET_RETURN_DATA, SYS_SOL_GET_RETURN_DATA, SYS_SOL_SHA256, Bool.false_or, Bool.or_false, ite_false,
        ite_true, Bool.false_eq_true]
      rw [ite_eq_right hcnt', e]
      dsimp only
      rw [hs1, g1, g2, g3, canWrite_flat hg R.flat (by rw [hm]; exact hw)]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hres]
      dsimp only
      rw [haligned]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hf]
      dsimp only
      rw [ew, ef1, e1]
    · show st'.cu.toInt = _
      rw [ef3, e3', hm]; push_cast at hc ⊢; omega


theorem Is.handles {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) :
    Handles (Refine.asmHandler (.ofProgram prog)) :=
  handles_asm _ P.gaps

/-- **A run with system calls is a completed `Svm.run` under the runtime's handler.** Where the two loaders gave the
same program and the two machines start alike, what `Exec` says of the entry function, under trjitt's handler of the
four system calls, is what the runtime's interpreter `Svm.run` ends with under its own handler: it exits, the context
unchanged, in a state that trjitt's end state, which is `t`, is related to. -/
theorem Exec.runtime {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {d : Nat} {c : Code} {s t : St}
    {n : Nat} (hf : fs[0]? = some c) (E : Exec fs d c s n t) {vm : VmState} (R : VRel vm s) (hp : vm.pc = 0)
    (hfr : vm.frames = #[]) (hd : d < 63) (hc : (n + 1 : Int) ≤ vm.cu.toInt)
    (p : Svm.Program) (f : Svm.FeatureSet) (invoke : Svm.Invoker) (ctx : Svm.InvokeCtx) (sv : Svm.VmState)
    (PR : Refine.ProgRel prog p) (SR : Refine.StateRel p vm sv) :
    ∃ sv' vm', Svm.run p (Svm.syscallHandler f p.memCfg invoke) sv ctx = .exit sv' ctx ∧
      Refine.StateRel p vm' sv' ∧ VRel vm' t := by
  obtain ⟨vm', hr, R', -⟩ := E.halts P P.handles hf R hp hfr hd hc
  obtain ⟨sv', c', run, hc', rel, -⟩ := Refine.runRefines prog p (· = ctx) _ _ (n + 1) vm vm' sv ctx PR
    (Refine.handlerRel_asm PR.cfgRel rfl f invoke ctx) SR rfl hr
  subst hc'
  exact ⟨sv', vm', run, rel, R'⟩

/-! ## A program that hashes `abc` -/

/-- One call of `sol_sha256`: the slices named by the array at `r1`, `r2` of them, to `r3`. -/
def hashAbc : List Code := [.ops [.callSyscall sysSha256]]

/-- A heap of 64 bytes: one slice descriptor (address `0x300000010`, length 3), the bytes `abc` there, and 32 bytes
for the digest at `0x300000020`. -/
def abcHeap : ByteArray := ⟨#[0x10, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
  0x61, 0x62, 0x63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

def abcMem : GuestMem where
  rodata := ⟨0, ByteArray.empty, false⟩
  stack := ⟨0x200000000, ByteArray.empty, true⟩
  heap := ⟨0x300000000, abcHeap, true⟩
  input := ⟨0x400000000, ByteArray.empty, true⟩

def abcRegs : Array UInt64 := #[0, 0x300000000, 1, 0x300000020, 0, 0, 0, 0, 0, 0, 0x200000000]

def abcVm : VmState := { regs := abcRegs, pc := 0, cu := 1000, frames := #[], mem := abcMem }

def abcSt : St := stOf abcVm

theorem abc_flat : Flat abcMem :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

theorem abc_rel : VRel abcVm abcSt := ⟨rfl, fun _ _ => rfl, abc_flat, rfl⟩

theorem abc_heap_size : abcHeap.size = 64 := by decide +kernel

theorem abc_reads {a n : UInt64} (h1 : 0x300000000 ≤ a.toNat) (h2 : a.toNat + n.toNat ≤ 0x300000000 + 64) :
    (memOf abcMem).reads a n := fun i hi => by
  have := UInt64.lt_iff_toNat_lt.mp hi
  have := a.toNat_lt
  show inStack abcMem _ ∨ inInput abcMem _ ∨ inHeap abcMem _ ∨ inRo abcMem _
  refine .inr (.inr (.inl ?_))
  show 0x300000000 ≤ (a + i).toNat ∧ (a + i).toNat < 0x300000000 + abcHeap.size
  rw [abc_heap_size, UInt64.toNat_add]
  omega

theorem abc_writes {a n : UInt64} (h1 : 0x300000000 ≤ a.toNat) (h2 : a.toNat + n.toNat ≤ 0x300000000 + 64) :
    (memOf abcMem).writes a n := fun i hi => by
  have := UInt64.lt_iff_toNat_lt.mp hi
  have := a.toNat_lt
  show inStack abcMem _ ∨ inInput abcMem _ ∨ inHeap abcMem _
  refine .inr (.inr ?_)
  show 0x300000000 ≤ (a + i).toNat ∧ (a + i).toNat < 0x300000000 + abcHeap.size
  rw [abc_heap_size, UInt64.toNat_add]
  omega

theorem abc_ptr : slicePtr abcSt.mem.byte 0x300000000 0 = 0x300000010 := by decide +kernel
theorem abc_len : sliceLen abcSt.mem.byte 0x300000000 0 = 3 := by decide +kernel
theorem abc_input : hashInput abcSt.mem.byte 0x300000000 1 = [0x61, 0x62, 0x63] := by decide +kernel

theorem bytesAt_put (b : UInt64 → UInt8) (a : UInt64) (l : List UInt8) (hl : l.length < 2 ^ 64) :
    bytesAt (putBytes b a l) a l.length = l := by
  apply List.ext_getElem (by simp [bytesAt])
  intro j h1 h2
  have hj : j < l.length := by simpa [bytesAt] using h1
  have e : (a + UInt64.ofNat j - a).toNat = j := by
    rw [show a + UInt64.ofNat j - a = UInt64.ofNat j by grind, UInt64.toNat_ofNat']; omega
  simp only [bytesAt, List.getElem_map, List.getElem_range, putBytes, e, hj, ite_true]
  simp [List.getD_eq_getElem?_getD, hj]

/-- **The hypotheses of `Sys.sha256` hold of a state**: from the state with the heap above and `r1`, `r2`, `r3` naming
one slice of 3 bytes and a place for the digest, the call writes there SHA-256 of `abc`. -/
theorem abc_exec : ∃ t, Exec hashAbc 0 (.ops [.callSyscall sysSha256]) abcSt
    (hashUnits abcSt.mem.byte 0x300000000 1 + 1) t ∧ bytesAt t.mem.byte 0x300000020 32 = Dsig.Sha256.sha256 [0x61, 0x62, 0x63] := by
  have S := Sys.sha256 abcSt (by decide +kernel) (abc_reads (by decide +kernel) (by decide +kernel))
    (fun _ => by decide +kernel)
    (fun i hi => by
      have : i = 0 := by have : (abcSt.reg r2).toNat = 1 := rfl; omega
      subst this
      rw [show abcSt.reg r1 = 0x300000000 from rfl, abc_ptr, abc_len]
      exact abc_reads (by decide +kernel) (by decide +kernel))
    (abc_writes (by decide +kernel) (by decide +kernel))
  refine ⟨_, Exec.sys S, ?_⟩
  show bytesAt (putBytes abcSt.mem.byte 0x300000020 (Dsig.Sha256.sha256 (hashInput abcSt.mem.byte 0x300000000 1)))
    0x300000020 32 = _
  rw [abc_input]
  have h := bytesAt_put abcSt.mem.byte 0x300000020 (Dsig.Sha256.sha256 [0x61, 0x62, 0x63]) (by rw [Refine.sha256_length]; decide)
  rwa [Refine.sha256_length] at h

/-- **And on the machine**: the assembled program, run by trjitt's machine under `asmHandler` from that state, ends
with success, the digest of `abc` in the heap. -/
theorem abc_runs {out : Assembled} (h : assemble hashAbc ByteArray.empty = .ok out) :
    ∃ vm', runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) (hashUnits abcSt.mem.byte 0x300000000 1 + 1 + 1)
      abcVm = .halt .ok vm' ∧ bytesAt (memOf vm'.mem).byte 0x300000020 32 = Dsig.Sha256.sha256 [0x61, 0x62, 0x63] := by
  obtain ⟨P, -⟩ := assemble_is h (by decide +kernel) (by decide +kernel)
  obtain ⟨t, E, ht⟩ := abc_exec
  obtain ⟨vm', hr, R', -⟩ := E.halts P P.handles rfl abc_rel rfl rfl (by decide)
    (by rw [show abcVm.cu.toInt = 1000 from rfl]; decide +kernel)
  exact ⟨vm', hr, by rw [R'.mem]; exact ht⟩

-- trjitt's own run of the assembled ELF, evaluated: the digest it leaves is FIPS 180-4's SHA-256 of `abc`.
#guard match assemble hashAbc ByteArray.empty with
  | .ok out =>
    match runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) 10 abcVm with
    | .halt .ok v => (v.mem.heap.data.extract 32 64).toList == Dsig.Sha256.sha256 [0x61, 0x62, 0x63] &&
        v.getReg 0 == 0
    | _ => false
  | .error _ => false

#assert_std_axioms handles_asm Is.handles Exec.runtime abc_exec abc_runs

end SolanaLift.Asm
