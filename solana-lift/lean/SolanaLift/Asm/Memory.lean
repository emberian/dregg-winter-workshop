-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Exec

/-!
# The machine's memory as bytes by address

`memOf g` is the memory of trjitt's machine as `SolanaLift.Asm.Mem`. In a `Flat` memory (read-only data, stack, heap
and one writable input region, each where sBPF v3 puts it) the machine's loads and stores are its.
-/

namespace SolanaLift.Asm
open Trjitt.Sbpf

set_option autoImplicit false

structure Flat (g : GuestMem) : Prop where
  ext : g.extRegions = #[]
  ro : g.rodata.vaddr = 0
  stack : g.stack.vaddr = 0x200000000
  heap : g.heap.vaddr = 0x300000000
  input : g.input.vaddr = 0x400000000
  roSize : g.rodata.data.size + 8 ≤ 2 ^ 32
  stackSize : g.stack.data.size + 8 ≤ 2 ^ 32
  heapSize : g.heap.data.size + 8 ≤ 2 ^ 32
  inputSize : g.input.data.size + 8 ≤ 2 ^ 32
  stackW : g.stack.writable = true
  heapW : g.heap.writable = true
  inputW : g.input.writable = true

abbrev inRo (g : GuestMem) (a : Nat) : Prop := a < g.rodata.data.size
abbrev inStack (g : GuestMem) (a : Nat) : Prop := 0x200000000 ≤ a ∧ a < 0x200000000 + g.stack.data.size
abbrev inHeap (g : GuestMem) (a : Nat) : Prop := 0x300000000 ≤ a ∧ a < 0x300000000 + g.heap.data.size
abbrev inInput (g : GuestMem) (a : Nat) : Prop := 0x400000000 ≤ a ∧ a < 0x400000000 + g.input.data.size


/-- Decide each `if` of the goal by arithmetic. -/
macro "ifs" : tactic => `(tactic| repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])

def memOf (g : GuestMem) : Mem where
  byte a :=
    if inStack g a.toNat then g.stack.data.get! (a.toNat - 0x200000000)
    else if inInput g a.toNat then g.input.data.get! (a.toNat - 0x400000000)
    else if inHeap g a.toNat then g.heap.data.get! (a.toNat - 0x300000000)
    else if inRo g a.toNat then g.rodata.data.get! a.toNat
    else 0
  rd a := inStack g a.toNat ∨ inInput g a.toNat ∨ inHeap g a.toNat ∨ inRo g a.toNat
  wr a := inStack g a.toNat ∨ inInput g a.toNat ∨ inHeap g a.toNat

theorem offsetOf_eq (r : MemRegion) (a len : UInt64) :
    r.offsetOf a len = if r.vaddr.toNat ≤ a.toNat ∧ a.toNat - r.vaddr.toNat + len.toNat ≤ r.data.size then
      some (a.toNat - r.vaddr.toNat) else none := by
  unfold MemRegion.offsetOf
  by_cases h : r.vaddr ≤ a
  · have h' : r.vaddr.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp h
    have e : (a - r.vaddr).toNat = a.toNat - r.vaddr.toNat := UInt64.toNat_sub_of_le _ _ h
    simp only [ge_iff_le, h, ite_true, e, h', true_and]
  · have h' : ¬ r.vaddr.toNat ≤ a.toNat := fun k => h (UInt64.le_iff_toNat_le.mpr k)
    simp only [ge_iff_le, h, ite_false, h', false_and]

theorem halves16 (x0 x1 : UInt8) : (x0.toUInt16 ||| x1.toUInt16 <<< 8).toUInt64 = x0.toUInt64 ||| x1.toUInt64 <<< 8 := by
  apply UInt64.toNat_inj.mp
  have := x0.toNat_lt; have := x1.toNat_lt
  simp [Nat.shiftLeft_eq, UInt64.toNat_shiftLeft]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
theorem halves32 (x0 x1 x2 x3 : UInt8) : (x0.toUInt32 ||| x1.toUInt32 <<< 8 ||| x2.toUInt32 <<< 16 ||| x3.toUInt32 <<< 24).toUInt64
   = x0.toUInt64 ||| x1.toUInt64 <<< 8 ||| x2.toUInt64 <<< 16 ||| x3.toUInt64 <<< 24 := by
  apply UInt64.toNat_inj.mp
  have := x0.toNat_lt; have := x1.toNat_lt; have := x2.toNat_lt; have := x3.toNat_lt
  simp [Nat.shiftLeft_eq, UInt64.toNat_shiftLeft]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
theorem halves64 (a b c d e f g h : UInt64) :
   (a ||| b <<< 8 ||| c <<< 16 ||| d <<< 24) ||| (e ||| f <<< 8 ||| g <<< 16 ||| h <<< 24) <<< 32 =
   a ||| b <<< 8 ||| c <<< 16 ||| d <<< 24 ||| e <<< 32 ||| f <<< 40 ||| g <<< 48 ||| h <<< 56 := by
  have s : ∀ (x : UInt64) (i j k : UInt64), i < 64 → j < 64 → k < 64 → i + j = k → (x <<< i) <<< j = x <<< k := by
    intro x i j k hi hj hk e
    subst e; exact (UInt64.shiftLeft_add hi hj hk).symm
  simp only [UInt64.shiftLeft_or, s f 8 32 40 (by decide) (by decide) (by decide) rfl, s g 16 32 48 (by decide) (by decide) (by decide) rfl,
    s h 24 32 56 (by decide) (by decide) (by decide) rfl, UInt64.or_assoc]
theorem readU64LE_eq (b : ByteArray) (i : Nat) (f : UInt64 → UInt8) (a : UInt64)
    (h : ∀ k : Nat, k < 8 → f (a + UInt64.ofNat k) = b.get! (i + k)) : readU64LE b i = get64 f a := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, show UInt64.ofNat 2 = 2 from rfl,
    show UInt64.ofNat 3 = 3 from rfl, show UInt64.ofNat 4 = 4 from rfl, show UInt64.ofNat 5 = 5 from rfl,
    show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 7 = 7 from rfl, UInt64.add_zero, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [readU64LE, readU32LE, get64, h0, h1, h2, h3, h4, h5, h6, h7, Nat.add_assoc, Nat.reduceAdd]
  generalize b.get! i = x0; generalize b.get! (i + 1) = x1; generalize b.get! (i + 2) = x2; generalize b.get! (i + 3) = x3
  generalize b.get! (i + 4) = x4; generalize b.get! (i + 5) = x5; generalize b.get! (i + 6) = x6; generalize b.get! (i + 7) = x7
  rw [halves32, halves32, halves64]

theorem readU16LE_eq (b : ByteArray) (i : Nat) (f : UInt64 → UInt8) (a : UInt64)
    (h : ∀ k : Nat, k < 2 → f (a + UInt64.ofNat k) = b.get! (i + k)) : (readU16LE b i).toUInt64 = get16 f a := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_zero, Nat.add_zero] at h0 h1
  simp only [readU16LE, get16, h0, h1]
  generalize b.get! i = x0; generalize b.get! (i + 1) = x1
  exact halves16 x0 x1

/-- Where the first and the last of a few bytes are in the memory, they all are, in one region, at offset `i`. -/
theorem region_cases {g : GuestMem} (F : Flat g) {a : UInt64} {n : Nat} (hn : 0 < n) (hn' : n ≤ 8)
    (h : ∀ k : Nat, k < n → (memOf g).rd (a + UInt64.ofNat k)) :
    (∀ k, k < n → (a + UInt64.ofNat k).toNat = a.toNat + k) ∧
    ((0x200000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x200000000 + g.stack.data.size) ∨
     (0x400000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x400000000 + g.input.data.size) ∨
     (0x300000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x300000000 + g.heap.data.size) ∨
     a.toNat + n ≤ g.rodata.data.size) := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  have h0 := h 0 hn
  have h1 := h (n - 1) (by omega)
  have := a.toNat_lt
  simp only [memOf, inStack, inInput, inHeap, inRo, UInt64.toNat_add, UInt64.toNat_ofNat'] at h0 h1
  have w : ∀ k, k < n → (a + UInt64.ofNat k).toNat = a.toNat + k := by
    intro k hk
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  refine ⟨w, ?_⟩
  omega

theorem load_eq {g : GuestMem} (F : Flat g) {a : UInt64} (w : MemWidth) (hw : w = .b8 ∨ w = .b2)
    (h : (memOf g).reads a w.bytes) :
    g.load w a = some (if w = .b8 then get64 (memOf g).byte a else get16 (memOf g).byte a) := by
  have hb : 0 < w.bytes.toNat ∧ w.bytes.toNat ≤ 8 := by rcases hw with rfl | rfl <;> decide
  obtain ⟨wrap, reg⟩ := region_cases F hb.1 hb.2 (a := a) fun k hk => h (UInt64.ofNat k) (by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; omega)
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  have region : ∀ (b : ByteArray) (i : Nat), (∀ k, k < w.bytes.toNat → (memOf g).byte (a + UInt64.ofNat k) = b.get! (i + k)) →
      (w = .b8 → readU64LE b i = get64 (memOf g).byte a) ∧ (w = .b2 → (readU16LE b i).toUInt64 = get16 (memOf g).byte a) :=
    fun b i e => ⟨fun h => readU64LE_eq b i _ a (by subst h; exact e), fun h => readU16LE_eq b i _ a (by subst h; exact e)⟩
  unfold GuestMem.load
  simp only [offsetOf_eq, F.ro, F.stack, F.heap, F.input, UInt64.reduceToNat]
  rcases reg with r | r | r | r
  · have e := region g.stack.data (a.toNat - 0x200000000) fun k hk => by
      simp only [memOf, wrap k hk]
      ifs; exact congrArg _ (by omega)
    ifs
    rcases hw with rfl | rfl <;> simp [e.1, e.2]
  · have e := region g.input.data (a.toNat - 0x400000000) fun k hk => by
      simp only [memOf, wrap k hk]
      ifs; exact congrArg _ (by omega)
    ifs
    rcases hw with rfl | rfl <;> simp [e.1, e.2]
  · have e := region g.heap.data (a.toNat - 0x300000000) fun k hk => by
      simp only [memOf, wrap k hk]
      ifs; exact congrArg _ (by omega)
    ifs
    rcases hw with rfl | rfl <;> simp [e.1, e.2]
  · have e := region g.rodata.data (a.toNat - 0) fun k hk => by
      simp only [memOf, wrap k hk]
      ifs; exact congrArg _ (by omega)
    ifs
    rw [Nat.sub_zero] at e
    rcases hw with rfl | rfl <;> simp [e.1, e.2]

theorem get!_set! (b : ByteArray) (i j : Nat) (v : UInt8) :
    (b.set! i v).get! j = if i = j ∧ j < b.size then v else b.get! j := by
  rcases b with ⟨d⟩
  simp only [ByteArray.set!, ByteArray.get!, ByteArray.size, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases k : i < d.size <;> simp [k]
  · simp [h]

theorem get!_write (b : ByteArray) (i j : Nat) (v : UInt64) (h : i + 8 ≤ b.size) :
    (writeBytesLE b i .b8 v).get! j =
      if i ≤ j ∧ j < i + 8 then (v >>> (8 * UInt64.ofNat (j - i))).toUInt8 else b.get! j := by
  have sz : ∀ (b : ByteArray) k x, (b.set! k x).size = b.size := fun b k x => by
    rcases b with ⟨d⟩; simp [ByteArray.set!, ByteArray.size]
  simp only [writeBytesLE, get!_set!, sz]
  by_cases hj : i ≤ j ∧ j < i + 8
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ j = i + k := ⟨j - i, by omega, by omega⟩
    rw [ite_eq_left hj, Nat.add_sub_cancel_left]
    have : i + k < b.size := by omega
    simp only [this, and_true]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp
      try bv_decide
  · rw [ite_eq_right hj]
    repeat rw [ite_eq_right (by omega)]

theorem store_eq {g : GuestMem} (F : Flat g) {a v : UInt64} (h : (memOf g).writes a 8) :
    ∃ g', g.store .b8 a v = some g' ∧ Flat g' ∧
      memOf g' = { memOf g with byte := put64 (memOf g).byte a v } := by
  have hrd : ∀ k : Nat, k < 8 → (memOf g).wr (a + UInt64.ofNat k) := fun k hk => h _ (by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', show (8 : UInt64).toNat = 8 from rfl]; omega)
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  have reg : (0x200000000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x200000000 + g.stack.data.size) ∨
      (0x400000000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x400000000 + g.input.data.size) ∨
      (0x300000000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x300000000 + g.heap.data.size) := by
    have h0 := hrd 0 (by decide); have h7 := hrd 7 (by decide)
    have := a.toNat_lt
    simp only [memOf, inStack, inInput, inHeap, UInt64.toNat_add, UInt64.toNat_ofNat'] at h0 h7
    omega
  have sub : ∀ x : UInt64, x - a < 8 ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8 := by
    intro x
    have := x.toNat_lt; have := a.toNat_lt
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, show (8 : UInt64).toNat = 8 from rfl]
    omega
  have sube : ∀ x : UInt64, a.toNat ≤ x.toNat → x - a = UInt64.ofNat (x.toNat - a.toNat) := by
    intro x hx
    apply UInt64.toNat_inj.mp
    have := x.toNat_lt
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hx), UInt64.toNat_ofNat']; omega
  unfold GuestMem.store
  simp only [offsetOf_eq, F.stack, F.heap, F.input, UInt64.reduceToNat, show (MemWidth.b8.bytes).toNat = 8 from rfl]
  rcases reg with r | r | r
  · rw [ite_eq_left (by omega)]
    simp only [F.stackW, ite_true]
    refine ⟨_, rfl, ⟨F.ext, F.ro, rfl, F.heap, F.input, F.roSize, by simpa only [writeBytesLE_size] using F.stackSize,
      F.heapSize, F.inputSize, rfl, F.heapW, F.inputW⟩, ?_⟩
    simp only [memOf, inStack, inInput, inHeap, inRo, writeBytesLE_size, Mem.mk.injEq, and_true]
    funext x
    simp only [put64, sub]
    by_cases hx : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8
    · rw [ite_eq_left hx, ite_eq_left (by omega), get!_write _ _ _ _ (by omega), ite_eq_left (by omega), sube x hx.1]
      exact congrArg (fun n => (v >>> (8 * UInt64.ofNat n)).toUInt8) (by omega)
    · rw [ite_eq_right hx]
      by_cases hs : 0x200000000 ≤ x.toNat ∧ x.toNat < 0x200000000 + g.stack.data.size
      · rw [ite_eq_left hs, ite_eq_left hs, get!_write _ _ _ _ (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hs, ite_eq_right hs]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [F.inputW, ite_true]
    refine ⟨_, rfl, ⟨F.ext, F.ro, F.stack, F.heap, rfl, F.roSize, F.stackSize,
      F.heapSize, by simpa only [writeBytesLE_size] using F.inputSize, F.stackW, F.heapW, rfl⟩, ?_⟩
    simp only [memOf, inStack, inInput, inHeap, inRo, writeBytesLE_size, Mem.mk.injEq, and_true]
    funext x
    simp only [put64, sub]
    by_cases hx : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8
    · rw [ite_eq_left hx, ite_eq_right (by omega), ite_eq_left (by omega), get!_write _ _ _ _ (by omega), ite_eq_left (by omega), sube x hx.1]
      exact congrArg (fun n => (v >>> (8 * UInt64.ofNat n)).toUInt8) (by omega)
    · rw [ite_eq_right hx]
      by_cases hs : 0x400000000 ≤ x.toNat ∧ x.toNat < 0x400000000 + g.input.data.size
      · ifs; rw [get!_write _ _ _ _ (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hs, ite_eq_right hs]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [F.heapW, ite_true]
    refine ⟨_, rfl, ⟨F.ext, F.ro, F.stack, rfl, F.input, F.roSize, F.stackSize,
      by simpa only [writeBytesLE_size] using F.heapSize, F.inputSize, F.stackW, rfl, F.inputW⟩, ?_⟩
    simp only [memOf, inStack, inInput, inHeap, inRo, writeBytesLE_size, Mem.mk.injEq, and_true]
    funext x
    simp only [put64, sub]
    by_cases hx : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8
    · rw [ite_eq_left hx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), get!_write _ _ _ _ (by omega),
        ite_eq_left (by omega), sube x hx.1]
      exact congrArg (fun n => (v >>> (8 * UInt64.ofNat n)).toUInt8) (by omega)
    · rw [ite_eq_right hx]
      by_cases hs : 0x300000000 ≤ x.toNat ∧ x.toNat < 0x300000000 + g.heap.data.size
      · ifs; rw [get!_write _ _ _ _ (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hs, ite_eq_right hs]

end SolanaLift.Asm
