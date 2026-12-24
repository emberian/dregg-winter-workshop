-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Memory

/-!
# Loads and stores of the machine's memory

In a `Flat` memory: a word that was stored is loaded, bytes apart from a store are as they were, two stores apart from
each other can change places, and of two stores to one place the second is enough.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (Flat offsetOf_eq get!_set! get!_write readU64LE_eq get64_put64 put64)

set_option autoImplicit false

abbrev len (w : MemWidth) : Nat := w.bytes.toNat

theorem len_pos (w : MemWidth) : 0 < len w ∧ len w ≤ 8 := by cases w <;> decide

/-- The word of `w` bytes at place `i`. -/
def rd (b : ByteArray) (w : MemWidth) (i : Nat) : UInt64 := readRegionBytes ⟨0, b, false⟩ w i

theorem rd_congr {b b' : ByteArray} (w : MemWidth) (i : Nat) (h : ∀ k, i ≤ k → k < i + len w → b.get! k = b'.get! k) :
    rd b w i = rd b' w i := by
  cases w
  · simp only [rd, readRegionBytes]; rw [h i (by omega) (by simp [len, MemWidth.bytes])]
  · simp only [rd, readRegionBytes, readU16LE]
    rw [h i (by omega) (by simp [len, MemWidth.bytes]), h (i + 1) (by omega) (by simp [len, MemWidth.bytes])]
  · simp only [rd, readRegionBytes, readU32LE]
    rw [h i (by omega) (by simp [len, MemWidth.bytes]), h (i + 1) (by omega) (by simp [len, MemWidth.bytes]),
      h (i + 2) (by omega) (by simp [len, MemWidth.bytes]), h (i + 3) (by omega) (by simp [len, MemWidth.bytes])]
  · have e : ∀ k, k < 8 → b.get! (i + k) = b'.get! (i + k) := fun k hk => h _ (by omega) (by simp [len, MemWidth.bytes]; omega)
    have h0 := e 0 (by decide)
    rw [Nat.add_zero] at h0
    simp only [rd, readRegionBytes, readU64LE, readU32LE, Nat.add_assoc, Nat.reduceAdd, h0, e 1 (by decide), e 2 (by decide), e 3 (by decide),
      e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide)]

theorem get!_out (b : ByteArray) (i j : Nat) (w : MemWidth) (v : UInt64) (h : j < i ∨ i + len w ≤ j) :
    (writeBytesLE b i w v).get! j = b.get! j := by
  cases w <;> simp only [len, MemWidth.bytes, UInt64.reduceToNat] at h <;> simp only [writeBytesLE, get!_set!] <;>
    repeat rw [ite_eq_right (by omega)]

theorem rd_out (b : ByteArray) (i j : Nat) (w w' : MemWidth) (v : UInt64) (h : j + len w' ≤ i ∨ i + len w ≤ j) :
    rd (writeBytesLE b i w v) w' j = rd b w' j :=
  rd_congr w' j fun k _ _ => get!_out b i k w v (by omega)

theorem rd_same (b : ByteArray) (i : Nat) (v : UInt64) (h : i + 8 ≤ b.size) : rd (writeBytesLE b i .b8 v) .b8 i = v := by
  simp only [rd, readRegionBytes]
  rw [readU64LE_eq (writeBytesLE b i .b8 v) i (put64 (fun _ => 0) 0 v) 0 ?_, get64_put64]
  intro k hk
  rw [get!_write b i _ v h, ite_eq_left (by omega), Nat.add_sub_cancel_left, UInt64.zero_add]
  have : UInt64.ofNat k < 8 := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; simp; omega
  simp only [put64, UInt64.sub_zero, this, ite_true]

theorem bytes_ext {b b' : ByteArray} (hs : b.size = b'.size) (h : ∀ i, b.get! i = b'.get! i) : b = b' := by
  rcases b with ⟨a⟩; rcases b' with ⟨a'⟩
  simp only [ByteArray.size] at hs
  congr 1
  apply Array.ext hs
  intro i h1 h2
  have := h i
  simpa [ByteArray.get!, getElem!_pos, h1, h2] using this

theorem wr_comm (b : ByteArray) (i j : Nat) (v u : UInt64) (hi : i + 8 ≤ b.size) (hj : j + 8 ≤ b.size) (h : i + 8 ≤ j ∨ j + 8 ≤ i) :
    writeBytesLE (writeBytesLE b i .b8 v) j .b8 u = writeBytesLE (writeBytesLE b j .b8 u) i .b8 v := by
  apply bytes_ext (by simp [writeBytesLE_size])
  intro k
  rw [get!_write (writeBytesLE b i .b8 v) j k u (by simpa [writeBytesLE_size] using hj), get!_write (writeBytesLE b j .b8 u) i k v (by simpa [writeBytesLE_size] using hi),
    get!_write b i k v hi, get!_write b j k u hj]
  by_cases a : i ≤ k ∧ k < i + 8
  · rw [ite_eq_right (by omega), ite_eq_left a, ite_eq_left a]
  · rw [ite_eq_right a, ite_eq_right a]

theorem wr_twice (b : ByteArray) (i : Nat) (v u : UInt64) (hi : i + 8 ≤ b.size) :
    writeBytesLE (writeBytesLE b i .b8 v) i .b8 u = writeBytesLE b i .b8 u := by
  apply bytes_ext (by simp [writeBytesLE_size])
  intro k
  rw [get!_write (writeBytesLE b i .b8 v) i k u (by simpa [writeBytesLE_size] using hi), get!_write b i k v hi, get!_write b i k u hi]
  split <;> rfl

/-! ## The regions -/

/-- Offsets in the stack, the input and the heap. They stay folded, so that no proof computes with where the regions start. -/
@[irreducible] def oS (a : UInt64) : Nat := a.toNat - 0x200000000
@[irreducible] def oI (a : UInt64) : Nat := a.toNat - 0x400000000
@[irreducible] def oH (a : UInt64) : Nat := a.toNat - 0x300000000
theorem oS_eq (a : UInt64) : oS a = a.toNat - 0x200000000 := by unfold oS; rfl
theorem oI_eq (a : UInt64) : oI a = a.toNat - 0x400000000 := by unfold oI; rfl
theorem oH_eq (a : UInt64) : oH a = a.toNat - 0x300000000 := by unfold oH; rfl

abbrev inS (m : GuestMem) (w : MemWidth) (a : UInt64) : Prop := 0x200000000 ≤ a.toNat ∧ oS a + len w ≤ m.stack.data.size
abbrev inI (m : GuestMem) (w : MemWidth) (a : UInt64) : Prop := 0x400000000 ≤ a.toNat ∧ oI a + len w ≤ m.input.data.size
abbrev inH (m : GuestMem) (w : MemWidth) (a : UInt64) : Prop := 0x300000000 ≤ a.toNat ∧ oH a + len w ≤ m.heap.data.size

theorem load_def {m : GuestMem} (F : Flat m) (w : MemWidth) (a : UInt64) :
    m.load w a = if inS m w a then some (rd m.stack.data w (oS a))
      else if inI m w a then some (rd m.input.data w (oI a))
      else if inH m w a then some (rd m.heap.data w (oH a))
      else if a.toNat + len w ≤ m.rodata.data.size then some (rd m.rodata.data w a.toNat) else none := by
  simp only [GuestMem.load, offsetOf_eq, F.stack, F.input, F.heap, F.ro, F.ext, inS, inI, inH, len, oS_eq, oI_eq, oH_eq,
    show (0x200000000 : UInt64).toNat = 0x200000000 from rfl, show (0x400000000 : UInt64).toNat = 0x400000000 from rfl,
    show (0x300000000 : UInt64).toNat = 0x300000000 from rfl, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_le, true_and, Nat.sub_zero]
  by_cases c1 : 0x200000000 ≤ a.toNat ∧ a.toNat - 0x200000000 + w.bytes.toNat ≤ m.stack.data.size <;>
  by_cases c2 : 0x400000000 ≤ a.toNat ∧ a.toNat - 0x400000000 + w.bytes.toNat ≤ m.input.data.size <;>
  by_cases c3 : 0x300000000 ≤ a.toNat ∧ a.toNat - 0x300000000 + w.bytes.toNat ≤ m.heap.data.size <;>
  by_cases c4 : a.toNat + w.bytes.toNat ≤ m.rodata.data.size <;>
  simp only [c1, c2, c3, c4, ite_true, ite_false] <;> cases w <;> rfl

theorem store_def {m : GuestMem} (F : Flat m) (w : MemWidth) (a v : UInt64) :
    m.store w a v = if inS m w a then some { m with stack := { m.stack with data := writeBytesLE m.stack.data (oS a) w v } }
      else if inI m w a then some { m with input := { m.input with data := writeBytesLE m.input.data (oI a) w v } }
      else if inH m w a then some { m with heap := { m.heap with data := writeBytesLE m.heap.data (oH a) w v } }
      else none := by
  simp only [GuestMem.store, offsetOf_eq, F.stack, F.input, F.heap, F.stackW, F.inputW, F.heapW, F.ext, inS, inI, inH, len, oS_eq, oI_eq, oH_eq,
    show (0x200000000 : UInt64).toNat = 0x200000000 from rfl, show (0x400000000 : UInt64).toNat = 0x400000000 from rfl,
    show (0x300000000 : UInt64).toNat = 0x300000000 from rfl]
  by_cases c1 : 0x200000000 ≤ a.toNat ∧ a.toNat - 0x200000000 + w.bytes.toNat ≤ m.stack.data.size <;>
  by_cases c2 : 0x400000000 ≤ a.toNat ∧ a.toNat - 0x400000000 + w.bytes.toNat ≤ m.input.data.size <;>
  by_cases c3 : 0x300000000 ≤ a.toNat ∧ a.toNat - 0x300000000 + w.bytes.toNat ≤ m.heap.data.size <;>
  simp only [c1, c2, c3, ite_true, ite_false] <;> rfl

/-- A region with other bytes. -/
def upS (m : GuestMem) (b : ByteArray) : GuestMem := { m with stack := { m.stack with data := b } }
def upI (m : GuestMem) (b : ByteArray) : GuestMem := { m with input := { m.input with data := b } }
def upH (m : GuestMem) (b : ByteArray) : GuestMem := { m with heap := { m.heap with data := b } }

section
variable (m : GuestMem) (b c : ByteArray)
theorem upSS : upS (upS m b) c = upS m c := by cases m; rfl
theorem upII : upI (upI m b) c = upI m c := by cases m; rfl
theorem upHH : upH (upH m b) c = upH m c := by cases m; rfl
theorem upIS : upI (upS m b) c = upS (upI m c) b := by cases m; rfl
theorem upHS : upH (upS m b) c = upS (upH m c) b := by cases m; rfl
theorem upHI : upH (upI m b) c = upI (upH m c) b := by cases m; rfl
theorem dSS : (upS m b).stack.data = b := by cases m; rfl
theorem dSI : (upS m b).input.data = m.input.data := by cases m; rfl
theorem dSH : (upS m b).heap.data = m.heap.data := by cases m; rfl
theorem dIS : (upI m b).stack.data = m.stack.data := by cases m; rfl
theorem dII : (upI m b).input.data = b := by cases m; rfl
theorem dIH : (upI m b).heap.data = m.heap.data := by cases m; rfl
theorem dHS : (upH m b).stack.data = m.stack.data := by cases m; rfl
theorem dHI : (upH m b).input.data = m.input.data := by cases m; rfl
theorem dHH : (upH m b).heap.data = b := by cases m; rfl
end

section
variable {m : GuestMem} (F : Flat m) {w : MemWidth} {a : UInt64}
include F

theorem load_S (c : inS m w a) : m.load w a = some (rd m.stack.data w (oS a)) := by
  rw [load_def F, ite_eq_left c]
theorem load_I (c : inI m w a) : m.load w a = some (rd m.input.data w (oI a)) := by
  have := F.stackSize; have := len_pos w
  rw [load_def F, ite_eq_right (by simp only [inS, inI, oS_eq, oI_eq, oH_eq] at *; omega), ite_eq_left c]
theorem load_H (c : inH m w a) : m.load w a = some (rd m.heap.data w (oH a)) := by
  have := F.stackSize; have := F.heapSize; have := len_pos w
  rw [load_def F, ite_eq_right (by simp only [inS, inH, oS_eq, oI_eq, oH_eq] at *; omega), ite_eq_right (by simp only [inI, inH, oS_eq, oI_eq, oH_eq] at *; omega), ite_eq_left c]
theorem load_R (c : ¬ inS m w a) (c' : ¬ inI m w a) (c'' : ¬ inH m w a) :
    m.load w a = if a.toNat + len w ≤ m.rodata.data.size then some (rd m.rodata.data w a.toNat) else none := by
  rw [load_def F, ite_eq_right c, ite_eq_right c', ite_eq_right c'']

variable (v : UInt64)
theorem store_S (c : inS m w a) : m.store w a v = some (upS m (writeBytesLE m.stack.data (oS a) w v)) := by
  rw [store_def F, ite_eq_left c]; rfl
theorem store_I (c : inI m w a) : m.store w a v = some (upI m (writeBytesLE m.input.data (oI a) w v)) := by
  have := F.stackSize; have := len_pos w
  rw [store_def F, ite_eq_right (by simp only [inS, inI, oS_eq, oI_eq, oH_eq] at *; omega), ite_eq_left c]; rfl
theorem store_H (c : inH m w a) : m.store w a v = some (upH m (writeBytesLE m.heap.data (oH a) w v)) := by
  have := F.stackSize; have := F.heapSize; have := len_pos w
  rw [store_def F, ite_eq_right (by simp only [inS, inH, oS_eq, oI_eq, oH_eq] at *; omega), ite_eq_right (by simp only [inI, inH, oS_eq, oI_eq, oH_eq] at *; omega), ite_eq_left c]; rfl
theorem store_none (c : ¬ (inS m w a ∨ inI m w a ∨ inH m w a)) : m.store w a v = none := by
  rw [store_def F, ite_eq_right (fun x => c (.inl x)), ite_eq_right (fun x => c (.inr (.inl x))), ite_eq_right (fun x => c (.inr (.inr x)))]

theorem upS_flat {b : ByteArray} (h : b.size = m.stack.data.size) : Flat (upS m b) :=
  ⟨F.ext, F.ro, F.stack, F.heap, F.input, F.roSize, by simpa [upS, h] using F.stackSize, F.heapSize, F.inputSize, F.stackW, F.heapW, F.inputW⟩
theorem upI_flat {b : ByteArray} (h : b.size = m.input.data.size) : Flat (upI m b) :=
  ⟨F.ext, F.ro, F.stack, F.heap, F.input, F.roSize, F.stackSize, F.heapSize, by simpa [upI, h] using F.inputSize, F.stackW, F.heapW, F.inputW⟩
theorem upH_flat {b : ByteArray} (h : b.size = m.heap.data.size) : Flat (upH m b) :=
  ⟨F.ext, F.ro, F.stack, F.heap, F.input, F.roSize, F.stackSize, by simpa [upH, h] using F.heapSize, F.inputSize, F.stackW, F.heapW, F.inputW⟩

theorem store_cases {m' : GuestMem} {v : UInt64} (h : m.store w a v = some m') :
    (inS m w a ∧ m' = upS m (writeBytesLE m.stack.data (oS a) w v)) ∨
    (inI m w a ∧ m' = upI m (writeBytesLE m.input.data (oI a) w v)) ∨
    (inH m w a ∧ m' = upH m (writeBytesLE m.heap.data (oH a) w v)) := by
  by_cases c : inS m w a
  · rw [store_S F v c] at h; exact .inl ⟨c, (Option.some.inj h).symm⟩
  by_cases c' : inI m w a
  · rw [store_I F v c'] at h; exact .inr (.inl ⟨c', (Option.some.inj h).symm⟩)
  by_cases c'' : inH m w a
  · rw [store_H F v c''] at h; exact .inr (.inr ⟨c'', (Option.some.inj h).symm⟩)
  rw [store_none F v (by simp only [not_or]; exact ⟨c, c', c''⟩)] at h; cases h

/-- What a store leaves alone: the places of the regions and their sizes. -/
theorem store_shape {m' : GuestMem} {v : UInt64} (h : m.store w a v = some m') :
    Flat m' ∧ m'.stack.data.size = m.stack.data.size ∧ m'.input.data.size = m.input.data.size ∧
      m'.heap.data.size = m.heap.data.size ∧ m'.rodata = m.rodata := by
  rcases store_cases F h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨upS_flat F (writeBytesLE_size _ _ _ _), writeBytesLE_size _ _ _ _, rfl, rfl, rfl⟩
  · exact ⟨upI_flat F (writeBytesLE_size _ _ _ _), rfl, writeBytesLE_size _ _ _ _, rfl, rfl⟩
  · exact ⟨upH_flat F (writeBytesLE_size _ _ _ _), rfl, rfl, writeBytesLE_size _ _ _ _, rfl⟩

theorem store_flat {m' : GuestMem} {v : UInt64} (h : m.store w a v = some m') : Flat m' := (store_shape F h).1

/-- An address that can be stored to is below `2 ^ 35`. -/
theorem store_low {m' : GuestMem} {v : UInt64} (h : m.store w a v = some m') : a.toNat < 2 ^ 35 := by
  have := F.stackSize; have := F.inputSize; have := F.heapSize; have := len_pos w
  rcases store_cases F h with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ <;> simp only [inS, inI, inH, oS_eq, oI_eq, oH_eq] at c <;> omega

end

/-- Bytes from `a` and from `a'` on have none in common. -/
abbrev Apart (w w' : MemWidth) (a a' : UInt64) : Prop := a.toNat + len w ≤ a'.toNat ∨ a'.toNat + len w' ≤ a.toNat

theorem load_apart {m m' : GuestMem} (F : Flat m) {w w' : MemWidth} {a a' v : UInt64} (h : m.store w a v = some m') (d : Apart w w' a a') :
    m'.load w' a' = m.load w' a' := by
  obtain ⟨F', s1, s2, s3, s4⟩ := store_shape F h
  have e1 : inS m' w' a' = inS m w' a' := by simp only [inS, s1]
  have e2 : inI m' w' a' = inI m w' a' := by simp only [inI, s2]
  have e3 : inH m' w' a' = inH m w' a' := by simp only [inH, s3]
  by_cases c1 : inS m w' a'
  · rw [load_S F c1, load_S F' (e1 ▸ c1)]
    rcases store_cases F h with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact congrArg some (rd_out _ _ _ _ _ _ (by simp only [inS, oS_eq, oI_eq, oH_eq] at c c1 ⊢; omega))
    · rfl
    · rfl
  by_cases c2 : inI m w' a'
  · rw [load_I F c2, load_I F' (e2 ▸ c2)]
    rcases store_cases F h with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rfl
    · exact congrArg some (rd_out _ _ _ _ _ _ (by simp only [inI, oS_eq, oI_eq, oH_eq] at c c2 ⊢; omega))
    · rfl
  by_cases c3 : inH m w' a'
  · rw [load_H F c3, load_H F' (e3 ▸ c3)]
    rcases store_cases F h with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rfl
    · rfl
    · exact congrArg some (rd_out _ _ _ _ _ _ (by simp only [inH, oS_eq, oI_eq, oH_eq] at c c3 ⊢; omega))
  rw [load_R F c1 c2 c3, load_R F' (e1 ▸ c1) (e2 ▸ c2) (e3 ▸ c3), s4]

theorem load_stored {m m' : GuestMem} (F : Flat m) {a v : UInt64} (h : m.store .b8 a v = some m') : m'.load .b8 a = some v := by
  obtain ⟨F', s1, s2, s3, s4⟩ := store_shape F h
  have l8 : len .b8 = 8 := rfl
  rcases store_cases F h with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [load_S F' (by simpa only [inS, s1] using c)]; rw [dSS, rd_same m.stack.data _ v (by simp only [inS, oS_eq, oI_eq, oH_eq] at c ⊢; omega)]
  · rw [load_I F' (by simpa only [inI, s2] using c)]; rw [dII, rd_same m.input.data _ v (by simp only [inI, oS_eq, oI_eq, oH_eq] at c ⊢; omega)]
  · rw [load_H F' (by simpa only [inH, s3] using c)]; rw [dHH, rd_same m.heap.data _ v (by simp only [inH, oS_eq, oI_eq, oH_eq] at c ⊢; omega)]

/-- Whether a store can be made does not depend on what was stored. -/
theorem store_again {m m' : GuestMem} (F : Flat m) {w w' : MemWidth} {a a' v v' : UInt64} (h : m.store w a v = some m') :
    (m'.store w' a' v' = none ↔ m.store w' a' v' = none) := by
  obtain ⟨F', s1, s2, s3, s4⟩ := store_shape F h
  have e : (inS m' w' a' ∨ inI m' w' a' ∨ inH m' w' a') = (inS m w' a' ∨ inI m w' a' ∨ inH m w' a') := by simp only [inS, inI, inH, s1, s2, s3]
  by_cases c : inS m w' a' ∨ inI m w' a' ∨ inH m w' a'
  · have some_ : ∀ {m : GuestMem} (_ : Flat m), (inS m w' a' ∨ inI m w' a' ∨ inH m w' a') → m.store w' a' v' ≠ none := by
      intro m F c
      rcases c with c | c | c
      · rw [store_S F v' c]; simp
      · rw [store_I F v' c]; simp
      · rw [store_H F v' c]; simp
    exact ⟨fun x => absurd x (some_ F' (e ▸ c)), fun x => absurd x (some_ F c)⟩
  · exact ⟨fun _ => store_none F v' c, fun _ => store_none F' v' (e ▸ c)⟩

/-- Two stores to different regions. -/
theorem swap_regions {m : GuestMem} {b c : ByteArray} :
    upI (upS m b) c = upS (upI m c) b ∧ upH (upS m b) c = upS (upH m c) b ∧ upH (upI m b) c = upI (upH m c) b :=
  ⟨upIS m b c, upHS m b c, upHI m b c⟩

theorem store_comm {m : GuestMem} (F : Flat m) {a a' v v' : UInt64} (d : Apart .b8 .b8 a a') :
    ((m.store .b8 a v).bind fun m => m.store .b8 a' v') = (m.store .b8 a' v').bind fun m => m.store .b8 a v := by
  have l8 : len .b8 = 8 := rfl
  cases e : m.store .b8 a v with
  | none =>
    cases e' : m.store .b8 a' v' with
    | none => rw [Option.bind_none, Option.bind_none]
    | some m2 => rw [Option.bind_none, Option.bind_some]; exact ((store_again F e').mpr e).symm
  | some m1 =>
    cases e' : m.store .b8 a' v' with
    | none => rw [Option.bind_none, Option.bind_some]; exact (store_again F e).mpr e'
    | some m2 =>
      rw [Option.bind_some, Option.bind_some]
      obtain ⟨F1, s1, s2, s3, _⟩ := store_shape F e
      obtain ⟨F2, t1, t2, t3, _⟩ := store_shape F e'
      have c1 := store_cases F e
      have c2 := store_cases F e'
      simp only [inS, inI, inH, ← s1, ← s2, ← s3] at c2
      simp only [inS, inI, inH, ← t1, ← t2, ← t3] at c1
      have z1 := F1.stackSize; have z2 := F1.inputSize; have z3 := F1.heapSize
      have far : oS a + 8 ≤ oS a' ∨ oS a' + 8 ≤ oS a ∨ a.toNat < 0x200000000 ∨ a'.toNat < 0x200000000 := by simp only [oS_eq]; omega
      have far' : oI a + 8 ≤ oI a' ∨ oI a' + 8 ≤ oI a ∨ a.toNat < 0x400000000 ∨ a'.toNat < 0x400000000 := by simp only [oI_eq]; omega
      have far'' : oH a + 8 ≤ oH a' ∨ oH a' + 8 ≤ oH a ∨ a.toNat < 0x300000000 ∨ a'.toNat < 0x300000000 := by simp only [oH_eq]; omega
      rcases c1 with ⟨c, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩ <;> rcases c2 with ⟨c', h2⟩ | ⟨c', h2⟩ | ⟨c', h2⟩
      · rw [store_S F1 v' c', store_S F2 v c, h1, h2, upSS, upSS, dSS, dSS]
        rw [t1] at c; rw [s1] at c'
        rw [wr_comm _ _ _ _ _ (by omega) (by omega) (by omega)]
      · rw [store_I F1 v' c', store_S F2 v c, h1, h2, dSI, dIS, swap_regions.1]
      · rw [store_H F1 v' c', store_S F2 v c, h1, h2, dSH, dHS, swap_regions.2.1]
      · rw [store_S F1 v' c', store_I F2 v c, h1, h2, dIS, dSI, swap_regions.1]
      · rw [store_I F1 v' c', store_I F2 v c, h1, h2, upII, upII, dII, dII]
        rw [t2] at c; rw [s2] at c'
        rw [wr_comm _ _ _ _ _ (by omega) (by omega) (by omega)]
      · rw [store_H F1 v' c', store_I F2 v c, h1, h2, dIH, dHI, swap_regions.2.2]
      · rw [store_S F1 v' c', store_H F2 v c, h1, h2, dHS, dSH, swap_regions.2.1]
      · rw [store_I F1 v' c', store_H F2 v c, h1, h2, dHI, dIH, swap_regions.2.2]
      · rw [store_H F1 v' c', store_H F2 v c, h1, h2, upHH, upHH, dHH, dHH]
        rw [t3] at c; rw [s3] at c'
        rw [wr_comm _ _ _ _ _ (by omega) (by omega) (by omega)]

theorem store_twice {m : GuestMem} (F : Flat m) {a v v' : UInt64} :
    ((m.store .b8 a v).bind fun m => m.store .b8 a v') = m.store .b8 a v' := by
  have l8 : len .b8 = 8 := rfl
  cases e : m.store .b8 a v with
  | none =>
    cases e' : m.store .b8 a v' with
    | none => rfl
    | some m2 =>
      rcases store_cases F e' with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩
      · rw [store_S F v c] at e; cases e
      · rw [store_I F v c] at e; cases e
      · rw [store_H F v c] at e; cases e
  | some m1 =>
    obtain ⟨F1, s1, s2, s3, _⟩ := store_shape F e
    rw [Option.bind_some]
    rcases store_cases F e with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [store_S F1 v' (by simpa only [inS, s1] using c), store_S F v' c]
      rw [upSS, dSS, wr_twice _ _ _ _ (by simp only [inS, oS_eq, oI_eq, oH_eq] at c ⊢; omega)]
    · rw [store_I F1 v' (by simpa only [inI, s2] using c), store_I F v' c]
      rw [upII, dII, wr_twice _ _ _ _ (by simp only [inI, oS_eq, oI_eq, oH_eq] at c ⊢; omega)]
    · rw [store_H F1 v' (by simpa only [inH, s3] using c), store_H F v' c]
      rw [upHH, dHH, wr_twice _ _ _ _ (by simp only [inH, oS_eq, oI_eq, oH_eq] at c ⊢; omega)]

/-- Two places at offsets from one address. -/
theorem apart_of {b : UInt64} {o o' : Nat} {w w' : MemWidth} (h : o + len w ≤ o' ∨ o' + len w' ≤ o) (ho : o < 32768) (ho' : o' < 32768)
    (l : (b + UInt64.ofNat o).toNat < 2 ^ 35) : Apart w w' (b + UInt64.ofNat o) (b + UInt64.ofNat o') := by
  have := b.toNat_lt; have := len_pos w; have := len_pos w'
  simp only [Apart, UInt64.toNat_add, UInt64.toNat_ofNat'] at *
  omega

end SolanaLift.Surface
