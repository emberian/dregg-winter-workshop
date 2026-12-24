-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StmRun

/-!
# What a statement leaves alone

A handler reads its instruction and its accounts through many statements that write only their own words of the heap. `Stm.foot` is where such a statement writes, read off its text, and
`foot_keeps` that all else is as it was; `Keeps.load` that a load from elsewhere then answers as before. So a comparison made late in a handler is one of what the instruction began with.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## Loads and stores by bytes -/

def size : MemWidth → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

theorem size_bytes (w : MemWidth) : w.bytes.toNat = size w := by cases w <;> rfl
theorem size_pos (w : MemWidth) : 0 < size w ∧ size w ≤ 8 := by cases w <;> decide

/-- The `n` bytes from `a` on are where a program may read. -/
def Readable (g : GuestMem) (a : UInt64) (n : Nat) : Prop := ∀ k, k < n → (memOf g).rd (a + .ofNat k)
def Writable (g : GuestMem) (a : UInt64) (n : Nat) : Prop := ∀ k, k < n → (memOf g).wr (a + .ofNat k)

/-- A little-endian word of the bytes `b` from `a` on. -/
def wordOf (b : UInt64 → UInt8) (a : UInt64) : MemWidth → UInt64
  | .b1 => (b a).toUInt64
  | .b2 => ((b a).toUInt16 ||| (b (a + 1)).toUInt16 <<< 8).toUInt64
  | .b4 => ((b a).toUInt32 ||| (b (a + 1)).toUInt32 <<< 8 ||| (b (a + 2)).toUInt32 <<< 16 ||| (b (a + 3)).toUInt32 <<< 24).toUInt64
  | .b8 => ((b a).toUInt32 ||| (b (a + 1)).toUInt32 <<< 8 ||| (b (a + 2)).toUInt32 <<< 16 ||| (b (a + 3)).toUInt32 <<< 24).toUInt64 |||
      ((b (a + 4)).toUInt32 ||| (b (a + 5)).toUInt32 <<< 8 ||| (b (a + 6)).toUInt32 <<< 16 ||| (b (a + 7)).toUInt32 <<< 24).toUInt64 <<< 32

theorem wordOf_congr {b b' : UInt64 → UInt8} {a : UInt64} {w : MemWidth} (h : ∀ k, k < size w → b (a + .ofNat k) = b' (a + .ofNat k)) :
    wordOf b a w = wordOf b' a w := by
  have z : a + .ofNat 0 = a := by simp
  have h0 := h 0 (size_pos w).1
  rw [z] at h0
  cases w <;> simp only [wordOf, h0]
  · rw [show b (a + 1) = b' (a + 1) from h 1 (by decide)]
  · rw [show b (a + 1) = b' (a + 1) from h 1 (by decide), show b (a + 2) = b' (a + 2) from h 2 (by decide), show b (a + 3) = b' (a + 3) from h 3 (by decide)]
  · rw [show b (a + 1) = b' (a + 1) from h 1 (by decide), show b (a + 2) = b' (a + 2) from h 2 (by decide), show b (a + 3) = b' (a + 3) from h 3 (by decide),
      show b (a + 4) = b' (a + 4) from h 4 (by decide), show b (a + 5) = b' (a + 5) from h 5 (by decide), show b (a + 6) = b' (a + 6) from h 6 (by decide),
      show b (a + 7) = b' (a + 7) from h 7 (by decide)]

/-- What a region answers at offset `i` is the word of its bytes. -/
theorem region_word (d : ByteArray) (i : Nat) (b : UInt64 → UInt8) (a : UInt64) (w : MemWidth) : (∀ k, k < size w → b (a + .ofNat k) = d.get! (i + k)) →
    (match w with
      | .b1 => some (d.get! i).toUInt64 | .b2 => some (readU16LE d i).toUInt64 | .b4 => some (readU32LE d i).toUInt64 | .b8 => some (readU64LE d i)) = some (wordOf b a w) := by
  intro h
  have h0 := h 0 (size_pos w).1
  rw [show a + UInt64.ofNat 0 = a by simp, Nat.add_zero] at h0
  cases w <;> simp only [wordOf, readU16LE, readU32LE, readU64LE, h0]
  · rw [show b (a + 1) = _ from h 1 (by decide)]
  · rw [show b (a + 1) = _ from h 1 (by decide), show b (a + 2) = _ from h 2 (by decide), show b (a + 3) = _ from h 3 (by decide)]
  · rw [show b (a + 1) = _ from h 1 (by decide), show b (a + 2) = _ from h 2 (by decide), show b (a + 3) = _ from h 3 (by decide),
      show b (a + 4) = _ from h 4 (by decide), show b (a + 5) = _ from h 5 (by decide), show b (a + 6) = _ from h 6 (by decide),
      show b (a + 7) = _ from h 7 (by decide)]

theorem load_word {g : GuestMem} (F : Flat g) {a : UInt64} {w : MemWidth} (h : Readable g a (size w)) : g.load w a = some (wordOf (memOf g).byte a w) := by
  obtain ⟨wrap, reg⟩ := region_cases F (size_pos w).1 (size_pos w).2 h
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize; have := size_pos w
  unfold GuestMem.load
  simp only [offsetOf_eq, F.ro, F.stack, F.heap, F.input, UInt64.reduceToNat, size_bytes]
  have go : ∀ (d : ByteArray) (i : Nat), (∀ k, k < size w → (memOf g).byte (a + .ofNat k) = d.get! (i + k)) → (match (match w with
      | .b1 => some (d.get! i).toUInt64 | .b2 => some (readU16LE d i).toUInt64 | .b4 => some (readU32LE d i).toUInt64 | .b8 => some (readU64LE d i)) with
      | some v => v | none => 0) = wordOf (memOf g).byte a w := fun d i e => by rw [region_word d i _ a w e]
  rcases reg with r | r | r | r
  · have e := go g.stack.data (a.toNat - 0x200000000) fun k hk => by simp only [memOf, wrap k hk]; ifs; exact congrArg _ (by omega)
    ifs; cases w <;> exact congrArg some e
  · have e := go g.input.data (a.toNat - 0x400000000) fun k hk => by simp only [memOf, wrap k hk]; ifs; exact congrArg _ (by omega)
    ifs; cases w <;> exact congrArg some e
  · have e := go g.heap.data (a.toNat - 0x300000000) fun k hk => by simp only [memOf, wrap k hk]; ifs; exact congrArg _ (by omega)
    ifs; cases w <;> exact congrArg some e
  · have e := go g.rodata.data (a.toNat - 0) fun k hk => by simp only [memOf, wrap k hk]; ifs; exact congrArg _ (by omega)
    ifs; cases w <;> exact congrArg some e

theorem load_none {g : GuestMem} (F : Flat g) {a : UInt64} {w : MemWidth} (h : ¬ Readable g a (size w)) : g.load w a = none := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize; have := a.toNat_lt; have := size_pos w
  have no : ∀ lo hi : Nat, hi ≤ 2 ^ 40 → (∀ x : UInt64, lo ≤ x.toNat → x.toNat < hi → (memOf g).rd x) → ¬ (lo ≤ a.toNat ∧ a.toNat + size w ≤ hi) := fun lo hi hb k ⟨h1, h2⟩ =>
    h fun i hi' => k _ (by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega)
  have n1 := no 0x200000000 (0x200000000 + g.stack.data.size) (by omega) fun x a b => .inl ⟨a, b⟩
  have n2 := no 0x400000000 (0x400000000 + g.input.data.size) (by omega) fun x a b => .inr (.inl ⟨a, b⟩)
  have n3 := no 0x300000000 (0x300000000 + g.heap.data.size) (by omega) fun x a b => .inr (.inr (.inl ⟨a, b⟩))
  have n4 := no 0 g.rodata.data.size (by omega) fun x _ b => .inr (.inr (.inr b))
  unfold GuestMem.load
  simp only [offsetOf_eq, F.ro, F.stack, F.heap, F.input, F.ext, UInt64.reduceToNat, size_bytes]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem load_some {g : GuestMem} (F : Flat g) {a v : UInt64} {w : MemWidth} (h : g.load w a = some v) : Readable g a (size w) ∧ v = wordOf (memOf g).byte a w := by
  by_cases r : Readable g a (size w)
  · rw [load_word F r] at h; exact ⟨r, (Option.some.inj h).symm⟩
  · rw [load_none F r] at h; cases h

/-! ## Memories that differ in some places only -/

/-- `a` is in one of the ranges. -/
def In (W : List (Nat × Nat)) (a : Nat) : Prop := ∃ w ∈ W, w.1 ≤ a ∧ a < w.1 + w.2

/-- `g'` is laid out as `g` and has its bytes, but in the ranges `W`. -/
structure Keeps (W : List (Nat × Nat)) (g g' : GuestMem) : Prop where
  flat : Flat g'
  rd : (memOf g').rd = (memOf g).rd
  wr : (memOf g').wr = (memOf g).wr
  byte : ∀ a : UInt64, ¬ In W a.toNat → (memOf g').byte a = (memOf g).byte a

theorem Keeps.refl {W : List (Nat × Nat)} {g : GuestMem} (F : Flat g) : Keeps W g g := ⟨F, rfl, rfl, fun _ _ => rfl⟩

theorem Keeps.trans {W : List (Nat × Nat)} {a b c : GuestMem} (x : Keeps W a b) (y : Keeps W b c) : Keeps W a c :=
  ⟨y.flat, y.rd.trans x.rd, y.wr.trans x.wr, fun p h => (y.byte p h).trans (x.byte p h)⟩

theorem Keeps.mono {W W' : List (Nat × Nat)} {a b : GuestMem} (x : Keeps W a b) (s : ∀ w ∈ W, w ∈ W') : Keeps W' a b :=
  ⟨x.flat, x.rd, x.wr, fun p h => x.byte p fun ⟨w, m, q⟩ => h ⟨w, s w m, q⟩⟩

/-- The `n` bytes from `a` on are in none of the ranges. -/
def Off (W : List (Nat × Nat)) (a n : Nat) : Prop := ∀ w ∈ W, a + n ≤ w.1 ∨ w.1 + w.2 ≤ a

instance (W : List (Nat × Nat)) (a n : Nat) : Decidable (Off W a n) := inferInstanceAs (Decidable (∀ w ∈ W, _))

/-- **A load from elsewhere answers as before.** -/
theorem Keeps.load {W : List (Nat × Nat)} {g g' : GuestMem} (K : Keeps W g g') (F : Flat g) {a : UInt64} {w : MemWidth} (o : Off W a.toNat (size w)) :
    g'.load w a = g.load w a := by
  have same : Readable g' a (size w) ↔ Readable g a (size w) := by unfold Readable; rw [K.rd]
  by_cases r : Readable g a (size w)
  · rw [load_word F r, load_word K.flat (same.2 r)]
    refine congrArg _ (wordOf_congr fun k hk => K.byte _ fun ⟨x, m, h1, h2⟩ => ?_)
    have e := (region_cases F (size_pos w).1 (size_pos w).2 r).1 k hk
    rw [e] at h1 h2
    rcases o x m with q | q <;> omega
  · rw [load_none F r, load_none K.flat fun q => r (same.1 q)]

/-! ## A store -/

theorem get!_writes (b : ByteArray) (i j : Nat) (w : MemWidth) (v : UInt64) (o : j < i ∨ i + size w ≤ j) : (writeBytesLE b i w v).get! j = b.get! j := by
  cases w <;> simp only [writeBytesLE, get!_set!] <;> simp only [size] at o <;> repeat rw [ite_eq_right (by omega)]

/-- **A store changes its own bytes.** -/
theorem store_keeps {g g' : GuestMem} (F : Flat g) {a v : UInt64} {w : MemWidth} (h : g.store w a v = some g') : Keeps [(a.toNat, size w)] g g' := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize; have := size_pos w
  unfold GuestMem.store at h
  simp only [offsetOf_eq, F.stack, F.heap, F.input, F.ext, UInt64.reduceToNat, size_bytes, F.stackW, F.heapW, F.inputW, ite_true, storeExtRegions] at h
  have out : ∀ x : UInt64, ¬ In [(a.toNat, size w)] x.toNat → x.toNat < a.toNat ∨ a.toNat + size w ≤ x.toNat := fun x n => by
    by_cases c : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + size w
    · exact absurd ⟨_, List.mem_singleton_self _, c⟩ n
    · omega
  by_cases r1 : 0x200000000 ≤ a.toNat ∧ a.toNat - 0x200000000 + size w ≤ g.stack.data.size
  · rw [ite_eq_left (by omega)] at h
    cases h
    refine ⟨⟨rfl, F.ro, rfl, F.heap, F.input, F.roSize, by simpa only [writeBytesLE_size] using F.stackSize, F.heapSize, F.inputSize, rfl, F.heapW, F.inputW⟩, ?_, ?_, fun x n => ?_⟩
    · simp only [memOf, inStack, inInput, inHeap, inRo, writeBytesLE_size]
    · simp only [memOf, inStack, inInput, inHeap, writeBytesLE_size]
    · have := out x n
      simp only [memOf, inStack, inInput, inHeap, inRo, writeBytesLE_size]
      by_cases hs : 0x200000000 ≤ x.toNat ∧ x.toNat < 0x200000000 + g.stack.data.size
      · rw [ite_eq_left hs, ite_eq_left hs, get!_writes _ _ _ _ _ (by omega)]
      · rw [ite_eq_right hs, ite_eq_right hs]
  rw [ite_eq_right (by omega)] at h
  by_cases r2 : 0x400000000 ≤ a.toNat ∧ a.toNat - 0x400000000 + size w ≤ g.input.data.size
  · rw [ite_eq_left (by omega)] at h
    cases h
    refine ⟨⟨rfl, F.ro, F.stack, F.heap, rfl, F.roSize, F.stackSize, F.heapSize, by simpa only [writeBytesLE_size] using F.inputSize, F.stackW, F.heapW, rfl⟩, ?_, ?_, fun x n => ?_⟩
    · simp only [memOf, inStack, inInput, inHeap, inRo, writeBytesLE_size]
    · simp only [memOf, inStack, inInput, inHeap, writeBytesLE_size]
    · have := out x n
      simp only [memOf, inStack, inInput, inHeap, inRo, writeBytesLE_size]
      by_cases hs : 0x400000000 ≤ x.toNat ∧ x.toNat < 0x400000000 + g.input.data.size
      · ifs; rw [get!_writes _ _ _ _ _ (by omega)]
      · rw [ite_eq_right hs, ite_eq_right hs]
  rw [ite_eq_right (by omega)] at h
  by_cases r3 : 0x300000000 ≤ a.toNat ∧ a.toNat - 0x300000000 + size w ≤ g.heap.data.size
  · rw [ite_eq_left (by omega)] at h
    cases h
    refine ⟨⟨rfl, F.ro, F.stack, rfl, F.input, F.roSize, F.stackSize, by simpa only [writeBytesLE_size] using F.heapSize, F.inputSize, F.stackW, rfl, F.inputW⟩, ?_, ?_, fun x n => ?_⟩
    · simp only [memOf, inStack, inInput, inHeap, inRo, writeBytesLE_size]
    · simp only [memOf, inStack, inInput, inHeap, writeBytesLE_size]
    · have := out x n
      simp only [memOf, inStack, inInput, inHeap, inRo, writeBytesLE_size]
      by_cases hs : 0x300000000 ≤ x.toNat ∧ x.toNat < 0x300000000 + g.heap.data.size
      · ifs; rw [get!_writes _ _ _ _ _ (by omega)]
      · rw [ite_eq_right hs, ite_eq_right hs]
  rw [ite_eq_right (by omega)] at h
  simp at h

/-- What was written is read. -/
theorem store_load {g g' : GuestMem} (F : Flat g) {a v : UInt64} (h : g.store .b8 a v = some g') : g'.load .b8 a = some v := by
  have w : (memOf g).writes a 8 := by
    by_cases w : (memOf g).writes a 8
    · exact w
    · exfalso
      have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize; have := a.toNat_lt
      have no : ∀ lo hi : Nat, hi ≤ 2 ^ 40 → (∀ x : UInt64, lo ≤ x.toNat → x.toNat < hi → (memOf g).wr x) → ¬ (lo ≤ a.toNat ∧ a.toNat + 8 ≤ hi) := fun lo hi hb k ⟨h1, h2⟩ =>
        w fun i hi' => by
          have := UInt64.lt_iff_toNat_lt.mp hi'; simp only [UInt64.reduceToNat] at this
          exact k _ (by rw [UInt64.toNat_add]; omega) (by rw [UInt64.toNat_add]; omega)
      have n1 := no 0x200000000 (0x200000000 + g.stack.data.size) (by omega) fun x a b => .inl ⟨a, b⟩
      have n2 := no 0x400000000 (0x400000000 + g.input.data.size) (by omega) fun x a b => .inr (.inl ⟨a, b⟩)
      have n3 := no 0x300000000 (0x300000000 + g.heap.data.size) (by omega) fun x a b => .inr (.inr ⟨a, b⟩)
      unfold GuestMem.store at h
      simp only [offsetOf_eq, F.stack, F.heap, F.input, F.ext, UInt64.reduceToNat, show (MemWidth.b8.bytes).toNat = 8 from rfl, storeExtRegions] at h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
      simp at h
  obtain ⟨g2, e, F2, m⟩ := store_eq F (v := v) w
  rw [h] at e; cases e
  have r : (memOf g').reads a (MemWidth.b8).bytes := fun i hi => by
    rw [m]
    have := w i hi
    simp only [memOf] at this ⊢
    rcases this with x | x | x
    · exact .inl x
    · exact .inr (.inl x)
    · exact .inr (.inr (.inl x))
  rw [load_eq F2 .b8 (.inl rfl) r, m]
  simp [get64_put64]

/-! ## Footprints -/

/-- For a function of the runtime that only writes where its arguments say: which arguments, and how many bytes there. -/
def outArgs : UInt32 → Option (List (Nat × Nat))
  | 0xd7793abb => some [(2, 32)]
  | 0x48504a38 => some [(3, 32), (4, 1)]
  | 0x9377323c => some [(3, 32)]
  | 0xd56b5fe9 => some [(0, 40)]
  | 0xbf7188f6 => some [(0, 24)]
  | 0xa226d3eb => some []
  | 0x5fdcde31 => some [(3, 4)]
  | _ => none

/-- Those functions, the hash, the program addresses, the sysvars, the comparison of bytes and what a run says to who called it, write nowhere else. -/
def Tidy (S : Runtime) : Prop :=
  ∀ name vs l g r g', Flat g → outArgs name = some l → S name vs g = some (r, g') → Keeps (l.map fun (i, n) => ((vs.getD i 0).toNat, n)) g g'

/-- The value of an expression that reads no memory. -/
def E.const? : E → Option UInt64
  | .lit v => some v
  | .ld .. => none
  | .bin op a b => if op = .div ∨ op = .mod then none else a.const?.bind fun x => b.const?.map (op.val x)

theorem E.const_val {e : E} {v : UInt64} (h : e.const? = some v) (g : GuestMem) : e.val g = some v := by
  induction e generalizing v with
  | lit => exact h
  | ld => cases h
  | bin op a b iha ihb =>
    unfold E.const? at h
    split at h
    · cases h
    rename_i no
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [E.bin_val (not_or.1 no), iha hx, ihb hy]; rfl

/-- Where a statement writes, when that can be read off it: stores at constant addresses, functions of `outArgs` with constant addresses to write at, no calls. -/
def Stm.foot : Stm → Option (List (Nat × Nat))
  | .skip | .refuse _ => some []
  | .st w a o _ => a.const?.map fun a => [((a + off (.ofNat o)).toNat, size w)]
  | .sys name args => (outArgs name).bind fun l =>
    if l.all fun (i, _) => ((args[i]?).bind fun e => e.const?).isSome then some (l.map fun (i, n) => ((((args[i]?).bind fun e => e.const?).getD 0).toNat, n)) else none
  | .seq a b | .ite _ a b => a.foot.bind fun x => b.foot.map (x ++ ·)
  | .unless _ s | .loop s _ => s.foot
  | .call _ | .raw _ | .ask .. => none

theorem vals_const {g : GuestMem} : ∀ {es : List E} {vs : List UInt64}, vals g es = some vs → ∀ (i : Nat) (e : E) (v : UInt64), es[i]? = some e → E.const? e = some v → vs[i]? = some v
  | [], _, _, i, e, v, h, _ => by simp at h
  | e :: es, vs, h, i, e', v, hi, hc => by
    simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, ws, hw, rfl⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢; subst hi
      rw [E.const_val hc] at hx; exact (Option.some.inj hx).symm
    | succ i => simpa using vals_const hw i e' v (by simpa using hi) hc

theorem Res.of_ok {o : Option GuestMem} {g : GuestMem} (h : Res.of o = .ok g) : o = some g := by cases o <;> cases h; rfl

theorem Res.bind_ok {r : Res} {f : GuestMem → Res} {g : GuestMem} (h : r.bind f = .ok g) : ∃ m, r = .ok m ∧ f m = .ok g := by
  cases r with
  | ok m => exact ⟨m, rfl, h⟩
  | no => cases h
  | more => cases h

/-- **All but its footprint is as it was.** -/
theorem foot_keeps {S : Runtime} {fs : List Stm} (T : Tidy S) :
    ∀ (n d : Nat) (s : Stm) (W : List (Nat × Nat)), s.foot = some W → ∀ g g', Flat g → s.eval S fs n d g = .ok g' → Keeps W g g'
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, d, s, W, hW, g, g', F, h => by
    have again := foot_keeps (fs := fs) T n d
    change s.evalWith S fs (Stm.eval S fs n) d g = .ok g' at h
    induction s generalizing W g g' with
    | skip => cases h; exact .refl F
    | refuse => cases h
    | call | raw | ask => cases hW
    | st w a o v =>
      simp only [Stm.foot, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, rfl⟩ := hW
      have h := Res.of_ok h
      simp only [E.const_val hx, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨y, _, h⟩ := h
      exact store_keeps F h
    | sys name args =>
      have h := Res.of_ok h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨vs, hv, ⟨r, m⟩, hs, h⟩ := h
      dsimp only at h
      split at h
      · cases h
        simp only [Stm.foot, Option.bind_eq_some_iff] at hW
        obtain ⟨l, hl, hW⟩ := hW
        split at hW
        · rename_i all
          cases hW
          have k := T name vs l g r _ F hl hs
          have e : (l.map fun x : Nat × Nat => ((((args[x.1]?).bind fun e => e.const?).getD 0).toNat, x.2)) = l.map fun x => ((vs.getD x.1 0).toNat, x.2) := by
            refine List.map_congr_left fun x hx => ?_
            obtain ⟨i, n⟩ := x
            have := List.all_eq_true.mp all _ hx
            simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff] at this
            obtain ⟨v, e, he, hc⟩ := this
            simp only [he, Option.bind_some, hc, Option.getD_some, List.getD_eq_getElem?_getD, vals_const hv i e v he hc]
          exact e ▸ k
        · cases hW
      · cases h
    | seq a b iha ihb =>
      simp only [Stm.foot, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, y, hy, rfl⟩ := hW
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      have k := iha x hx g m F h1
      exact (k.mono fun w hw => List.mem_append_left _ hw).trans ((ihb y hy m g' k.flat h2).mono fun w hw => List.mem_append_right _ hw)
    | «unless» t s ih =>
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · cases h; exact .refl F
      · exact ih W hW g g' F h
    | ite t a b iha ihb =>
      simp only [Stm.foot, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, y, hy, rfl⟩ := hW
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · exact (iha x hx g g' F h).mono fun w hw => List.mem_append_left _ hw
      · exact (ihb y hy g g' F h).mono fun w hw => List.mem_append_right _ hw
    | ite t a b iha ihb =>
      simp only [Stm.foot, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, y, hy, rfl⟩ := hW
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · exact (iha x hx g g' F h).mono fun w hw => List.mem_append_left _ hw
      · exact (ihb y hy g g' F h).mono fun w hw => List.mem_append_right _ hw
    | loop s t ih =>
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      have k := ih W hW g m F h1
      split at h2
      · cases h2
      · exact k.trans (again (.loop s t) W hW m g' k.flat h2)
      · cases h2; exact k

#assert_std_axioms Keeps.load store_keeps store_load foot_keeps

end SolanaLift.Vault
