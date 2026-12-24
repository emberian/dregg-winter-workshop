-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeKeeps
import SolanaLift.Vault.System
import Svm.Proof.Memory

/-!
# Bytes that a function of the runtime reads and writes, by address

The specification's functions translate an address to a place in a buffer and read or write there. `Has m a b`: from the address `a` on a program finds the bytes `b`. `Put m m' a b`: `m'` is `m` with `b` written from `a` on.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm SolanaLift.Layout
open SolanaLift.Vault hiding bytesAt
open Svm (Bytes.le Bytes.zeros loadLE storeLE)
open Cpi (Shape)

set_option autoImplicit false

/-- What a program finds at an address. -/
abbrev byteOf (m : Svm.Memory) (x : UInt64) : UInt8 := (memOf (guest m)).byte x

/-- From `a` on a program finds the bytes `b`. -/
def Has (m : Svm.Memory) (a : Nat) (b : ByteArray) : Prop := ∀ i, i < b.size → (memOf (guest m)).rd (.ofNat (a + i)) ∧ byteOf m (.ofNat (a + i)) = b.get! i

/-- `m'` is `m` with the bytes `b` from `a` on. -/
structure Put (m m' : Svm.Memory) (a : Nat) (b : ByteArray) : Prop where
  shape : Shape m' m
  byte : ∀ x : UInt64, byteOf m' x = if a ≤ x.toNat ∧ x.toNat < a + b.size then b.get! (x.toNat - a) else byteOf m x

section
variable {m m' : Svm.Memory} {c : Svm.MemCfg} {a n : Nat} {w : Bool} {q : Svm.Loc}

theorem has_read (o : One m) (l : Lower c) (ha : a < 2 ^ 64) (h : m.translate c (.ofNat a) n w = some q) (pos : 0 < n) :
    Has m a ((m.bytes q.region).extract q.off (q.off + n)) ∧ ((m.bytes q.region).extract q.off (q.off + n)).size = n := by
  obtain ⟨r, e, f, -, z⟩ := translate_there o l h pos
  have sz : ((m.bytes q.region).extract q.off (q.off + n)).size = n := by rw [ByteArray.size_extract]; omega
  refine ⟨fun i hi => ?_, sz⟩
  rw [sz] at hi
  have ea : a + i = baseOf q.region + q.off + i := by rw [← e, UInt64.toNat_ofNat']; omega
  obtain ⟨b1, b2, -⟩ := byte_there o r z f hi
  rw [ea]
  exact ⟨b2, by rw [Cpi.get_extract _ _ _ _ (by omega)]; exact b1⟩

theorem Has.sub {b : ByteArray} (h : Has m a b) {o k : Nat} (fit : o + k ≤ b.size) : Has m (a + o) (b.extract o (o + k)) := fun i hi => by
  have : i < k := by rw [ByteArray.size_extract] at hi; omega
  obtain ⟨h1, h2⟩ := h (o + i) (by omega)
  rw [Nat.add_assoc]
  exact ⟨h1, by rw [Cpi.get_extract _ _ _ _ (by omega)]; exact h2⟩

theorem ofNat_plus (a i : Nat) : UInt64.ofNat a + UInt64.ofNat i = UInt64.ofNat (a + i) := by
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]

theorem Has.word {b : ByteArray} (o : One m) (h : Has m a b) {k : Nat} (fit : k + 8 ≤ b.size) : wd (guest m) (a + k) = some (.ofNat (loadLE b k 8)) := by
  have r : Readable (guest m) (.ofNat (a + k)) (size .b8) := fun i hi => by rw [ofNat_plus, Nat.add_assoc]; exact (h (k + i) (by simp only [size] at hi; omega)).1
  unfold wd
  rw [load_word (guest_flat o) r]
  have := region_word b k (memOf (guest m)).byte (.ofNat (a + k)) .b8 fun i hi => by rw [ofNat_plus, Nat.add_assoc]; exact (h (k + i) (by simp only [size] at hi; omega)).2
  dsimp only at this
  rw [← this, Refine.loadLE8, UInt64.ofNat_toNat]

theorem Has.half {b : ByteArray} (o : One m) (h : Has m a b) {k : Nat} (fit : k + 4 ≤ b.size) : (guest m).load .b4 (.ofNat (a + k)) = some (.ofNat (loadLE b k 4)) := by
  have r : Readable (guest m) (.ofNat (a + k)) (size .b4) := fun i hi => by rw [ofNat_plus, Nat.add_assoc]; exact (h (k + i) (by simp only [size] at hi; omega)).1
  rw [load_word (guest_flat o) r]
  have := region_word b k (memOf (guest m)).byte (.ofNat (a + k)) .b4 fun i hi => by rw [ofNat_plus, Nat.add_assoc]; exact (h (k + i) (by simp only [size] at hi; omega)).2
  dsimp only at this
  rw [← this]
  congr 1
  apply UInt64.toNat_inj.mp
  have lt := Svm.loadLE_lt b k 4
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (by decide)), UInt32.toNat_toUInt64, Refine.readU32LE_toNat]
  simp only [loadLE, Nat.add_assoc, Nat.reduceAdd]; omega

theorem Has.one {b : ByteArray} (o : One m) (h : Has m a b) {k : Nat} (fit : k < b.size) : (guest m).load .b1 (.ofNat (a + k)) = some (b.get! k).toUInt64 := by
  have r : Readable (guest m) (.ofNat (a + k)) (size .b1) := fun i hi => by rw [ofNat_plus, Nat.add_assoc]; exact (h (k + i) (by simp only [size] at hi; omega)).1
  rw [load_word (guest_flat o) r]
  exact (region_word b k (memOf (guest m)).byte (.ofNat (a + k)) .b1 fun i hi => by rw [ofNat_plus, Nat.add_assoc]; exact (h (k + i) (by simp only [size] at hi; omega)).2).symm

/-- A word that a load answers is there. -/
theorem word_le (o : One m) {v : Nat} (hv : v < 2 ^ 64) (h : Has m a (Bytes.le 8 v)) : wd (guest m) a = some (.ofNat v) := by
  have e : loadLE (Bytes.le 8 v) 0 8 = v := Svm.loadLE_storeLE_self _ _ _ _ (by rw [Path.zeros_size]; exact Nat.le_refl _) (by rw [show (256 : Nat) ^ 8 = 2 ^ 64 from rfl]; exact hv)
  have := h.word o (k := 0) (by rw [Alike.le_size]; exact Nat.le_refl _)
  rw [Nat.add_zero, e] at this
  exact this

theorem low_byte (v j : Nat) (h : j < 8) : v % 2 ^ 64 / 256 ^ j % 256 = v / 256 ^ j % 256 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Nat.reducePow]; omega)

/-! ## Writes -/

theorem Put.one {b : ByteArray} (p : Put m m' a b) (o : One m) : One m' := o.of_shape p.shape

theorem Put.none (m : Svm.Memory) (a : Nat) {b : ByteArray} (h : b.size = 0) : Put m m a b := ⟨.refl _, fun x => by rw [ite_eq_right (by omega)]⟩

theorem Put.rd {b : ByteArray} (p : Put m m' a b) (o : One m) : (memOf (guest m')).rd = (memOf (guest m)).rd := by
  have h1 := p.shape.rodata; have h2 := p.shape.stack; have h3 := p.shape.heap
  have h4 : (inputOf_ m').size = (inputOf_ m).size := p.shape.size (.input 0)
  funext x
  show ((_ ∧ _ < _ + m'.stack.size) ∨ (_ ∧ _ < _ + (inputOf_ m').size) ∨ (_ ∧ _ < _ + m'.heap.size) ∨ _ < m'.rodata.size) = _
  rw [h1, h2, h3, h4]; rfl

theorem Put.wr {b : ByteArray} (p : Put m m' a b) (o : One m) : (memOf (guest m')).wr = (memOf (guest m)).wr := by
  have h2 := p.shape.stack; have h3 := p.shape.heap
  have h4 : (inputOf_ m').size = (inputOf_ m).size := p.shape.size (.input 0)
  funext x
  show ((_ ∧ _ < _ + m'.stack.size) ∨ (_ ∧ _ < _ + (inputOf_ m').size) ∨ (_ ∧ _ < _ + m'.heap.size)) = _
  rw [h2, h3, h4]; rfl

theorem Put.keeps {b : ByteArray} (p : Put m m' a b) (o : One m) {W : List (Nat × Nat)} (hw : b.size = 0 ∨ ∃ w ∈ W, w.1 ≤ a ∧ a + b.size ≤ w.1 + w.2) : Keeps W (guest m) (guest m') :=
  ⟨guest_flat (p.one o), p.rd o, p.wr o, fun x no => by
    have := p.byte x
    unfold byteOf at this
    rw [this, ite_eq_right]
    rintro ⟨h1, h2⟩
    rcases hw with hw | ⟨w, m, w1, w2⟩
    · omega
    · exact no ⟨w, m, by omega, by omega⟩⟩

/-- What is elsewhere is still there. -/
theorem Put.far {b d : ByteArray} {x : Nat} (p : Put m m' a b) (o : One m) (h : Has m x d) (hx : x + d.size ≤ 2 ^ 64) (ap : x + d.size ≤ a ∨ a + b.size ≤ x) : Has m' x d := fun i hi => by
  obtain ⟨h1, h2⟩ := h i hi
  refine ⟨by rw [p.rd o]; exact h1, ?_⟩
  rw [p.byte, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]; exact h2

/-- **What was written is there.** -/
theorem Put.near {b : ByteArray} (p : Put m m' a b) (o : One m) (ha : a + b.size ≤ 2 ^ 64) (r : ∀ i, i < b.size → (memOf (guest m)).rd (.ofNat (a + i))) : Has m' a b := fun i hi => by
  refine ⟨by rw [p.rd o]; exact r i hi, ?_⟩
  rw [p.byte, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- What is at an address, by the lengths of the four buffers. -/
def pick (st ip hp ro : Nat) (S I H R : UInt8) (x : Nat) : UInt8 :=
  if 0x200000000 ≤ x ∧ x < 0x200000000 + st then S else if 0x400000000 ≤ x ∧ x < 0x400000000 + ip then I else if 0x300000000 ≤ x ∧ x < 0x300000000 + hp then H else if x < ro then R else 0

theorem pick_eq (m : Svm.Memory) (x : UInt64) : byteOf m x = pick m.stack.size (inputOf_ m).size m.heap.size m.rodata.size (m.stack.get! (x.toNat - 0x200000000)) ((inputOf_ m).get! (x.toNat - 0x400000000)) (m.heap.get! (x.toNat - 0x300000000)) (m.rodata.get! x.toNat) x.toNat := rfl

/-- Two changes of a region's bytes at a place that was found for writing. -/
theorem put_at (o : One m) (l : Lower c) (ha : a < 2 ^ 64) (h : m.translate c (.ofNat a) n true = some q) (pos : 0 < n) {D b : ByteArray} (hb : b.size ≤ n) (W : Wrote (m.bytes q.region) D q.off b.size fun k => b.get! k) (sh : Shape (m.setBytes q.region D) m) :
    Put m (m.setBytes q.region D) a b := by
  obtain ⟨r, e, f, k, z⟩ := translate_there o l h pos
  have k := k rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha] at e
  refine ⟨sh, fun x => ?_⟩
  have s1 : m.rodata.size + 8 ≤ 2 ^ 32 := o.roSize
  have s2 : m.stack.size = 262144 := o.stackSize
  have s3 : m.heap.size + 8 ≤ 2 ^ 32 := o.heapSize
  have s4 : (inputOf_ m).size + 8 ≤ 2 ^ 32 := o.inputSize
  obtain ⟨g, y⟩ := q
  obtain ⟨sz, get⟩ := W
  cases g with
  | unmapped => exact absurd rfl r
  | rodata => exact absurd rfl k
  | stack =>
    have sz : D.size = m.stack.size := sz
    have get : ∀ k, k < m.stack.size → D.get! k = if y ≤ k ∧ k < y + b.size then b.get! (k - y) else m.stack.get! k := get
    have f : y + n ≤ m.stack.size := f
    simp only [baseOf] at e
    rw [pick_eq, pick_eq]
    show pick D.size (inputOf_ m).size m.heap.size m.rodata.size (D.get! (x.toNat - 0x200000000)) _ _ _ _ = _
    rw [sz]
    by_cases i : a ≤ x.toNat ∧ x.toNat < a + b.size
    · rw [ite_eq_left i]; unfold pick; rw [ite_eq_left (by omega), get _ (by omega), ite_eq_left (by omega)]; exact congrArg _ (by omega)
    · rw [ite_eq_right i]; unfold pick
      by_cases hs : 0x200000000 ≤ x.toNat ∧ x.toNat < 0x200000000 + m.stack.size
      · rw [ite_eq_left hs, ite_eq_left hs, get _ (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hs, ite_eq_right hs]; rfl
  | heap =>
    have sz : D.size = m.heap.size := sz
    have get : ∀ k, k < m.heap.size → D.get! k = if y ≤ k ∧ k < y + b.size then b.get! (k - y) else m.heap.get! k := get
    have f : y + n ≤ m.heap.size := f
    simp only [baseOf] at e
    rw [pick_eq, pick_eq]
    show pick m.stack.size (inputOf_ m).size D.size m.rodata.size _ _ (D.get! (x.toNat - 0x300000000)) _ _ = _
    rw [sz]
    by_cases i : a ≤ x.toNat ∧ x.toNat < a + b.size
    · rw [ite_eq_left i]; unfold pick; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), get _ (by omega), ite_eq_left (by omega)]; exact congrArg _ (by omega)
    · rw [ite_eq_right i]; unfold pick
      by_cases hs : 0x300000000 ≤ x.toNat ∧ x.toNat < 0x300000000 + m.heap.size
      · have n1 : ¬ (0x200000000 ≤ x.toNat ∧ x.toNat < 0x200000000 + m.stack.size) := by omega
        have n2 : ¬ (0x400000000 ≤ x.toNat ∧ x.toNat < 0x400000000 + (inputOf_ m).size) := by omega
        rw [ite_eq_right n1, ite_eq_right n1, ite_eq_right n2, ite_eq_right n2, ite_eq_left hs, ite_eq_left hs, get _ (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hs, ite_eq_right hs]; rfl
  | input j =>
    obtain rfl := z j rfl
    have ei : inputOf_ (m.setBytes (.input 0) D) = D := by unfold inputOf_; simp only [Svm.Memory.setBytes, o.region]; simp
    have sz : D.size = (inputOf_ m).size := sz
    have get : ∀ k, k < (inputOf_ m).size → D.get! k = if y ≤ k ∧ k < y + b.size then b.get! (k - y) else (inputOf_ m).get! k := get
    have f : y + n ≤ (inputOf_ m).size := f
    simp only [baseOf] at e
    rw [pick_eq, pick_eq]
    show pick m.stack.size (inputOf_ (m.setBytes (.input 0) D)).size m.heap.size m.rodata.size _ ((inputOf_ (m.setBytes (.input 0) D)).get! (x.toNat - 0x400000000)) _ _ _ = _
    rw [ei, sz]
    by_cases i : a ≤ x.toNat ∧ x.toNat < a + b.size
    · rw [ite_eq_left i]; unfold pick; rw [ite_eq_right (by omega), ite_eq_left (by omega), get _ (by omega), ite_eq_left (by omega)]; exact congrArg _ (by omega)
    · rw [ite_eq_right i]; unfold pick
      by_cases hs : 0x400000000 ≤ x.toNat ∧ x.toNat < 0x400000000 + (inputOf_ m).size
      · have n1 : ¬ (0x200000000 ≤ x.toNat ∧ x.toNat < 0x200000000 + m.stack.size) := by omega
        rw [ite_eq_right n1, ite_eq_right n1, ite_eq_left hs, ite_eq_left hs, get _ (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hs, ite_eq_right hs]; rfl

/-- **Bytes written at an address.** -/
theorem put_bytes (o : One m) (l : Lower c) (ha : a < 2 ^ 64) (h : m.translate c (.ofNat a) n true = some q) (pos : 0 < n) {b : ByteArray} (hb : b.size ≤ n) : Put m (m.setBytes q.region (b.copySlice 0 (m.bytes q.region) q.off b.size)) a b := by
  have f := (translate_there o l h pos).2.2.1
  exact put_at o l ha h pos hb (wrote_copy _ _ _ (by omega)) (Shape.put (l := q) (b := b) (by omega))

/-- **A word written at an address.** -/
theorem put_word (o : One m) (l : Lower c) (ha : a < 2 ^ 64) (h : m.translate c (.ofNat a) 8 true = some q) (v : Nat) : Put m (m.store q 8 (.ofNat v)) a (Bytes.le 8 v) := by
  have f := (translate_there o l h (by decide)).2.2.1
  refine put_at o l ha h (by decide) (Nat.le_of_eq (Alike.le_size _ _)) ?_ (Cpi.shape_store _ _ _ _)
  have w := wrote_store (m.bytes q.region) q.off 8 (UInt64.ofNat v).toNat f
  have w' := wrote_store (Bytes.zeros 8) 0 8 v (by rw [Path.zeros_size]; exact Nat.le_refl _)
  rw [Alike.le_size]
  refine ⟨w.size, fun k hk => ?_⟩
  refine (w.get k hk).trans ?_
  by_cases i : q.off ≤ k ∧ k < q.off + 8
  · rw [ite_eq_left i, ite_eq_left i]
    have := w'.get (k - q.off) (by rw [Path.zeros_size]; omega)
    unfold Bytes.le
    rw [this, ite_eq_left (by omega), Nat.sub_zero, UInt64.toNat_ofNat', low_byte v _ (by omega)]
  · rw [ite_eq_right i, ite_eq_right i]

/-- An address that was found may be read. -/
theorem there_rd (o : One m) (l : Lower c) (ha : a < 2 ^ 64) (h : m.translate c (.ofNat a) n w = some q) (i : Nat) (hi : i < n) : (memOf (guest m)).rd (.ofNat (a + i)) := by
  obtain ⟨k, s⟩ := has_read o l ha h (by omega)
  exact (k i (by omega)).1
end

#assert_std_axioms has_read put_bytes put_word word_le
end SolanaLift.Ran
