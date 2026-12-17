import RvLift.Run.Word
import Std.Data.HashMap

/-!
# Paged memory for the compiled runner

The specification's memory is a function `BitVec 64 → BitVec 8`. The runner keeps the
touched 4 KiB pages in a hash map from page number to a 4096-byte `ByteArray`; an
absent page reads as zeros. `PMem.abs` is the specification memory it represents, and
every operation here comes with the theorem that it acts on `abs` as the specification's
operation of the same name (`abs_set`, `abs_write16`, `read32_eq`, …).
-/

namespace RvLift.Run
open RvLift.Isa

def zeroPage : ByteArray := ⟨Array.replicate 4096 0⟩

theorem zeroPage_size : zeroPage.size = 4096 := by simp [zeroPage, ByteArray.size]

structure PMem where
  pages : Std.HashMap UInt64 ByteArray
  wf : ∀ (k : UInt64) (p : ByteArray), pages[k]? = some p → p.size = 4096

namespace PMem

def empty : PMem := ⟨∅, by simp⟩

@[inline] def pageOf (a : UInt64) : UInt64 := a >>> 12
@[inline] def offOf (a : UInt64) : Nat := (a &&& 4095).toNat

theorem offOf_lt (a : UInt64) : offOf a < 4096 := by
  simp only [offOf, UInt64.toNat_and]
  have := Nat.and_le_right (n := a.toNat) (m := 4095)
  simp at *; omega

/-- The page with number `k`, a zero page if none. -/
@[inline] def pageAt (m : PMem) (k : UInt64) : ByteArray := m.pages.getD k zeroPage

/-- The byte at `a`. -/
@[inline] def get (m : PMem) (a : UInt64) : UInt8 := (m.pageAt (pageOf a))[offOf a]!

theorem pageAt_size (m : PMem) (k : UInt64) : (m.pageAt k).size = 4096 := by
  simp only [pageAt, Std.HashMap.getD_eq_getD_getElem?]
  cases h : m.pages[k]? with
  | none => simp [zeroPage_size]
  | some p => simp [m.wf k p h]

/-- Write one byte. The page is taken out of the map before it is changed, so that it is
not shared and `set!` updates it in place. -/
@[inline] def set (m : PMem) (a : UInt64) (v : UInt8) : PMem :=
  let k := pageOf a
  let p := m.pageAt k
  ⟨(m.pages.erase k).insert k (p.set! (offOf a) v), by
    intro k' p' h
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · cases h; simpa using pageAt_size m (pageOf a)
    · rw [Std.HashMap.getElem?_erase] at h
      split at h
      · cases h
      · exact m.wf k' p' h⟩

/-- The specification memory this paged memory represents. -/
def abs (m : PMem) : Mem := fun a => (m.get (UInt64.ofBitVec a)).toBitVec

theorem abs_apply (m : PMem) (a : UInt64) : m.abs a.toBitVec = (m.get a).toBitVec := rfl

theorem eq_iff_page_off (a b : UInt64) : a = b ↔ pageOf a = pageOf b ∧ offOf a = offOf b := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    apply UInt64.toNat_inj.1
    have h1' := congrArg UInt64.toNat h1
    have e4095 : (4095 : UInt64).toNat = 2 ^ 12 - 1 := rfl
    have e12 : (12 : UInt64).toNat % 64 = 12 := rfl
    simp only [pageOf, UInt64.toNat_shiftRight, e12, Nat.shiftRight_eq_div_pow] at h1'
    simp only [offOf, UInt64.toNat_and, e4095, Nat.and_two_pow_sub_one_eq_mod] at h2
    omega

theorem get_eq_pageAt (m : PMem) (a : UInt64) : m.get a = (m.pageAt (pageOf a))[offOf a]! := rfl

/-- Within one page, `a + k` is on `a`'s page at offset `offOf a + k`. -/
theorem page_add (a k : UInt64) (h : offOf a + k.toNat < 4096) :
    pageOf (a + k) = pageOf a ∧ offOf (a + k) = offOf a + k.toNat := by
  have hA := a.toNat_lt
  have e4095 : (4095 : UInt64).toNat = 2 ^ 12 - 1 := rfl
  simp only [offOf, UInt64.toNat_and, e4095, Nat.and_two_pow_sub_one_eq_mod] at h ⊢
  constructor
  · apply UInt64.toNat_inj.1
    have e12 : (12 : UInt64).toNat % 64 = 12 := rfl
    simp only [pageOf, UInt64.toNat_shiftRight, UInt64.toNat_add, e12, Nat.shiftRight_eq_div_pow]
    omega
  · simp only [UInt64.toNat_add]; omega

theorem get_add (m : PMem) (a k : UInt64) (h : offOf a + k.toNat < 4096) :
    m.get (a + k) = (m.pageAt (pageOf a))[offOf a + k.toNat]! := by
  obtain ⟨h1, h2⟩ := page_add a k h
  rw [get_eq_pageAt, h1, h2]

theorem get_set (m : PMem) (a b : UInt64) (v : UInt8) :
    (m.set a v).get b = if b = a then v else m.get b := by
  rw [get_eq_pageAt, get_eq_pageAt m b]
  simp only [set, pageAt, Std.HashMap.getD_insert, Std.HashMap.getD_erase]
  by_cases hp : pageOf a = pageOf b
  · simp only [hp, beq_self_eq_true, ite_true]
    by_cases ho : offOf b = offOf a
    · have : b = a := (eq_iff_page_off b a).2 ⟨hp.symm, ho⟩
      subst this
      simp only [ite_true]
      exact ByteArray.getElem!_set!_self _ _ _ (by rw [← pageAt, pageAt_size]; exact offOf_lt b)
    · have hne : b ≠ a := fun e => ho (e ▸ rfl)
      simp only [hne, ite_false]
      exact ByteArray.getElem!_set!_ne _ _ _ _ (Ne.symm ho)
  · have hne : b ≠ a := fun e => hp (e ▸ rfl)
    have hk : (pageOf a == pageOf b) = false := by simpa using hp
    simp [hk, hne]

theorem abs_set (m : PMem) (a : UInt64) (v : UInt8) :
    (m.set a v).abs = m.abs.write8 a.toBitVec v.toBitVec := by
  funext b
  simp only [abs, Mem.write8, get_set]
  by_cases h : UInt64.ofBitVec b = a
  · subst h; simp
  · have : b ≠ a.toBitVec := fun e => h (by subst e; rfl)
    simp [h, this]

/-! ## Multi-byte access, little-endian -/

@[inline] def read8 (m : PMem) (a : UInt64) : UInt64 := (m.get a).toUInt64
@[inline] def read16 (m : PMem) (a : UInt64) : UInt64 := read8 m a + (read8 m (a + 1) <<< 8)
@[inline] def read32 (m : PMem) (a : UInt64) : UInt64 := read16 m a + (read16 m (a + 2) <<< 16)
@[inline] def read64 (m : PMem) (a : UInt64) : UInt64 := read32 m a + (read32 m (a + 4) <<< 32)

theorem ofBitVec_add (a : UInt64) (k : BitVec 64) :
    UInt64.ofBitVec (a.toBitVec + k) = a + UInt64.ofBitVec k := rfl

/-- `x + y * 2^k` as `UInt64` when `x < 2^k` and the sum fits. -/
theorem toNat_add_shl (x y k : UInt64) (K : Nat) (hk : k.toNat = K) (hK : K < 64)
    (hx : x.toNat < 2 ^ K) (hy : y.toNat * 2 ^ K < 2 ^ 64) :
    (x + (y <<< k)).toNat = x.toNat + y.toNat * 2 ^ K := by
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, hk, Nat.mod_eq_of_lt hK, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hy]
  apply Nat.mod_eq_of_lt
  have : 2 ^ K * (y.toNat + 1) ≤ 2 ^ 64 := by
    have h := Nat.pow_dvd_pow 2 (Nat.le_of_lt hK)
    obtain ⟨c, hc⟩ := h
    have : y.toNat * 2 ^ K < 2 ^ K * c := by rw [← hc]; exact hy
    rw [hc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_comm] at this; exact Nat.lt_of_mul_lt_mul_left this)
  rw [Nat.mul_add, Nat.mul_one] at this
  rw [Nat.mul_comm] at this
  omega

theorem read8_eq (m : PMem) (a : UInt64) :
    (m.read8 a).toBitVec = (m.abs.read8 a.toBitVec).setWidth 64 := by
  simp [read8, Mem.read8, abs]

theorem toNat_read16 (m : PMem) (a : UInt64) :
    (m.read16 a).toNat = (m.abs.read16 a.toBitVec).toNat := by
  have e : m.abs.read16 a.toBitVec = (m.get (a + 1)).toBitVec ++ (m.get a).toBitVec := rfl
  have h0 := (m.get a).toNat_lt
  have h1 := (m.get (a + 1)).toNat_lt
  rw [e, BitVec.toNat_append_eq_mul_add, read16, read8, read8,
    toNat_add_shl _ _ 8 8 rfl (by decide) (by simpa using h0) (by simp; omega)]
  simp only [UInt8.toNat_toUInt64, UInt8.toNat_toBitVec]
  omega

theorem toNat_read32 (m : PMem) (a : UInt64) :
    (m.read32 a).toNat = (m.abs.read32 a.toBitVec).toNat := by
  have e : m.abs.read32 a.toBitVec = m.abs.read16 (a + 2).toBitVec ++ m.abs.read16 a.toBitVec := rfl
  have h0 := (m.abs.read16 a.toBitVec).isLt
  have h1 := (m.abs.read16 (a + 2).toBitVec).isLt
  rw [e, BitVec.toNat_append_eq_mul_add, read32,
    toNat_add_shl _ _ 16 16 rfl (by decide) (by rw [toNat_read16]; exact h0)
      (by rw [toNat_read16]; omega), toNat_read16, toNat_read16]
  omega

theorem toNat_read64 (m : PMem) (a : UInt64) :
    (m.read64 a).toNat = (m.abs.read64 a.toBitVec).toNat := by
  have e : m.abs.read64 a.toBitVec = m.abs.read32 (a + 4).toBitVec ++ m.abs.read32 a.toBitVec := rfl
  have h0 := (m.abs.read32 a.toBitVec).isLt
  have h1 := (m.abs.read32 (a + 4).toBitVec).isLt
  rw [e, BitVec.toNat_append_eq_mul_add, read64,
    toNat_add_shl _ _ 32 32 rfl (by decide) (by rw [toNat_read32]; exact h0)
      (by rw [toNat_read32]; omega), toNat_read32, toNat_read32]
  omega

theorem read16_eq (m : PMem) (a : UInt64) :
    (m.read16 a).toBitVec = (m.abs.read16 a.toBitVec).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, toNat_read16, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

theorem read32_eq (m : PMem) (a : UInt64) :
    (m.read32 a).toBitVec = (m.abs.read32 a.toBitVec).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, toNat_read32, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

theorem read64_eq (m : PMem) (a : UInt64) :
    (m.read64 a).toBitVec = m.abs.read64 a.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, toNat_read64]

/-! ## Reads within one page: one page lookup -/

@[inline] def read16F (m : PMem) (a : UInt64) : UInt64 :=
  if offOf a + 1 < 4096 then
    let p := m.pageAt (pageOf a)
    let o := offOf a
    p[o]!.toUInt64 + (p[o + 1]!.toUInt64 <<< 8)
  else m.read16 a

/-- Bytes `o, o+1` of a page, little-endian (the shape of `read16`). -/
@[inline] def pg16 (p : ByteArray) (o : Nat) : UInt64 := p[o]!.toUInt64 + (p[o + 1]!.toUInt64 <<< 8)
@[inline] def pg32 (p : ByteArray) (o : Nat) : UInt64 := pg16 p o + (pg16 p (o + 2) <<< 16)

@[inline] def read32F (m : PMem) (a : UInt64) : UInt64 :=
  if offOf a + 3 < 4096 then pg32 (m.pageAt (pageOf a)) (offOf a) else m.read32 a

@[inline] def read64F (m : PMem) (a : UInt64) : UInt64 :=
  if offOf a + 7 < 4096 then
    let p := m.pageAt (pageOf a)
    pg32 p (offOf a) + (pg32 p (offOf a + 4) <<< 32)
  else m.read64 a

theorem read16F_eq (m : PMem) (a : UInt64) : m.read16F a = m.read16 a := by
  unfold read16F; split
  · rename_i h
    simp only [read16, read8, get_add m a 1 (by simpa using h)]
    rfl
  · rfl

theorem read32F_eq (m : PMem) (a : UInt64) : m.read32F a = m.read32 a := by
  unfold read32F; split
  · rename_i h
    simp only [read32, read16, read8, UInt64.add_assoc, UInt64.reduceAdd,
      get_add m a 1 (by simpa using (by omega : offOf a + 1 < 4096)),
      get_add m a 2 (by simpa using (by omega : offOf a + 2 < 4096)),
      get_add m a 3 (by simpa using h), UInt64.reduceToNat, pg32, pg16, Nat.add_assoc]
    rfl
  · rfl

theorem read64F_eq (m : PMem) (a : UInt64) : m.read64F a = m.read64 a := by
  unfold read64F; split
  · rename_i h
    simp only [read64, read32, read16, read8, UInt64.add_assoc, UInt64.reduceAdd,
      get_add m a 1 (by simpa using (by omega : offOf a + 1 < 4096)),
      get_add m a 2 (by simpa using (by omega : offOf a + 2 < 4096)),
      get_add m a 3 (by simpa using (by omega : offOf a + 3 < 4096)),
      get_add m a 4 (by simpa using (by omega : offOf a + 4 < 4096)),
      get_add m a 5 (by simpa using (by omega : offOf a + 5 < 4096)),
      get_add m a 6 (by simpa using (by omega : offOf a + 6 < 4096)),
      get_add m a 7 (by simpa using h), UInt64.reduceToNat, pg32, pg16, Nat.add_assoc]
    rfl
  · rfl

@[inline] def write8 (m : PMem) (a v : UInt64) : PMem := m.set a v.toUInt8
@[inline] def write16 (m : PMem) (a v : UInt64) : PMem := write8 (write8 m a v) (a + 1) (v >>> 8)
@[inline] def write32 (m : PMem) (a v : UInt64) : PMem := write16 (write16 m a v) (a + 2) (v >>> 16)
@[inline] def write64 (m : PMem) (a v : UInt64) : PMem := write32 (write32 m a v) (a + 4) (v >>> 32)

/-- Equations between pieces of a stored value, compared as numbers. -/
macro "byte_eq" : tactic => `(tactic| (
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight,
    BitVec.ushiftRight_eq', BitVec.toNat_umod, Nat.shiftRight_eq_div_pow, UInt64.toNat_toBitVec,
    Nat.reducePow, Nat.div_one, Nat.pow_zero, BitVec.toNat_ofNat, Nat.reduceMod,
    UInt64.reduceToNat, BitVec.ofNat_eq_ofNat]
  omega))

theorem abs_write8 (m : PMem) (a v : UInt64) :
    (m.write8 a v).abs = m.abs.write8 a.toBitVec (v.toBitVec.setWidth 8) := by
  simp [write8, abs_set]

theorem abs_write16 (m : PMem) (a v : UInt64) :
    (m.write16 a v).abs = m.abs.write16 a.toBitVec (v.toBitVec.setWidth 16) := by
  simp only [write16, abs_write8, Mem.write16, UInt64.toBitVec_add, UInt64.toBitVec_shiftRight]
  congr 1 <;> first | byte_eq | (congr 1 <;> byte_eq)

theorem abs_write32 (m : PMem) (a v : UInt64) :
    (m.write32 a v).abs = m.abs.write32 a.toBitVec (v.toBitVec.setWidth 32) := by
  simp only [write32, abs_write16, Mem.write32, UInt64.toBitVec_add, UInt64.toBitVec_shiftRight]
  congr 1 <;> first | byte_eq | (congr 1 <;> byte_eq)

theorem abs_write64 (m : PMem) (a v : UInt64) :
    (m.write64 a v).abs = m.abs.write64 a.toBitVec v.toBitVec := by
  simp only [write64, abs_write32, Mem.write64, UInt64.toBitVec_add, UInt64.toBitVec_shiftRight]
  congr 1 <;> first | byte_eq | (congr 1 <;> byte_eq)

/-- Write a list of bytes at consecutive addresses. -/
def writeList (m : PMem) (a : UInt64) : List UInt8 → PMem
  | [] => m
  | b :: bs => writeList (m.set a b) (a + 1) bs

theorem abs_writeList (m : PMem) (a : UInt64) (bs : List UInt8) :
    (m.writeList a bs).abs = m.abs.writeBytes a.toBitVec (bs.map UInt8.toBitVec) := by
  induction bs generalizing m a with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeList, ih, abs_set, List.map_cons, Mem.writeBytes, UInt64.toBitVec_add]
    rfl

/-- The `n` bytes at consecutive addresses, appended to `out`. -/
def readInto (m : PMem) (a : UInt64) : Nat → Array UInt8 → Array UInt8
  | 0, out => out
  | n + 1, out => readInto m (a + 1) n (out.push (m.get a))

theorem readInto_eq (m : PMem) (a : UInt64) (n : Nat) (out : Array UInt8) :
    (m.readInto a n out).toList.map UInt8.toBitVec =
      out.toList.map UInt8.toBitVec ++ m.abs.readBytes a.toBitVec n := by
  induction n generalizing a out with
  | zero => simp [readInto, Mem.readBytes]
  | succ n ih =>
    simp only [readInto, ih, Array.toList_push, List.map_append, List.map_cons, List.map_nil,
      Mem.readBytes, List.append_assoc, List.singleton_append, UInt64.toBitVec_add]
    rfl

end PMem

end RvLift.Run
