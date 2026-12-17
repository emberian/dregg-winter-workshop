import SolanaLift.Refine

/-!
# trjitt's guest memory refines `Svm`'s memory

Under `MemRel`, a load trjitt's `GuestMem.loadWithCfg` completes is a load
`Svm.Memory.translate` accepts at the same address, reading the same value,
and a store trjitt's `GuestMem.storeWithCfg` completes is an `Svm` store that
keeps the memories related. With `vasAdjust = false` (`ProgRel.vas`),
`Svm.Memory.growForWrite` changes nothing.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf

set_option autoImplicit false
set_option linter.deprecated false

/-! ## Little-endian bytes -/

theorem or_shl (a b i : Nat) (hb : b < 2^i) : b ||| a <<< i = b + a * 2^i := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]; omega

theorem readU16LE_toNat (b : ByteArray) (off : Nat) :
    (readU16LE b off).toNat = (b.get! off).toNat + 256 * (b.get! (off+1)).toNat := by
  unfold readU16LE
  have h0 := (b.get! off).toNat_lt
  have h1 := (b.get! (off+1)).toNat_lt
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16]
  rw [show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    or_shl _ _ _ (by omega)]
  omega

theorem readU32LE_toNat (b : ByteArray) (off : Nat) :
    (readU32LE b off).toNat = (b.get! off).toNat + 256 * ((b.get! (off+1)).toNat +
      256 * ((b.get! (off+2)).toNat + 256 * (b.get! (off+3)).toNat)) := by
  unfold readU32LE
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
    (readU64LE b off).toNat = (readU32LE b off).toNat + 2^32 * (readU32LE b (off + 4)).toNat := by
  unfold readU64LE
  have h0 := (readU32LE b off).toNat_lt
  have h1 := (readU32LE b (off+4)).toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
  rw [show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), or_shl _ _ 32 (by omega)]
  omega

/-- A read of a trjitt region whose bytes are those of an `Svm` buffer from `o` on is the
    `Svm` load there. -/
theorem read_window (r : MemRegion) (w : MemWidth) (off : Nat) (b : ByteArray) (o : Nat)
    (h : ∀ i, i < (memSz w).bytes → r.data.get! (off + i) = b.get! (o + i)) :
    readRegionBytes r w off = Svm.loadLE64 b o (memSz w).bytes := by
  apply UInt64.toNat_inj.mp
  rw [Svm.loadLE64_toNat _ _ _ (by cases w <;> decide)]
  cases w
  · have e0 := h 0 (by decide)
    simp only [Nat.add_zero] at e0
    simp [readRegionBytes, memSz, Svm.MemSz.bytes, Svm.loadLE, e0]
  · have e0 := h 0 (by decide); have e1 := h 1 (by decide)
    simp only [Nat.add_zero] at e0
    simp only [readRegionBytes, memSz, Svm.MemSz.bytes, Svm.loadLE, UInt16.toNat_toUInt64,
      readU16LE_toNat, e0, e1]
    omega
  · have e0 := h 0 (by decide); have e1 := h 1 (by decide)
    have e2 := h 2 (by decide); have e3 := h 3 (by decide)
    simp only [Nat.add_zero] at e0
    simp only [readRegionBytes, memSz, Svm.MemSz.bytes, Svm.loadLE, UInt32.toNat_toUInt64,
      readU32LE_toNat, Nat.add_assoc, Nat.reduceAdd, e0, e1, e2, e3]
    omega
  · have e0 := h 0 (by decide); have e1 := h 1 (by decide)
    have e2 := h 2 (by decide); have e3 := h 3 (by decide)
    have e4 := h 4 (by decide); have e5 := h 5 (by decide)
    have e6 := h 6 (by decide); have e7 := h 7 (by decide)
    simp only [Nat.add_zero] at e0
    simp only [readRegionBytes, memSz, Svm.MemSz.bytes, Svm.loadLE, readU64LE_toNat,
      readU32LE_toNat, Nat.add_assoc, Nat.reduceAdd] at *
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    omega

theorem ba_get!_set! (b : ByteArray) (i k : Nat) (v : UInt8) :
    (b.set! i v).get! k = if i = k ∧ i < b.size then v else b.get! k := by
  rcases b with ⟨a⟩
  simp only [ByteArray.set!, ByteArray.get!, ByteArray.size]
  simp [Array.set!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split <;> split <;> simp_all <;> omega

/-- Byte `i` after an `Svm` little-endian store. -/
theorem storeLE_get! (n : Nat) : ∀ (b : ByteArray) (off v i : Nat),
    (Svm.storeLE b off v n).get! i =
      if off ≤ i ∧ i < off + n ∧ i < b.size then UInt8.ofNat (v / 256 ^ (i - off) % 256)
      else b.get! i := by
  induction n with
  | zero => intro b off v i; simp [Svm.storeLE]; intro h1 h2; omega
  | succ n ih =>
    intro b off v i
    simp only [Svm.storeLE]
    rw [ih, ByteArray.size_set!, ba_get!_set!]
    by_cases h1 : off + 1 ≤ i ∧ i < off + 1 + n ∧ i < b.size
    · rw [if_pos h1, if_pos (by omega)]
      congr 2
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      congr 2
      omega
    · rw [if_neg h1]
      by_cases h2 : off = i ∧ off < b.size
      · rw [if_pos h2, if_pos (by omega)]
        obtain ⟨rfl, _⟩ := h2
        simp
      · rw [if_neg h2, if_neg (by omega)]

theorem byte_shift (val : UInt64) (s : Nat) (hs : s < 64) :
    ((val >>> UInt64.ofNat s) &&& 0xFF).toUInt8 = UInt8.ofNat (val.toNat / 2 ^ s % 256) := by
  apply UInt8.toNat_inj.mp
  have hs' : (UInt64.ofNat s).toNat = s := by simp; omega
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight]
  rw [show (0xFF : UInt64).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hs',
    Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
  simp

theorem byte0 (val : UInt64) : (val &&& 0xFF).toUInt8 = UInt8.ofNat (val.toNat % 256) := by
  have := byte_shift val 0 (by decide)
  simpa using this

/-- trjitt's little-endian store is `Svm`'s. -/
theorem writeBytesLE_eq (b : ByteArray) (off : Nat) (w : MemWidth) (val : UInt64) :
    writeBytesLE b off w val = Svm.storeLE64 b off val (memSz w).bytes := by
  cases w <;>
    simp only [writeBytesLE, Svm.storeLE64, memSz, Svm.MemSz.bytes, Svm.storeLE, byte0,
      UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.add_assoc,
      Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, UInt64.reduceToNat, Nat.reduceMod]

/-! ## Addresses -/

theorem offsetOf_some {r : MemRegion} {vaddr len : UInt64} {off : Nat}
    (h : r.offsetOf vaddr len = some off) :
    r.vaddr.toNat ≤ vaddr.toNat ∧ off = vaddr.toNat - r.vaddr.toNat ∧ off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  split at h
  · rename_i hge
    simp only at h
    split at h
    · cases h
      rename_i hfit
      have hge' : r.vaddr.toNat ≤ vaddr.toNat := UInt64.le_iff_toNat_le.mp hge
      rw [UInt64.toNat_sub_of_le _ _ hge] at hfit ⊢
      exact ⟨hge', rfl, hfit⟩
    · cases h
  · cases h

/-- An access trjitt places at offset `off` of a window at `R * 2^32 + k` is at offset
    `k + off` of `Svm` region `R`. -/
theorem split_addr {vaddr : UInt64} {R k off len size : Nat} (hR : R < 2^32)
    (hv : vaddr.toNat = R * 2^32 + k + off) (hlen : 0 < len) (hfit : k + off + len ≤ size)
    (hsmall : size ≤ 2^32) :
    (vaddr >>> 32).toNat = R ∧ (vaddr &&& 0xffffffff).toNat = k + off := by
  have hand : (vaddr &&& 0xffffffff).toNat = vaddr.toNat % 2^32 := by
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2^32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hshr : (vaddr >>> 32).toNat = vaddr.toNat / 2^32 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  rw [hand, hshr, hv]
  omega

/-- The address of a hit in a window. -/
theorem window_addr {r : MemRegion} {base : UInt64} {k : Nat} {b : ByteArray} (hw : Window r base k b)
    {R : Nat} (hbase : base.toNat = R * 2^32) (hR : R ≤ 4) {vaddr len : UInt64} {off : Nat}
    (h : r.offsetOf vaddr len = some off) (hlen : 0 < len.toNat) :
    (vaddr >>> 32).toNat = R ∧ (vaddr &&& 0xffffffff).toNat = k + off ∧
      k + off + len.toNat ≤ b.size := by
  obtain ⟨hge, hoff, hfit⟩ := offsetOf_some h
  have hfits := hw.fits
  have hsmall := hw.small
  have hrv : r.vaddr.toNat = R * 2^32 + k := by
    rw [hw.vaddr, UInt64.toNat_add, hbase]
    have : (UInt64.ofNat k).toNat = k := by simp; omega
    rw [this]
    omega
  have hv : vaddr.toNat = R * 2^32 + k + off := by omega
  obtain ⟨h1, h2⟩ := split_addr (len := len.toNat) (size := b.size) (by omega) hv hlen (by omega) hsmall
  exact ⟨h1, h2, by omega⟩

theorem memSz_bytes (w : MemWidth) : (memSz w).bytes = w.bytes.toNat := by cases w <;> rfl

theorem memSz_pos (w : MemWidth) : 0 < w.bytes.toNat := by cases w <;> decide

/-! ## `Svm.Memory.translate` on the regions trjitt models -/

section translate
variable (cfg : Svm.MemCfg) (s : Svm.Memory) {vaddr : UInt64} {n o : Nat} (wr : Bool)

theorem translate_stack (hg : cfg.stackGaps = false) (hreg : (vaddr >>> 32).toNat = 2)
    (hoff : (vaddr &&& 0xffffffff).toNat = o) (hfit : o + n ≤ s.stack.size) :
    s.translate cfg vaddr n wr = some ⟨.stack, o⟩ := by
  unfold Svm.Memory.translate
  simp only [hreg, hoff, hg, Bool.false_eq_true, if_false]
  rw [if_pos (by omega)]

theorem translate_heap (hreg : (vaddr >>> 32).toNat = 3)
    (hoff : (vaddr &&& 0xffffffff).toNat = o) (hfit : o + n ≤ s.heap.size) :
    s.translate cfg vaddr n wr = some ⟨.heap, o⟩ := by
  unfold Svm.Memory.translate
  simp only [hreg, hoff]
  rw [if_pos (by omega)]

theorem translate_rodata (hreg : (vaddr >>> 32).toNat = if cfg.lowerRodata then 0 else 1)
    (hoff : (vaddr &&& 0xffffffff).toNat = o) (hfit : o + n ≤ s.rodata.size) :
    s.translate cfg vaddr n false = some ⟨.rodata, o⟩ := by
  unfold Svm.Memory.translate
  cases hl : cfg.lowerRodata
  · simp only [hl, Bool.false_eq_true, if_false] at hreg
    simp only [hreg, hoff, hl, Bool.false_eq_true, if_false]
    rw [if_pos (by omega)]
  · simp only [hl, if_true] at hreg
    simp only [hreg, hoff, hl, if_true, Bool.false_eq_true, if_false]
    rw [if_pos (by omega)]

theorem translate_stack_gapped (hg : cfg.stackGaps = true) (hreg : (vaddr >>> 32).toNat = 2)
    (hoff : (vaddr &&& 0xffffffff).toNat = o) (hev : o / 4096 % 2 = 0)
    (hfit : o / 4096 / 2 * 4096 + o % 4096 + n ≤ s.stack.size) :
    s.translate cfg vaddr n wr = some ⟨.stack, o / 4096 / 2 * 4096 + o % 4096⟩ := by
  unfold Svm.Memory.translate
  simp only [hreg, hoff, hg, if_true]
  rw [if_neg (by omega)]
  have e : o / 4096 * 2048 + o % 4096 = o / 4096 / 2 * 4096 + o % 4096 := by omega
  simp only [show (0x1000 : Nat) = 4096 from rfl, show (0x800 : Nat) = 2048 from rfl, e]
  rw [if_pos (by omega)]

end translate

/-! ## Loads, region by region -/

theorem window_read {r : MemRegion} {base : UInt64} {k : Nat} {b : ByteArray}
    (hw : Window r base k b) (w : MemWidth) {off : Nat} (hfit : off + w.bytes.toNat ≤ r.data.size) :
    readRegionBytes r w off = Svm.loadLE64 b (k + off) (memSz w).bytes := by
  apply read_window
  intro i hi
  rw [memSz_bytes] at hi
  rw [hw.bytes (off + i) (by omega), Nat.add_assoc]

theorem offsetOfGapped_some {r : MemRegion} {vaddr len : UInt64} {phys : Nat}
    (h : r.offsetOfGapped 4096 vaddr len = some phys) :
    r.vaddr.toNat ≤ vaddr.toNat ∧
      (vaddr.toNat - r.vaddr.toNat) / 4096 % 2 = 0 ∧
      phys = (vaddr.toNat - r.vaddr.toNat) / 4096 / 2 * 4096 + (vaddr.toNat - r.vaddr.toNat) % 4096 ∧
      phys + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOfGapped at h
  simp only [show ((4096 : Nat) == 0) = false from rfl, Bool.false_eq_true, if_false] at h
  split at h
  · rename_i hge
    have hge' : r.vaddr.toNat ≤ vaddr.toNat := UInt64.le_iff_toNat_le.mp hge
    simp only [UInt64.toNat_sub_of_le _ _ hge] at h
    split at h
    · cases h
    · rename_i hc
      split at h
      · cases h
        rename_i hfit
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
        exact ⟨hge', by omega, rfl, hfit⟩
      · cases h
  · cases h

/-! ## Input regions -/

@[simp] theorem inputAt_zero (j : GuestMem) : inputAt j 0 = j.input := rfl

@[simp] theorem inputAt_succ (j : GuestMem) (i : Nat) : inputAt j (i + 1) = j.extRegions[i]! := rfl

section inputs
variable {cfg : Svm.MemCfg} {j : GuestMem} {s : Svm.Memory} (hm : MemRel cfg j s)
include hm

/-- The runtime selects input region `i` for an offset inside region `i`'s bytes: no earlier
    region's reserved range reaches it, and region `i`'s does. -/
theorem inputIdx_of {i o : Nat} (hi : i < s.input.size) (hlo : s.input[i].vaddrOffset ≤ o)
    (hhi : o < s.input[i].vaddrOffset + s.input[i].data.size) : s.inputIdx o = i := by
  have hres := (hm.input i hi).reserved
  have hf : s.input.findIdx? (fun r => decide (o < r.vaddrOffset + r.addressSpaceReserved)) =
      some i := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hi, by simp; omega, fun k hk => ?_⟩
    have := hm.ordered k i hk hi
    simp; omega
  unfold Svm.Memory.inputIdx
  rw [hf]
  rfl

/-- The runtime's input region `i` is trjitt's input region `i` at the start of the input
    region plus its offset. -/
theorem inputAt_vaddr {i : Nat} (hi : i < s.input.size) :
    (inputAt j i).vaddr.toNat = 4 * 2 ^ 32 + s.input[i].vaddrOffset := by
  have hr := hm.input i hi
  have := hr.small
  rw [hr.vaddr, UInt64.toNat_add]
  simp [Svm.inputRegionStart]
  omega

/-- **An access trjitt places in its input region `i`** at offset `off` is the access the
    runtime translates to offset `off` of its input region `i`. -/
theorem translate_inputAt {i : Nat} (hi : i < s.input.size) {vaddr len : UInt64} {off : Nat}
    (h : (inputAt j i).offsetOf vaddr len = some off) (hlen : 0 < len.toNat) (wr : Bool)
    (hw : wr = true → (inputAt j i).writable = true) :
    s.translate cfg vaddr len.toNat wr = some ⟨.input i, off⟩ ∧
      off + len.toNat ≤ s.input[i].data.size := by
  have hr := hm.input i hi
  obtain ⟨hge, hoff, hfit⟩ := offsetOf_some h
  rw [hr.data] at hfit
  have hsm := hr.small
  have hrv := inputAt_vaddr hm hi
  obtain ⟨hreg, hoffs⟩ := split_addr (vaddr := vaddr) (R := 4) (k := s.input[i].vaddrOffset)
    (off := off) (len := len.toNat) (size := 2 ^ 32) (by decide) (by omega) hlen (by omega)
    (Nat.le_refl _)
  have hidx := inputIdx_of hm hi (o := s.input[i].vaddrOffset + off) (by omega) (by omega)
  refine ⟨?_, hfit⟩
  have hwr : wr = true → s.input[i].writable = true := fun h => hr.writable ▸ hw h
  unfold Svm.Memory.translate
  simp only [hreg, hoffs, hidx, Array.getElem?_eq_getElem hi, Nat.add_sub_cancel_left]
  rw [if_neg (by omega)]
  cases wr
  · rfl
  · rw [hwr rfl]; rfl

/-- Input region 0 is the first runtime input region, at offset 0. -/
theorem input_first : ∃ h : 0 < s.input.size, s.input[0].vaddrOffset = 0 := by
  have h0 : 0 < s.input.size := by rw [hm.count]; omega
  refine ⟨h0, ?_⟩
  have hv := inputAt_vaddr hm h0
  rw [inputAt_zero, hm.inputVaddr] at hv
  simp [Svm.inputRegionStart] at hv
  omega

end inputs

section loads
variable {cfg : Svm.MemCfg} {j : GuestMem} {s : Svm.Memory} (hm : MemRel cfg j s)
  (w : MemWidth) {vaddr : UInt64} {off : Nat}
include hm

theorem bytes_inputAt {i : Nat} (hi : i < s.input.size) :
    s.bytes (.input i) = (inputAt j i).data := by
  simp [Svm.Memory.bytes, Array.getElem?_eq_getElem hi, (hm.input i hi).data]

theorem inputAt_load {i : Nat} (hi : i < s.input.size)
    (h : (inputAt j i).offsetOf vaddr w.bytes = some off) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes false = some l ∧
      s.load l (memSz w).bytes = readRegionBytes (inputAt j i) w off := by
  obtain ⟨ht, -⟩ := translate_inputAt hm hi h (memSz_pos w) false nofun
  obtain ⟨-, -, hfit⟩ := offsetOf_some h
  rw [memSz_bytes]
  refine ⟨_, ht, ?_⟩
  rw [← memSz_bytes, window_read (base := (inputAt j i).vaddr) (b := (inputAt j i).data) (k := 0)
    ⟨by simp, by omega, by rw [(hm.input i hi).data]; have := (hm.input i hi).small; omega,
      fun _ _ => by simp⟩ w hfit]
  simp [Svm.Memory.load, bytes_inputAt hm hi]

theorem stack_load (hng : cfg.stackGaps = false) (h : j.stack.offsetOf vaddr w.bytes = some off) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes false = some l ∧
      s.load l (memSz w).bytes = readRegionBytes j.stack w off := by
  obtain ⟨hreg, hoff, hfit⟩ := window_addr hm.stack (R := 2) rfl (by decide) h (memSz_pos w)
  obtain ⟨-, -, hfit'⟩ := offsetOf_some h
  refine ⟨_, translate_stack cfg s false hng hreg hoff (by rw [memSz_bytes]; omega), ?_⟩
  rw [window_read hm.stack w hfit']
  rfl

theorem heap_load (h : j.heap.offsetOf vaddr w.bytes = some off) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes false = some l ∧
      s.load l (memSz w).bytes = readRegionBytes j.heap w off := by
  obtain ⟨hreg, hoff, hfit⟩ := window_addr hm.heap (R := 3) rfl (by decide) h (memSz_pos w)
  obtain ⟨-, -, hfit'⟩ := offsetOf_some h
  refine ⟨_, translate_heap cfg s false hreg hoff (by rw [memSz_bytes]; omega), ?_⟩
  rw [window_read hm.heap w hfit']
  rfl

theorem rodata_load (h : j.rodata.offsetOf vaddr w.bytes = some off) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes false = some l ∧
      s.load l (memSz w).bytes = readRegionBytes j.rodata w off := by
  obtain ⟨k, hw⟩ := hm.rodata
  obtain ⟨hreg, hoff, hfit⟩ := window_addr hw (R := if cfg.lowerRodata then 0 else 1)
    (by cases cfg.lowerRodata <;> rfl) (by split <;> decide) h (memSz_pos w)
  obtain ⟨-, -, hfit'⟩ := offsetOf_some h
  refine ⟨_, translate_rodata cfg s hreg hoff (by rw [memSz_bytes]; omega), ?_⟩
  rw [window_read hw w hfit']
  rfl

theorem input_load (h : j.input.offsetOf vaddr w.bytes = some off) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes false = some l ∧
      s.load l (memSz w).bytes = readRegionBytes j.input w off :=
  inputAt_load hm w (i := 0) (by rw [hm.count]; omega) h

theorem ext_load {v : UInt64} (h : loadExtRegions j.extRegions w vaddr = some v) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes false = some l ∧ s.load l (memSz w).bytes = v := by
  unfold loadExtRegions at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i idx off hf
  obtain ⟨hlt, hoff, -⟩ := findExtRegionIdx_bounds hf
  rw [← inputAt_succ] at hoff
  obtain ⟨l, ht, hv⟩ := inputAt_load hm w (i := idx + 1) (by rw [hm.count]; omega) hoff
  refine ⟨l, ht, ?_⟩
  rw [hv, inputAt_succ]
  cases w <;> (simp only [Option.some.injEq] at h; exact h)

theorem stack_load_gapped (hg : cfg.stackGaps = true)
    (h : j.stack.offsetOfGapped 4096 vaddr w.bytes = some off) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes false = some l ∧
      s.load l (memSz w).bytes = readRegionBytes j.stack w off := by
  obtain ⟨hge, hev, hphys, hfit⟩ := offsetOfGapped_some h
  have hw := hm.stack
  have hsm := hm.stackSmall
  have hfits := hw.fits
  have hrv : j.stack.vaddr.toNat = 2 * 2^32 := by rw [hw.vaddr]; rfl
  have hpos := memSz_pos w
  obtain ⟨hreg, hoff⟩ := split_addr (vaddr := vaddr) (R := 2) (k := 0) (off := vaddr.toNat - j.stack.vaddr.toNat)
    (len := w.bytes.toNat) (size := 2^32) (by decide) (by omega) hpos (by omega) (Nat.le_refl _)
  have := translate_stack_gapped cfg s false (n := (memSz w).bytes) hg hreg (by rw [hoff]; simp)
    hev (by rw [memSz_bytes]; omega)
  refine ⟨_, this, ?_⟩
  rw [← hphys, window_read hw w hfit]
  simp [Svm.Memory.load, Svm.Memory.bytes]

end loads

/-- **Loads.** A load trjitt completes is a load `Svm` translates at the same address,
    reading the same value. -/
theorem load_refines {prog : Sbpf.VerifiedProgram} {p : Svm.Program} {j : Sbpf.GuestMem}
    {s : Svm.Memory} {w : Sbpf.MemWidth} {vaddr v : UInt64} (hp : ProgRel prog p)
    (hm : MemRel p.memCfg j s) (h : j.loadWithCfg prog.cfg w vaddr = some v) :
    ∃ l, s.translate p.memCfg vaddr (memSz w).bytes false = some l ∧
      s.load l (memSz w).bytes = v := by
  have hgaps : p.memCfg.stackGaps = prog.cfg.enableStackFrameGaps := by
    rw [hp.gaps]; rfl
  unfold GuestMem.loadWithCfg at h
  by_cases hg : prog.cfg.enableStackFrameGaps = true
  · rw [if_neg (by simp [hg])] at h
    rw [hp.frame] at h
    simp only at h
    cases hs : j.stack.offsetOfGapped Svm.stackFrameSize vaddr w.bytes with
    | some off =>
      rw [hs] at h
      obtain ⟨l, h1, h2⟩ := stack_load_gapped hm w (hgaps.trans hg) hs
      exact ⟨l, h1, by rw [h2]; cases w <;> (simp only [Option.some.injEq] at h; exact h)⟩
    | none =>
      rw [hs] at h
      simp only at h
      split at h
      · cases h
      cases hi : j.input.offsetOf vaddr w.bytes with
      | some off =>
        rw [hi] at h
        obtain ⟨l, h1, h2⟩ := input_load hm w hi
        exact ⟨l, h1, by rw [h2]; cases w <;> (simp only [Option.some.injEq] at h; exact h)⟩
      | none =>
        rw [hi] at h
        cases hh : j.heap.offsetOf vaddr w.bytes with
        | some off =>
          rw [hh] at h
          obtain ⟨l, h1, h2⟩ := heap_load hm w hh
          exact ⟨l, h1, by rw [h2]; cases w <;> (simp only [Option.some.injEq] at h; exact h)⟩
        | none =>
          rw [hh] at h
          cases hr : j.rodata.offsetOf vaddr w.bytes with
          | some off =>
            rw [hr] at h
            obtain ⟨l, h1, h2⟩ := rodata_load hm w hr
            exact ⟨l, h1, by rw [h2]; cases w <;> (simp only [Option.some.injEq] at h; exact h)⟩
          | none =>
            rw [hr] at h
            simp only at h
            split at h
            · cases h
            exact ext_load hm w h
  · rw [if_pos (by simp [hg])] at h
    have hng : p.memCfg.stackGaps = false := by rw [hgaps]; simpa using hg
    unfold GuestMem.load at h
    simp only at h
    cases hs : j.stack.offsetOf vaddr w.bytes with
    | some off =>
      obtain ⟨l, h1, h2⟩ := stack_load hm w hng hs
      refine ⟨l, h1, ?_⟩
      rw [h2]; rw [hs] at h
      cases w <;> (simp only [Option.some.injEq] at h; exact h)
    | none =>
      rw [hs] at h
      cases hi : j.input.offsetOf vaddr w.bytes with
      | some off =>
        obtain ⟨l, h1, h2⟩ := input_load hm w hi
        refine ⟨l, h1, ?_⟩
        rw [h2]; rw [hi] at h
        cases w <;> (simp only [Option.some.injEq] at h; exact h)
      | none =>
        rw [hi] at h
        cases hh : j.heap.offsetOf vaddr w.bytes with
        | some off =>
          obtain ⟨l, h1, h2⟩ := heap_load hm w hh
          refine ⟨l, h1, ?_⟩
          rw [h2]; rw [hh] at h
          cases w <;> (simp only [Option.some.injEq] at h; exact h)
        | none =>
          rw [hh] at h
          cases hr : j.rodata.offsetOf vaddr w.bytes with
          | some off =>
            obtain ⟨l, h1, h2⟩ := rodata_load hm w hr
            refine ⟨l, h1, ?_⟩
            rw [h2]; rw [hr] at h
            cases w <;> (simp only [Option.some.injEq] at h; exact h)
          | none =>
            rw [hr] at h
            simp only at h
            split at h
            · cases h
            exact ext_load hm w h

/-! ## Stores -/

/-- A store the runtime translates grows no region: `Svm.Memory.growForWrite` changes the memory
    only for a store reaching past its region's end, which does not translate. -/
theorem growForWrite_of_translate {cfg : Svm.MemCfg} {m : Svm.Memory} {vaddr : UInt64} {n : Nat}
    {l : Svm.Loc} (h : m.translate cfg vaddr n true = some l) : m.growForWrite cfg vaddr n = m := by
  by_cases region : vaddr >>> 32 = 4
  · cases slot : m.input[m.inputIdx ((vaddr &&& 0xffffffff).toNat)]? with
    | none => simp [Svm.Memory.growForWrite, region, slot, -UInt64.toNat_and]
    | some r =>
      have fits : n ≤ r.data.size - ((vaddr &&& 0xffffffff).toNat - r.vaddrOffset) := by
        apply Nat.le_of_not_gt
        intro big
        simp [Svm.Memory.translate, region, slot, big, -UInt64.toNat_and] at h
      simp [Svm.Memory.growForWrite, region, slot, fits, -UInt64.toNat_and]
  · simp [Svm.Memory.growForWrite, region]

/-- A store keeps the account-growth total. -/
theorem store_resize (m : Svm.Memory) (l : Svm.Loc) (n : Nat) (v : UInt64) :
    (m.store l n v).resizeDelta = m.resizeDelta := by
  unfold Svm.Memory.store Svm.Memory.setBytes; split <;> rfl

/-- trjitt's memory with the bytes of its input region `i` (`inputAt`) replaced by `d`. -/
def setInputAt (j : GuestMem) (i : Nat) (d : ByteArray) : GuestMem :=
  if i = 0 then { j with input := { j.input with data := d } }
  else { j with extRegions := j.extRegions.set! (i - 1) { j.extRegions[i - 1]! with data := d } }

theorem set!_get! (a : Array MemRegion) (i k : Nat) (v : MemRegion) :
    (a.set! i v)[k]! = if i = k ∧ i < a.size then v else a[k]! := by
  simp only [Array.set!, getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h1 : i = k
  · subst h1
    by_cases h2 : i < a.size <;> simp [h2]
  · simp [h1]

theorem inputAt_setInputAt (j : GuestMem) {i : Nat} (hi : i < j.extRegions.size + 1)
    (d : ByteArray) (k : Nat) :
    inputAt (setInputAt j i d) k = if i = k then { inputAt j k with data := d } else inputAt j k := by
  unfold setInputAt inputAt
  by_cases h0 : i = 0
  · subst h0
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  · simp only [h0, if_false]
    by_cases hk : k = 0
    · subst hk; simp [h0]
    · simp only [hk, if_false, set!_get!]
      by_cases hki : i = k
      · subst hki; simp; omega
      · simp only [hki, if_false]
        rw [if_neg (by omega)]

section setInput
variable (j : GuestMem) (i : Nat) (d : ByteArray)
@[simp] theorem setInputAt_rodata : (setInputAt j i d).rodata = j.rodata := by
  unfold setInputAt; split <;> rfl
@[simp] theorem setInputAt_stack : (setInputAt j i d).stack = j.stack := by
  unfold setInputAt; split <;> rfl
@[simp] theorem setInputAt_heap : (setInputAt j i d).heap = j.heap := by
  unfold setInputAt; split <;> rfl
@[simp] theorem setInputAt_vaddr : (setInputAt j i d).input.vaddr = j.input.vaddr := by
  unfold setInputAt; split <;> rfl
@[simp] theorem setInputAt_extRegions_size :
    (setInputAt j i d).extRegions.size = j.extRegions.size := by
  unfold setInputAt; split <;> simp
end setInput

/-- **Replacing one input region's bytes** in both memories by bytes of the same length keeps
    them related. -/
theorem MemRel.setInput {cfg : Svm.MemCfg} {j : GuestMem} {s : Svm.Memory} (hm : MemRel cfg j s)
    {i : Nat} (hi : i < s.input.size) (d : ByteArray) (hd : d.size = s.input[i].data.size) :
    MemRel cfg (setInputAt j i d) (s.setBytes (.input i) d) := by
  have hi' : i < j.extRegions.size + 1 := by rw [← hm.count]; exact hi
  have hsz : (s.setBytes (.input i) d).input.size = s.input.size := by
    simp [Svm.Memory.setBytes]
  have hget : ∀ k (hk : k < (s.setBytes (.input i) d).input.size),
      (s.setBytes (.input i) d).input[k] =
        if i = k then { s.input[k]'(hsz ▸ hk) with data := d } else s.input[k]'(hsz ▸ hk) := by
    intro k hk
    simp only [Svm.Memory.setBytes, Array.getElem_modify]
  have same : ∀ k (hk : k < (s.setBytes (.input i) d).input.size),
      (s.setBytes (.input i) d).input[k].vaddrOffset = (s.input[k]'(hsz ▸ hk)).vaddrOffset ∧
      (s.setBytes (.input i) d).input[k].addressSpaceReserved =
        (s.input[k]'(hsz ▸ hk)).addressSpaceReserved := by
    intro k hk; rw [hget k hk]; split <;> exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, hm.stackSmall, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setInputAt_rodata]; exact hm.rodata
  · rw [setInputAt_stack]; exact hm.stack
  · rw [setInputAt_stack]; exact hm.stackWritable
  · rw [setInputAt_heap]; exact hm.heap
  · rw [setInputAt_heap]; exact hm.heapWritable
  · rw [hsz, setInputAt_extRegions_size]; exact hm.count
  · intro k hk
    have hk' : k < s.input.size := hsz ▸ hk
    have hr := hm.input k hk'
    rw [hget k hk, inputAt_setInputAt j hi' d k]
    by_cases hki : i = k
    · subst hki
      simp only [if_true]
      exact ⟨hr.vaddr, rfl, hr.writable, by rw [hd]; exact hr.reserved, by rw [hd]; exact hr.small⟩
    · simp only [hki, if_false]; exact hr
  · intro a b hab hb
    rw [(same a _).1, (same a _).2, (same b hb).1]
    exact hm.ordered a b hab (hsz ▸ hb)
  · rw [setInputAt_vaddr]; exact hm.inputVaddr

theorem window_store {r : MemRegion} {base : UInt64} {b : ByteArray} (hw : Window r base 0 b)
    {off n : Nat} (hfit : off + n ≤ r.data.size) (val : UInt64) :
    Window { r with data := Svm.storeLE64 r.data off val n } base 0 (Svm.storeLE64 b off val n) := by
  have hf := hw.fits
  refine ⟨hw.vaddr, ?_, ?_, ?_⟩
  · simp only [Svm.storeLE64, Svm.storeLE_size]; exact hw.fits
  · simp only [Svm.storeLE64, Svm.storeLE_size]; exact hw.small
  · intro i hi
    simp only [Svm.storeLE64, Svm.storeLE_size] at hi ⊢
    rw [storeLE_get!, storeLE_get!, Nat.zero_add]
    by_cases hc : off ≤ i ∧ i < off + n
    · rw [if_pos ⟨hc.1, hc.2, hi⟩, if_pos ⟨hc.1, hc.2, by omega⟩]
    · rw [if_neg (by omega), if_neg (by omega), hw.bytes i hi, Nat.zero_add]

section stores
variable {cfg : Svm.MemCfg} {j : GuestMem} {s : Svm.Memory} (hm : MemRel cfg j s)
  (w : MemWidth) {vaddr : UInt64} {off : Nat} (val : UInt64)
include hm

theorem stack_store_at (hl : s.translate cfg vaddr (memSz w).bytes true = some ⟨.stack, off⟩)
    (hfit : off + w.bytes.toNat ≤ j.stack.data.size) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes true = some l ∧
      MemRel cfg { j with stack := { j.stack with data := writeBytesLE j.stack.data off w val } }
        (s.store l (memSz w).bytes val) :=
  ⟨_, hl, { hm with
    stack := by
      rw [writeBytesLE_eq]
      exact window_store hm.stack (off := off) (n := (memSz w).bytes) (by rw [memSz_bytes]; omega) val
    stackSmall := by simp [Svm.Memory.store, Svm.Memory.setBytes, Svm.Memory.bytes, Svm.storeLE64]; exact hm.stackSmall }⟩

theorem heap_store (h : j.heap.offsetOf vaddr w.bytes = some off) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes true = some l ∧
      MemRel cfg { j with heap := { j.heap with data := writeBytesLE j.heap.data off w val } }
        (s.store l (memSz w).bytes val) := by
  obtain ⟨hreg, hoff, hfit⟩ := window_addr hm.heap (R := 3) rfl (by decide) h (memSz_pos w)
  obtain ⟨-, -, hfit'⟩ := offsetOf_some h
  rw [Nat.zero_add] at hoff
  refine ⟨_, translate_heap cfg s true hreg hoff (by rw [memSz_bytes]; omega), { hm with heap := ?_ }⟩
  rw [writeBytesLE_eq]
  exact window_store hm.heap (off := off) (n := (memSz w).bytes) (by rw [memSz_bytes]; omega) val

theorem inputAt_store {i : Nat} (hi : i < s.input.size)
    (h : (inputAt j i).offsetOf vaddr w.bytes = some off) (hwr : (inputAt j i).writable = true) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes true = some l ∧
      MemRel cfg (setInputAt j i (writeBytesLE (inputAt j i).data off w val))
        (s.store l (memSz w).bytes val) := by
  obtain ⟨ht, -⟩ := translate_inputAt hm hi h (memSz_pos w) true (fun _ => hwr)
  rw [← memSz_bytes] at ht
  refine ⟨_, ht, ?_⟩
  show MemRel cfg _ (s.setBytes (.input i)
    (Svm.storeLE64 (s.bytes (.input i)) off val (memSz w).bytes))
  rw [bytes_inputAt hm hi, ← writeBytesLE_eq]
  exact hm.setInput hi _ (by rw [writeBytesLE_size, (hm.input i hi).data])

theorem input_store (h : j.input.offsetOf vaddr w.bytes = some off) (hwr : j.input.writable = true) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes true = some l ∧
      MemRel cfg { j with input := { j.input with data := writeBytesLE j.input.data off w val } }
        (s.store l (memSz w).bytes val) :=
  inputAt_store hm w val (i := 0) (by rw [hm.count]; omega) h hwr

theorem ext_store {exts : Array MemRegion} (h : storeExtRegions j.extRegions w vaddr val = some exts) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes true = some l ∧
      MemRel cfg { j with extRegions := exts } (s.store l (memSz w).bytes val) := by
  unfold storeExtRegions at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i idx off hf
  dsimp only at h
  split at h
  · rename_i hwr
    obtain ⟨hlt, hoff, -⟩ := findExtRegionIdx_bounds hf
    rw [← inputAt_succ] at hoff hwr
    obtain ⟨l, ht, hrel⟩ := inputAt_store hm w val (i := idx + 1) (by rw [hm.count]; omega) hoff hwr
    refine ⟨l, ht, ?_⟩
    cases h
    simpa [setInputAt] using hrel
  · cases h

theorem stack_store (hng : cfg.stackGaps = false) (h : j.stack.offsetOf vaddr w.bytes = some off) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes true = some l ∧
      MemRel cfg { j with stack := { j.stack with data := writeBytesLE j.stack.data off w val } }
        (s.store l (memSz w).bytes val) := by
  obtain ⟨hreg, hoff, hfit⟩ := window_addr hm.stack (R := 2) rfl (by decide) h (memSz_pos w)
  obtain ⟨-, -, hfit'⟩ := offsetOf_some h
  rw [Nat.zero_add] at hoff
  exact stack_store_at hm w val (translate_stack cfg s true hng hreg hoff (by rw [memSz_bytes]; omega)) hfit'

theorem stack_store_gapped (hg : cfg.stackGaps = true)
    (h : j.stack.offsetOfGapped 4096 vaddr w.bytes = some off) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes true = some l ∧
      MemRel cfg { j with stack := { j.stack with data := writeBytesLE j.stack.data off w val } }
        (s.store l (memSz w).bytes val) := by
  obtain ⟨hge, hev, hphys, hfit⟩ := offsetOfGapped_some h
  have hw := hm.stack
  have hsm := hm.stackSmall
  have hfits := hw.fits
  have hrv : j.stack.vaddr.toNat = 2 * 2^32 := by rw [hw.vaddr]; rfl
  have hpos := memSz_pos w
  obtain ⟨hreg, hoff⟩ := split_addr (vaddr := vaddr) (R := 2) (k := 0)
    (off := vaddr.toNat - j.stack.vaddr.toNat) (len := w.bytes.toNat) (size := 2^32)
    (by decide) (by omega) hpos (by omega) (Nat.le_refl _)
  have := translate_stack_gapped cfg s true (n := (memSz w).bytes) hg hreg (by rw [hoff]; simp)
    hev (by rw [memSz_bytes]; omega)
  rw [← hphys] at this
  exact stack_store_at hm w val this hfit


end stores

/-- **Stores.** A store trjitt completes is a store `Svm` translates at the same address,
    and the memories stay related. -/
theorem store_refines {prog : Sbpf.VerifiedProgram} {p : Svm.Program} {j : Sbpf.GuestMem}
    {s : Svm.Memory} {w : Sbpf.MemWidth} {vaddr val : UInt64} {j' : Sbpf.GuestMem}
    (hp : ProgRel prog p) (hm : MemRel p.memCfg j s) (h : j.storeWithCfg prog.cfg w vaddr val = some j') :
    ∃ l, s.translate p.memCfg vaddr (memSz w).bytes true = some l ∧
      MemRel p.memCfg j' (s.store l (memSz w).bytes val) := by
  have hgaps : p.memCfg.stackGaps = prog.cfg.enableStackFrameGaps := by
    rw [hp.gaps]; rfl
  unfold GuestMem.storeWithCfg at h
  by_cases hg : prog.cfg.enableStackFrameGaps = true
  · rw [if_neg (by simp [hg])] at h
    rw [hp.frame] at h
    simp only at h
    cases hs : j.stack.offsetOfGapped Svm.stackFrameSize vaddr w.bytes with
    | some off =>
      rw [hs] at h
      cases hw : j.stack.writable <;> simp only [hw] at h <;> simp only [Bool.false_eq_true, ite_false, ite_true, if_false, if_true, decide_true, decide_false, reduceCtorEq, Option.some.injEq] at h
      subst h; obtain ⟨l, h1, h2⟩ := stack_store_gapped hm w val (hgaps.trans hg) hs; simp only [hw] at h2; exact ⟨l, h1, h2⟩
    | none =>
      rw [hs] at h
      simp only at h
      cases hgf : j.stack.isStackGapFault prog.cfg vaddr w.bytes <;> simp only [hgf] at h <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, if_false, if_true, decide_true, decide_false, reduceCtorEq, Option.some.injEq] at h
      cases hi : j.input.offsetOf vaddr w.bytes with
      | some off =>
        rw [hi] at h
        cases hw : j.input.writable <;> simp only [hw] at h <;> simp only [Bool.false_eq_true, ite_false, ite_true, if_false, if_true, decide_true, decide_false, reduceCtorEq, Option.some.injEq] at h
        subst h; obtain ⟨l, h1, h2⟩ := input_store hm w val hi hw; simp only [hw] at h2; exact ⟨l, h1, h2⟩
      | none =>
        rw [hi] at h
        cases hh : j.heap.offsetOf vaddr w.bytes with
        | some off =>
          rw [hh] at h
          cases hw : j.heap.writable <;> simp only [hw] at h <;> simp only [Bool.false_eq_true, ite_false, ite_true, if_false, if_true, decide_true, decide_false, reduceCtorEq, Option.some.injEq] at h
          subst h; obtain ⟨l, h1, h2⟩ := heap_store hm w val hh; simp only [hw] at h2; exact ⟨l, h1, h2⟩
        | none =>
          rw [hh] at h
          simp only at h
          split at h
          · cases h
          split at h
          · cases h
          split at h
          · rename_i exts hx
            cases h
            exact ext_store hm w val hx
          · cases h
  · rw [if_pos (by simp [hg])] at h
    have hng : p.memCfg.stackGaps = false := by rw [hgaps]; simpa using hg
    unfold GuestMem.store at h
    simp only at h
    cases hs : j.stack.offsetOf vaddr w.bytes with
    | some off =>
      rw [hs] at h
      cases hw : j.stack.writable <;> simp only [hw] at h <;> simp only [Bool.false_eq_true, ite_false, ite_true, if_false, if_true, decide_true, decide_false, reduceCtorEq, Option.some.injEq] at h
      subst h; obtain ⟨l, h1, h2⟩ := stack_store hm w val hng hs; simp only [hw] at h2; exact ⟨l, h1, h2⟩
    | none =>
      rw [hs] at h
      cases hi : j.input.offsetOf vaddr w.bytes with
      | some off =>
        rw [hi] at h
        cases hw : j.input.writable <;> simp only [hw] at h <;> simp only [Bool.false_eq_true, ite_false, ite_true, if_false, if_true, decide_true, decide_false, reduceCtorEq, Option.some.injEq] at h
        subst h; obtain ⟨l, h1, h2⟩ := input_store hm w val hi hw; simp only [hw] at h2; exact ⟨l, h1, h2⟩
      | none =>
        rw [hi] at h
        cases hh : j.heap.offsetOf vaddr w.bytes with
        | some off =>
          rw [hh] at h
          cases hw : j.heap.writable <;> simp only [hw] at h <;> simp only [Bool.false_eq_true, ite_false, ite_true, if_false, if_true, decide_true, decide_false, reduceCtorEq, Option.some.injEq] at h
          subst h; obtain ⟨l, h1, h2⟩ := heap_store hm w val hh; simp only [hw] at h2; exact ⟨l, h1, h2⟩
        | none =>
          rw [hh] at h
          simp only at h
          split at h
          · cases h
          split at h
          · cases h
          split at h
          · rename_i exts hx
            cases h
            exact ext_store hm w val hx
          · cases h

end SolanaLift.Refine
