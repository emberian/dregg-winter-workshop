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

theorem translate_input {r : Svm.InputRegion} (hin : s.input = #[r]) (hv0 : r.vaddrOffset = 0)
    (hreg : (vaddr >>> 32).toNat = 4) (hoff : (vaddr &&& 0xffffffff).toNat = o)
    (hfit : o + n ≤ r.data.size) (hw : wr = true → r.writable = true) :
    s.translate cfg vaddr n wr = some ⟨.input 0, o⟩ := by
  have hidx : s.inputIdx o = 0 := by
    unfold Svm.Memory.inputIdx; rw [hin]
    rw [Array.findIdx?_singleton]
    split <;> rfl
  unfold Svm.Memory.translate
  simp only [hreg, hoff, hidx, hin]
  simp only [Array.getElem?_singleton, if_pos, hv0, Nat.sub_zero]
  rw [if_neg (by omega)]
  cases wr
  · rfl
  · rw [hw rfl]; rfl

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

section loads
variable {cfg : Svm.MemCfg} {j : GuestMem} {s : Svm.Memory} (hm : MemRel cfg j s)
  (w : MemWidth) {vaddr : UInt64} {off : Nat}
include hm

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

theorem input_window : ∃ r, s.input = #[r] ∧ r.vaddrOffset = 0 ∧ r.writable = j.input.writable ∧
    Window j.input 0x400000000 0 r.data := by
  obtain ⟨r, hin, hv0, hdata, hwr, hres⟩ := hm.input
  refine ⟨r, hin, hv0, hwr, ⟨by rw [hm.inputVaddr]; rfl, by rw [hdata]; omega,
    by rw [hdata]; have := hm.inputSmall; omega, fun i _ => by rw [hdata]; simp⟩⟩

theorem input_load (h : j.input.offsetOf vaddr w.bytes = some off) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes false = some l ∧
      s.load l (memSz w).bytes = readRegionBytes j.input w off := by
  obtain ⟨r, hin, hv0, -, hw⟩ := input_window hm
  obtain ⟨hreg, hoff, hfit⟩ := window_addr hw (R := 4) rfl (by decide) h (memSz_pos w)
  obtain ⟨-, -, hfit'⟩ := offsetOf_some h
  refine ⟨_, translate_input cfg s false hin hv0 hreg hoff (by rw [memSz_bytes]; omega)
    (fun h => by cases h), ?_⟩
  rw [window_read hw w hfit']
  simp [Svm.Memory.load, Svm.Memory.bytes, hin]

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
  have hext := hm.flat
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
            rw [hr, hext] at h
            simp at h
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
            rw [hr, hext] at h
            simp at h

/-! ## Stores -/

/-- With `virtual_address_space_adjustments` off, `growForWrite` changes nothing. -/
theorem growForWrite_id {prog : Sbpf.VerifiedProgram} {p : Svm.Program} (hp : ProgRel prog p)
    (s : Svm.Memory) (vaddr : UInt64) (n : Nat) : s.growForWrite p.memCfg vaddr n = s := by
  unfold Svm.Memory.growForWrite
  simp [Svm.Program.memCfg, hp.vas]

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

theorem input_store (h : j.input.offsetOf vaddr w.bytes = some off) (hwr : j.input.writable = true) :
    ∃ l, s.translate cfg vaddr (memSz w).bytes true = some l ∧
      MemRel cfg { j with input := { j.input with data := writeBytesLE j.input.data off w val } }
        (s.store l (memSz w).bytes val) := by
  obtain ⟨r, hin, hv0, hrw, hw⟩ := input_window hm
  obtain ⟨hreg, hoff, hfit⟩ := window_addr hw (R := 4) rfl (by decide) h (memSz_pos w)
  obtain ⟨-, -, hfit'⟩ := offsetOf_some h
  obtain ⟨r', hin', hv0', hdata, hwr', hres⟩ := hm.input
  rw [hin] at hin'
  rw [Nat.zero_add] at hoff
  have hr : r' = r := by simpa using hin'.symm
  subst hr
  refine ⟨_, translate_input cfg s true hin hv0 hreg hoff (by rw [memSz_bytes]; omega)
    (fun _ => by rw [hrw, hwr]), { hm with input := ?_, inputSmall := ?_ }⟩
  · refine ⟨{ r' with data := Svm.storeLE64 r'.data off val (memSz w).bytes }, ?_, hv0, ?_, hwr', ?_⟩
    · simp [Svm.Memory.store, Svm.Memory.setBytes, Svm.Memory.bytes, hin]
    · simp only [writeBytesLE_eq, hdata]
    · simp only [writeBytesLE_size]; exact hres
  · simp only [writeBytesLE_size]; exact hm.inputSmall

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
  have hext := hm.flat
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
          rw [hh, hext] at h
          simp at h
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
          rw [hh, hext] at h
          simp at h

end SolanaLift.Refine
