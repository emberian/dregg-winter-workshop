-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Arx.Port
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# `RvLift.Cfg.ByteMem` — Byte-Accurate & Arbitrary-Alignment RV64 Memory over Aligned 8-Byte `MemTwist`

Decomposes every RV64 load (`lb`, `lh`, `lw`, `ld`, `lbu`, `lhu`, `lwu`) and store (`sb`, `sh`, `sw`, `sd`)
at any byte alignment `0 .. 7` — including cross-8-byte straddles `(addr &&& 7).toNat + bytes > 8` —
into `1` (statically aligned / non-straddling) or `2` aligned 8-byte `MemTwist` port operations
(`PW` / `TOp Word 64` with `key &&& 7 = 0`), together with read-only `.rodata` / `.text` cell
reads from committed public ELF ROM tables:

1. **Aligned 2-Cell Decomposition**:
   - `base₀ := addr &&& ~~~7#64`, `off := (addr &&& 7#64).toNat`, `straddles := decide (off + bytes > 8)`.
   - Low cell `base₀`: byte mask `maskLo off bytes`, writing
     `(rd₀ &&& ~~~maskLo) ||| ((val <<< (8 * off)) &&& maskLo)`.
   - High cell `base₁ := if straddles then base₀ + 8#64 else base₀`: byte mask `maskHi off bytes`
     (`0#64` when `!straddles`), writing
     `(rd₁ &&& ~~~maskHi) ||| ((val >>> (64 - 8 * off)) &&& maskHi)`.
   - When `!straddles`, `base₁ = base₀` and `maskHi = 0#64`, so the second operation is an
     idempotent `(base₀, wr₀, wr₀)` on the *same* valid `Elf.portKey` cell `base₀`, never touching
     an unmapped or `.rodata` page at `base₀ + 8#64`.

2. **Non-Writable `.rodata` / `.text` Cell Invariance**:
   - Every 8-byte cell `base` with `base &&& 7#64 = 0#64` and `e.portKey base = false` (overlapping
     a non-writable ELF segment where `e.romByte` is `some`) is untouched by every `PortValid e ops`
     trace (`romCell_invariant_of_portValid`), so reading `(base, e.cell base)` from the public ROM table agrees identically with runtime memory `(portMem e.imageByte ops).read64 base`.

3. **Mechanized Soundness & Refuters**:
   - `byteLoad_sound` & `byteLoad1_sound`: exact equivalence with `LOp.load` (`Mem.read8`,
     `Mem.read16`, `Mem.read32`, `Mem.read64` with sign/zero extension) across all alignments `0..7`,
     all 7 `LOp`s, mixed RAM (`PortValid`) / ROM cells, and 64-bit address wrap-around.
   - `byteStore_sound` & `byteStore1_sound`: exact equivalence with `SWidth.store` (`Mem.write8`,
     `Mem.write16`, `Mem.write32`, `Mem.write64`) and preservation of `PortRun e.portKey` across
     all alignments `0..7` and all 4 `SWidth`s.
   - `#tooth` refuters `tooth_unaligned_single_cell_truncates_straddle` and
     `tooth_nonstraddle_blind_plus8_hits_rom`.
-/

namespace RvLift.Cfg

open RvLift RvLift.Isa RvLift.Isa.Mem RvLift.Arx Dsig

set_option autoImplicit false

/-! ## 1. Aligned Cell Geometry & Byte Masks -/

/-- The 8-byte aligned cell base `addr &&& ~~~7#64`. -/
def alignBase (addr : Word) : Word := addr &&& ~~~7#64

/-- The intra-cell byte offset `(addr &&& 7#64).toNat ∈ {0, ..., 7}`. -/
def byteOff (addr : Word) : Nat := (addr &&& 7#64).toNat

/-- Whether an access of `bytes` bytes at intra-cell offset `off` crosses into the next 8-byte cell. -/
def straddles (off bytes : Nat) : Bool := decide (off + bytes > 8)

/-- High cell address: `base₀ + 8#64` strictly when the access straddles, else `base₀` itself. -/
def highBase (base₀ : Word) (off bytes : Nat) : Word :=
  if straddles off bytes then base₀ + 8#64 else base₀

/-- Mask with the low `8 * min bytes 8` bits set (`0` when `bytes = 0`). -/
def widthMask (bytes : Nat) : Word :=
  if bytes = 0 then 0#64 else BitVec.allOnes 64 >>> (64 - 8 * min bytes 8)

/-- Low-cell byte mask: `widthMask bytes <<< (8 * off)`. -/
def maskLo (off bytes : Nat) : Word :=
  widthMask bytes <<< (8 * off)

/-- High-cell byte mask: `widthMask bytes >>> (64 - 8 * off)` when straddling, else `0#64`. -/
def maskHi (off bytes : Nat) : Word :=
  if straddles off bytes then widthMask bytes >>> (64 - 8 * off) else 0#64

/-- Merge `val` into low cell word `rd₀` at byte offset `off`. -/
def mergeLo (rd₀ val : Word) (off bytes : Nat) : Word :=
  let m := maskLo off bytes
  (rd₀ &&& ~~~m) ||| ((val <<< (8 * off)) &&& m)

/-- Merge `val` into high cell word `rd₁` at byte offset `off`. -/
def mergeHi (rd₁ val : Word) (off bytes : Nat) : Word :=
  let m := maskHi off bytes
  (rd₁ &&& ~~~m) ||| ((val >>> (64 - 8 * off)) &&& m)

/-- Reconstruct the unextended 64-bit load payload from low cell `rd₀` and high cell `rd₁`. -/
def rawLoad (rd₀ rd₁ : Word) (off : Nat) (strad : Bool) : Word :=
  if strad then (rd₀ >>> (8 * off)) ||| (rd₁ <<< (64 - 8 * off))
  else rd₀ >>> (8 * off)

/-- Reconstruct and sign/zero-extend the loaded register value for `op : LOp`. -/
def assembleLoad (op : LOp) (rd₀ rd₁ : Word) (off : Nat) : Word :=
  op.ext (rawLoad rd₀ rd₁ off (straddles off op.width.bytes))

/-- The two aligned 8-byte `PW` store operations at `addr` given cell reads `rd₀`, `rd₁`. -/
def byteStoreOps (addr : Word) (w : SWidth) (val rd₀ rd₁ : Word) : List PW :=
  let base₀ := alignBase addr
  let off := byteOff addr
  let wr₀ := mergeLo rd₀ val off w.bytes
  let base₁ := highBase base₀ off w.bytes
  let wr₁ := mergeHi rd₁ val off w.bytes
  [⟨base₀, rd₀, wr₀⟩, ⟨base₁, rd₁, wr₁⟩]

/-- Single-cell aligned `PW` store operation when `off + w.bytes ≤ 8` is statically known. -/
def byteStoreOp1 (addr : Word) (w : SWidth) (val rd₀ : Word) : PW :=
  let base₀ := alignBase addr
  let off := byteOff addr
  ⟨base₀, rd₀, mergeLo rd₀ val off w.bytes⟩

/-- Two-cell idempotent `PW` read operations when both cells live in `MemTwist` RAM. -/
def byteLoadRamOps (addr : Word) (op : LOp) (rd₀ rd₁ : Word) : List PW :=
  let base₀ := alignBase addr
  let off := byteOff addr
  let base₁ := highBase base₀ off op.width.bytes
  [⟨base₀, rd₀, rd₀⟩, ⟨base₁, rd₁, rd₁⟩]

/-! ## 2. Bitwise & Alignment Algebra -/

theorem alignBase_aligned (addr : Word) : alignBase addr &&& 7#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [alignBase, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    hi, decide_true, Bool.true_and]
  cases addr.getLsbD i <;> cases (7#64).getLsbD i <;> decide

theorem byteOff_lt (addr : Word) : byteOff addr < 8 := by
  unfold byteOff
  rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem ofNat_byteOff (addr : Word) : BitVec.ofNat 64 (byteOff addr) = addr &&& 7#64 := by
  unfold byteOff
  simp

theorem alignBase_add_off (addr : Word) :
    alignBase addr + BitVec.ofNat 64 (byteOff addr) = addr := by
  rw [ofNat_byteOff]
  have hdisj : alignBase addr &&& (addr &&& 7#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [alignBase, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and]
    cases addr.getLsbD i <;> cases (7#64).getLsbD i <;> decide
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [alignBase, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases addr.getLsbD i <;> cases (7#64).getLsbD i <;> decide

theorem add8_aligned {base₀ : Word} (h : base₀ &&& 7#64 = 0#64) :
    (base₀ + 8#64) &&& 7#64 = 0#64 := by
  have hm := RvLift.Arx.aligned_toNat h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  have : (8#64 : Word).toNat = 8 := rfl
  rw [this]
  show ((base₀.toNat + 8) % 2 ^ 64) % 8 = 0
  have hdvd : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

theorem highBase_aligned {base₀ : Word} (h : base₀ &&& 7#64 = 0#64) (off bytes : Nat) :
    highBase base₀ off bytes &&& 7#64 = 0#64 := by
  unfold highBase
  split
  · exact add8_aligned h
  · exact h

theorem base_ne_add8 (base₀ : Word) : base₀ ≠ base₀ + 8#64 := by
  intro heq
  have h0 : (0#64 : Word) = 8#64 := by
    calc (0#64 : Word) = base₀ - base₀ := (BitVec.sub_self base₀).symm
      _ = (base₀ + 8#64) - base₀ := by rw [← heq]
      _ = 8#64 := RvLift.Isa.Mem.add_sub_self base₀ 8#64
  exact absurd h0 (by decide)

theorem mergeHi_not_straddles (rd₁ val : Word) {off bytes : Nat}
    (h : straddles off bytes = false) :
    mergeHi rd₁ val off bytes = rd₁ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [mergeHi, maskHi, h, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
  simp

theorem widthMask_getLsbD {bytes : Nat} (hb0 : 1 ≤ bytes) (hb8 : bytes ≤ 8) (i : Nat) (_hi : i < 64) :
    (widthMask bytes).getLsbD i = decide (i < 8 * bytes) := by
  unfold widthMask
  rw [ite_eq_right (by omega), Nat.min_eq_left hb8, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  by_cases hlt : i < 8 * bytes
  · have : 64 - 8 * bytes + i < 64 := by omega
    simp [this, hlt]
  · have : ¬ (64 - 8 * bytes + i < 64) := by omega
    simp [this, hlt]

theorem maskLo_getLsbD {off bytes : Nat} (hoff : off < 8) (hb0 : 1 ≤ bytes) (hb8 : bytes ≤ 8)
    (i : Nat) (hi : i < 64) :
    (maskLo off bytes).getLsbD i = decide (8 * off ≤ i ∧ i < 8 * (off + bytes)) := by
  unfold maskLo
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < 8 * off
  · have hnot : ¬ (8 * off ≤ i ∧ i < 8 * (off + bytes)) := by omega
    simp [hi, hlt, hnot]
  · have hsub : i - 8 * off < 64 := by omega
    rw [widthMask_getLsbD hb0 hb8 (i - 8 * off) hsub]
    simp only [hi, decide_true, hlt, decide_false, Bool.not_false, Bool.true_and]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    omega

theorem maskHi_getLsbD_straddles {off bytes : Nat} (hoff : off < 8) (hb0 : 1 ≤ bytes)
    (hb8 : bytes ≤ 8) (hstr : straddles off bytes = true) (i : Nat) (_hi : i < 64) :
    (maskHi off bytes).getLsbD i = decide (i < 8 * (off + bytes - 8)) := by
  have hgt : off + bytes > 8 := by simpa [straddles] using hstr
  unfold maskHi
  rw [ite_eq_left hstr, BitVec.getLsbD_ushiftRight]
  by_cases hlt : i < 8 * (off + bytes - 8)
  · have hsum : 64 - 8 * off + i < 64 := by omega
    rw [widthMask_getLsbD hb0 hb8 _ hsum]
    simp only [hlt, decide_true]
    apply decide_eq_true
    omega
  · by_cases hsum : 64 - 8 * off + i < 64
    · rw [widthMask_getLsbD hb0 hb8 _ hsum]
      simp only [hlt, decide_false]
      apply decide_eq_false
      omega
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      simp [hlt]

/-! ## 3. Byte Extraction of `mergeLo`, `mergeHi`, and `rawLoad` -/

theorem byteOf_mergeLo (rd₀ val : Word) {off bytes j : Nat}
    (hoff : off < 8) (hb0 : 1 ≤ bytes) (hb8 : bytes ≤ 8) (hj : j < 8) :
    byteOf (mergeLo rd₀ val off bytes) j =
      if off ≤ j ∧ j < off + bytes then byteOf val (j - off) else byteOf rd₀ j := by
  by_cases hin : off ≤ j ∧ j < off + bytes
  · rw [ite_eq_left hin]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hbit : 8 * j + k < 64 := by omega
    have hcond : 8 * off ≤ 8 * j + k ∧ 8 * j + k < 8 * (off + bytes) := by omega
    have hnotLt : ¬ (8 * j + k < 8 * off) := by omega
    have hidx : 8 * j + k - 8 * off = 8 * (j - off) + k := by omega
    simp only [byteOf, mergeLo, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      maskLo_getLsbD hoff hb0 hb8 (8 * j + k) hbit, hbit, decide_eq_true hcond,
      Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_or,
      BitVec.getLsbD_shiftLeft, hnotLt, decide_false, Bool.not_false, hidx]
  · rw [ite_eq_right hin]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hbit : 8 * j + k < 64 := by omega
    have hcond : ¬ (8 * off ≤ 8 * j + k ∧ 8 * j + k < 8 * (off + bytes)) := by omega
    simp only [byteOf, mergeLo, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      maskLo_getLsbD hoff hb0 hb8 (8 * j + k) hbit, hbit, decide_eq_false hcond]
    simp

theorem byteOf_mergeHi_straddles (rd₁ val : Word) {off bytes j : Nat}
    (hoff : off < 8) (hb0 : 1 ≤ bytes) (hb8 : bytes ≤ 8)
    (hstr : straddles off bytes = true) (hj : j < 8) :
    byteOf (mergeHi rd₁ val off bytes) j =
      if j < off + bytes - 8 then byteOf val (8 - off + j) else byteOf rd₁ j := by
  have hgt : off + bytes > 8 := by simpa [straddles] using hstr
  by_cases hin : j < off + bytes - 8
  · rw [ite_eq_left hin]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hbit : 8 * j + k < 64 := by omega
    have hcond : 8 * j + k < 8 * (off + bytes - 8) := by omega
    have hidx : 64 - 8 * off + (8 * j + k) = 8 * (8 - off + j) + k := by omega
    simp only [byteOf, mergeHi, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      maskHi_getLsbD_straddles hoff hb0 hb8 hstr (8 * j + k) hbit, hbit,
      decide_eq_true hcond, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_or,
      BitVec.getLsbD_ushiftRight, hidx]
  · rw [ite_eq_right hin]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hbit : 8 * j + k < 64 := by omega
    have hcond : ¬ (8 * j + k < 8 * (off + bytes - 8)) := by omega
    simp only [byteOf, mergeHi, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      maskHi_getLsbD_straddles hoff hb0 hb8 hstr (8 * j + k) hbit, hbit,
      decide_eq_false hcond]
    simp

theorem byteOf_rawLoad (rd₀ rd₁ : Word) {off bytes i : Nat}
    (hoff : off < 8) (hb8 : bytes ≤ 8) (hi : i < bytes) :
    byteOf (rawLoad rd₀ rd₁ off (straddles off bytes)) i =
      if off + i < 8 then byteOf rd₀ (off + i) else byteOf rd₁ (off + i - 8) := by
  by_cases hlo : off + i < 8
  · rw [ite_eq_left hlo]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hbit : 8 * i + k < 64 := by omega
    have hidx : 8 * off + (8 * i + k) = 8 * (off + i) + k := by omega
    unfold rawLoad
    cases hstr : straddles off bytes
    · simp only [Bool.false_eq_true, ↓reduceIte, byteOf, BitVec.getLsbD_extractLsb',
        hk, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight, hidx]
    · have hlt : 8 * i + k < 64 - 8 * off := by omega
      simp only [↓reduceIte, byteOf, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        hlt, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false, hidx]
  · rw [ite_eq_right hlo]
    have hstr : straddles off bytes = true := by
      simp only [straddles, decide_eq_true_eq]; omega
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hbit : 8 * i + k < 64 := by omega
    have hge : 64 ≤ 8 * off + (8 * i + k) := by omega
    have hnot : ¬ (8 * i + k < 64 - 8 * off) := by omega
    have hidx : 8 * i + k - (64 - 8 * off) = 8 * (off + i - 8) + k := by omega
    unfold rawLoad
    rw [hstr]
    simp only [↓reduceIte, byteOf, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge rd₀ _ hge, Bool.false_or, hbit, hnot, decide_false,
      Bool.not_false, hidx]

/-! ## 4. Idempotent `write64` Laws & `.rodata` Cell Invariance under `PortValid` -/

theorem write64_read64_self (m : Mem) (a : Word) :
    m.write64 a (m.read64 a) = m := by
  funext x
  rw [write64_apply]
  by_cases h : (x - a).toNat < 8
  · rw [ite_eq_left h]
    have hbyte := RvLift.Arx.byte_read64 m a (x - a).toNat h
    unfold byteOf at hbyte
    rw [hbyte]
    obtain ⟨d, _, rfl, hsub⟩ := exists_offset a x
    rw [hsub]
  · rw [ite_eq_right h]

theorem write64_idem (m : Mem) (a v : Word) :
    (m.write64 a v).write64 a v = m.write64 a v := by
  have h : v = (m.write64 a v).read64 a := (read64_write64 m a v).symm
  conv => lhs; arg 3; rw [h]
  exact write64_read64_self (m.write64 a v) a

/-- Every 8-byte aligned cell `base` that is NOT an `Elf.portKey` (i.e. overlaps `.rodata` or
`.text`) is completely untouched by any `PortRun e.portKey` memory trace. -/
theorem romCell_invariant_of_portRun {e : Elf} {base : Word}
    (hal : base &&& 7#64 = 0#64) (hrom : e.portKey base = false) :
    ∀ (ops : List PW) (P : Mem),
      PortRun e.portKey P ops → (portMem P ops).read64 base = P.read64 base
  | [], P, _ => rfl
  | o :: t, P, ⟨hok, hoal, _, hrest⟩ => by
    have hne : o.key ≠ base := fun heq => by rw [heq, hrom] at hok; cases hok
    change (portMem (P.write64 o.key o.wr) t).read64 base = P.read64 base
    rw [romCell_invariant_of_portRun hal hrom t (P.write64 o.key o.wr) hrest]
    exact RvLift.Arx.read64_write64_cell P o.wr hoal hal hne

/-- Under `PortValid e ops` (`MemTwist`), every non-writable 8-byte cell `base` retains its initial
ELF image word `e.cell base`. -/
theorem romCell_invariant_of_portValid {e : Elf} {ops : List PW} {base : Word}
    (hvalid : PortValid e ops) (hal : base &&& 7#64 = 0#64) (hrom : e.portKey base = false) :
    (portMem e.imageByte ops).read64 base = e.cell base := by
  have hrun := RvLift.Arx.portRun_of_valid hvalid
  rw [romCell_invariant_of_portRun hal hrom ops e.imageByte hrun]
  rfl

/-! ## 5. Committed Public ELF ROM Table -/

/-- One 8-byte aligned non-writable cell in the ELF ROM table. -/
structure RomCellEntry where
  base : Word
  word : Word
  deriving DecidableEq, Repr

/-- Extract all aligned 8-byte non-writable (`e.portKey base = false`) cells of `seg`. -/
def segmentRomBases (seg : Segment) : List Word :=
  if seg.memsz == 0 then []
  else
    let loAligned := (seg.vaddr.toNat / 8) * 8
    let hiByte := seg.vaddr.toNat + seg.memsz.toNat - 1
    let hiAligned := (hiByte / 8) * 8
    let count := (hiAligned - loAligned) / 8 + 1
    (List.range count).map fun k => BitVec.ofNat 64 (loAligned + 8 * k)

/-- Canonical deduplicated list of non-writable 8-byte ROM cells of `e : Elf`. -/
def elfRomTable (e : Elf) : List RomCellEntry :=
  let bases := (e.segments.filter fun s => s.flags &&& Elf.PF_W == 0).flatMap segmentRomBases
  let validBases := (bases.eraseDups).filter fun b => (b &&& 7#64 == 0#64) && !e.portKey b
  validBases.map fun b => ⟨b, e.cell b⟩

theorem elfRomTable_mem_spec {e : Elf} {entry : RomCellEntry} (h : entry ∈ elfRomTable e) :
    entry.base &&& 7#64 = 0#64 ∧ e.portKey entry.base = false ∧ entry.word = e.cell entry.base := by
  unfold elfRomTable at h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
  have hf := (List.mem_filter.1 hb).2
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hf
  exact ⟨hf.1, hf.2, rfl⟩

/-! ## 6. Unified Cell Source (RAM `MemTwist` or Public ROM) & Load/Store Soundness -/

/-- Provenance of an aligned 8-byte cell read `val` at `base` after `pre : List PW`:
either a read-only ELF ROM cell (`e.portKey base = false`, emitting `0` `MemTwist` ops) or a
writable `MemTwist` RAM cell (`⟨base, val, val⟩`, emitting `1` idempotent `MemTwist` op). -/
inductive CellRead (e : Elf) (pre : List PW) (base val : Word) : List PW → Prop where
  | rom (hal : base &&& 7#64 = 0#64) (hrom : e.portKey base = false)
      (hval : val = e.cell base) :
      CellRead e pre base val []
  | ram (hvalid : PortValid e (pre ++ [⟨base, val, val⟩])) :
      CellRead e pre base val [⟨base, val, val⟩]

theorem CellRead.eval_eq {e : Elf} {pre ops : List PW} {base val : Word}
    (hpre : PortValid e pre) (h : CellRead e pre base val ops) :
    base &&& 7#64 = 0#64 ∧
    val = (portMem e.imageByte pre).read64 base ∧
    portMem e.imageByte (pre ++ ops) = portMem e.imageByte pre ∧
    PortValid e (pre ++ ops) := by
  cases h with
  | rom hal hrom hval =>
    rw [List.append_nil]
    exact ⟨hal, hval.trans (romCell_invariant_of_portValid hpre hal hrom).symm, rfl, hpre⟩
  | ram hvalid =>
    have hrun := (PortRun.append.1 (RvLift.Arx.portRun_of_valid hvalid)).2
    obtain ⟨_, hal, hrd, _⟩ := hrun
    have hrd' : val = (portMem e.imageByte pre).read64 base := hrd
    refine ⟨hal, hrd', ?_, hvalid⟩
    rw [portMem_append]
    change (portMem e.imageByte pre).write64 base val = portMem e.imageByte pre
    rw [hrd']
    exact write64_read64_self (portMem e.imageByte pre) base

/-- **Byte-Accurate Arbitrary-Alignment RV64 Load Soundness (`byteLoad_sound`)**:
For any `op : LOp` (`lb/lh/lw/ld/lbu/lhu/lwu`), any byte address `addr : Word` (alignments `0..7`,
including cross-8-byte straddles and 64-bit address wrap-around), and any `PortValid e pre` memory
state `M := portMem e.imageByte pre`:
reading `base₀ := alignBase addr` and `base₁ := highBase base₀ (byteOff addr) op.width.bytes`
via `CellRead` (each cell from either `MemTwist` RAM or the public ELF `.rodata` table!) leaves
byte memory `M` unchanged, preserves `PortValid`, and reconstructs `op.load M addr` bit-for-bit! -/
theorem byteLoad_sound {e : Elf} {pre ops₀ ops₁ : List PW}
    (hpre : PortValid e pre) (op : LOp) (addr rd₀ rd₁ : Word)
    (h₀ : CellRead e pre (alignBase addr) rd₀ ops₀)
    (h₁ : CellRead e (pre ++ ops₀) (highBase (alignBase addr) (byteOff addr) op.width.bytes) rd₁ ops₁) :
    let M := portMem e.imageByte pre
    assembleLoad op rd₀ rd₁ (byteOff addr) = op.load M addr ∧
    portMem e.imageByte (pre ++ ops₀ ++ ops₁) = M ∧
    PortValid e (pre ++ ops₀ ++ ops₁) := by
  obtain ⟨_, hrd₀, hmem₀, hval₀⟩ := h₀.eval_eq hpre
  obtain ⟨_, hrd₁, hmem₁, hval₁⟩ := h₁.eval_eq hval₀
  rw [hmem₀] at hrd₁ hmem₁
  refine ⟨?_, by simpa [List.append_assoc] using hmem₁, by simpa [List.append_assoc] using hval₁⟩
  have hoff : byteOff addr < 8 := byteOff_lt addr
  have hb8 : op.width.bytes ≤ 8 := RvLift.Arx.bytes_le8 op.width
  have hload : op.load (portMem e.imageByte pre) addr =
      op.ext (rawLoad rd₀ rd₁ (byteOff addr) (straddles (byteOff addr) op.width.bytes) >>> (8 * 0)) := by
    apply RvLift.Arx.load_of_bytes op (portMem e.imageByte pre) addr _ 0
    intro i hi
    rw [Nat.zero_add, byteOf_rawLoad rd₀ rd₁ hoff hb8 hi]
    by_cases hlo : byteOff addr + i < 8
    · rw [ite_eq_left hlo, hrd₀, RvLift.Arx.byte_read64 _ _ _ hlo]
      have hAddrEq : addr + BitVec.ofNat 64 i = alignBase addr + BitVec.ofNat 64 (byteOff addr + i) := by
        calc addr + BitVec.ofNat 64 i
            = (alignBase addr + BitVec.ofNat 64 (byteOff addr)) + BitVec.ofNat 64 i := by
              rw [alignBase_add_off]
          _ = alignBase addr + BitVec.ofNat 64 (byteOff addr + i) := by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [hAddrEq]
    · have hstr : straddles (byteOff addr) op.width.bytes = true := by
        simp only [straddles, decide_eq_true_eq]; omega
      have hhi : byteOff addr + i - 8 < 8 := by omega
      rw [ite_eq_right hlo, hrd₁, highBase, ite_eq_left hstr, RvLift.Arx.byte_read64 _ _ _ hhi]
      have hAddrEq : addr + BitVec.ofNat 64 i =
          alignBase addr + 8#64 + BitVec.ofNat 64 (byteOff addr + i - 8) := by
        calc addr + BitVec.ofNat 64 i
            = (alignBase addr + BitVec.ofNat 64 (byteOff addr)) + BitVec.ofNat 64 i := by
              rw [alignBase_add_off]
          _ = alignBase addr + (8#64 + BitVec.ofNat 64 (byteOff addr + i - 8)) := by
              rw [BitVec.add_assoc]
              congr 1
              apply BitVec.eq_of_toNat_eq
              have h8 : (8#64 : Word).toNat = 8 := rfl
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]
              omega
          _ = alignBase addr + 8#64 + BitVec.ofNat 64 (byteOff addr + i - 8) := by
              rw [← BitVec.add_assoc]
      rw [hAddrEq]
  simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at hload
  exact hload.symm

/-- Single-cell specialization of `byteLoad_sound` when `byteOff addr + op.width.bytes ≤ 8` is statically known. -/
theorem byteLoad1_sound {e : Elf} {pre ops₀ : List PW}
    (hpre : PortValid e pre) (op : LOp) (addr rd₀ : Word)
    (hfit : byteOff addr + op.width.bytes ≤ 8)
    (h₀ : CellRead e pre (alignBase addr) rd₀ ops₀) :
    let M := portMem e.imageByte pre
    op.ext (rd₀ >>> (8 * byteOff addr)) = op.load M addr ∧
    portMem e.imageByte (pre ++ ops₀) = M ∧
    PortValid e (pre ++ ops₀) := by
  obtain ⟨_, hrd₀, hmem₀, hval₀⟩ := h₀.eval_eq hpre
  refine ⟨?_, hmem₀, hval₀⟩
  have hload := RvLift.Arx.load_of_bytes op (portMem e.imageByte pre) addr rd₀ (byteOff addr)
    (fun i hi => by
      rw [hrd₀, RvLift.Arx.byte_read64 _ _ _ (by omega)]
      have hAddrEq : addr + BitVec.ofNat 64 i = alignBase addr + BitVec.ofNat 64 (byteOff addr + i) := by
        calc addr + BitVec.ofNat 64 i
            = (alignBase addr + BitVec.ofNat 64 (byteOff addr)) + BitVec.ofNat 64 i := by
              rw [alignBase_add_off]
          _ = alignBase addr + BitVec.ofNat 64 (byteOff addr + i) := by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [hAddrEq])
  exact hload.symm

private theorem sub_add_same_base (base x y : Word) :
    (base + x) - (base + y) = x - y := by
  apply BitVec.eq_of_toNat_eq
  have hb := base.isLt
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

/-- **Pure Byte-Memory Equivalence of 2-Cell Aligned Store (`byteStore_mem_eq`)**:
For any byte-addressed memory `M : Mem`, any `w : SWidth` (`sb/sh/sw/sd`), any `addr val : Word`
(at any alignment `0..7`, straddling or non-straddling, including 64-bit wrap-around):
applying the two aligned 8-byte cell writes of `byteStoreOps` produces `w.store M addr val`
at every byte address `x : Word`! -/
theorem byteStore_mem_eq (M : Mem) (addr : Word) (w : SWidth) (val : Word) :
    let base₀ := alignBase addr
    let off := byteOff addr
    let rd₀ := M.read64 base₀
    let wr₀ := mergeLo rd₀ val off w.bytes
    let M₁ := M.write64 base₀ wr₀
    let base₁ := highBase base₀ off w.bytes
    let rd₁ := M₁.read64 base₁
    let wr₁ := mergeHi rd₁ val off w.bytes
    M₁.write64 base₁ wr₁ = w.store M addr val := by
  dsimp only
  have hoff : byteOff addr < 8 := byteOff_lt addr
  have hb0 : 1 ≤ w.bytes := RvLift.Arx.bytes_pos w
  have hb8 : w.bytes ≤ 8 := RvLift.Arx.bytes_le8 w
  have hal₀ : alignBase addr &&& 7#64 = 0#64 := alignBase_aligned addr
  funext x
  rw [RvLift.Arx.store_apply]
  obtain ⟨d, hd64, hxEq, hdSub⟩ := exists_offset (alignBase addr) x
  have hxAddr : (x - addr).toNat = (d + 2 ^ 64 - byteOff addr) % 2 ^ 64 := by
    have hsub : x - addr = BitVec.ofNat 64 d - BitVec.ofNat 64 (byteOff addr) := by
      calc x - addr
          = (alignBase addr + BitVec.ofNat 64 d) - addr := by rw [hxEq]
        _ = (alignBase addr + BitVec.ofNat 64 d) - (alignBase addr + BitVec.ofNat 64 (byteOff addr)) := by
            rw [alignBase_add_off addr]
        _ = BitVec.ofNat 64 d - BitVec.ofNat 64 (byteOff addr) := sub_add_same_base _ _ _
    rw [hsub]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64,
      Nat.mod_eq_of_lt (show byteOff addr < 2 ^ 64 by omega)]
    omega
  cases hstr : straddles (byteOff addr) w.bytes with
  | false =>
    have hle8 : byteOff addr + w.bytes ≤ 8 := by
      simpa [straddles, decide_eq_false_iff_not, Nat.not_lt] using hstr
    have hbase₁ : highBase (alignBase addr) (byteOff addr) w.bytes = alignBase addr := by
      simp [highBase, hstr]
    rw [hbase₁, read64_write64, mergeHi_not_straddles _ _ hstr, write64_idem, write64_apply, hdSub]
    by_cases hd8 : d < 8
    · rw [ite_eq_left hd8]
      change byteOf (mergeLo (M.read64 (alignBase addr)) val (byteOff addr) w.bytes) d = _
      rw [byteOf_mergeLo _ _ hoff hb0 hb8 hd8]
      by_cases hin : byteOff addr ≤ d ∧ d < byteOff addr + w.bytes
      · have hxa : (x - addr).toNat = d - byteOff addr := by rw [hxAddr]; omega
        rw [ite_eq_left hin, hxa, ite_eq_left (by omega)]
      · have hxa : ¬ ((x - addr).toNat < w.bytes) := by rw [hxAddr]; omega
        rw [ite_eq_right hin, ite_eq_right hxa, RvLift.Arx.byte_read64 M (alignBase addr) d hd8, ← hxEq]
    · have hxa : ¬ ((x - addr).toNat < w.bytes) := by rw [hxAddr]; omega
      rw [ite_eq_right hd8, ite_eq_right hxa]
  | true =>
    have hgt8 : byteOff addr + w.bytes > 8 := by simpa [straddles] using hstr
    have hbase₁ : highBase (alignBase addr) (byteOff addr) w.bytes = alignBase addr + 8#64 := by
      simp [highBase, hstr]
    have hal₁ : (alignBase addr + 8#64) &&& 7#64 = 0#64 := add8_aligned hal₀
    have hrd₁ : (M.write64 (alignBase addr)
        (mergeLo (M.read64 (alignBase addr)) val (byteOff addr) w.bytes)).read64
          (alignBase addr + 8#64) = M.read64 (alignBase addr + 8#64) :=
      RvLift.Arx.read64_write64_cell M _ hal₀ hal₁ (base_ne_add8 _)
    rw [hbase₁, hrd₁, write64_apply]
    have hxBase₁ : (x - (alignBase addr + 8#64)).toNat = (d + 2 ^ 64 - 8) % 2 ^ 64 := by
      have hsub : x - (alignBase addr + 8#64) = BitVec.ofNat 64 d - 8#64 := by
        rw [hxEq]
        exact sub_add_same_base (alignBase addr) (BitVec.ofNat 64 d) 8#64
      rw [hsub]
      have h8 : (8#64 : Word).toNat = 8 := rfl
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64, h8]
      omega
    rw [hxBase₁]
    by_cases hd8 : d < 8
    · have hnotHi : ¬ ((d + 2 ^ 64 - 8) % 2 ^ 64 < 8) := by omega
      rw [ite_eq_right hnotHi, write64_apply, hdSub, ite_eq_left hd8]
      change byteOf (mergeLo (M.read64 (alignBase addr)) val (byteOff addr) w.bytes) d = _
      rw [byteOf_mergeLo _ _ hoff hb0 hb8 hd8]
      by_cases hin : byteOff addr ≤ d ∧ d < byteOff addr + w.bytes
      · have hxa : (x - addr).toNat = d - byteOff addr := by rw [hxAddr]; omega
        rw [ite_eq_left hin, hxa, ite_eq_left (by omega)]
      · have hxa : ¬ ((x - addr).toNat < w.bytes) := by
          rw [hxAddr]
          by_cases hlt : d < byteOff addr
          · omega
          · exfalso; exact hin ⟨by omega, by omega⟩
        rw [ite_eq_right hin, ite_eq_right hxa, RvLift.Arx.byte_read64 M (alignBase addr) d hd8, ← hxEq]
    · by_cases hd16 : d < 16
      · have hhiLt : (d + 2 ^ 64 - 8) % 2 ^ 64 = d - 8 := by omega
        rw [hhiLt, ite_eq_left (by omega)]
        change byteOf (mergeHi (M.read64 (alignBase addr + 8#64)) val (byteOff addr) w.bytes) (d - 8) = _
        rw [byteOf_mergeHi_straddles _ _ hoff hb0 hb8 hstr (by omega)]
        by_cases hin : d - 8 < byteOff addr + w.bytes - 8
        · have hxa : (x - addr).toNat = 8 - byteOff addr + (d - 8) := by rw [hxAddr]; omega
          rw [ite_eq_left hin, hxa, ite_eq_left (by omega)]
        · have hxa : ¬ ((x - addr).toNat < w.bytes) := by rw [hxAddr]; omega
          have hAddrEq : alignBase addr + 8#64 + BitVec.ofNat 64 (d - 8) = x := by
            rw [hxEq, BitVec.add_assoc]
            apply congrArg (fun z => alignBase addr + z)
            apply BitVec.eq_of_toNat_eq
            have h8 : (8#64 : Word).toNat = 8 := rfl
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]
            omega
          rw [ite_eq_right hin, ite_eq_right hxa,
            RvLift.Arx.byte_read64 M (alignBase addr + 8#64) (d - 8) (by omega), hAddrEq]
      · have hnotHi : ¬ ((d + 2 ^ 64 - 8) % 2 ^ 64 < 8) := by omega
        have hxa : ¬ ((x - addr).toNat < w.bytes) := by rw [hxAddr]; omega
        rw [ite_eq_right hnotHi, write64_apply, hdSub, ite_eq_right hd8, ite_eq_right hxa]

/-- **Byte-Accurate Arbitrary-Alignment RV64 Store Soundness under `PortValid` (`byteStore_sound`)**:
When `pre ++ byteStoreOps addr w val rd₀ rd₁` is `PortValid e` (`MemTwist`), `rd₀` and `rd₁` are
constrained to the cell words immediately before each port, both accessed cells are valid writable `e.portKey`s,
and the resulting `portMem` equals `w.store (portMem e.imageByte pre) addr val` across all 2^64 bytes! -/
theorem byteStore_sound {e : Elf} {pre : List PW} (addr : Word) (w : SWidth) (val rd₀ rd₁ : Word)
    (hvalid : PortValid e (pre ++ byteStoreOps addr w val rd₀ rd₁)) :
    let M := portMem e.imageByte pre
    e.portKey (alignBase addr) = true ∧
    e.portKey (highBase (alignBase addr) (byteOff addr) w.bytes) = true ∧
    portMem e.imageByte (pre ++ byteStoreOps addr w val rd₀ rd₁) = w.store M addr val := by
  have hrun := (PortRun.append.1 (RvLift.Arx.portRun_of_valid hvalid)).2
  dsimp only [byteStoreOps, PortRun] at hrun
  obtain ⟨hok₀, _, hrd₀, hok₁, _, hrd₁, _⟩ := hrun
  refine ⟨hok₀, hok₁, ?_⟩
  rw [portMem_append]
  simp only [byteStoreOps, portMem, List.foldl_cons, List.foldl_nil, hrd₀, hrd₁]
  exact byteStore_mem_eq (portMem e.imageByte pre) addr w val

/-- Single-cell aligned store soundness when `byteOff addr + w.bytes ≤ 8` is statically known. -/
theorem byteStore1_sound {e : Elf} {pre : List PW} (addr : Word) (w : SWidth) (val rd₀ : Word)
    (hfit : byteOff addr + w.bytes ≤ 8)
    (hvalid : PortValid e (pre ++ [byteStoreOp1 addr w val rd₀])) :
    let M := portMem e.imageByte pre
    e.portKey (alignBase addr) = true ∧
    portMem e.imageByte (pre ++ [byteStoreOp1 addr w val rd₀]) = w.store M addr val := by
  have hrun := (PortRun.append.1 (RvLift.Arx.portRun_of_valid hvalid)).2
  dsimp only [byteStoreOp1, PortRun] at hrun
  obtain ⟨hok₀, _, hrd₀, _⟩ := hrun
  refine ⟨hok₀, ?_⟩
  have hstr : straddles (byteOff addr) w.bytes = false := by
    simp only [straddles, decide_eq_false_iff_not]; omega
  have hmem := byteStore_mem_eq (portMem e.imageByte pre) addr w val
  dsimp only at hmem
  have hbase₁ : highBase (alignBase addr) (byteOff addr) w.bytes = alignBase addr := by
    simp [highBase, hstr]
  rw [hbase₁, read64_write64, mergeHi_not_straddles _ _ hstr, write64_idem] at hmem
  rw [portMem_append]
  simpa only [byteStoreOp1, portMem, List.foldl_cons, List.foldl_nil, hrd₀] using hmem

/-! ## 7. `#tooth` Refuters -/

/-- **`#tooth` 1 (`tooth_unaligned_single_cell_truncates_straddle`)**:
Omitting the high cell `base₀ + 8#64` on a cross-8-byte straddling store (`sw` of `0xDEADBEEF` at
offset `6`, address `0x1006`) drops the upper 16 bits `0xDEAD` at `0x1008..0x1009`, disagreeing
with `SWidth.store` (`Mem.write32`). -/
#tooth tooth_unaligned_single_cell_truncates_straddle :
    let M0 : Mem := fun _ => 0#8
    let addr : Word := 0x1006#64
    let val : Word := 0xDEADBEEF#64
    let singleCell := M0.write64 (alignBase addr) (mergeLo (M0.read64 (alignBase addr)) val (byteOff addr) 4)
    singleCell.read32 addr ≠ (SWidth.sw.store M0 addr val).read32 addr := by
  decide

/-- **`#tooth` 2 (`tooth_nonstraddle_blind_plus8_hits_rom`)**:
An ELF with writable `.bss` `[0x200000, 0x201000)` (`PF_W = 2`) right below non-writable `.rodata`
`[0x201000, 0x201020)` (`flags = 4`, `PF_W = 0`): a non-straddling `sw` at `0x200FFC` (`off = 4, bytes = 4`)
has `e.portKey (alignBase 0x200FFC + 8) = false` (blind `+ 8` illegally hits `.rodata`!), whereas
`highBase` stays on `0x200FF8` where `e.portKey = true`. -/
def toothAdjacentRomElf : Elf where
  is64 := true
  entry := 0x201000
  segments :=
    [ { vaddr := 0x200000, data := .empty, memsz := 0x1000, flags := 2 },
      { vaddr := 0x201000, data := ByteArray.mk (Array.replicate 32 0xAA), memsz := 0x20, flags := 4 } ]

#tooth tooth_nonstraddle_blind_plus8_hits_rom :
    let e := toothAdjacentRomElf
    let addr : Word := 0x200FFC#64
    let base₀ := alignBase addr
    let off := byteOff addr
    straddles off SWidth.sw.bytes = false ∧
    e.portKey (highBase base₀ off SWidth.sw.bytes) = true ∧
    e.portKey (base₀ + 8#64) = false := by
  decide

#assert_std_axioms
  alignBase_aligned
  byteOff_lt
  alignBase_add_off
  highBase_aligned
  romCell_invariant_of_portValid
  elfRomTable_mem_spec
  byteLoad_sound
  byteLoad1_sound
  byteStore_mem_eq
  byteStore_sound
  byteStore1_sound
  tooth_unaligned_single_cell_truncates_straddle
  tooth_nonstraddle_blind_plus8_hits_rom

end RvLift.Cfg
