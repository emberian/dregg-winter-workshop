-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfWordSys
import PanZk.Zkvm.SbpfWordMem
import Dsig.Tactics.StdAxioms

/-!
# Copying, filling and comparing guest memory one aligned word at a time

The memory syscalls (`sysCopy`, `sysSet`, `sysCmp`) act on whole slices. The syscall regions of
the chiplet book do one chunk a lane: the bytes of the remaining range that lie in one aligned
word. This file has the lane's arithmetic on words (`chunkTake`, `chunkAt`, `window`, `putWord`,
`winDiff`), what one lane does to the bytes, and the loops: chunk by chunk, the slice's result.

A lane reads its source window before it writes. A copy goes forward when the source is not below
the destination and backward when it is, so that no lane reads a byte an earlier lane wrote.
-/

namespace PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

/-! ## The lane's arithmetic -/

/-- What is left of a copy, a fill (`src` unused) or a compare (`dst`, `src` the two operands). -/
structure Cur where
  dst : Word
  src : Word
  rem : Word
  deriving DecidableEq, Repr

/-- The number of bytes of the next chunk, `1..8` when `rem ≠ 0`: forward, up to the end of the
aligned word of `dst`; backward, down to the start of the aligned word of the last byte. -/
def chunkTake (back : Bool) (c : Cur) : Word :=
  let room := if back then ((c.dst + c.rem - 1#64) &&& 7#64) + 1#64 else 8#64 - (c.dst &&& 7#64)
  if c.rem < room then c.rem else room

/-- The chunk's offset in the remaining range. -/
def chunkAt (back : Bool) (c : Cur) : Word := if back then c.rem - chunkTake back c else 0#64

/-- The chunk's destination and source addresses. -/
def chunkDst (back : Bool) (c : Cur) : Word := c.dst + chunkAt back c
def chunkSrc (back : Bool) (c : Cur) : Word := c.src + chunkAt back c

/-- What the next lane has. -/
def Cur.next (back : Bool) (c : Cur) : Cur :=
  let t := chunkTake back c
  if back then ⟨c.dst, c.src, c.rem - t⟩ else ⟨c.dst + t, c.src + t, c.rem - t⟩

/-- The aligned word an address lies in, and the bit offset of the address in it. -/
def alignW (a : Word) : Word := a &&& ~~~7#64
def bitOff (a : Word) : Nat := 8 * (a &&& 7#64).toNat

/-- Ones in the low `t` bytes. -/
def byteMask (t : Word) : Word := BitVec.allOnes 64 >>> (64 - 8 * t.toNat)

/-- The eight bytes at `a`, from the aligned word of `a` and the one after it. -/
def window (lo hi a : Word) : Word := (lo >>> bitOff a) ||| (hi <<< (64 - bitOff a))

/-- The aligned word of `a` with `t` bytes of `v` put at `a`. -/
def putWord (old v a t : Word) : Word :=
  (old &&& ~~~(byteMask t <<< bitOff a)) ||| ((v &&& byteMask t) <<< bitOff a)

/-- A byte in all eight places. -/
def fillWord (w : Word) : Word :=
  let x := w &&& 0xFF#64
  let y := x ||| (x <<< 8)
  let z := y ||| (y <<< 16)
  z ||| (z <<< 32)

/-- The 32-bit difference of the first bytes two windows differ at, among the low `n`. -/
def winDiff (wa wb : Word) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 =>
    if wa.setWidth 8 ≠ wb.setWidth 8 then (wa.setWidth 8).setWidth 32 - (wb.setWidth 8).setWidth 32
    else winDiff (wa >>> 8) (wb >>> 8) n

/-! ## Lanes and loops -/

/-- The aligned word at `a`. -/
def wordAt (m : Bytes) (a : Word) : Word := readLE m (alignW a) 8

/-- The source window at `a`. The second word counts only where the chunk reaches it
(`window_mask`). -/
def windowAt (m : Bytes) (a : Word) : Word := window (wordAt m a) (readLE m (alignW a + 8#64) 8) a

/-- One lane's write of the low `chunkTake` bytes of `v`: the aligned word of the chunk replaced. -/
def putChunk (back : Bool) (m : Bytes) (c : Cur) (v : Word) : Bytes :=
  writeLE m (alignW (chunkDst back c)) 8
    (putWord (wordAt m (chunkDst back c)) v (chunkDst back c) (chunkTake back c))

/-- The copy loop within one memory, for at most `fuel` lanes. -/
def copyLoop (back : Bool) : Nat → Bytes → Cur → Bytes
  | 0, m, _ => m
  | fuel + 1, m, c =>
    if c.rem = 0#64 then m
    else copyLoop back fuel (putChunk back m c (windowAt m (chunkSrc back c))) (c.next back)

/-- The copy loop from bytes `src` the loop does not write (the arena). -/
def copyFromLoop (back : Bool) (src : Bytes) : Nat → Bytes → Cur → Bytes
  | 0, m, _ => m
  | fuel + 1, m, c =>
    if c.rem = 0#64 then m
    else copyFromLoop back src fuel (putChunk back m c (windowAt src (chunkSrc back c))) (c.next back)

/-- The fill loop with the word `v`. -/
def fillLoop (back : Bool) (v : Word) : Nat → Bytes → Cur → Bytes
  | 0, m, _ => m
  | fuel + 1, m, c =>
    if c.rem = 0#64 then m else fillLoop back v fuel (putChunk back m c v) (c.next back)

/-- The compare loop: the operands are `c.dst` in `ma` and `c.src` in `mb`, `d` the difference
latched so far. Chunks go forward, by the aligned words of `c.dst`. -/
def cmpLoop (ma mb : Bytes) : Nat → Cur → BitVec 32 → BitVec 32
  | 0, _, d => d
  | fuel + 1, c, d =>
    if c.rem = 0#64 then d
    else cmpLoop ma mb fuel (c.next false)
      (if d ≠ 0#32 then d
       else winDiff (windowAt ma c.dst) (windowAt mb c.src) (chunkTake false c).toNat)

/-! ## Words and bytes -/

theorem and7_toNat (a : Word) : (a &&& 7#64).toNat = a.toNat % 8 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

theorem alignW_add (a : Word) : alignW a + (a &&& 7#64) = a := by
  unfold alignW
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases a.getLsbD i <;> cases (7#64).getLsbD i <;> rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_zero]
    cases a.getLsbD i <;> cases (7#64).getLsbD i <;> rfl

theorem alignW_toNat (a : Word) : (alignW a).toNat = a.toNat - a.toNat % 8 := by
  have h := congrArg BitVec.toNat (alignW_add a)
  have hl := (alignW a).isLt
  have ha := a.isLt
  have h8 : (alignW a).toNat % 8 = 0 := by
    rw [← and7_toNat, alignW, BitVec.and_assoc]
    simp
  rw [BitVec.toNat_add, and7_toNat] at h
  omega

theorem getLsbD_byteMask {t : Word} (ht : t.toNat ≤ 8) (i : Nat) :
    (byteMask t).getLsbD i = decide (i < 8 * t.toNat) := by
  rw [byteMask, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  exact decide_eq_decide.mpr (by omega)

/-- The window at `a` is the eight bytes at `a`. -/
theorem windowAt_eq (m : Bytes) (a : Word) : windowAt m a = readLE m a 8 := by
  have hs : (a &&& 7#64).toNat < 8 := by rw [and7_toNat]; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [windowAt, window, wordAt, bitOff, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, getLsbD_readLE]
  have ha := alignW_add a
  have key : ∀ (x : Word) (k : Nat), x = BitVec.ofNat 64 k →
      k = (a &&& 7#64).toNat + i / 8 → alignW a + x = a + BitVec.ofNat 64 (i / 8) := by
    intro x k hx hk
    rw [hx, hk, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc, ha]
  have e3 : i < 8 * 8 := by omega
  by_cases h : i < 64 - 8 * (a &&& 7#64).toNat
  · have e1 : 8 * (a &&& 7#64).toNat + i < 64 := by omega
    have e2 : (8 * (a &&& 7#64).toNat + i) % 8 = i % 8 := by omega
    have e4 : 8 * (a &&& 7#64).toNat + i < 8 * 8 := by omega
    rw [key _ _ rfl (by omega)]
    simp only [h, hi, e1, e2, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
      Bool.or_false]
  · have e1 : ¬ 8 * (a &&& 7#64).toNat + i < 64 := by omega
    have e2 : (i - (64 - 8 * (a &&& 7#64).toNat)) % 8 = i % 8 := by omega
    have e4 : i - (64 - 8 * (a &&& 7#64).toNat) < 8 * 8 := by omega
    have e5 : i - (64 - 8 * (a &&& 7#64).toNat) < 64 := by omega
    rw [BitVec.add_assoc (alignW a) 8#64,
      key (8#64 + _) (8 + (i - (64 - 8 * (a &&& 7#64).toNat)) / 8) (by rw [BitVec.ofNat_add])
        (by omega)]
    simp only [h, hi, e1, e2, e4, decide_true, decide_false, Bool.not_false, Bool.and_true,
      Bool.true_and, Bool.false_and, Bool.false_or]

/-- Where the chunk lies in one source word, the second word does not matter. -/
theorem window_mask (lo hi hi' a t : Word) (h : (a &&& 7#64).toNat + t.toNat ≤ 8) :
    window lo hi a &&& byteMask t = window lo hi' a &&& byteMask t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [window, bitOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    getLsbD_byteMask (show t.toNat ≤ 8 by omega)]
  by_cases h1 : i < 8 * t.toNat
  · have h2 : i < 64 - 8 * (a &&& 7#64).toNat := by omega
    simp only [h2, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
  · simp only [h1, decide_false, Bool.and_false]

/-- The window as the load region computes it: the two words spliced, then rotated. -/
theorem window_eq_rotate (lo up a : Word) :
    window lo up a =
      (up ^^^ ((BitVec.allOnes 64 <<< bitOff a) &&& (lo ^^^ up))).rotateRight (bitOff a) := by
  have hs : (a &&& 7#64).toNat < 8 := by rw [and7_toNat]; omega
  have hb : bitOff a < 64 := by unfold bitOff; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hb]
  simp only [window, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]
  by_cases h : i < 64 - bitOff a
  · have e1 : bitOff a + i < 64 := by omega
    have e2 : ¬ bitOff a + i < bitOff a := by omega
    have e3 : bitOff a + i - bitOff a < 64 := by omega
    simp only [h, hi, e1, e2, e3, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and, ↓reduceIte]
    cases lo.getLsbD (bitOff a + i) <;> cases up.getLsbD (bitOff a + i) <;> rfl
  · have e1 : lo.getLsbD (bitOff a + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have e2 : i - (64 - bitOff a) < bitOff a := by omega
    have e3 : i - (64 - bitOff a) < 64 := by omega
    simp only [h, hi, e1, e2, e3, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.false_and, Bool.false_or, Bool.true_and, Bool.xor_false, ↓reduceIte]

theorem getLsbD_putWord (old v a t : Word) (h : (a &&& 7#64).toNat + t.toNat ≤ 8) {i : Nat}
    (hi : i < 64) : (putWord old v a t).getLsbD i =
      if bitOff a ≤ i ∧ i < bitOff a + 8 * t.toNat then v.getLsbD (i - bitOff a)
      else old.getLsbD i := by
  have ht : t.toNat ≤ 8 := by omega
  simp only [putWord, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, getLsbD_byteMask ht, hi, decide_true, Bool.true_and]
  by_cases h1 : i < bitOff a
  · have h2 : ¬ (bitOff a ≤ i ∧ i < bitOff a + 8 * t.toNat) := by omega
    simp only [h1, h2, decide_true, Bool.not_true, Bool.false_and, Bool.not_false, Bool.and_true,
      Bool.or_false, ↓reduceIte]
  · by_cases h3 : i < bitOff a + 8 * t.toNat
    · have h2 : bitOff a ≤ i ∧ i < bitOff a + 8 * t.toNat := by omega
      have h4 : i - bitOff a < 8 * t.toNat := by omega
      simp only [h1, h2, h4, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_or, and_self, ↓reduceIte]
    · have h2 : ¬ (bitOff a ≤ i ∧ i < bitOff a + 8 * t.toNat) := by omega
      have h4 : ¬ i - bitOff a < 8 * t.toNat := by omega
      simp only [h1, h2, h4, decide_false, Bool.not_false, Bool.and_false, Bool.and_true,
        Bool.or_false, ↓reduceIte]

/-- The replaced word as the store region computes it: the masked difference, rotated back. -/
theorem putWord_eq_rotate (old v a t : Word) (h : (a &&& 7#64).toNat + t.toNat ≤ 8) :
    putWord old v a t =
      old ^^^ (((old.rotateRight (bitOff a)) ^^^ v) &&& byteMask t).rotateLeft (bitOff a) := by
  by_cases h0 : t.toNat = 0
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hz : byteMask t = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j _
      rw [getLsbD_byteMask (by omega), h0]
      simp
    have h2 : ¬ (bitOff a ≤ i ∧ i < bitOff a + 8 * t.toNat) := by omega
    rw [getLsbD_putWord _ _ _ _ h hi, hz]
    simp only [h2, ↓reduceIte, BitVec.and_zero, BitVec.getLsbD_xor, BitVec.getLsbD_rotateLeft,
      BitVec.getLsbD_zero, Bool.and_false, ite_self, Bool.xor_false]
  have hb : bitOff a + 8 * t.toNat ≤ 64 := by unfold bitOff; omega
  have hb' : bitOff a < 64 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_putWord _ _ _ _ h hi, BitVec.getLsbD_xor, BitVec.getLsbD_rotateLeft,
    Nat.mod_eq_of_lt hb']
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight,
    Nat.mod_eq_of_lt hb', getLsbD_byteMask (show t.toNat ≤ 8 by omega)]
  by_cases h1 : i < bitOff a
  · have h2 : ¬ (bitOff a ≤ i ∧ i < bitOff a + 8 * t.toNat) := by omega
    have h3 : ¬ 64 - bitOff a + i < 8 * t.toNat := by omega
    simp only [h1, h2, h3, ↓reduceIte, decide_false, Bool.and_false, Bool.xor_false]
  · by_cases h4 : i < bitOff a + 8 * t.toNat
    · have h2 : bitOff a ≤ i ∧ i < bitOff a + 8 * t.toNat := by omega
      have h3 : i - bitOff a < 8 * t.toNat := by omega
      have h5 : i - bitOff a < 64 - bitOff a := by omega
      have h6 : bitOff a + (i - bitOff a) = i := by omega
      simp only [h1, h2, h3, h5, h6, hi, and_self, ↓reduceIte, decide_true, Bool.true_and,
        Bool.and_true]
      cases old.getLsbD i <;> cases v.getLsbD (i - bitOff a) <;> rfl
    · have h2 : ¬ (bitOff a ≤ i ∧ i < bitOff a + 8 * t.toNat) := by omega
      have h3 : ¬ i - bitOff a < 8 * t.toNat := by omega
      simp only [h1, h2, h3, ↓reduceIte, decide_false, Bool.and_false, Bool.xor_false]

/-- Replacing bytes in their aligned word writes those bytes and no other. -/
theorem writeLE_putWord (m : Bytes) (v a t : Word) (h : (a &&& 7#64).toNat + t.toNat ≤ 8) :
    writeLE m (alignW a) 8 (putWord (wordAt m a) v a t) = writeLE m a t.toNat v := by
  funext x
  have hA := alignW_toNat a
  have h7 := and7_toNat a
  have hx := x.isLt
  have ha := a.isLt
  have ho : (x - alignW a).toNat = (2 ^ 64 - (alignW a).toNat + x.toNat) % 2 ^ 64 :=
    BitVec.toNat_sub ..
  have hq : (x - a).toNat = (2 ^ 64 - a.toNat + x.toNat) % 2 ^ 64 := BitVec.toNat_sub ..
  by_cases h8 : (x - alignW a).toNat < 8
  · have hmx : m x = m (alignW a + BitVec.ofNat 64 (x - alignW a).toNat) := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    by_cases hc : (x - a).toNat < t.toNat
    · have e : (x - alignW a).toNat = (a &&& 7#64).toNat + (x - a).toNat := by omega
      simp only [writeLE, h8, hc, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have h1 : bitOff a ≤ 8 * (x - alignW a).toNat + j ∧
          8 * (x - alignW a).toNat + j < bitOff a + 8 * t.toNat := by unfold bitOff; omega
      have h2 : 8 * (x - alignW a).toNat + j - bitOff a = 8 * (x - a).toNat + j := by
        unfold bitOff; omega
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        getLsbD_putWord _ _ _ _ h (show 8 * (x - alignW a).toNat + j < 64 by omega), h1, h2,
        and_self, ↓reduceIte]
    · simp only [writeLE, h8, hc, ↓reduceIte]
      rw [hmx]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have h1 : ¬ (bitOff a ≤ 8 * (x - alignW a).toNat + j ∧
          8 * (x - alignW a).toNat + j < bitOff a + 8 * t.toNat) := by unfold bitOff; omega
      have h2 : 8 * (x - alignW a).toNat + j < 64 := by omega
      have h3 : (8 * (x - alignW a).toNat + j) / 8 = (x - alignW a).toNat := by omega
      have h4 : (8 * (x - alignW a).toNat + j) % 8 = j := by omega
      have h5 : 8 * (x - alignW a).toNat + j < 8 * 8 := by omega
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_putWord _ _ _ _ h h2,
        h1, ↓reduceIte, wordAt, getLsbD_readLE, h2, h3, h4, hj, decide_true, Bool.true_and]
  · have hc : ¬ (x - a).toNat < t.toNat := by omega
    simp only [writeLE, h8, hc, ↓reduceIte]

/-- `n` bytes from `s` in `rd` put at `d` in `m`. -/
def blit (m rd : Bytes) (d s : Word) (n : Nat) : Bytes := fun a =>
  if (a - d).toNat < n then rd (s + (a - d)) else m a

theorem writeBytes_readBytes (m rd : Bytes) (d s : Word) (n : Nat) :
    writeBytes m d (readBytes rd s n) = blit m rd d s n := by
  funext a
  simp only [writeBytes, readBytes, blit, List.getElem?_map]
  by_cases h : (a - d).toNat < n
  · simp only [h, List.getElem?_range h, Option.map_some, ↓reduceIte, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
    simp only [h, Option.map_none, ↓reduceIte]

theorem writeLE_readLE (m rd : Bytes) (d s : Word) {t : Nat} (ht : t ≤ 8) :
    writeLE m d t (readLE rd s 8) = blit m rd d s t := by
  funext a
  by_cases h : (a - d).toNat < t
  · simp only [writeLE, blit, h, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h1 : 8 * (a - d).toNat + j < 64 := by omega
    have h2 : 8 * (a - d).toNat + j < 8 * 8 := by omega
    have h3 : (8 * (a - d).toNat + j) / 8 = (a - d).toNat := by omega
    have h4 : (8 * (a - d).toNat + j) % 8 = j := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_readLE, h1, h3, h4,
      hj, decide_true, Bool.true_and, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [writeLE, blit, h, ↓reduceIte]

/-! ## One lane -/

theorem sub_add_sub (a d x : Word) : a - (d + x) = a - d - x := by bv_omega

/-- The offset of `a` from `d + x`, by its offset from `d`. -/
theorem sub_add_toNat (a d x : Word) :
    (x.toNat ≤ (a - d).toNat → (a - (d + x)).toNat = (a - d).toNat - x.toNat) ∧
    ((a - d).toNat < x.toNat → (a - (d + x)).toNat = 2 ^ 64 + (a - d).toNat - x.toNat) := by
  have h1 := (a - d).isLt
  have h2 := x.isLt
  rw [sub_add_sub, BitVec.toNat_sub (a - d) x]
  omega

theorem shift_sub (a d s x : Word) : s + x + (a - (d + x)) = s + (a - d) := by
  rw [sub_add_sub, BitVec.add_assoc, BitVec.add_comm x, BitVec.sub_add_cancel]

/-- The chunk in numbers. The hypothesis is that the destination range does not pass `2^64`. -/
theorem chunk_spec (back : Bool) {c : Cur} (h0 : c.rem ≠ 0#64)
    (hd : c.dst.toNat + c.rem.toNat ≤ 2 ^ 64) :
    0 < (chunkTake back c).toNat ∧ (chunkTake back c).toNat ≤ 8 ∧
      (chunkTake back c).toNat ≤ c.rem.toNat ∧
      (chunkAt back c).toNat = (if back then c.rem.toNat - (chunkTake back c).toNat else 0) ∧
      (chunkDst back c &&& 7#64).toNat + (chunkTake back c).toNat ≤ 8 ∧
      (c.next back).rem.toNat = c.rem.toNat - (chunkTake back c).toNat := by
  have h0' : 0 < c.rem.toNat := Nat.pos_of_ne_zero fun e => h0 (BitVec.eq_of_toNat_eq e)
  have hrl := c.rem.isLt
  have hdl := c.dst.isLt
  have sub : ∀ t : Word, t.toNat ≤ c.rem.toNat → (c.rem - t).toNat = c.rem.toNat - t.toNat :=
    fun t h => BitVec.toNat_sub_of_le h
  cases back
  · have hroom : (8#64 - (c.dst &&& 7#64)).toNat = 8 - c.dst.toNat % 8 := by
      rw [BitVec.toNat_sub, and7_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    have ht : (chunkTake false c).toNat = min c.rem.toNat (8 - c.dst.toNat % 8) := by
      simp only [chunkTake, Bool.false_eq_true, ↓reduceIte, BitVec.lt_def]
      split <;> omega
    have hn : (c.next false).rem = c.rem - chunkTake false c := rfl
    have ha : chunkDst false c = c.dst := BitVec.add_zero _
    rw [hn, sub _ (by omega), ha, and7_toNat]
    refine ⟨by omega, by omega, by omega, rfl, by omega, rfl⟩
  · have hroom : (((c.dst + c.rem - 1#64) &&& 7#64) + 1#64).toNat =
        (c.dst.toNat + c.rem.toNat - 1) % 8 + 1 := by
      rw [BitVec.toNat_add, and7_toNat, BitVec.toNat_sub, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    have ht : (chunkTake true c).toNat =
        min c.rem.toNat ((c.dst.toNat + c.rem.toNat - 1) % 8 + 1) := by
      simp only [chunkTake, ↓reduceIte, BitVec.lt_def]
      split <;> omega
    have hn : (c.next true).rem = c.rem - chunkTake true c := rfl
    have ha : (chunkAt true c).toNat = c.rem.toNat - (chunkTake true c).toNat := by
      simp only [chunkAt, ↓reduceIte]
      exact sub _ (by omega)
    rw [hn, sub _ (by omega), and7_toNat, chunkDst, BitVec.toNat_add, ha]
    refine ⟨by omega, by omega, by omega, rfl, by omega, rfl⟩

/-- A lane's write of a source window copies the chunk. -/
theorem putChunk_window (back : Bool) (m rd : Bytes) {c : Cur} (h0 : c.rem ≠ 0#64)
    (hd : c.dst.toNat + c.rem.toNat ≤ 2 ^ 64) :
    putChunk back m c (windowAt rd (chunkSrc back c)) =
      blit m rd (chunkDst back c) (chunkSrc back c) (chunkTake back c).toNat := by
  obtain ⟨_, h8, _, _, h7, _⟩ := chunk_spec back h0 hd
  rw [putChunk, writeLE_putWord _ _ _ _ h7, windowAt_eq, writeLE_readLE _ _ _ _ h8]

/-- Only the chunk's bytes of the written word count. -/
theorem putChunk_congr (back : Bool) (m : Bytes) (c : Cur) {v v' : Word}
    (h : v &&& byteMask (chunkTake back c) = v' &&& byteMask (chunkTake back c)) :
    putChunk back m c v = putChunk back m c v' := by
  simp only [putChunk, putWord, h]

/-- The next lane's range does not pass `2^64` either. -/
theorem next_fits (back : Bool) {c : Cur} (h0 : c.rem ≠ 0#64)
    (hd : c.dst.toNat + c.rem.toNat ≤ 2 ^ 64) :
    (c.next back).dst.toNat + (c.next back).rem.toNat ≤ 2 ^ 64 := by
  obtain ⟨h1, _, h3, _, _, h6⟩ := chunk_spec back h0 hd
  rw [h6]
  cases back
  · show (c.dst + chunkTake false c).toNat + _ ≤ _
    rw [BitVec.toNat_add]
    omega
  · show c.dst.toNat + _ ≤ _
    omega

/-- **One lane of a copy from bytes the loop does not write**: what is left after the lane, done
at once, is what was left before it, done at once. -/
theorem copyFrom_step (back : Bool) (m rd : Bytes) {c : Cur} (h0 : c.rem ≠ 0#64)
    (hd : c.dst.toNat + c.rem.toNat ≤ 2 ^ 64) :
    blit (putChunk back m c (windowAt rd (chunkSrc back c))) rd (c.next back).dst (c.next back).src
        (c.next back).rem.toNat = blit m rd c.dst c.src c.rem.toNat := by
  obtain ⟨h1, _, h3, h4, _, h6⟩ := chunk_spec back h0 hd
  rw [putChunk_window back m rd h0 hd, h6]
  funext a
  have hrl := c.rem.isLt
  have hol := (a - c.dst).isLt
  have hcd := sub_add_toNat a c.dst (chunkAt back c)
  have hsrc : chunkSrc back c + (a - chunkDst back c) = c.src + (a - c.dst) := shift_sub ..
  cases back
  · have hn := sub_add_toNat a c.dst (chunkTake false c)
    have hs2 : (c.next false).src + (a - (c.next false).dst) = c.src + (a - c.dst) := shift_sub ..
    simp only [Bool.false_eq_true, ↓reduceIte] at h4
    rw [h4] at hcd
    rw [show c.dst + chunkTake false c = (c.next false).dst from rfl] at hn
    rw [show c.dst + chunkAt false c = chunkDst false c from rfl] at hcd
    simp only [blit, hs2, hsrc]
    by_cases k1 : (a - c.dst).toNat < c.rem.toNat
    · by_cases k2 : (a - c.dst).toNat < (chunkTake false c).toNat
      · have e1 : ¬ (a - (c.next false).dst).toNat < c.rem.toNat - (chunkTake false c).toNat := by
          omega
        have e2 : (a - chunkDst false c).toNat < (chunkTake false c).toNat := by omega
        simp only [k1, e1, e2, ↓reduceIte]
      · have e1 : (a - (c.next false).dst).toNat < c.rem.toNat - (chunkTake false c).toNat := by
          omega
        simp only [k1, e1, ↓reduceIte]
    · have e1 : ¬ (a - (c.next false).dst).toNat < c.rem.toNat - (chunkTake false c).toNat := by
        omega
      have e2 : ¬ (a - chunkDst false c).toNat < (chunkTake false c).toNat := by omega
      simp only [k1, e1, e2, ↓reduceIte]
  · have hn : (c.next true).dst = c.dst := rfl
    have hs2 : (c.next true).src = c.src := rfl
    simp only [↓reduceIte] at h4
    rw [h4, show c.dst + chunkAt true c = chunkDst true c from rfl] at hcd
    simp only [blit, hn, hs2, hsrc]
    by_cases k1 : (a - c.dst).toNat < c.rem.toNat - (chunkTake true c).toNat
    · have e1 : (a - c.dst).toNat < c.rem.toNat := by omega
      simp only [k1, e1, ↓reduceIte]
    · by_cases k2 : (a - c.dst).toNat < c.rem.toNat
      · have e2 : (a - chunkDst true c).toNat < (chunkTake true c).toNat := by omega
        simp only [k1, k2, e2, ↓reduceIte]
      · have e2 : ¬ (a - chunkDst true c).toNat < (chunkTake true c).toNat := by omega
        simp only [k1, k2, e2, ↓reduceIte]

/-- When a copy within one memory may run in the given direction: neither range passes `2^64`, and
forward the source is not below the destination, backward it is; or the ranges are apart. -/
structure CopyOk (back : Bool) (c : Cur) : Prop where
  dst : c.dst.toNat + c.rem.toNat ≤ 2 ^ 64
  src : c.src.toNat + c.rem.toNat ≤ 2 ^ 64
  order : if back then c.src.toNat < c.dst.toNat ∨ c.dst.toNat + c.rem.toNat ≤ c.src.toNat
    else c.dst.toNat ≤ c.src.toNat ∨ c.src.toNat + c.rem.toNat ≤ c.dst.toNat

theorem CopyOk.next {back : Bool} {c : Cur} (h : CopyOk back c) (h0 : c.rem ≠ 0#64) :
    CopyOk back (c.next back) := by
  have hd := h.dst
  have hs := h.src
  have ho := h.order
  obtain ⟨h1, _, h3, _, _, h6⟩ := chunk_spec back h0 hd
  have hrl := c.rem.isLt
  cases back
  · simp only [Bool.false_eq_true, ↓reduceIte] at ho
    have e1 : (c.next false).dst.toNat = (c.dst.toNat + (chunkTake false c).toNat) % 2 ^ 64 :=
      BitVec.toNat_add ..
    have e2 : (c.next false).src.toNat = (c.src.toNat + (chunkTake false c).toNat) % 2 ^ 64 :=
      BitVec.toNat_add ..
    by_cases hz : (c.next false).rem.toNat = 0
    · refine ⟨by omega, by omega, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · refine ⟨by omega, by omega, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  · simp only [↓reduceIte] at ho
    have e1 : (c.next true).dst = c.dst := rfl
    have e2 : (c.next true).src = c.src := rfl
    refine ⟨by rw [e1]; omega, by rw [e2]; omega, ?_⟩
    simp only [↓reduceIte, e1, e2]
    omega

/-- **One lane of a copy within one memory.** The later lanes read what was there before this
one: the rest of the copy after the lane is the whole copy before it. -/
theorem copy_step (back : Bool) (m : Bytes) {c : Cur} (h0 : c.rem ≠ 0#64) (h : CopyOk back c) :
    let m1 := putChunk back m c (windowAt m (chunkSrc back c))
    blit m1 m1 (c.next back).dst (c.next back).src (c.next back).rem.toNat =
      blit m m c.dst c.src c.rem.toNat := by
  intro m1
  have hd := h.dst
  have hs := h.src
  have ho := h.order
  rw [← copyFrom_step back m m h0 hd]
  obtain ⟨h1, _, h3, h4, _, h6⟩ := chunk_spec back h0 hd
  have hm : m1 = blit m m (chunkDst back c) (chunkSrc back c) (chunkTake back c).toNat :=
    putChunk_window back m m h0 hd
  funext a
  show (if _ then _ else _) = (if _ then _ else _)
  by_cases k : (a - (c.next back).dst).toNat < (c.next back).rem.toNat
  · simp only [k, ↓reduceIte]
    rw [hm]
    have ha := a.isLt
    have hdl := c.dst.isLt
    have hsl := c.src.isLt
    have hrl := c.rem.isLt
    generalize hx : (c.next back).src + (a - (c.next back).dst) = x
    have hxn := congrArg BitVec.toNat hx
    rw [BitVec.toNat_add] at hxn
    have far : ¬ (x - chunkDst back c).toNat < (chunkTake back c).toNat := by
      rw [BitVec.toNat_sub, chunkDst, BitVec.toNat_add, h4]
      cases back
      · simp only [Bool.false_eq_true, ↓reduceIte] at ho ⊢
        have e2 : (c.next false).src.toNat = (c.src.toNat + (chunkTake false c).toNat) % 2 ^ 64 :=
          BitVec.toNat_add ..
        omega
      · simp only [↓reduceIte] at ho ⊢
        have e2 : (c.next true).src = c.src := rfl
        rw [e2] at hxn
        omega
    simp only [blit, far, ↓reduceIte]
  · simp only [k, ↓reduceIte]
    rfl

/-! ## The loops -/

theorem blit_zero (m rd : Bytes) (d s : Word) : blit m rd d s 0 = m := by
  funext a
  simp only [blit, Nat.not_lt_zero, ↓reduceIte]

/-- **The copy loop from bytes it does not write** (the arena), in either direction. -/
theorem copyFromLoop_eq (back : Bool) (rd : Bytes) : ∀ (fuel : Nat) (m : Bytes) (c : Cur),
    c.rem.toNat ≤ fuel → c.dst.toNat + c.rem.toNat ≤ 2 ^ 64 →
    copyFromLoop back rd fuel m c =
      writeBytes m c.dst (readBytes rd c.src c.rem.toNat) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m c hf _
    rw [writeBytes_readBytes, Nat.le_zero.mp hf, blit_zero]
    rfl
  | succ fuel ih =>
    intro m c hf hd
    unfold copyFromLoop
    by_cases h0 : c.rem = 0#64
    · simp only [h0, ↓reduceIte, writeBytes_readBytes]
      exact (blit_zero ..).symm
    · obtain ⟨h1, _, h3, _, _, h6⟩ := chunk_spec back h0 hd
      simp only [h0, ↓reduceIte]
      rw [ih _ _ (by omega) (next_fits back h0 hd), writeBytes_readBytes, writeBytes_readBytes,
        copyFrom_step back m rd h0 hd]

/-- **The copy loop within one memory**: the source as it was before the loop, at the
destination. -/
theorem copyLoop_eq (back : Bool) : ∀ (fuel : Nat) (m : Bytes) (c : Cur),
    c.rem.toNat ≤ fuel → CopyOk back c →
    copyLoop back fuel m c = writeBytes m c.dst (readBytes m c.src c.rem.toNat) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m c hf _
    rw [writeBytes_readBytes, Nat.le_zero.mp hf, blit_zero]
    rfl
  | succ fuel ih =>
    intro m c hf h
    unfold copyLoop
    by_cases h0 : c.rem = 0#64
    · simp only [h0, ↓reduceIte, writeBytes_readBytes]
      exact (blit_zero ..).symm
    · obtain ⟨h1, _, h3, _, _, h6⟩ := chunk_spec back h0 h.dst
      simp only [h0, ↓reduceIte]
      rw [ih _ _ (by omega) (h.next h0), writeBytes_readBytes, writeBytes_readBytes]
      exact copy_step back m h0 h

theorem readBytes_const (b : BitVec 8) (a : Word) (n : Nat) :
    readBytes (fun _ => b) a n = List.replicate n b := by
  simp [readBytes, List.map_const']

/-- A word whose low `k` bits repeat a byte, joined with itself moved up by `k`. -/
theorem double_bits {u : Word} {f : Nat → Bool} {k : Nat} (hk : k % 8 = 0)
    (hu : ∀ j, j < 64 → u.getLsbD j = (decide (j < k) && f (j % 8))) (j : Nat) (hj : j < 64) :
    (u ||| (u <<< k)).getLsbD j = (decide (j < 2 * k) && f (j % 8)) := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hu j hj, hu (j - k) (by omega)]
  by_cases h1 : j < k
  · have h2 : j < 2 * k := by omega
    simp only [h1, h2, decide_true, Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_and,
      Bool.or_false]
  · have h3 : (j - k) % 8 = j % 8 := by omega
    have h4 : (j - k < k) = (j < 2 * k) := by apply propext; omega
    simp only [h1, h3, h4, hj, decide_true, decide_false, Bool.true_and, Bool.not_false,
      Bool.false_and, Bool.false_or]

/-- The fill word is any window of a memory that holds the byte everywhere. -/
theorem fillWord_eq (w a : Word) : fillWord w = windowAt (fun _ => w.setWidth 8) a := by
  rw [windowAt_eq]
  have hx : ∀ j, j < 64 → (w &&& 0xFF#64).getLsbD j = (decide (j < 8) && w.getLsbD (j % 8)) := by
    intro j _
    rw [BitVec.getLsbD_and, show (0xFF#64 : Word) = BitVec.allOnes 64 >>> 56 by decide,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
    by_cases h : j < 8
    · have h1 : 56 + j < 64 := by omega
      simp only [h, h1, Nat.mod_eq_of_lt h, decide_true, Bool.true_and, Bool.and_true]
    · have h1 : ¬ 56 + j < 64 := by omega
      simp only [h, h1, decide_false, Bool.false_and, Bool.and_false]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  refine (double_bits (k := 32) rfl (double_bits (k := 16) rfl (double_bits (k := 8) rfl hx))
    i hi).trans ?_
  have h1 : i < 2 * 32 := by omega
  have h2 : i < 8 * 8 := by omega
  have h3 : i % 8 < 8 := by omega
  rw [getLsbD_readLE, BitVec.getLsbD_setWidth]
  simp only [hi, h3, decide_true, Bool.true_and]

/-- One lane of a fill. -/
theorem fill_step (back : Bool) (m : Bytes) (w : Word) {c : Cur} (h0 : c.rem ≠ 0#64)
    (hd : c.dst.toNat + c.rem.toNat ≤ 2 ^ 64) :
    writeBytes (putChunk back m c (fillWord w)) (c.next back).dst
        (List.replicate (c.next back).rem.toNat (w.setWidth 8)) =
      writeBytes m c.dst (List.replicate c.rem.toNat (w.setWidth 8)) := by
  rw [← readBytes_const _ (c.next back).src, ← readBytes_const _ c.src, writeBytes_readBytes,
    writeBytes_readBytes, fillWord_eq w (chunkSrc back c), copyFrom_step back m _ h0 hd]

/-- **The fill loop.** -/
theorem fillLoop_eq (back : Bool) (w : Word) : ∀ (fuel : Nat) (m : Bytes) (c : Cur),
    c.rem.toNat ≤ fuel → c.dst.toNat + c.rem.toNat ≤ 2 ^ 64 →
    fillLoop back (fillWord w) fuel m c =
      writeBytes m c.dst (List.replicate c.rem.toNat (w.setWidth 8)) := by
  intro fuel
  induction fuel with
  | zero => intro m c hf _; rw [Nat.le_zero.mp hf]; rfl
  | succ fuel ih =>
    intro m c hf hd
    unfold fillLoop
    by_cases h0 : c.rem = 0#64
    · simp only [h0, ↓reduceIte]; rfl
    · obtain ⟨h1, _, h3, _, _, h6⟩ := chunk_spec back h0 hd
      simp only [h0, ↓reduceIte]
      rw [ih _ _ (by omega) (next_fits back h0 hd), fill_step back m w h0 hd]

/-! ## Comparison -/

theorem readBytes_succ (m : Bytes) (a : Word) (n : Nat) :
    readBytes m a (n + 1) = m a :: readBytes m (a + 1#64) n := by
  simp only [readBytes, List.range_succ_eq_map, List.map_cons, List.map_map, BitVec.add_zero]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]

theorem readBytes_add (m : Bytes) (t r : Nat) : ∀ a : Word,
    readBytes m a (t + r) = readBytes m a t ++ readBytes m (a + BitVec.ofNat 64 t) r := by
  induction t with
  | zero => intro a; rw [Nat.zero_add, BitVec.add_zero]; rfl
  | succ t ih =>
    intro a
    rw [Nat.add_right_comm, readBytes_succ, readBytes_succ, ih, List.cons_append,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 t]

theorem readBytes_length (m : Bytes) (a : Word) (n : Nat) : (readBytes m a n).length = n := by
  simp only [readBytes, List.length_map, List.length_range]

/-- The bytes at `va` of a memory, seen from `base` (the arena's byte offsets). -/
theorem readBytes_from (m : Bytes) (base va : Word) (n : Nat) :
    readBytes (fun o => m (base + o)) (va - base) n = readBytes m va n := by
  simp only [readBytes]
  apply List.map_congr_left
  intro k _
  rw [← BitVec.add_assoc, BitVec.add_comm base, BitVec.sub_add_cancel]

/-- The first difference of two lists in two parts: the first part's, or the second's if the first
parts agree. -/
theorem cmpDiff_append : ∀ (a b c d : ByteList), a.length = b.length →
    cmpDiff (a ++ c) (b ++ d) = if cmpDiff a b ≠ 0#32 then cmpDiff a b else cmpDiff c d
  | [], [], _, _, _ => by simp [cmpDiff]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: a, y :: b, c, d, h => by
    simp only [List.cons_append, cmpDiff]
    by_cases e : x = y
    · simp only [e, ne_eq, not_true_eq_false, ↓reduceIte]
      exact cmpDiff_append a b c d (by simpa using h)
    · have hne : x.setWidth 32 - y.setWidth 32 ≠ 0#32 := by
        intro h0
        apply e
        have hx := x.isLt
        have hy := y.isLt
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        exact BitVec.eq_of_toNat_eq (by omega)
      simp only [e, hne, ne_eq, not_false_eq_true, ↓reduceIte]

theorem readLE_low (m : Bytes) (a : Word) (k : Nat) :
    (readLE m a (k + 1)).setWidth 8 = m a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : i < 64 := by omega
  have h2 : i < 8 * (k + 1) := by omega
  have h3 : i / 8 = 0 := by omega
  have h4 : i % 8 = i := by omega
  simp only [BitVec.getLsbD_setWidth, getLsbD_readLE, hi, h1, h2, h3, h4, decide_true,
    Bool.true_and, BitVec.add_zero]

theorem readLE_high (m : Bytes) (a : Word) {k : Nat} (hk : k < 8) :
    readLE m a (k + 1) >>> 8 = readLE m (a + 1#64) k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, getLsbD_readLE, getLsbD_readLE]
  by_cases h : i < 8 * k
  · have h1 : 8 + i < 64 := by omega
    have h2 : 8 + i < 8 * (k + 1) := by omega
    have h3 : (8 + i) / 8 = 1 + i / 8 := by omega
    have h4 : (8 + i) % 8 = i % 8 := by omega
    simp only [h, hi, h1, h2, h3, h4, decide_true, Bool.true_and, BitVec.ofNat_add,
      BitVec.add_assoc]
  · have h2 : ¬ 8 + i < 8 * (k + 1) := by omega
    simp only [h, h2, decide_false, Bool.and_false, Bool.false_and]

theorem winDiff_readLE (ma mb : Bytes) : ∀ (n k : Nat) (a b : Word), n ≤ k → k ≤ 8 →
    winDiff (readLE ma a k) (readLE mb b k) n = cmpDiff (readBytes ma a n) (readBytes mb b n) := by
  intro n
  induction n with
  | zero => intro k a b _ _; rfl
  | succ n ih =>
    intro k a b h1 h2
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [winDiff, readBytes_succ, cmpDiff, readLE_low, readLE_high _ _ (show k < 8 by omega)]
    rw [ih k _ _ (by omega) (by omega)]

/-- The windows' first difference is at byte `j` when the bytes below `j` agree and byte `j` does
not. -/
theorem winDiff_at : ∀ (n j : Nat) (wa wb : Word), j < n →
    (∀ i, i < j → (wa >>> (8 * i)).setWidth 8 = (wb >>> (8 * i)).setWidth 8) →
    (wa >>> (8 * j)).setWidth 8 ≠ (wb >>> (8 * j)).setWidth 8 →
    winDiff wa wb n = ((wa >>> (8 * j)).setWidth 8).setWidth 32 -
      ((wb >>> (8 * j)).setWidth 8).setWidth 32 := by
  intro n
  induction n with
  | zero => intro j _ _ h; omega
  | succ n ih =>
    intro j wa wb hj hlow hne
    cases j with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at hne ⊢
      simp only [winDiff, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    | succ j =>
      have h0 := hlow 0 (by omega)
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at h0
      have e : ∀ (w : Word) (i : Nat), w >>> (8 * (i + 1)) = w >>> 8 >>> (8 * i) := by
        intro w i
        rw [← BitVec.shiftRight_add, Nat.mul_add, Nat.add_comm]
      simp only [winDiff, h0, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [e, e] at hne ⊢
      exact ih j _ _ (by omega) (fun i hi => by rw [← e, ← e]; exact hlow (i + 1) (by omega)) hne

theorem winDiff_eq_zero : ∀ (n : Nat) (wa wb : Word),
    (∀ i, i < n → (wa >>> (8 * i)).setWidth 8 = (wb >>> (8 * i)).setWidth 8) →
    winDiff wa wb n = 0#32 := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro wa wb h
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at h0
    simp only [winDiff, h0, ne_eq, not_true_eq_false, ↓reduceIte]
    refine ih _ _ fun i hi => ?_
    have := h (i + 1) (by omega)
    rwa [Nat.mul_add, Nat.add_comm, BitVec.shiftRight_add, BitVec.shiftRight_add] at this

/-- Words whose XOR has no bit in the low `t` bytes agree on those bytes. -/
theorem bytes_eq_of_xor {wa wb t : Word} (ht : t.toNat ≤ 8)
    (h : (wa ^^^ wb) &&& byteMask t = 0#64) (i : Nat) (hi : i < t.toNat) :
    (wa >>> (8 * i)).setWidth 8 = (wb >>> (8 * i)).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hb := congrArg (fun w : Word => w.getLsbD (8 * i + j)) h
  have h1 : 8 * i + j < 8 * t.toNat := by omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_byteMask ht, h1, decide_true,
    Bool.and_true, BitVec.getLsbD_zero] at hb
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  revert hb
  cases wa.getLsbD (8 * i + j) <;> cases wb.getLsbD (8 * i + j) <;> simp

/-- **One lane of a compare**: the difference of what was left before the lane is the lane's, or
that of what is left after it if the chunk's bytes agree. -/
theorem cmp_step (ma mb : Bytes) {c : Cur} (h0 : c.rem ≠ 0#64)
    (hd : c.dst.toNat + c.rem.toNat ≤ 2 ^ 64) :
    let d := winDiff (windowAt ma c.dst) (windowAt mb c.src) (chunkTake false c).toNat
    cmpDiff (readBytes ma c.dst c.rem.toNat) (readBytes mb c.src c.rem.toNat) =
      if d ≠ 0#32 then d
      else cmpDiff (readBytes ma (c.next false).dst (c.next false).rem.toNat)
        (readBytes mb (c.next false).src (c.next false).rem.toNat) := by
  intro d
  obtain ⟨_, h2, h3, _, _, h6⟩ := chunk_spec false h0 hd
  have hd' : d = cmpDiff (readBytes ma c.dst (chunkTake false c).toNat)
      (readBytes mb c.src (chunkTake false c).toNat) := by
    show winDiff _ _ _ = _
    rw [windowAt_eq, windowAt_eq, winDiff_readLE _ _ _ _ _ _ h2 (Nat.le_refl 8)]
  have e : c.rem.toNat = (chunkTake false c).toNat + (c.next false).rem.toNat := by omega
  have e1 : (c.next false).dst = c.dst + BitVec.ofNat 64 (chunkTake false c).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have e2 : (c.next false).src = c.src + BitVec.ofNat 64 (chunkTake false c).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  rw [e, readBytes_add, readBytes_add, cmpDiff_append _ _ _ _ (by simp only [readBytes_length]),
    hd', e1, e2]

/-- **The compare loop.** -/
theorem cmpLoop_eq (ma mb : Bytes) : ∀ (fuel : Nat) (c : Cur) (d : BitVec 32),
    c.rem.toNat ≤ fuel → c.dst.toNat + c.rem.toNat ≤ 2 ^ 64 →
    cmpLoop ma mb fuel c d = if d ≠ 0#32 then d
      else cmpDiff (readBytes ma c.dst c.rem.toNat) (readBytes mb c.src c.rem.toNat) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c d hf _
    rw [Nat.le_zero.mp hf]
    show d = if d ≠ 0#32 then d else 0#32
    split
    · rfl
    · next h => exact Decidable.not_not.mp h
  | succ fuel ih =>
    intro c d hf hd
    unfold cmpLoop
    by_cases h0 : c.rem = 0#64
    · simp only [h0, ↓reduceIte]
      show d = if d ≠ 0#32 then d else 0#32
      split
      · rfl
      · next h => exact Decidable.not_not.mp h
    · obtain ⟨h1, _, h3, _, _, h6⟩ := chunk_spec false h0 hd
      simp only [h0, ↓reduceIte]
      rw [ih _ _ (by omega) (next_fits false h0 hd), cmp_step ma mb h0 hd]
      by_cases hz : d = 0#32
      · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
      · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]

/-! ## The result's bytes -/

theorem writeBytes_leBytes (m : Bytes) (a v : Word) (n : Nat) :
    writeBytes m a (leBytes v n) = writeLE m a n v := by
  funext x
  simp only [writeBytes, writeLE, leBytes, List.getElem?_map]
  by_cases h : (x - a).toNat < n
  · simp only [h, List.getElem?_range h, Option.map_some, ↓reduceIte]
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
    simp only [h, Option.map_none, ↓reduceIte]

/-- The first `n` bytes at `a` are the low `n` of the eight there. -/
theorem readBytes_eq_leBytes (m : Bytes) (a : Word) {n : Nat} (hn : n ≤ 8) :
    readBytes m a n = leBytes (readLE m a 8) n := by
  apply List.map_congr_left
  intro k hk
  have hk' : k < n := List.mem_range.mp hk
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : 8 * k + j < 64 := by omega
  have h2 : 8 * k + j < 8 * 8 := by omega
  have h3 : (8 * k + j) / 8 = k := by omega
  have h4 : (8 * k + j) % 8 = j := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_readLE, hj, h1, h3,
    h4, decide_true, Bool.true_and]

/-! ## The lane as the book computes it

`SbpfSyscalls` keeps the length less one, keeps a window's bytes at their positions modulo 8, turns
the source window to the destination's positions, and masks with the span of the chunk. -/

/-- The chunk's length less one; `len1` is the remaining length less one. -/
def laneRoom (down : Bool) (dst len1 : Word) : Word :=
  (if down then dst + len1 else ~~~dst) &&& 7#64
def laneT1 (down : Bool) (dst len1 : Word) : Word :=
  if laneRoom down dst len1 < len1 then laneRoom down dst len1 else len1

theorem not_and7_toNat (a : Word) : (~~~a &&& 7#64).toNat = 7 - a.toNat % 8 := by
  have := a.isLt
  rw [and7_toNat, BitVec.toNat_not]
  omega

theorem lane_chunk (down : Bool) (dst src len1 : Word) (h : len1 + 1#64 ≠ 0#64) :
    let c : Cur := ⟨dst, src, len1 + 1#64⟩
    let t1 := laneT1 down dst len1
    chunkTake down c = t1 + 1#64 ∧ (chunkTake down c).toNat = t1.toNat + 1 ∧
      chunkAt down c = (if down then len1 - t1 else 0#64) ∧
      c.next down = (if down then ⟨dst, src, (len1 - t1 - 1#64) + 1#64⟩
        else ⟨dst + (t1 + 1#64), src + (t1 + 1#64), (len1 - t1 - 1#64) + 1#64⟩) ∧
      (laneRoom down dst len1 < len1 ↔ (c.next down).rem ≠ 0#64) := by
  intro c t1
  have hl := len1.isLt
  have hr : (len1 + 1#64).toNat = len1.toNat + 1 := by
    have h' : (len1 + 1#64).toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h' ⊢
    omega
  have hroom : (laneRoom down dst len1).toNat ≤ 7 := by
    rw [laneRoom, and7_toNat]; omega
  have ht1 : t1.toNat = min (laneRoom down dst len1).toNat len1.toNat := by
    show (if _ then _ else _ : Word).toNat = _
    simp only [BitVec.lt_def]
    split <;> omega
  have hs : (t1 + 1#64).toNat = t1.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR : (if down then ((dst + (len1 + 1#64) - 1#64) &&& 7#64) + 1#64
      else 8#64 - (dst &&& 7#64)).toNat = (laneRoom down dst len1).toNat + 1 := by
    cases down
    · simp only [Bool.false_eq_true, ↓reduceIte, laneRoom, not_and7_toNat]
      rw [BitVec.toNat_sub, and7_toNat, BitVec.toNat_ofNat]
      omega
    · have e : dst + (len1 + 1#64) - 1#64 = dst + len1 := by
        rw [← BitVec.add_assoc, BitVec.add_sub_cancel]
      simp only [↓reduceIte, laneRoom, e]
      rw [BitVec.toNat_add, and7_toNat, BitVec.toNat_ofNat]
      omega
  have h1 : (chunkTake down c).toNat = t1.toNat + 1 := by
    have key : ∀ R : Word, R.toNat = (laneRoom down dst len1).toNat + 1 →
        (if len1 + 1#64 < R then len1 + 1#64 else R).toNat = t1.toNat + 1 := by
      intro R e
      simp only [BitVec.lt_def]
      split <;> omega
    exact key _ hR
  have h2 : chunkTake down c = t1 + 1#64 := BitVec.eq_of_toNat_eq (by rw [h1, hs])
  have h3 : len1 + 1#64 - (t1 + 1#64) = len1 - t1 := by bv_omega
  have h4 : len1 - t1 - 1#64 + 1#64 = len1 - t1 := BitVec.sub_add_cancel ..
  have h5 : (len1 - t1).toNat = len1.toNat - t1.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
  have h6 : (c.next down).rem = len1 - t1 := by
    cases down <;> show len1 + 1#64 - chunkTake _ c = _ <;> rw [h2, h3]
  refine ⟨h2, h1, ?_, ?_, ?_⟩
  · simp only [chunkAt, h2]
    cases down
    · rfl
    · simp only [↓reduceIte]; exact h3
  · cases down <;> simp only [Cur.next, h2, h4, Bool.false_eq_true, ↓reduceIte] <;> rw [← h3]
  · rw [h6, BitVec.lt_def]
    constructor
    · intro hlt e
      rw [e] at h5
      simp only [BitVec.toNat_ofNat] at h5
      omega
    · intro hne
      have : (len1 - t1).toNat ≠ 0 := fun e => hne (BitVec.eq_of_toNat_eq e)
      omega

/-- Two consecutive words with the bytes from `a` on at their positions modulo 8. -/
def splice (lo hi a : Word) : Word :=
  hi ^^^ ((BitVec.allOnes 64 <<< bitOff a) &&& (lo ^^^ hi))

/-- A word turned right by `k % 8` bytes. -/
def turn (k x : Word) : Word := x.rotateRight (bitOff k)

/-- The bytes at the positions of `lo ..= hi`, two addresses in one word. -/
def spanMask (lo hi : Word) : Word :=
  (BitVec.allOnes 64 <<< bitOff lo) &&& (BitVec.allOnes 64 >>> (56 - bitOff hi))

theorem bitOff_eq (a : Word) : bitOff a = 8 * (a.toNat % 8) := by rw [bitOff, and7_toNat]

theorem splice_self (x a : Word) : splice x x a = x := by
  rw [splice, BitVec.xor_self, BitVec.and_zero, BitVec.xor_zero]

theorem window_eq_turn (lo hi a : Word) : window lo hi a = turn a (splice lo hi a) :=
  window_eq_rotate lo hi a

/-- Turning a source window by the distance puts byte `i` of the window at position `i` of the
destination's bytes. -/
theorem getLsbD_turn_sub (cs cd z : Word) {i : Nat} (h : bitOff cd + i < 64) :
    (turn (cs - cd) z).getLsbD (bitOff cd + i) = (turn cs z).getLsbD i := by
  have h1 := cs.isLt
  have h2 := cd.isLt
  have e : (cs - cd).toNat % 8 = (cs.toNat % 8 + 8 - cd.toNat % 8) % 8 := by
    rw [BitVec.toNat_sub]; omega
  simp only [turn, bitOff_eq] at h ⊢
  rw [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateRight, e]
  have m1 : 8 * (cs.toNat % 8) % 64 = 8 * (cs.toNat % 8) := by omega
  have m2 : 8 * ((cs.toNat % 8 + 8 - cd.toNat % 8) % 8) % 64 =
      8 * ((cs.toNat % 8 + 8 - cd.toNat % 8) % 8) := by omega
  rw [m1, m2]
  have hi : i < 64 := by omega
  simp only [h, hi, decide_true, Bool.true_and]
  split <;> split <;> first | (congr 1; omega) | (exfalso; omega)

theorem getLsbD_spanMask {cd t1 : Word} (h : (cd &&& 7#64).toNat + t1.toNat ≤ 7) {i : Nat}
    (hi : i < 64) : (spanMask cd (cd + t1)).getLsbD i =
      decide (bitOff cd ≤ i ∧ i < bitOff cd + 8 * (t1.toNat + 1)) := by
  have h2 := cd.isLt
  rw [and7_toNat] at h
  have e : (cd + t1).toNat % 8 = cd.toNat % 8 + t1.toNat := by
    rw [BitVec.toNat_add]; omega
  simp only [spanMask, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, bitOff_eq, e, hi, decide_true, Bool.true_and]
  rw [← decide_not, ← Bool.decide_and, ← Bool.decide_and]
  exact decide_eq_decide.mpr (by omega)

/-- **The destination word as the book computes it**: the old word with the turned window under the
span's mask is `putWord` of the chunk. -/
theorem lane_word (old lo hi cs cd t1 t : Word) (h : (cd &&& 7#64).toNat + t1.toNat ≤ 7)
    (ht : t.toNat = t1.toNat + 1) :
    old ^^^ ((old ^^^ turn (cs - cd) (splice lo hi cs)) &&& spanMask cd (cd + t1)) =
      putWord old (window lo hi cs) cd t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  rw [getLsbD_putWord _ _ _ _ (by omega) hi', BitVec.getLsbD_xor, BitVec.getLsbD_and,
    getLsbD_spanMask h hi', ht]
  by_cases hc : bitOff cd ≤ i ∧ i < bitOff cd + 8 * (t1.toNat + 1)
  · obtain ⟨k, rfl⟩ : ∃ k, i = bitOff cd + k := ⟨i - bitOff cd, by omega⟩
    simp only [hc, and_self, decide_true, Bool.and_true, ↓reduceIte, BitVec.getLsbD_xor,
      getLsbD_turn_sub cs cd _ hi', Nat.add_sub_cancel_left, window_eq_turn]
    cases old.getLsbD (bitOff cd + k) <;> cases (turn cs (splice lo hi cs)).getLsbD k <;> rfl
  · simp only [hc, decide_false, Bool.and_false, Bool.xor_false, ↓reduceIte]

/-- **One lane's write in the book's terms**, for a source word pair `lo`, `hi` where `hi` is the
second word if the chunk reaches it. -/
theorem lane_putChunk (down : Bool) (m rd : Bytes) (dst src len1 hi : Word)
    (h : len1 + 1#64 ≠ 0#64) (hd : dst.toNat + (len1.toNat + 1) ≤ 2 ^ 64) :
    let c : Cur := ⟨dst, src, len1 + 1#64⟩
    let t1 := laneT1 down dst len1
    let cd := chunkDst down c
    let cs := chunkSrc down c
    (8 ≤ (cs &&& 7#64).toNat + t1.toNat → hi = readLE rd (alignW cs + 8#64) 8) →
    writeLE m (alignW cd) 8 (wordAt m cd ^^^
        ((wordAt m cd ^^^ turn (cs - cd) (splice (wordAt rd cs) hi cs)) &&& spanMask cd (cd + t1))) =
      putChunk down m c (windowAt rd cs) := by
  intro c t1 cd cs hhi
  obtain ⟨-, ht, -, -, -⟩ := lane_chunk down dst src len1 h
  have hr : c.rem.toNat = len1.toNat + 1 := by
    have h' : (len1 + 1#64).toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have := len1.isLt
    show (len1 + 1#64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h' ⊢
    omega
  obtain ⟨-, -, -, -, h7, -⟩ := chunk_spec down (c := c) h (by rw [hr]; exact hd)
  have ht' : (chunkTake down c).toNat = t1.toNat + 1 := ht
  rw [lane_word _ _ _ cs cd t1 (chunkTake down c) (by show (chunkDst down c &&& _).toNat + _ ≤ _; omega)
    ht']
  show putChunk down m c (window (wordAt rd cs) hi cs) = _
  apply putChunk_congr
  by_cases h8 : 8 ≤ (cs &&& 7#64).toNat + t1.toNat
  · rw [hhi h8]; rfl
  · exact window_mask _ _ _ _ _ (by omega)

/-! ### A word by positions -/

/-- The bytes a word puts at every address: byte `p` at the addresses that are `p` modulo 8. -/
def patBytes (aux : Word) : Bytes := fun a => (aux >>> bitOff a).setWidth 8

theorem wordAt_patBytes (aux a : Word) : wordAt (patBytes aux) a = aux := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := alignW_toNat a
  have h2 : (alignW a + BitVec.ofNat 64 (i / 8)).toNat % 8 = i / 8 := by
    have := a.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
    omega
  have h3 : i < 8 * 8 := by omega
  have h4 : i % 8 < 8 := by omega
  have h5 : 8 * (i / 8) + i % 8 = i := by omega
  simp only [wordAt, getLsbD_readLE, patBytes, bitOff_eq, h2, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi, h4, h5, decide_true, Bool.true_and]

/-- **One lane's write of a word by positions**: a copy of `patBytes aux` from the same
addresses. -/
theorem lane_putChunk_pat (down : Bool) (m : Bytes) (dst len1 aux : Word)
    (h : len1 + 1#64 ≠ 0#64) (hd : dst.toNat + (len1.toNat + 1) ≤ 2 ^ 64) :
    let c : Cur := ⟨dst, dst, len1 + 1#64⟩
    let cd := chunkDst down c
    writeLE m (alignW cd) 8
        (wordAt m cd ^^^ ((wordAt m cd ^^^ aux) &&& spanMask cd (cd + laneT1 down dst len1))) =
      putChunk down m c (windowAt (patBytes aux) (chunkSrc down c)) := by
  intro c cd
  have ha : readLE (patBytes aux) (alignW cd + 8#64) 8 = aux := by
    have := wordAt_patBytes aux (alignW cd + 8#64)
    have e : alignW (alignW cd + 8#64) = alignW cd + 8#64 := by
      apply BitVec.eq_of_toNat_eq
      have h1 := alignW_toNat cd
      have := cd.isLt
      rw [alignW_toNat, BitVec.toNat_add, h1]
      simp only [BitVec.toNat_ofNat]
      omega
    rwa [wordAt, e] at this
  have key := lane_putChunk down m (patBytes aux) dst dst len1 aux h hd (fun _ => ha.symm)
  have hz : ∀ x : Word, turn (cd - cd) x = x := by
    intro x
    rw [BitVec.sub_self]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [turn, BitVec.getLsbD_rotateRight]
    have : bitOff 0#64 = 0 := rfl
    rw [this]
    simp only [Nat.zero_mod, Nat.sub_zero, hi, ↓reduceIte, Nat.zero_add]
  rw [← key]
  show writeLE m (alignW cd) 8 _ = writeLE m (alignW cd) 8 (wordAt m cd ^^^ ((wordAt m cd ^^^
    turn (cd - cd) (splice (wordAt (patBytes aux) cd) aux cd)) &&& _))
  rw [wordAt_patBytes, splice_self, hz]

/-- The fill word by positions is the byte everywhere. -/
theorem patBytes_fillWord (w : Word) : patBytes (fillWord w) = fun _ => w.setWidth 8 := by
  funext a
  rw [fillWord_eq w 0#64, windowAt_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : bitOff a + j < 64 := by rw [bitOff_eq]; omega
  have h2 : bitOff a + j < 8 * 8 := by omega
  have h3 : (bitOff a + j) % 8 = j := by rw [bitOff_eq]; omega
  simp only [patBytes, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_readLE, hj, h1,
    h3, decide_true, Bool.true_and]

/-- **One lane's write of a fill**, in the book's terms. -/
theorem lane_putChunk_fill (down : Bool) (m : Bytes) (dst src len1 w : Word)
    (h : len1 + 1#64 ≠ 0#64) (hd : dst.toNat + (len1.toNat + 1) ≤ 2 ^ 64) :
    let c : Cur := ⟨dst, src, len1 + 1#64⟩
    let cd := chunkDst down c
    writeLE m (alignW cd) 8 (wordAt m cd ^^^
        ((wordAt m cd ^^^ fillWord w) &&& spanMask cd (cd + laneT1 down dst len1))) =
      putChunk down m c (fillWord w) := by
  intro c cd
  refine (lane_putChunk_pat down m dst len1 (fillWord w) h hd).trans ?_
  rw [patBytes_fillWord, ← fillWord_eq]
  rfl

/-- The comparison's result `d` in both halves of a word: its four bytes at any 4-aligned
address. -/
theorem readBytes_pat_result (d : BitVec 32) (out : Word) (h : out.toNat % 4 = 0) :
    readBytes (patBytes (d.setWidth 64 ^^^ (d.setWidth 64 <<< 32))) out 4 =
      leBytes (d.setWidth 64) 4 := by
  apply List.map_congr_left
  intro k hk
  have hk' : k < 4 := List.mem_range.mp hk
  have ho := out.isLt
  have e : (out + BitVec.ofNat 64 k).toNat % 8 = out.toNat % 8 + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [patBytes, bitOff_eq, e, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
  have h8 : out.toNat % 8 = 0 ∨ out.toNat % 8 = 4 := by omega
  rcases h8 with h8 | h8
  · have h1 : 8 * (out.toNat % 8 + k) + j < 32 := by omega
    have h2 : 8 * (out.toNat % 8 + k) + j = 8 * k + j := by omega
    simp only [h1, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.xor_false]
    rw [h2]
  · have h1 : ¬ 8 * (out.toNat % 8 + k) + j < 32 := by omega
    have h2 : 8 * (out.toNat % 8 + k) + j - 32 = 8 * k + j := by omega
    have h3 : 8 * (out.toNat % 8 + k) + j < 64 := by omega
    have h4 : 8 * k + j < 64 := by omega
    have h5 : d.getLsbD (8 * (out.toNat % 8 + k) + j) = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [h1, h2, h3, h4, h5, decide_true, decide_false, Bool.and_false, Bool.not_false,
      Bool.true_and, Bool.false_xor]

/-! ### The first difference -/

/-- Byte `i` of a word. -/
def byteOf (w : Word) (i : Nat) : BitVec 8 := (w >>> (8 * i)).setWidth 8

theorem byteOf_shift (w : Word) (i n : Nat) : byteOf (w >>> (8 * n)) i = byteOf w (n + i) := by
  rw [byteOf, byteOf, ← BitVec.shiftRight_add, Nat.mul_add]

theorem winDiff_eq_byteOf (wa wb : Word) (n : Nat) : winDiff wa wb (n + 1) =
    if byteOf wa 0 ≠ byteOf wb 0 then (byteOf wa 0).setWidth 32 - (byteOf wb 0).setWidth 32
    else winDiff (wa >>> 8) (wb >>> 8) n := by
  simp only [winDiff, byteOf, Nat.mul_zero, BitVec.ushiftRight_zero]

/-- `winDiff` sees the low `n` bytes only. -/
theorem winDiff_congr : ∀ (n : Nat) {wa wb wa' wb' : Word},
    (∀ i, i < n → byteOf wa i = byteOf wa' i) → (∀ i, i < n → byteOf wb i = byteOf wb' i) →
    winDiff wa wb n = winDiff wa' wb' n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro wa wb wa' wb' ha hb
    rw [winDiff_eq_byteOf, winDiff_eq_byteOf, ha 0 (by omega), hb 0 (by omega)]
    rw [ih (wa := wa >>> 8) (wb := wb >>> 8) (wa' := wa' >>> 8) (wb' := wb' >>> 8)
      (fun i hi => by
        have := ha (1 + i) (by omega)
        rwa [← byteOf_shift, ← byteOf_shift] at this)
      (fun i hi => by
        have := hb (1 + i) (by omega)
        rwa [← byteOf_shift, ← byteOf_shift] at this)]

/-- The first `n + r` bytes: past the first `n` where those agree, else within them. -/
theorem winDiff_split : ∀ (n r : Nat) (wa wb : Word),
    ((∀ i, i < n → byteOf wa i = byteOf wb i) →
      winDiff wa wb (n + r) = winDiff (wa >>> (8 * n)) (wb >>> (8 * n)) r) ∧
    ((¬ ∀ i, i < n → byteOf wa i = byteOf wb i) → winDiff wa wb (n + r) = winDiff wa wb n) := by
  intro n
  induction n with
  | zero =>
    intro r wa wb
    refine ⟨fun _ => by rw [Nat.zero_add]; rfl, fun h => absurd (fun i hi => by omega) h⟩
  | succ n ih =>
    intro r wa wb
    obtain ⟨h1, h2⟩ := ih r (wa >>> 8) (wb >>> 8)
    have sh : ∀ (w : Word) (i : Nat), byteOf (w >>> 8) i = byteOf w (i + 1) := by
      intro w i
      rw [show w >>> 8 = w >>> (8 * 1) from rfl, byteOf_shift, Nat.add_comm]
    rw [show n + 1 + r = (n + r) + 1 by omega, winDiff_eq_byteOf, winDiff_eq_byteOf]
    constructor
    · intro h
      simp only [h 0 (by omega), ne_eq, not_true_eq_false, ↓reduceIte]
      rw [h1 fun i hi => by rw [sh, sh]; exact h (i + 1) (by omega), ← BitVec.shiftRight_add,
        ← BitVec.shiftRight_add, show 8 + 8 * n = 8 * (n + 1) by omega]
    · intro h
      by_cases h0 : byteOf wa 0 = byteOf wb 0
      · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
        refine h2 fun h' => h fun i hi => ?_
        cases i with
        | zero => exact h0
        | succ i => rw [← sh, ← sh]; exact h' i (by omega)
      · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]

/-- The book's test that the low `n` bytes agree. -/
theorem low_bytes_eq_iff (p q : Word) {n : Nat} (hn : n ≤ 8) :
    (p ^^^ q) <<< (64 - 8 * n) = 0#64 ↔ ∀ i, i < n → byteOf p i = byteOf q i := by
  constructor
  · intro h i hi
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hb := congrArg (fun w : Word => w.getLsbD (64 - 8 * n + (8 * i + j))) h
    have h1 : 64 - 8 * n + (8 * i + j) < 64 := by omega
    have h2 : ¬ 64 - 8 * n + (8 * i + j) < 64 - 8 * n := by omega
    simp only [BitVec.getLsbD_shiftLeft, h1, h2, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Nat.add_sub_cancel_left, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
    simp only [byteOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    revert hb
    cases p.getLsbD (8 * i + j) <;> cases q.getLsbD (8 * i + j) <;> simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    by_cases h2 : i < 64 - 8 * n
    · simp only [h2, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
    · have hb := congrArg (fun w : BitVec 8 => w.getLsbD ((i - (64 - 8 * n)) % 8))
        (h ((i - (64 - 8 * n)) / 8) (by omega))
      have h3 : 8 * ((i - (64 - 8 * n)) / 8) + (i - (64 - 8 * n)) % 8 = i - (64 - 8 * n) := by omega
      have h4 : (i - (64 - 8 * n)) % 8 < 8 := by omega
      simp only [byteOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h3, h4, decide_true,
        Bool.true_and] at hb
      rw [hb, Bool.xor_self, Bool.and_false]

/-- One halving of the search: `p`, `q` moved down by `k` bits where their low `k` bits agree. -/
def halve (k : Nat) (pq : Word × Word) : Word × Word :=
  if (pq.1 ^^^ pq.2) <<< (64 - k) = 0#64 then (pq.1 >>> k, pq.2 >>> k) else pq

/-- The difference of the first bytes that differ, as a 64-bit subtraction of two bytes. -/
def firstDiff (p q : Word) : Word :=
  let pq := halve 16 (halve 32 (p, q))
  let k := if (pq.1 ^^^ pq.2) <<< 56 = 0#64 then 48 else 56
  ((pq.1 <<< k) >>> 56) - ((pq.2 <<< k) >>> 56)

theorem winDiff_halve (n : Nat) (hn : n ≤ 8) (p q : Word) :
    winDiff p q (n + n) = winDiff (halve (8 * n) (p, q)).1 (halve (8 * n) (p, q)).2 n := by
  obtain ⟨h1, h2⟩ := winDiff_split n n p q
  unfold halve
  by_cases h : (p ^^^ q) <<< (64 - 8 * n) = 0#64
  · simp only [h, ↓reduceIte]
    exact h1 ((low_bytes_eq_iff p q hn).mp h)
  · simp only [h, ↓reduceIte]
    exact h2 fun h' => h ((low_bytes_eq_iff p q hn).mpr h')

/-- **The book's search is `winDiff` of the eight bytes.** -/
theorem firstDiff_eq (p q : Word) : (firstDiff p q).setWidth 32 = winDiff p q 8 := by
  have sub : ∀ x y : Word, (x - y).setWidth 32 = x.setWidth 32 - y.setWidth 32 := by
    intro x y
    have := x.isLt
    have := y.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
    omega
  have byte0 : ∀ w : Word, ((w <<< 56) >>> 56).setWidth 32 = (byteOf w 0).setWidth 32 := by
    intro w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [byteOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
    have h1 : ¬ 56 + i < 56 := by omega
    have h2 : (56 + i < 64) = (i < 8) := by apply propext; omega
    simp only [h1, h2, decide_false, Bool.not_false, Bool.and_true, Nat.add_sub_cancel_left]
  have byte1 : ∀ w : Word, ((w <<< 48) >>> 56).setWidth 32 = (byteOf (w >>> 8) 0).setWidth 32 := by
    intro w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [byteOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
    have h1 : ¬ 56 + i < 48 := by omega
    have h2 : (56 + i < 64) = (i < 8) := by apply propext; omega
    have h3 : 56 + i - 48 = 8 + i := by omega
    simp only [h1, h2, h3, decide_false, Bool.not_false, Bool.and_true]
  have two : ∀ p q : Word, (((p <<< (if (p ^^^ q) <<< 56 = 0#64 then 48 else 56)) >>> 56) -
      ((q <<< (if (p ^^^ q) <<< 56 = 0#64 then 48 else 56)) >>> 56)).setWidth 32 =
        winDiff p q 2 := by
    intro p q
    have h0 : (p ^^^ q) <<< 56 = 0#64 ↔ byteOf p 0 = byteOf q 0 := by
      rw [show (56 : Nat) = 64 - 8 * 1 from rfl, low_bytes_eq_iff p q (by decide)]
      exact ⟨fun h => h 0 (by decide), fun h i hi => by
        rw [show i = 0 by omega]; exact h⟩
    rw [sub, winDiff_eq_byteOf]
    by_cases h : byteOf p 0 = byteOf q 0
    · simp only [h0.mpr h, h, ne_eq, not_true_eq_false, ↓reduceIte, byte1]
      rw [winDiff_eq_byteOf]
      by_cases h' : byteOf (p >>> 8) 0 = byteOf (q >>> 8) 0
      · simp only [h', ne_eq, not_true_eq_false, ↓reduceIte, BitVec.sub_self]; rfl
      · simp only [h', ne_eq, not_false_eq_true, ↓reduceIte]
    · have h1 : ¬ (p ^^^ q) <<< 56 = 0#64 := fun e => h (h0.mp e)
      simp only [h1, h, ne_eq, not_false_eq_true, ↓reduceIte, byte0]
  have h1 : winDiff p q 8 = winDiff (halve 32 (p, q)).1 (halve 32 (p, q)).2 4 :=
    winDiff_halve 4 (by decide) p q
  have h2 : ∀ pq : Word × Word, winDiff pq.1 pq.2 4 =
      winDiff (halve 16 pq).1 (halve 16 pq).2 2 :=
    fun pq => winDiff_halve 2 (by decide) pq.1 pq.2
  rw [h1, h2, ← two]
  rfl

/-- **The compare lane's difference**: the first operand's word and the second's turned window,
both under the span's mask. -/
theorem lane_diff (wa lo hi a y t1 : Word) (h : (a &&& 7#64).toNat + t1.toNat ≤ 7) :
    (firstDiff (wa &&& spanMask a (a + t1))
        (turn (y - a) (splice lo hi y) &&& spanMask a (a + t1))).setWidth 32 =
      winDiff (wa >>> bitOff a) (window lo hi y) (t1.toNat + 1) := by
  have hs := h
  rw [and7_toNat] at hs
  have hb := bitOff_eq a
  -- a masked word by bytes
  have out : ∀ (w : Word) (i : Nat), i < 8 → ¬ (a.toNat % 8 ≤ i ∧ i ≤ a.toNat % 8 + t1.toNat) →
      byteOf (w &&& spanMask a (a + t1)) i = 0#8 := by
    intro w i hi hc
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h1 : ¬ (bitOff a ≤ 8 * i + j ∧ 8 * i + j < bitOff a + 8 * (t1.toNat + 1)) := by omega
    simp only [byteOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
      getLsbD_spanMask h (show 8 * i + j < 64 by omega), h1, decide_false, Bool.and_false,
      BitVec.getLsbD_zero]
  have ins : ∀ (w v : Word) (i : Nat), i < t1.toNat + 1 →
      (∀ j, bitOff a + j < 64 → w.getLsbD (bitOff a + j) = v.getLsbD j) →
      byteOf ((w &&& spanMask a (a + t1)) >>> (8 * (a.toNat % 8))) i = byteOf v i := by
    intro w v i hi hw
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h1 : bitOff a ≤ bitOff a + (8 * i + j) ∧
        bitOff a + (8 * i + j) < bitOff a + 8 * (t1.toNat + 1) := by omega
    simp only [byteOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
      ← hb, getLsbD_spanMask h (show bitOff a + (8 * i + j) < 64 by omega), h1, and_self,
      decide_true, Bool.and_true, hw (8 * i + j) (by omega)]
  rw [firstDiff_eq, show (8 : Nat) = a.toNat % 8 + ((t1.toNat + 1) +
    (7 - a.toNat % 8 - t1.toNat)) by omega]
  rw [(winDiff_split _ _ _ _).1 fun i hi => by
    rw [out _ i (by omega) (by omega), out _ i (by omega) (by omega)]]
  have low : winDiff ((wa &&& spanMask a (a + t1)) >>> (8 * (a.toNat % 8)))
      ((turn (y - a) (splice lo hi y) &&& spanMask a (a + t1)) >>> (8 * (a.toNat % 8)))
        (t1.toNat + 1) = winDiff (wa >>> bitOff a) (window lo hi y) (t1.toNat + 1) :=
    winDiff_congr _
      (fun i hi => ins _ _ i hi fun j _ => by rw [BitVec.getLsbD_ushiftRight])
      (fun i hi => ins _ _ i hi fun j hj => by rw [getLsbD_turn_sub y a _ hj, window_eq_turn])
  rw [← low]
  obtain ⟨s1, s2⟩ := winDiff_split (t1.toNat + 1) (7 - a.toNat % 8 - t1.toNat)
    ((wa &&& spanMask a (a + t1)) >>> (8 * (a.toNat % 8)))
    ((turn (y - a) (splice lo hi y) &&& spanMask a (a + t1)) >>> (8 * (a.toNat % 8)))
  by_cases hall : ∀ i, i < t1.toNat + 1 →
      byteOf ((wa &&& spanMask a (a + t1)) >>> (8 * (a.toNat % 8))) i =
        byteOf ((turn (y - a) (splice lo hi y) &&& spanMask a (a + t1)) >>> (8 * (a.toNat % 8))) i
  · rw [s1 hall, winDiff_eq_zero _ _ _ hall]
    apply winDiff_eq_zero
    intro i hi
    show byteOf _ i = byteOf _ i
    rw [byteOf_shift, byteOf_shift, byteOf_shift, byteOf_shift, out _ _ (by omega) (by omega),
      out _ _ (by omega) (by omega)]
  · exact s2 hall

/-- **One lane of a compare in the book's terms**: its difference is the chunk's. `hi` is the
second operand's second word if the chunk reaches it. -/
theorem lane_cmp (ma mb : Bytes) (a y len1 hi : Word) (h : len1 + 1#64 ≠ 0#64) :
    let c : Cur := ⟨a, y, len1 + 1#64⟩
    let t1 := laneT1 false a len1
    (8 ≤ (y &&& 7#64).toNat + t1.toNat → hi = readLE mb (alignW y + 8#64) 8) →
    (firstDiff (wordAt ma a &&& spanMask a (a + t1))
        (turn (y - a) (splice (wordAt mb y) hi y) &&& spanMask a (a + t1))).setWidth 32 =
      winDiff (windowAt ma a) (windowAt mb y) (chunkTake false c).toNat := by
  intro c t1 hhi
  obtain ⟨-, ht, -, -, -⟩ := lane_chunk false a y len1 h
  have hroom : (laneRoom false a len1).toNat = 7 - a.toNat % 8 := not_and7_toNat a
  have ht1 : t1.toNat ≤ 7 - a.toNat % 8 := by
    show (if _ then _ else _ : Word).toNat ≤ _
    split
    · omega
    · next hn => rw [BitVec.lt_def] at hn; omega
  have h7 : (a &&& 7#64).toNat + t1.toNat ≤ 7 := by rw [and7_toNat]; omega
  have ht' : (chunkTake false c).toNat = t1.toNat + 1 := ht
  -- bytes of a word are fixed by the word under a byte mask
  have masked : ∀ (v v' t : Word), t.toNat = t1.toNat + 1 → v &&& byteMask t = v' &&& byteMask t →
      ∀ i, i < t1.toNat + 1 → byteOf v i = byteOf v' i := by
    intro v v' t htt hv i hi'
    refine bytes_eq_of_xor (t := t) (by omega) ?_ i (by omega)
    have hx := congrArg (v &&& byteMask t ^^^ ·) hv
    simp only [BitVec.xor_self] at hx
    rw [hx]
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases v.getLsbD j <;> cases v'.getLsbD j <;> cases (byteMask t).getLsbD j <;> rfl
  rw [lane_diff _ _ _ _ _ _ h7, ht']
  refine winDiff_congr _ (masked _ _ _ ht' ?_) (masked _ _ _ ht' ?_)
  · have hz : window (wordAt ma a) 0#64 a = wordAt ma a >>> bitOff a := by
      rw [window, BitVec.zero_shiftLeft, BitVec.or_zero]
    rw [← hz]
    exact window_mask _ _ _ _ _ (by omega)
  · by_cases h8 : 8 ≤ (y &&& 7#64).toNat + t1.toNat
    · rw [hhi h8]; rfl
    · exact window_mask _ _ _ _ _ (by omega)

/-! ## The syscalls by their loops -/

/-- A slice in memory whose regions fit their 4 GiB windows does not pass `2^64`. -/
theorem canWrite_fits {cfg : Cfg} (hstack : cfg.stackLen.toNat ≤ 2 ^ 32)
    (hheap : cfg.heapLen.toNat ≤ 2 ^ 32) (hinput : cfg.inputLen.toNat ≤ 2 ^ 32) {va : Word}
    {n : Nat} (h : canWrite cfg va n = true) : va.toNat + n ≤ 2 ^ 64 := by
  have hva := va.isLt
  have flat : ∀ (base : Word) (len : Nat), base.toNat ≤ 2 ^ 35 → len ≤ 2 ^ 32 →
      inRegion base len va n = true → va.toNat + n ≤ 2 ^ 64 := by
    intro base len hb hl hr
    simp only [inRegion, Bool.and_eq_true, decide_eq_true_eq] at hr
    have := BitVec.le_def.mp hr.1
    rw [BitVec.toNat_sub_of_le hr.1] at hr
    omega
  have b1 : stackBase.toNat ≤ 2 ^ 35 := by decide
  have b2 : heapBase.toNat ≤ 2 ^ 35 := by decide
  have b3 : inputBase.toNat ≤ 2 ^ 35 := by decide
  simp only [canWrite, ramOk, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | (h | h) | h
  · omega
  · cases hg : cfg.gaps
    · simp only [inStack, hg, Bool.false_eq_true, ↓reduceIte] at h
      exact flat _ _ b1 hstack h
    · simp only [inStack, hg, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
      have := BitVec.le_def.mp h1
      rw [BitVec.toNat_sub_of_le h1] at h2 h3 h4
      simp only [frameSize] at h2 h3 h4
      omega
  · exact flat _ _ b3 hinput h
  · exact flat _ _ b2 hheap h

/-- The direction the dispatcher picks is a sound one. -/
theorem copyOk_dir {c : Cur} (hd : c.dst.toNat + c.rem.toNat ≤ 2 ^ 64)
    (hs : c.src.toNat + c.rem.toNat ≤ 2 ^ 64) : CopyOk (decide (c.src < c.dst)) c := by
  refine ⟨hd, hs, ?_⟩
  by_cases h : c.src < c.dst
  · simp only [h, decide_true, ↓reduceIte]
    exact .inl (BitVec.lt_def.mp h)
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .inl (Nat.not_lt.mp fun e => h (BitVec.lt_def.mpr e))

theorem readSlice_ram {cfg : Cfg} {mem ro : Bytes} {va : Word} {n : Nat}
    (h : canWrite cfg va n = true) : readSlice cfg mem ro va n = some (readBytes mem va n) := by
  unfold readSlice
  by_cases h0 : n = 0
  · subst h0; rfl
  · have hr : ramOk cfg va n = true := by simpa [canWrite, h0] using h
    simp only [h0, hr, ↓reduceIte]

/-- A read-only slice, by its bytes' offsets from the start of the read-only data. -/
theorem readSlice_ro {cfg : Cfg} {mem ro : Bytes} {va : Word} {n : Nat}
    (h : n = 0 ∨ ramOk cfg va n = false ∧ roOk cfg va n = true) :
    readSlice cfg mem ro va n =
      some (readBytes (fun o => ro (cfg.roVaddr + o)) (va - cfg.roVaddr) n) := by
  unfold readSlice
  rw [readBytes_from]
  by_cases h0 : n = 0
  · subst h0; rfl
  · obtain ⟨h1, h2⟩ := h.resolve_left h0
    simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]

theorem writeSlice_ram {cfg : Cfg} {mem : Bytes} {va : Word} {bs : ByteList} {n : Nat}
    (hn : bs.length = n) (h : canWrite cfg va n = true) :
    writeSlice cfg mem va bs = some (writeBytes mem va bs) := by
  subst hn
  unfold writeSlice
  by_cases h0 : bs.length = 0
  · rw [List.eq_nil_of_length_eq_zero h0]
    rfl
  · have hr : ramOk cfg va bs.length = true := by simpa [canWrite, h0] using h
    simp only [h0, hr, ↓reduceIte]

/-- A 4-aligned address of writable memory is 4-aligned on the host, where the input buffer is. -/
theorem hostAligned_four {cfg : Cfg} {sc : SysCfg} {va : Word} (hw : canWrite cfg va 4 = true)
    (hb : sc.inputHostBase % 4 = 0) (hva : va.toNat % 4 = 0) :
    hostAligned cfg sc va 4 4 = true := by
  have sub : ∀ base : Word, base.toNat % 4 = 0 → (va - base).toNat % 4 = 0 := by
    intro base h
    have := base.isLt
    rw [BitVec.toNat_sub]
    omega
  have h1 := sub stackBase (by decide)
  have h2 := sub inputBase (by decide)
  have h3 := sub heapBase (by decide)
  have hr : ramOk cfg va 4 = true := hw
  have ho : hostOffset cfg sc va 4 % 4 = 0 := by
    unfold hostOffset
    cases a : inStack cfg va 4
    · cases b : inRegion inputBase cfg.inputLen.toNat va 4
      · cases c : inRegion heapBase cfg.heapLen.toNat va 4
        · simp [ramOk, a, b, c] at hr
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact h3
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, stackOffset, frameSize]
      split <;> omega
  simp only [hostAligned, ho, BEq.rfl, Bool.or_true]

section syscalls

variable {cfg : Cfg} {ro : Bytes} {s s1 : St}

/-- `sol_memcpy_`'s refusal of overlapping ranges. -/
def copyOverlaps (s : St) : Prop :=
  s.regs 3 ≠ 0#64 ∧
    (if s.regs 2 ≤ s.regs 1 then s.regs 1 - s.regs 2 else s.regs 2 - s.regs 1) < s.regs 3

/-- **`sysCopy` within memory is the copy loop.** -/
theorem sysCopy_loop {noOverlap back : Bool} {fuel : Nat}
    (hc : consume cfg s (memOpCost (s.regs 3)) = some s1)
    (hov : noOverlap = true → ¬ copyOverlaps s)
    (hs : canWrite cfg (s.regs 2) (s.regs 3).toNat = true)
    (hd : canWrite cfg (s.regs 1) (s.regs 3).toNat = true)
    (hok : CopyOk back ⟨s.regs 1, s.regs 2, s.regs 3⟩) (hf : (s.regs 3).toNat ≤ fuel) :
    sysCopy cfg ro noOverlap s =
      ret0 { s1 with mem := copyLoop back fuel s1.mem ⟨s.regs 1, s.regs 2, s.regs 3⟩ } 0#64 := by
  have hov' : ¬ (noOverlap = true ∧ s.regs 3 ≠ 0#64 ∧
      (if s.regs 2 ≤ s.regs 1 then s.regs 1 - s.regs 2 else s.regs 2 - s.regs 1) < s.regs 3) :=
    fun h => hov h.1 h.2
  simp only [sysCopy, hc, Option.bind_some, hov', ↓reduceIte, readSlice_ram hs,
    writeSlice_ram (readBytes_length _ _ _) hd]
  rw [copyLoop_eq back fuel s1.mem ⟨s.regs 1, s.regs 2, s.regs 3⟩ hf hok]

/-- **`sysCopy` from bytes the loop does not write**, `rd` at `src'` (`readSlice_ro`). -/
theorem sysCopy_loop_from {noOverlap back : Bool} {fuel : Nat} {rd : Bytes} {src' : Word}
    (hc : consume cfg s (memOpCost (s.regs 3)) = some s1)
    (hov : noOverlap = true → ¬ copyOverlaps s)
    (hs : readSlice cfg s1.mem ro (s.regs 2) (s.regs 3).toNat =
      some (readBytes rd src' (s.regs 3).toNat))
    (hd : canWrite cfg (s.regs 1) (s.regs 3).toNat = true)
    (hfit : (s.regs 1).toNat + (s.regs 3).toNat ≤ 2 ^ 64) (hf : (s.regs 3).toNat ≤ fuel) :
    sysCopy cfg ro noOverlap s =
      ret0 { s1 with mem := copyFromLoop back rd fuel s1.mem ⟨s.regs 1, src', s.regs 3⟩ }
        0#64 := by
  have hov' : ¬ (noOverlap = true ∧ s.regs 3 ≠ 0#64 ∧
      (if s.regs 2 ≤ s.regs 1 then s.regs 1 - s.regs 2 else s.regs 2 - s.regs 1) < s.regs 3) :=
    fun h => hov h.1 h.2
  simp only [sysCopy, hc, Option.bind_some, hov', ↓reduceIte, hs,
    writeSlice_ram (readBytes_length _ _ _) hd]
  rw [copyFromLoop_eq back rd fuel s1.mem ⟨s.regs 1, src', s.regs 3⟩ hf hfit]

/-- **`sysSet` is the fill loop.** -/
theorem sysSet_loop {back : Bool} {fuel : Nat} {src' : Word}
    (hc : consume cfg s (memOpCost (s.regs 3)) = some s1)
    (hd : canWrite cfg (s.regs 1) (s.regs 3).toNat = true)
    (hfit : (s.regs 1).toNat + (s.regs 3).toNat ≤ 2 ^ 64) (hf : (s.regs 3).toNat ≤ fuel) :
    sysSet cfg s =
      ret0 { s1 with
        mem := fillLoop back (fillWord (s.regs 2)) fuel s1.mem ⟨s.regs 1, src', s.regs 3⟩ }
        0#64 := by
  simp only [sysSet, hc, Option.bind_some, writeSlice_ram List.length_replicate hd]
  rw [fillLoop_eq back (s.regs 2) fuel s1.mem ⟨s.regs 1, src', s.regs 3⟩ hf hfit]

/-- **`sysCmp` is the compare loop, then a copy of four bytes** from `res` at `cell`, which
holds the difference (`readBytes_pat_result`, `readBytes_eq_leBytes`). The operands' bytes are `ma` at `a'` and `mb` at `b'` (`readSlice_ram`,
`readSlice_ro`). -/
theorem sysCmp_loop {sc : SysCfg} {back : Bool} {fuel fuel' : Nat} {ma mb res : Bytes}
    {a' b' cell : Word} (hc : consume cfg s (memOpCost (s.regs 3)) = some s1)
    (ha : readSlice cfg s1.mem ro (s.regs 1) (s.regs 3).toNat =
      some (readBytes ma a' (s.regs 3).toNat))
    (hb : readSlice cfg s1.mem ro (s.regs 2) (s.regs 3).toNat =
      some (readBytes mb b' (s.regs 3).toNat))
    (hfit : a'.toNat + (s.regs 3).toNat ≤ 2 ^ 64) (hf : (s.regs 3).toNat ≤ fuel)
    (hres : readBytes res cell 4 =
      leBytes ((cmpLoop ma mb fuel ⟨a', b', s.regs 3⟩ 0#32).setWidth 64) 4)
    (hd : canWrite cfg (s.regs 4) 4 = true) (hfit4 : (s.regs 4).toNat + 4 ≤ 2 ^ 64)
    (hal : hostAligned cfg sc (s.regs 4) 4 4 = true) (hf' : 4 ≤ fuel') :
    sysCmp cfg sc ro s =
      ret0 { s1 with mem := copyFromLoop back res fuel' s1.mem ⟨s.regs 4, cell, 4#64⟩ } 0#64 := by
  have hl : ∀ v, (leBytes v 4).length = 4 := fun _ => rfl
  simp only [sysCmp, hc, Option.bind_some, ha, hb, writeSlice_ram (hl _) hd, hal, ↓reduceIte]
  rw [copyFromLoop_eq back res fuel' s1.mem ⟨s.regs 4, cell, 4#64⟩ hf' hfit4]
  show _ = ret0 { s1 with mem := writeBytes s1.mem (s.regs 4) (readBytes res cell 4) } 0#64
  rw [hres,
    cmpLoop_eq ma mb fuel ⟨a', b', s.regs 3⟩ 0#32 hf hfit]
  rfl

end syscalls

end PanZk.Zkvm.SbpfWordSem

#assert_std_axioms
  PanZk.Zkvm.SbpfWordSem.copyLoop_eq
  PanZk.Zkvm.SbpfWordSem.copyFromLoop_eq
  PanZk.Zkvm.SbpfWordSem.fillLoop_eq
  PanZk.Zkvm.SbpfWordSem.cmpLoop_eq
  PanZk.Zkvm.SbpfWordSem.sysCopy_loop
  PanZk.Zkvm.SbpfWordSem.sysCopy_loop_from
  PanZk.Zkvm.SbpfWordSem.sysSet_loop
  PanZk.Zkvm.SbpfWordSem.sysCmp_loop
