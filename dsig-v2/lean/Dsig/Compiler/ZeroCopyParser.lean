import Dsig.Compiler.WRegion
import Dsig.Automata.Compositional

/-! # `Dsig.Compiler.ZeroCopyParser`: 3-primitive Lean-verified zero-copy parser kit

Implements and verifies the three reusable zero-copy parser primitives over `WRegion` and the
unified binary spine:

1. **`SliceView`**: `O(1)` unaligned subword read of `1..=8` bytes at an arbitrary byte offset
   `off` using only `2` aligned `Word64` `ShoutRead`/`Twist` lookups + shift-combine
   (`sliceView_sound`), replacing `O(N)` barrel-shifter muxes.
2. **`BijectiveTlv`**: Cinderella/Longfellow angelic skeleton verification for `ASN.1 DER`
   (`X.509`), `RFC 8949 §4.2 dCBOR`, and `RFC 8446 §5.2 TLS 1.3` records in `O(T)` `SliceView`
   reads with canonical minimal-length enforcement, container depth-stack invariants, bijective
   cursor coverage, and explicit parsed-field extraction (`extractTlvFields`, `bijectiveTlv_sound`).
3. **`ShoutDfa`**: Table-driven byte automaton (`s_{i+1} = T_DFA[s_i || byte_i]` in 1 `Shout`
   lookup per byte) with machine-checked characteristic-2 exact 1-hotness guard
   (`e1 = 1 ∧ e2 = 0`, `char2OneHot4_iff_weight_one`, rejecting Hamming-weight-3 forgery),
   explicit trace extractor, and soundness/completeness (`shoutDfa_sound`, `shoutDfa_complete`).
-/

namespace Dsig.Compiler.ZeroCopyParser

open Dsig.Compiler.WRegion
open Dsig.Automata (FinDfa finDfaAccepts finDfaRunFrom)

set_option autoImplicit false

/-! ## Primitive 1: `SliceView` — `O(1)` Unaligned Subword Read via 2 Aligned `Word64` Lookups -/

/-- Pack a byte buffer into little-endian 64-bit aligned words (`words i` holds bytes `8*i .. 8*i+7`). -/
def packWordsLE (buf : List UInt8) (wordIdx : Nat) : Word64 :=
  BitVec.ofNat 64 <|
    ((List.range 8).map fun j => (buf.getD (8 * wordIdx + j) 0).toNat * 2 ^ (8 * j)).sum

/-- Exact byte-level little-endian read of `len` bytes (`len ≤ 8`) starting at `off`. -/
def readBytesLE (buf : List UInt8) (off len : Nat) : Word64 :=
  BitVec.ofNat 64 <|
    ((List.range (min len 8)).map fun j => (buf.getD (off + j) 0).toNat * 2 ^ (8 * j)).sum

/-- Low-`len`-byte mask in `Word64`. -/
def sliceViewMask (len : Nat) : Word64 :=
  if len ≥ 8 then BitVec.allOnes 64 else BitVec.ofNat 64 (2 ^ (8 * len) - 1)

/-- Combine two consecutive aligned 64-bit words `w0 = words[off/8]`, `w1 = words[off/8 + 1]`
at byte shift `byteShift = off % 8` and mask to `len` bytes. -/
def sliceViewCombine (w0 w1 : Word64) (byteShift len : Nat) : Word64 :=
  let bitShift := 8 * byteShift
  let combined := if byteShift == 0 then w0 else (w0 >>> bitShift) ||| (w1 <<< (64 - bitShift))
  combined &&& sliceViewMask len

/-- `O(1)` unaligned subword read: performs only 2 aligned `Word64` reads (`off/8` and `off/8 + 1`). -/
def sliceViewRead (words : Nat → Word64) (off len : Nat) : Word64 :=
  sliceViewCombine (words (off / 8)) (words (off / 8 + 1)) (off % 8) len

/-- Explicit extractor for a `SliceView` subword from packed `Word64` memory. -/
abbrev extractSliceView := sliceViewRead

private theorem byteSum_testBit :
    ∀ (k : Nat) (f : Nat → UInt8) (b : Nat),
      (((List.range k).map fun j => (f j).toNat * 2 ^ (8 * j)).sum).testBit b =
        if b / 8 < k then (f (b / 8)).toNat.testBit (b % 8) else false
  | 0, _, _ => by simp
  | k + 1, f, b => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hloBound : ((List.range k).map fun j => (f j).toNat * 2 ^ (8 * j)).sum < 2 ^ (8 * k) := by
      clear b
      induction k with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hf : (f m).toNat < 256 := (f m).toBitVec.isLt
        have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
          rw [show 8 * (m + 1) = 8 + 8 * m by omega, Nat.pow_add]
        have hmul : (f m).toNat * 2 ^ (8 * m) + 2 ^ (8 * m) ≤ 256 * 2 ^ (8 * m) := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
    have hshift : (f k).toNat * 2 ^ (8 * k) = (f k).toNat <<< (8 * k) := by
      rw [Nat.shiftLeft_eq]
    rw [hshift]
    have hdisj :
        (((List.range k).map fun j => (f j).toNat * 2 ^ (8 * j)).sum + ((f k).toNat <<< (8 * k))).testBit b =
        ((((List.range k).map fun j => (f j).toNat * 2 ^ (8 * j)).sum).testBit b ||
          ((f k).toNat <<< (8 * k)).testBit b) := by
      have hcomm : ((List.range k).map fun j => (f j).toNat * 2 ^ (8 * j)).sum + ((f k).toNat <<< (8 * k)) =
          2 ^ (8 * k) * (f k).toNat + ((List.range k).map fun j => (f j).toNat * 2 ^ (8 * j)).sum := by
        rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]
      rw [hcomm, Nat.testBit_two_pow_mul_add _ hloBound]
      by_cases hlt : b < 8 * k
      · have hge : ¬ (8 * k ≤ b) := by omega
        simp [hlt, Nat.testBit_shiftLeft, hge]
      · have hge : 8 * k ≤ b := Nat.le_of_not_lt hlt
        have hloZero : (((List.range k).map fun j => (f j).toNat * 2 ^ (8 * j)).sum).testBit b = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hloBound (Nat.pow_le_pow_right (by decide) hge))
        simp [hlt, hloZero, Nat.testBit_shiftLeft, hge]
    rw [hdisj, byteSum_testBit k f b, Nat.testBit_shiftLeft]
    by_cases h1 : b / 8 < k
    · have h1' : b / 8 < k + 1 := by omega
      have hge : ¬ (8 * k ≤ b) := by omega
      simp [h1, h1', hge]
    · by_cases h2 : b / 8 = k
      · have hge : 8 * k ≤ b := by omega
        have hsub : b - 8 * k = b % 8 := by omega
        simp [hge, hsub, h2]
      · have h1' : ¬ (b / 8 < k + 1) := by omega
        have hge : 8 * k ≤ b := by omega
        have hf : (f k).toNat < 2 ^ (b - 8 * k) := by
          have hlt256 : (f k).toNat < 2 ^ 8 := (f k).toBitVec.isLt
          exact Nat.lt_of_lt_of_le hlt256 (Nat.pow_le_pow_right (by decide) (by omega))
        simp [h1, h1', hge, Nat.testBit_lt_two_pow hf]

private theorem packWordsLE_getLsbD (buf : List UInt8) (w b : Nat) (hb : b < 64) :
    (packWordsLE buf w).getLsbD b = (buf.getD (8 * w + b / 8) 0).toNat.testBit (b % 8) := by
  unfold packWordsLE
  rw [BitVec.getLsbD_ofNat, byteSum_testBit]
  have h1 : b / 8 < 8 := by omega
  simp [hb, h1]

private theorem readBytesLE_getLsbD (buf : List UInt8) (off len b : Nat) (hb : b < 64) :
    (readBytesLE buf off len).getLsbD b =
      if b / 8 < min len 8 then (buf.getD (off + b / 8) 0).toNat.testBit (b % 8) else false := by
  unfold readBytesLE
  rw [BitVec.getLsbD_ofNat, byteSum_testBit]
  simp [hb]

private theorem sliceViewMask_getLsbD (len b : Nat) (hb : b < 64) :
    (sliceViewMask len).getLsbD b = decide (b / 8 < min len 8) := by
  unfold sliceViewMask
  by_cases hlen : len ≥ 8
  · have hmin : min len 8 = 8 := by omega
    have hlt : b / 8 < 8 := by omega
    simp only [hlen, ↓reduceIte, hmin, hlt, decide_true]
    have hall : BitVec.allOnes 64 = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
    rw [hall, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hb]
  · have hmin : min len 8 = len := by omega
    simp only [hlen, ↓reduceIte, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and,
      Nat.testBit_two_pow_sub_one, hmin]
    by_cases hbl : b < 8 * len
    · have : b / 8 < len := by omega
      simp [hbl, this]
    · have : ¬ (b / 8 < len) := by omega
      simp [hbl, this]

/-- `SliceView` soundness theorem:
For ANY byte buffer `buf`, ANY byte offset `off`, and ANY length `len` (`0..=8`), the `O(1)`
2-word unaligned subword read `sliceViewRead (packWordsLE buf) off len` equals the exact
byte-level little-endian read `readBytesLE buf off len` bit-for-bit! -/
theorem sliceView_sound (buf : List UInt8) (off len : Nat) :
    sliceViewRead (packWordsLE buf) off len = readBytesLE buf off len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [sliceViewRead, sliceViewCombine, BitVec.getLsbD_and, sliceViewMask_getLsbD len i hi,
    readBytesLE_getLsbD buf off len i hi]
  by_cases hmask : i / 8 < min len 8
  · simp only [hmask, decide_true, Bool.and_true, ↓reduceIte]
    have hmodLt : off % 8 < 8 := Nat.mod_lt off (by decide)
    have hoffEq : 8 * (off / 8) + off % 8 = off := Nat.div_add_mod off 8
    by_cases hshift0 : off % 8 = 0
    · simp only [hshift0, beq_self_eq_true, ↓reduceIte]
      rw [packWordsLE_getLsbD buf (off / 8) i hi]
      have hidx : 8 * (off / 8) + i / 8 = off + i / 8 := by omega
      rw [hidx]
    · have hne : (off % 8 == 0) = false := beq_false_of_ne hshift0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      by_cases hcross : i + 8 * (off % 8) < 64
      · have hltShift : i < 64 - 8 * (off % 8) := by omega
        simp only [hltShift, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
        rw [packWordsLE_getLsbD buf (off / 8) (8 * (off % 8) + i) (by omega)]
        have hdiv : (8 * (off % 8) + i) / 8 = off % 8 + i / 8 := by omega
        have hmod : (8 * (off % 8) + i) % 8 = i % 8 := by omega
        have hidx : 8 * (off / 8) + (off % 8 + i / 8) = off + i / 8 := by omega
        rw [hdiv, hmod, hidx]
      · have hnotLt : ¬ (i < 64 - 8 * (off % 8)) := by omega
        have hw0False : (packWordsLE buf (off / 8)).getLsbD (8 * (off % 8) + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
            (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
        simp only [hw0False, Bool.false_or, hnotLt, decide_false, Bool.not_false, hi, decide_true,
          Bool.true_and]
        rw [packWordsLE_getLsbD buf (off / 8 + 1) (i - (64 - 8 * (off % 8))) (by omega)]
        have hdiv : (i - (64 - 8 * (off % 8))) / 8 = off % 8 + i / 8 - 8 := by omega
        have hmod : (i - (64 - 8 * (off % 8))) % 8 = i % 8 := by omega
        have hidx : 8 * (off / 8 + 1) + (off % 8 + i / 8 - 8) = off + i / 8 := by omega
        rw [hdiv, hmod, hidx]
  · simp [hmask]

/-- Compile an `O(1)` `SliceView` subword read of fixed length `len ≤ 8` at runtime byte offset
`inp 0` (from public/committed `Binary Shout` word table `tableId`) directly into a `WRegion`
using ONLY `2` `shoutRead` nodes (no `O(N)` barrel shifter!). -/
def sliceViewWRegion (tableId : Nat) (len : Nat) : WRegion :=
  let mask := sliceViewMask len
  -- Dynamic shift by `bitShift = 8 * (off & 7)` using 3-bit conditional mux (`8`, `16`, `32` bits!)
  -- instead of `O(N)` buffer barrel-shifter!
  .mk [.word64]
    [ .const64 1#64,                                -- 0: live = 1
      .shiftConst .lsr (.inp 0) 3,                  -- 1: wordIdx = off >>> 3
      .binOp .add (.out 1 0) (.out 0 0),            -- 2: wordIdx + 1
      .shoutRead tableId (.out 0 0) (.out 1 0),     -- 3: w0 = table[wordIdx]
      .shoutRead tableId (.out 0 0) (.out 2 0),     -- 4: w1 = table[wordIdx + 1]
      .const64 7#64,                                -- 5: 7
      .binOp .and (.inp 0) (.out 5 0),              -- 6: byteShift = off & 7
      -- 3-bit right-shift on `w0` by `8 * byteShift` (bits 0,1,2 of byteShift):
      .const64 1#64,                                -- 7: bit 0 mask
      .binOp .and (.out 6 0) (.out 7 0),            -- 8: b0
      .gamma (.out 8 0) [.out 3 0]
        (.mk [.word64] [.shiftConst .lsr (.inp 0) 8] [.out 0 0])
        (.mk [.word64] [] [.inp 0]),                -- 9: w0_1
      .const64 2#64,                                -- 10: bit 1 mask
      .binOp .and (.out 6 0) (.out 10 0),           -- 11: b1
      .gamma (.out 11 0) [.out 9 0]
        (.mk [.word64] [.shiftConst .lsr (.inp 0) 16] [.out 0 0])
        (.mk [.word64] [] [.inp 0]),                -- 12: w0_2
      .const64 4#64,                                -- 13: bit 2 mask
      .binOp .and (.out 6 0) (.out 13 0),           -- 14: b2
      .gamma (.out 14 0) [.out 12 0]
        (.mk [.word64] [.shiftConst .lsr (.inp 0) 32] [.out 0 0])
        (.mk [.word64] [] [.inp 0]),                -- 15: loPart = w0 >>> (8 * byteShift)
      -- Complement shift `w1 <<< (64 - 8 * byteShift)` when `byteShift != 0`, else `0`:
      .const64 8#64,                                -- 16: 8
      .binOp .sub (.out 16 0) (.out 6 0),           -- 17: remBytes = 8 - byteShift
      .gamma (.out 6 0) [.out 4 0, .out 17 0]
        (.mk [.word64, .word64]
          [ .const64 1#64, .binOp .and (.inp 1) (.out 0 0),
            .gamma (.out 1 0) [.inp 0]
              (.mk [.word64] [.shiftConst .lsl (.inp 0) 8] [.out 0 0])
              (.mk [.word64] [] [.inp 0]),
            .const64 2#64, .binOp .and (.inp 1) (.out 3 0),
            .gamma (.out 4 0) [.out 2 0]
              (.mk [.word64] [.shiftConst .lsl (.inp 0) 16] [.out 0 0])
              (.mk [.word64] [] [.inp 0]),
            .const64 4#64, .binOp .and (.inp 1) (.out 6 0),
            .gamma (.out 7 0) [.out 5 0]
              (.mk [.word64] [.shiftConst .lsl (.inp 0) 32] [.out 0 0])
              (.mk [.word64] [] [.inp 0]) ]
          [.out 8 0])
        (.mk [.word64, .word64] [.const64 0#64] [.out 0 0]), -- 18: hiPart
      .binOp .or (.out 15 0) (.out 18 0),           -- 19: combined
      .const64 mask,                                -- 20: mask
      .binOp .and (.out 19 0) (.out 20 0) ]         -- 21: masked result
    [.out 21 0]

/-- Concrete witness & boundary check for `SliceView`: reads an unaligned 4-byte word crossing the
8-byte boundary (offset 6 across words 0 and 1) and verifies both `sliceViewRead` and
`sliceViewWRegion` agree with `readBytesLE`, while shifting offset by 1 disagrees. -/
def sampleSliceBuf : List UInt8 :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0xAA, 0xBB, 0xCC, 0xDD, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F, 0x10]

theorem sliceView_unaligned_boundary_witness_and_falsifier :
    let words := [packWordsLE sampleSliceBuf 0, packWordsLE sampleSliceBuf 1, 0#64]
    sliceViewRead (packWordsLE sampleSliceBuf) 6 4 = 0xDDCCBBAA#64 ∧
    sliceViewRead (packWordsLE sampleSliceBuf) 7 4 ≠ 0xDDCCBBAA#64 ∧
    (match (sliceViewWRegion 0 4).eval [.w64 6#64] (WExecState.empty [words]) with
     | some (outs, st') => outs == [.w64 0xDDCCBBAA#64] && st'.shoutTrace.length == 2
     | none => false) = true := by
  decide +kernel

/-! ## Primitive 2: `BijectiveTlv` — Angelic Canonical DER / dCBOR / TLS 1.3 Skeleton Checker -/

/-- Supported canonical wire framing formats. -/
inductive TlvFormat where
  /-- ASN.1 DER (`X.509` certificates, SPKI, ECDSA/ML-DSA structures): strict minimal lengths. -/
  | der
  /-- RFC 8949 §4.2 canonical dCBOR: strict minimal integer/length headers. -/
  | dcbor
  /-- RFC 8446 §5.2 TLS 1.3 record framing: `[content_type, 0x03, 0x03, len_hi, len_lo]`. -/
  | tls13
  deriving DecidableEq, Repr

/-- One angelic token in the prover-supplied TLV skeleton. -/
structure TlvToken where
  off : Nat
  tag : Nat
  hdrLen : Nat
  valLen : Nat
  depth : Nat
  isConstructed : Bool
  deriving DecidableEq, Repr

/-- Explicitly extracted parsed TLV field (from `extractTlvFields`). -/
structure ParsedTlvField where
  off : Nat
  tag : Nat
  hdrLen : Nat
  valLen : Nat
  depth : Nat
  isConstructed : Bool
  valOffset : Nat
  valPrefix : Word64
  deriving DecidableEq, Repr

/-- Extract byte `k < 8` from a `Word64` returned by `sliceViewRead`. -/
def byteOfWord (w : Word64) (k : Nat) : Nat :=
  ((w >>> (8 * k)) &&& 0xFF#64).toNat

private theorem byteOfWord_readBytesLE (buf : List UInt8) (off k : Nat) (hk : k < 5) :
    byteOfWord (readBytesLE buf off 5) k = (buf.getD (off + k) 0).toNat := by
  unfold byteOfWord
  have hlt1 : (((readBytesLE buf off 5 >>> (8 * k)) &&& 0xFF#64)).toNat < 256 := by
    rw [BitVec.toNat_and]
    change (readBytesLE buf off 5 >>> (8 * k)).toNat &&& (2 ^ 8 - 1) < 2 ^ 8
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hlt2 : (buf.getD (off + k) 0).toNat < 256 := (buf.getD (off + k) 0).toBitVec.isLt
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases hbit : bit < 8
  · have h64 : bit < 64 := by omega
    have htest : (((readBytesLE buf off 5 >>> (8 * k)) &&& 0xFF#64)).toNat.testBit bit =
        ((readBytesLE buf off 5 >>> (8 * k)) &&& 0xFF#64).getLsbD bit := rfl
    rw [htest, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    have hff : (0xFF#64 : Word64).getLsbD bit = true := by
      have : (0xFF#64 : Word64) = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
      rw [this, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      simp [h64, hbit]
    rw [hff, Bool.and_true]
    have hkb : 8 * k + bit < 64 := by omega
    rw [readBytesLE_getLsbD buf off 5 (8 * k + bit) hkb]
    have hdiv : (8 * k + bit) / 8 = k := by omega
    have hmod : (8 * k + bit) % 8 = bit := by omega
    have hmin : k < min 5 8 := by omega
    simp only [hdiv, hmod, hmin, ↓reduceIte]
  · have hpow : 2 ^ 8 ≤ 2 ^ bit := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 hpow)]

/-- Check canonical header bytes `(b0, b1, b2, b3, b4)` against `tok` for `fmt`. -/
def checkCanonicalHeaderBytes (fmt : TlvFormat) (b0 b1 b2 b3 b4 : Nat) (tok : TlvToken) : Bool :=
  match fmt with
  | .der =>
    tok.tag == b0 &&
    if b1 < 0x80 then
      tok.hdrLen == 2 && tok.valLen == b1
    else if b1 == 0x81 then
      tok.hdrLen == 3 && b2 ≥ 0x80 && tok.valLen == b2
    else if b1 == 0x82 then
      let l := b2 * 256 + b3
      tok.hdrLen == 4 && l ≥ 0x100 && tok.valLen == l
    else false
  | .dcbor =>
    let maj := b0 / 32
    let ai := b0 % 32
    let checkLen (arg : Nat) : Bool :=
      if maj == 2 || maj == 3 then !tok.isConstructed && tok.valLen == arg
      else if maj == 0 || maj == 1 then !tok.isConstructed && tok.valLen == 0
      else if maj == 4 || maj == 5 then tok.isConstructed
      else false
    tok.tag == b0 &&
    if ai < 24 then
      tok.hdrLen == 1 && checkLen ai
    else if ai == 24 then
      tok.hdrLen == 2 && b1 ≥ 24 && checkLen b1
    else if ai == 25 then
      let l := b1 * 256 + b2
      tok.hdrLen == 3 && l ≥ 256 && checkLen l
    else if ai == 26 then
      let l := ((b1 * 256 + b2) * 256 + b3) * 256 + b4
      tok.hdrLen == 5 && l ≥ 65536 && checkLen l
    else false
  | .tls13 =>
    let l := b3 * 256 + b4
    tok.tag == b0 && b1 == 0x03 && b2 == 0x03 && tok.hdrLen == 5 && tok.valLen == l

/-- `O(1)` header check via ONE `sliceViewRead` of 5 bytes at `tok.off`. -/
def checkHeaderSliceView (fmt : TlvFormat) (words : Nat → Word64) (tok : TlvToken) : Bool :=
  let hw := sliceViewRead words tok.off 5
  checkCanonicalHeaderBytes fmt
    (byteOfWord hw 0) (byteOfWord hw 1) (byteOfWord hw 2) (byteOfWord hw 3) (byteOfWord hw 4) tok

/-- Direct byte-level specification of canonical header validity at `tok.off` in `buf`. -/
def checkHeaderBufSpec (fmt : TlvFormat) (buf : List UInt8) (tok : TlvToken) : Bool :=
  checkCanonicalHeaderBytes fmt
    (buf.getD (tok.off + 0) 0).toNat
    (buf.getD (tok.off + 1) 0).toNat
    (buf.getD (tok.off + 2) 0).toNat
    (buf.getD (tok.off + 3) 0).toNat
    (buf.getD (tok.off + 4) 0).toNat
    tok

theorem checkHeaderSliceView_eq_bufSpec (fmt : TlvFormat) (buf : List UInt8) (tok : TlvToken) :
    checkHeaderSliceView fmt (packWordsLE buf) tok = checkHeaderBufSpec fmt buf tok := by
  unfold checkHeaderSliceView checkHeaderBufSpec
  rw [sliceView_sound buf tok.off 5]
  dsimp only
  rw [byteOfWord_readBytesLE buf tok.off 0 (by decide),
      byteOfWord_readBytesLE buf tok.off 1 (by decide),
      byteOfWord_readBytesLE buf tok.off 2 (by decide),
      byteOfWord_readBytesLE buf tok.off 3 (by decide),
      byteOfWord_readBytesLE buf tok.off 4 (by decide)]

/-- Pop every container boundary from `stack` that ends exactly at `curOff`. -/
def popEnded : List Nat → Nat → List Nat
  | [], _ => []
  | top :: rest, curOff => if top == curOff then popEnded rest curOff else top :: rest

/-- Walk the angelic TLV token skeleton in `O(T)` `SliceView` reads, verifying canonical minimal
lengths, contiguous cursor chaining, and nested container boundaries. -/
def checkBijectiveTlvGo (fmt : TlvFormat) (words : Nat → Word64) (bufLen : Nat) :
    Nat → List Nat → List TlvToken → Bool
  | curOff, stack, [] =>
    let stack' := popEnded stack curOff
    curOff == bufLen && stack'.isEmpty
  | curOff, stack, tok :: rest =>
    let stack' := popEnded stack curOff
    let tokEnd := tok.off + tok.hdrLen + tok.valLen
    let withinParent := match stack' with | [] => true | pEnd :: _ => tokEnd ≤ pEnd
    let ok := tok.off == curOff &&
              tok.depth == stack'.length &&
              tok.hdrLen > 0 &&
              tokEnd ≤ bufLen &&
              withinParent &&
              checkHeaderSliceView fmt words tok
    if !ok then false
    else if tok.isConstructed then
      checkBijectiveTlvGo fmt words bufLen (tok.off + tok.hdrLen) (tokEnd :: stack') rest
    else
      checkBijectiveTlvGo fmt words bufLen tokEnd stack' rest

/-- Top-level `O(T)` `BijectiveTlv` verifier over packed `Word64` memory. -/
def checkBijectiveTlv (fmt : TlvFormat) (words : Nat → Word64) (bufLen : Nat)
    (tokens : List TlvToken) : Bool :=
  checkBijectiveTlvGo fmt words bufLen 0 [] tokens

/-- **Explicit parsed-field extractor** (`extractTlvFields`): reads every field's payload offset
and up to 8-byte value prefix directly via `O(1)` `SliceView` reads. -/
def extractTlvFields (words : Nat → Word64) (tokens : List TlvToken) : List ParsedTlvField :=
  tokens.map fun tok =>
    let valOff := tok.off + tok.hdrLen
    { off := tok.off
      tag := tok.tag
      hdrLen := tok.hdrLen
      valLen := tok.valLen
      depth := tok.depth
      isConstructed := tok.isConstructed
      valOffset := valOff
      valPrefix := sliceViewRead words valOff (min tok.valLen 8) }

/-- Byte-level semantic specification satisfied by every extracted `ParsedTlvField`. -/
def TlvFieldMatchesBuf (fmt : TlvFormat) (buf : List UInt8) (f : ParsedTlvField) : Prop :=
  f.off + f.hdrLen + f.valLen ≤ buf.length ∧
  f.valOffset = f.off + f.hdrLen ∧
  checkHeaderBufSpec fmt buf ⟨f.off, f.tag, f.hdrLen, f.valLen, f.depth, f.isConstructed⟩ = true ∧
  f.valPrefix = readBytesLE buf f.valOffset (min f.valLen 8)

private theorem checkBijectiveTlvGo_all_fields
    (fmt : TlvFormat) (buf : List UInt8) :
    ∀ (curOff : Nat) (stack : List Nat) (tokens : List TlvToken),
      checkBijectiveTlvGo fmt (packWordsLE buf) buf.length curOff stack tokens = true →
      ∀ f ∈ extractTlvFields (packWordsLE buf) tokens, TlvFieldMatchesBuf fmt buf f
  | _, _, [], _, f, hf => by cases hf
  | curOff, stack, tok :: rest, hok, f, hf => by
    unfold checkBijectiveTlvGo at hok
    dsimp only at hok
    by_cases hstep :
        (tok.off == curOff && tok.depth == (popEnded stack curOff).length &&
          decide (tok.hdrLen > 0) && decide (tok.off + tok.hdrLen + tok.valLen ≤ buf.length) &&
          (match popEnded stack curOff with | [] => true | pEnd :: _ => decide (tok.off + tok.hdrLen + tok.valLen ≤ pEnd)) &&
          checkHeaderSliceView fmt (packWordsLE buf) tok) = true
    · simp only [hstep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [extractTlvFields, List.map_cons, List.mem_cons] at hf
      rcases hf with rfl | hrest
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
        refine ⟨hstep.1.1.2, rfl, ?_, ?_⟩
        · rw [← checkHeaderSliceView_eq_bufSpec]; exact hstep.2
        · exact sliceView_sound buf (tok.off + tok.hdrLen) (min tok.valLen 8)
      · split at hok
        · exact checkBijectiveTlvGo_all_fields fmt buf _ _ rest hok f hrest
        · exact checkBijectiveTlvGo_all_fields fmt buf _ _ rest hok f hrest
    · simp [hstep] at hok

/-- `BijectiveTlv` soundness theorem (explicit extractor):
Whenever the `O(T)` `SliceView`-based checker `checkBijectiveTlv` accepts a prover-supplied token
skeleton on `packWordsLE buf`, EVERY parsed field returned by `extractTlvFields` is strictly
in bounds, has an exact canonical wire header in `buf` (`ASN.1 DER` / `RFC 8949 dCBOR` /
`TLS 1.3`), and has an exact little-endian payload prefix matching `readBytesLE buf`! -/
theorem bijectiveTlv_sound
    (fmt : TlvFormat) (buf : List UInt8) (tokens : List TlvToken)
    (hok : checkBijectiveTlv fmt (packWordsLE buf) buf.length tokens = true) :
    ∀ f ∈ extractTlvFields (packWordsLE buf) tokens, TlvFieldMatchesBuf fmt buf f :=
  checkBijectiveTlvGo_all_fields fmt buf 0 [] tokens hok

/-- Inhabited honest witnesses + falsifiers across all 3 formats (`DER X.509`, `dCBOR`, `TLS 1.3`):
1. Honest DER `SEQUENCE { INTEGER 0x02, OCTET STRING "hi" }` accepted & extracted;
2. Non-minimal DER length (`0x81 0x01`) REJECTED;
3. Honest canonical dCBOR `[h'aabb']` accepted, non-canonical `0x18 0x02` REJECTED;
4. Honest TLS 1.3 `ApplicationData` (`0x17 0x03 0x03 0x00 0x04 "PING"`) accepted, trailing-junk
   and token-gap forgeries REJECTED! -/
def sampleDerBuf : List UInt8 :=
  [0x30, 0x07, 0x02, 0x01, 0x02, 0x04, 0x02, 0x68, 0x69]

def sampleDerTokens : List TlvToken :=
  [ ⟨0, 0x30, 2, 7, 0, true⟩,
    ⟨2, 0x02, 2, 1, 1, false⟩,
    ⟨5, 0x04, 2, 2, 1, false⟩ ]

def sampleNonMinimalDerBuf : List UInt8 :=
  [0x02, 0x81, 0x01, 0x02] -- non-minimal BER length `0x81 0x01` instead of `0x01`

def sampleDcborBuf : List UInt8 :=
  [0x81, 0x42, 0xAA, 0xBB] -- canonical 1-elem array containing 2-byte bstr

def sampleDcborTokens : List TlvToken :=
  [ ⟨0, 0x81, 1, 3, 0, true⟩,
    ⟨1, 0x42, 1, 2, 1, false⟩ ]

def sampleNonCanonDcborBuf : List UInt8 :=
  [0x18, 0x05] -- non-canonical uint 5 (`ai = 24` with value `< 24`)

def sampleTls13Buf : List UInt8 :=
  [0x17, 0x03, 0x03, 0x00, 0x04, 0x50, 0x49, 0x4E, 0x47]

def sampleTls13Tokens : List TlvToken :=
  [ ⟨0, 0x17, 5, 4, 0, false⟩ ]

theorem bijectiveTlv_honest_witnesses_and_falsifiers :
    checkBijectiveTlv .der (packWordsLE sampleDerBuf) sampleDerBuf.length sampleDerTokens = true ∧
    checkBijectiveTlv .der (packWordsLE sampleNonMinimalDerBuf) sampleNonMinimalDerBuf.length
      [⟨0, 0x02, 3, 1, 0, false⟩] = false ∧
    checkBijectiveTlv .dcbor (packWordsLE sampleDcborBuf) sampleDcborBuf.length sampleDcborTokens = true ∧
    checkBijectiveTlv .dcbor (packWordsLE sampleNonCanonDcborBuf) sampleNonCanonDcborBuf.length
      [⟨0, 0x18, 2, 0, 0, false⟩] = false ∧
    checkBijectiveTlv .tls13 (packWordsLE sampleTls13Buf) sampleTls13Buf.length sampleTls13Tokens = true ∧
    -- Trailing unparsed byte rejected:
    checkBijectiveTlv .tls13 (packWordsLE (sampleTls13Buf ++ [0x00])) (sampleTls13Buf.length + 1)
      sampleTls13Tokens = false ∧
    -- Gap between tokens rejected:
    checkBijectiveTlv .der (packWordsLE sampleDerBuf) sampleDerBuf.length
      [⟨0, 0x30, 2, 7, 0, true⟩, ⟨5, 0x04, 2, 2, 1, false⟩] = false := by
  decide +kernel

/-! ## Primitive 3: `ShoutDfa` — Table-Driven Byte Automaton & Exact Char-2 1-Hotness Guard -/

/-- Exact characteristic-2 1-hotness check on a `B = 4` indicator chunk `(b0, b1, b2, b3)`:
* `e1 = b0 ⊕ b1 ⊕ b2 ⊕ b3 = 1` (odd Hamming weight: `{1, 3}`)
* `e2 = ⊕_{i < j} (b_i ∧ b_j) = 0` (since `C(3, 2) = 3 ≡ 1 (mod 2)`, this uniquely rejects weight 3!) -/
def char2E1 (b0 b1 b2 b3 : Bool) : Bool :=
  xor b0 (xor b1 (xor b2 b3))

def char2E2 (b0 b1 b2 b3 : Bool) : Bool :=
  xor (b0 && b1) (xor (b0 && b2) (xor (b0 && b3) (xor (b1 && b2) (xor (b1 && b3) (b2 && b3)))))

def char2OneHot4 (b0 b1 b2 b3 : Bool) : Bool :=
  char2E1 b0 b1 b2 b3 && !char2E2 b0 b1 b2 b3

/-- Exact char-2 1-hotness theorem:
Over `GF(2)`, `(e1 = 1 ∧ e2 = 0)` holds IF AND ONLY IF the Hamming weight is EXACTLY `1`! -/
theorem char2OneHot4_iff_weight_one (b0 b1 b2 b3 : Bool) :
    char2OneHot4 b0 b1 b2 b3 = true ↔ [b0, b1, b2, b3].count true = 1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Char-2 weight-3 forgery falsifier:
Hamming weight 3 (`[true, true, true, false]`) passes `e1 = 1` alone (the classic char-2 Shout/Twist
address forgery!) and is uniquely REJECTED by `char2OneHot4` (`e2 = 1 ≠ 0`). -/
theorem char2_weight3_forges_e1_rejected_by_e2 :
    char2E1 true true true false = true ∧
    char2E2 true true true false = true ∧
    char2OneHot4 true true true false = false := by
  decide

/-- Encode any byte-alphabet `FinDfa` (`alphabetSize = 256`) as a flat public `Binary Shout`
transition table `T_DFA[s * 256 + byte] = A.step s byte`. -/
def dfaShoutTable (A : FinDfa) : List Word64 :=
  (List.range A.numStates).flatMap fun s =>
    (List.range 256).map fun b => BitVec.ofNat 64 (A.step s b)

theorem dfaShoutTable_getElem (A : FinDfa) (s b : Nat) (hs : s < A.numStates) (hb : b < 256) :
    (dfaShoutTable A)[s * 256 + b]? = some (BitVec.ofNat 64 (A.step s b)) := by
  unfold dfaShoutTable
  suffices ∀ (k : Nat), s < k →
      ((List.range k).flatMap fun st => (List.range 256).map fun ch => BitVec.ofNat 64 (A.step st ch))[s * 256 + b]? =
        some (BitVec.ofNat 64 (A.step s b)) by
    exact this A.numStates hs
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hsk
    rw [List.range_succ (n := k), List.flatMap_append, List.flatMap_singleton]
    have hprefLen : ((List.range k).flatMap fun st => (List.range 256).map fun ch => BitVec.ofNat 64 (A.step st ch)).length = k * 256 := by
      clear ih hsk
      induction k with
      | zero => rfl
      | succ m ihm =>
        rw [List.range_succ (n := m), List.flatMap_append, List.flatMap_singleton, List.length_append, ihm,
          List.length_map, List.length_range]
        omega
    by_cases hlt : s < k
    · rw [List.getElem?_append_left (by rw [hprefLen]; omega)]
      exact ih hlt
    · have heq : s = k := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [hprefLen]; omega)]
      rw [hprefLen, Nat.add_sub_cancel_left]
      simp [hb]

/-- Honest `ShoutDfa` state trace builder (explicit witness generator). -/
def honestShoutDfaTraceAux (A : FinDfa) (cur : Nat) : List UInt8 → List Nat
  | [] => [cur]
  | b :: bs => cur :: honestShoutDfaTraceAux A (A.step cur b.toNat) bs

def honestShoutDfaTrace (A : FinDfa) (bs : List UInt8) : List Nat :=
  honestShoutDfaTraceAux A A.init bs

/-- Explicit trace extractor from a `ShoutDfa` witness trace. -/
def extractShoutDfaTrace (states : List Nat) : List Nat := states

/-- Check every step `s_{i+1} = T_DFA[s_i * 256 + bs[i]]` against `dfaShoutTable A`. -/
def checkShoutDfaSteps (tbl : List Word64) (numStates : Nat) : List UInt8 → List Nat → Bool
  | [], [_] => true
  | b :: bs, s0 :: s1 :: rest =>
    decide (s0 < numStates) &&
    (tbl[s0 * 256 + b.toNat]? == some (BitVec.ofNat 64 s1)) &&
    decide (s1 < 2 ^ 64) &&
    checkShoutDfaSteps tbl numStates bs (s1 :: rest)
  | _, _ => false

/-- Top-level `ShoutDfa` trace verifier: checks initial state, table transitions, and accepting
final state. -/
def checkShoutDfa (A : FinDfa) (bs : List UInt8) (states : List Nat) : Bool :=
  match states with
  | [] => false
  | s0 :: rest =>
    s0 == A.init &&
    checkShoutDfaSteps (dfaShoutTable A) A.numStates bs (s0 :: rest) &&
    A.acc ((s0 :: rest).getLast (by simp))

/-- `ShoutDfa` soundness theorem:
Any witness state trace accepted by `checkShoutDfa A bs states` (using 1 `Shout` lookup per byte
into `dfaShoutTable A`) proves `finDfaAccepts A (bs.map UInt8.toNat) = true`! -/
theorem shoutDfa_sound (A : FinDfa) (hwf : A.WF) (halpha : A.alphabetSize = 256)
    (hns : A.numStates < 2 ^ 64) (bs : List UInt8) (states : List Nat)
    (hok : checkShoutDfa A bs states = true) :
    finDfaAccepts A (bs.map UInt8.toNat) = true := by
  cases states with
  | nil => simp [checkShoutDfa] at hok
  | cons s0 rest =>
    simp only [checkShoutDfa, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hs0Eq, hsteps⟩, hacc⟩ := hok
    have hrun : ∀ (bs : List UInt8) (q0 : Nat) (qrest : List Nat),
        checkShoutDfaSteps (dfaShoutTable A) A.numStates bs (q0 :: qrest) = true →
        (q0 :: qrest).getLast (by simp) = finDfaRunFrom A q0 (bs.map UInt8.toNat) := by
      intro bs'
      induction bs' with
      | nil =>
        intro q0 qrest hst
        cases qrest with
        | nil => rfl
        | cons _ _ => simp [checkShoutDfaSteps] at hst
      | cons b bs' ih =>
        intro q0 qrest hst
        cases qrest with
        | nil => simp [checkShoutDfaSteps] at hst
        | cons s1 qrest =>
          simp only [checkShoutDfaSteps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
          obtain ⟨⟨⟨hq0, htbl⟩, hs1lt⟩, hrest⟩ := hst
          have hb : b.toNat < 256 := b.toBitVec.isLt
          rw [dfaShoutTable_getElem A q0 b.toNat hq0 hb, Option.some.injEq] at htbl
          have hstepLt : A.step q0 b.toNat < A.numStates := hwf.2 q0 hq0 b.toNat (by omega)
          have hstepEq : A.step q0 b.toNat = s1 := by
            have hcongr := congrArg BitVec.toNat htbl
            simp only [BitVec.toNat_ofNat] at hcongr
            rw [Nat.mod_eq_of_lt (Nat.lt_trans hstepLt hns), Nat.mod_eq_of_lt hs1lt] at hcongr
            exact hcongr
          simp only [List.getLast_cons (by simp : (s1 :: qrest) ≠ []), List.map_cons, finDfaRunFrom, hstepEq]
          exact ih s1 qrest hrest
    unfold finDfaAccepts
    rw [← hs0Eq, ← hrun bs s0 rest hsteps]
    exact hacc

/-- `ShoutDfa` completeness theorem:
Every accepting byte string has an explicit honest witness trace `honestShoutDfaTrace A bs`
accepted by `checkShoutDfa A bs`. -/
theorem shoutDfa_complete (A : FinDfa) (hwf : A.WF) (halpha : A.alphabetSize = 256)
    (hns : A.numStates < 2 ^ 64) (bs : List UInt8)
    (hacc : finDfaAccepts A (bs.map UInt8.toNat) = true) :
    checkShoutDfa A bs (honestShoutDfaTrace A bs) = true := by
  have haux : ∀ (bs : List UInt8) (s0 : Nat), s0 < A.numStates →
      checkShoutDfaSteps (dfaShoutTable A) A.numStates bs (honestShoutDfaTraceAux A s0 bs) = true ∧
      (honestShoutDfaTraceAux A s0 bs).getLast (by cases bs <;> simp [honestShoutDfaTraceAux]) =
        finDfaRunFrom A s0 (bs.map UInt8.toNat) := by
    intro bs
    induction bs with
    | nil => intro s0 _; exact ⟨rfl, rfl⟩
    | cons b bs ih =>
      intro s0 hs0
      have hb : b.toNat < 256 := b.toBitVec.isLt
      have hs1 : A.step s0 b.toNat < A.numStates := hwf.2 s0 hs0 b.toNat (by omega)
      obtain ⟨hstepRest, hlastRest⟩ := ih (A.step s0 b.toNat) hs1
      cases bs with
      | nil =>
        simp only [honestShoutDfaTraceAux, checkShoutDfaSteps, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, List.getLast_cons (by simp : [_] ≠ []), List.getLast_singleton,
          List.map_cons, List.map_nil, finDfaRunFrom]
        exact ⟨⟨⟨⟨hs0, dfaShoutTable_getElem A s0 b.toNat hs0 hb⟩, Nat.lt_trans hs1 hns⟩, trivial⟩, trivial⟩
      | cons b2 bs2 =>
        simp only [honestShoutDfaTraceAux] at hstepRest hlastRest ⊢
        simp only [checkShoutDfaSteps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨⟨⟨hs0, dfaShoutTable_getElem A s0 b.toNat hs0 hb⟩, Nat.lt_trans hs1 hns⟩, hstepRest⟩, ?_⟩
        rw [List.getLast_cons (by simp), hlastRest]
        rfl
  obtain ⟨hsteps, hlast⟩ := haux bs A.init hwf.1
  unfold checkShoutDfa honestShoutDfaTrace
  cases bs with
  | nil =>
    simp only [honestShoutDfaTraceAux, beq_self_eq_true, Bool.true_and, checkShoutDfaSteps,
      List.getLast_singleton]
    exact hacc
  | cons b bs =>
    simp only [honestShoutDfaTraceAux] at hsteps hlast ⊢
    simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
    exact ⟨hsteps, by rw [hlast]; exact hacc⟩

/-- Compile a `ShoutDfa` execution over `n` input bytes (`inp 0 .. inp (n-1)`) into a `WRegion`
using exactly `n` `shoutRead` lookups into public table `tableId` (1 lookup per byte!). -/
def shoutDfaWRegion (A : FinDfa) (tableId n : Nat) : WRegion :=
  let initNodes : List WNode := [.const64 1#64, .const64 (BitVec.ofNat 64 A.init)]
  let stepNodes := (List.range n).flatMap fun i =>
    let prevState : WPort := if i == 0 then .out 1 0 else .out (2 + 3 * (i - 1) + 2) 0
    let baseIdx := 2 + 3 * i
    [ .shiftConst .lsl prevState 8,                         -- baseIdx + 0: s_i << 8
      .binOp .or (.out baseIdx 0) (.inp i),                 -- baseIdx + 1: (s_i << 8) | byte_i
      .shoutRead tableId (.out 0 0) (.out (baseIdx + 1) 0) ] -- baseIdx + 2: s_{i+1} = T_DFA[idx]
  let finalState : WPort := if n == 0 then .out 1 0 else .out (2 + 3 * (n - 1) + 2) 0
  .mk (List.replicate n .word64) (initNodes ++ stepNodes) [finalState]

/-- Concrete HTTP/1.1 `\r\n\r\n` header-boundary detector DFA (`5` states: `0..3` prefix progress,
`4` seen `\r\n\r\n` accepting) — zero recompilation when swapping regex/DFA policies! -/
def httpHeaderEndDfa : FinDfa where
  numStates := 5
  alphabetSize := 256
  init := 0
  acc := fun q => q == 4
  step := fun q b =>
    if q == 4 then 4
    else if q == 0 then (if b == 13 then 1 else 0)
    else if q == 1 then (if b == 10 then 2 else if b == 13 then 1 else 0)
    else if q == 2 then (if b == 13 then 3 else 0)
    else if q == 3 then (if b == 10 then 4 else if b == 13 then 1 else 0)
    else 0

theorem httpHeaderEndDfa_wf : httpHeaderEndDfa.WF := by
  refine ⟨by decide, fun q hq b hb => ?_⟩
  unfold httpHeaderEndDfa at hq ⊢
  simp only at hq ⊢
  repeat (split <;> try omega)

theorem shoutDfa_http_boundary_honest_and_reject :
    let okBytes : List UInt8 := [0x48, 0x0D, 0x0A, 0x0D, 0x0A, 0x7B] -- "H\r\n\r\n{"
    let badBytes : List UInt8 := [0x48, 0x0D, 0x0A, 0x58, 0x0D, 0x0A] -- "H\r\nX\r\n"
    let tbl := dfaShoutTable httpHeaderEndDfa
    checkShoutDfa httpHeaderEndDfa okBytes (honestShoutDfaTrace httpHeaderEndDfa okBytes) = true ∧
    checkShoutDfa httpHeaderEndDfa badBytes (honestShoutDfaTrace httpHeaderEndDfa badBytes) = false ∧
    (match (shoutDfaWRegion httpHeaderEndDfa 0 6).eval
        (okBytes.map fun b => WVal.w64 (BitVec.ofNat 64 b.toNat)) (WExecState.empty [tbl]) with
     | some (outs, st') => outs == [.w64 4#64] && st'.shoutTrace.length == 6
     | none => false) = true := by
  decide +kernel

end Dsig.Compiler.ZeroCopyParser
