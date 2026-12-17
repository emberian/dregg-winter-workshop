import PanZk.WitnessedCall.RecordStream
import PanZk.WitnessedCall.RecordKdf

/-! # `PanZk.WitnessedCall.RecordChain` — the record regions `rec_start`, `chunk`, `rec_end`

The words `rec_start` computes for a record's header, nonce and one-time key, stated against the
specification (`Statement.recordNonce`, `Primitives.chacha20Block`, `polyClamp`):

* `hdrWord_eq`: the header word the region builds from the ciphertext length `n < 2^16 - 16` is
  the five bytes `23 3 3 (n + 16)/256 (n + 16)%256`, little-endian;
* `recordNonce_split`: the record nonce of a 12-byte IV and a 64-bit sequence number is the IV's
  first four bytes, then its last eight xored with the sequence number's big-endian bytes;
* `nonceHi_eq`: the region's `ivHi ^^^ bswap64 seq` is the little-endian word of those eight
  xored bytes;
* `clamp_of_words`: the region's masked one-time key words are the two words of RFC 8439's
  clamped `r`. -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmRefine (maskOf SRec)
open PanZk.Zkvm.WordCompile (ShiftOp)
open PanZk.WitnessedCall.Text (streamByte streamBytes byteOf byteOf_lt)

set_option autoImplicit false

/-! ## 1. The header word -/

theorem xor_two_pow_mul (a b k : Nat) (hb : b < 2 ^ k) : (2 ^ k * a) ^^^ b = 2 ^ k * a + b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hb]
  have h0 : (2 ^ k * a).testBit j = if j < k then false else a.testBit (j - k) := by
    have := Nat.testBit_two_pow_mul_add a (Nat.two_pow_pos k) j
    simpa using this
  rw [h0]
  split
  · simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

/-- **The header word.** For a ciphertext length `c < 2^16 - 16`, the word `rec_start` compares
the header cell's first word against is the five header bytes `23 3 3` and `c + 16` big-endian. -/
theorem hdrWord_eq (c : BitVec 64) (hc : c.toNat < 2 ^ 16 - 16) :
    197399#64 ^^^ (ShiftOp.sll 24).eval ((ShiftOp.srl 8).eval (c + 16#64)) ^^^
        (ShiftOp.sll 32).eval ((c + 16#64) &&& 255#64) =
      BitVec.ofNat 64 (leNat [23, 3, 3, (c.toNat + 16) / 256, (c.toNat + 16) % 256]) := by
  have h16 : (c + 16#64).toNat = c.toNat + 16 := by rw [BitVec.toNat_add]; simp; omega
  apply BitVec.eq_of_toNat_eq
  simp only [ShiftOp.eval, show (24 : UInt8).toNat = 24 from rfl, show (32 : UInt8).toNat = 32 from rfl,
    show (8 : UInt8).toNat = 8 from rfl, show ¬ (24 ≥ 64) by decide, show ¬ (32 ≥ 64) by decide,
    show ¬ (8 ≥ 64) by decide, ↓reduceIte, BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_and, h16, BitVec.toNat_ofNat]
  have ha : (c.toNat + 16) >>> 8 = (c.toNat + 16) / 256 := Nat.shiftRight_eq_div_pow _ _
  have hb : (c.toNat + 16) &&& 255 % 2 ^ 64 = (c.toNat + 16) % 256 := by
    rw [show 255 % 2 ^ 64 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [ha, hb, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have la : (c.toNat + 16) / 256 < 256 := by omega
  have lb : (c.toNat + 16) % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (show (c.toNat + 16) / 256 * 2 ^ 24 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (c.toNat + 16) % 256 * 2 ^ 32 < 2 ^ 64 by omega),
    show 197399 % 2 ^ 64 = 197399 by decide]
  have e1 : 197399 ^^^ (c.toNat + 16) / 256 * 2 ^ 24 = 2 ^ 24 * ((c.toNat + 16) / 256) + 197399 := by
    rw [Nat.xor_comm, Nat.mul_comm]; exact xor_two_pow_mul _ _ _ (by decide)
  rw [e1, Nat.xor_comm, Nat.mul_comm _ (2 ^ 32), xor_two_pow_mul _ _ _ (by omega)]
  simp only [leNat, List.foldr]
  omega

/-! ## 2. The nonce -/

theorem leBytes_zero (k : Nat) : leBytes k 0 = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [leBytes, ih, List.replicate_succ]

theorem leBytes_getD (k n i : Nat) (hi : i < k) : (leBytes k n).getD i 0 = n / 256 ^ i % 256 := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    match i with
    | 0 => simp [leBytes]
    | i + 1 =>
      simp only [leBytes, List.getD_cons_succ]
      rw [ih _ _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ i) 256]

/-- **The record nonce, split.** RFC 8446 §5.3's nonce of a 12-byte IV and a sequence number
below `2^64` is the IV's first four bytes, then its last eight xored with the sequence number's
eight big-endian bytes. -/
theorem recordNonce_split (iv : Bytes) (hiv : iv.length = 12) (seq : Nat) (hs : seq < 2 ^ 64) :
    recordNonce iv seq = iv.take 4 ++ ((iv.drop 4).zip (beBytes 8 seq)).map fun p => p.1 ^^^ p.2 := by
  have hb : beBytes 12 seq = List.replicate 4 0 ++ beBytes 8 seq := by
    rw [beBytes, beBytes, show 12 = 8 + 4 from rfl, leBytes_add,
      Nat.div_eq_of_lt (show seq < 256 ^ 8 by simpa using hs), leBytes_zero]
    simp
  rw [recordNonce, hb, ← List.take_append_drop 4 iv, List.zip_append (by simp [hiv]), List.map_append]
  congr 1
  · rw [List.take_append_drop]
    apply List.ext_getElem (by simp [hiv])
    intro i h1 h2
    rcases i with _ | _ | _ | _ | i
    any_goals simp_all
    simp [List.length_take] at h2; omega
  · rw [List.take_append_drop]

/-- `bswap64` as its operations compute it. -/
def bswap64W (x : BitVec 64) : BitVec 64 :=
  (ShiftOp.sll 32).eval (RecordKdf.bsw x) ^^^ RecordKdf.bsw ((ShiftOp.srl 32).eval x)

theorem bswap64W_bit (x : BitVec 64) (j : Nat) (hj : j < 64) :
    (bswap64W x).getLsbD j = x.getLsbD (8 * (7 - j / 8) + j % 8) := by
  simp only [bswap64W, sll_eval _ _ (show (32 : UInt8).toNat < 64 by decide),
    srl_eval _ _ (show (32 : UInt8).toNat < 64 by decide), show (32 : UInt8).toNat = 32 from rfl,
    BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
  by_cases h : j < 32
  · rw [RecordKdf.bsw_bit _ j hj]
    simp only [h, decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_xor,
      BitVec.getLsbD_ushiftRight]
    congr 1; omega
  · rw [RecordKdf.bsw_bit _ (j - 32) (by omega), RecordKdf.bsw_bit _ j hj]
    simp only [h, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.xor_false,
      show j - 32 < 32 by omega, decide_true]
    congr 1; omega

theorem beBytes8_testBit (n k i : Nat) (hk : k < 8) (hi : i < 8) :
    ((beBytes 8 n).getD k 0).testBit i = n.testBit (8 * (7 - k) + i) := by
  have e : (beBytes 8 n).getD k 0 = (leBytes 8 n).getD (7 - k) 0 := by
    rw [beBytes, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_reverse (by simp; omega)]
    simp
  rw [e, leBytes_getD _ _ _ (by omega), show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hi, Bool.true_and]
  congr 1; omega

/-- **The nonce's high word.** The region's `ivHi ^^^ bswap64 seq` is the little-endian word of
the IV's last eight bytes xored with the sequence number's big-endian bytes. -/
theorem nonceHi_eq (ivHi seqw : BitVec 64) (ivd : Bytes) (hl : ivd.length = 8) (hb : ByteRange ivd)
    (h : ivHi = BitVec.ofNat 64 (leNat ivd)) :
    ivHi ^^^ bswap64W seqw =
      BitVec.ofNat 64 (leNat ((ivd.zip (beBytes 8 seqw.toNat)).map fun p => p.1 ^^^ p.2)) := by
  subst h
  have hz : ∀ b ∈ (ivd.zip (beBytes 8 seqw.toNat)).map (fun p => p.1 ^^^ p.2), b < 256 := by
    intro b hb'
    simp only [List.mem_map] at hb'
    obtain ⟨⟨u, v⟩, hm, rfl⟩ := hb'
    have hu : u < 2 ^ 8 := hb u (List.of_mem_zip hm).1
    have hv : v < 2 ^ 8 := by
      have := (List.of_mem_zip hm).2
      simp only [beBytes, List.mem_reverse] at this
      exact RecordBook.leBytes_byteRange 8 _ v this
    exact Nat.xor_lt_two_pow hu hv
  have hbl : (beBytes 8 seqw.toNat).length = 8 := by simp [beBytes]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hk : j / 8 < 8 := by omega
  have hxor : ((ivd.zip (beBytes 8 seqw.toNat)).map fun p => p.1 ^^^ p.2).getD (j / 8) 0 =
      ivd.getD (j / 8) 0 ^^^ (beBytes 8 seqw.toNat).getD (j / 8) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem (by simp [hl, hbl]; omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem_zip]
    rfl
  rw [BitVec.getLsbD_xor, bswap64W_bit _ _ hj, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, decide_eq_true hj,
    Bool.true_and, Bool.true_and, RecordKdf.testBit_leNat' _ hb, RecordKdf.testBit_leNat' _ hz, hxor,
    Nat.testBit_xor, beBytes8_testBit _ _ _ hk (Nat.mod_lt _ (by decide))]
  rfl

/-! ## 3. The clamped key -/

theorem and_two_pow_mul_add (a b c d k : Nat) (hb : b < 2 ^ k) (hd : d < 2 ^ k) :
    (2 ^ k * a + b) &&& (2 ^ k * c + d) = 2 ^ k * (a &&& c) + (b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hd,
    Nat.testBit_two_pow_mul_add _ (Nat.lt_of_le_of_lt Nat.and_le_left hb), Nat.testBit_and, Nat.testBit_and]
  split <;> rfl

/-- **The clamped key's words.** `rec_start`'s `r0 = o0 & 0x0ffffffc0fffffff` and
`r1 = o1 & 0x0ffffffc0ffffffc` are the two words of RFC 8439's clamped `r` of the one-time key's
first sixteen bytes `o0 + 2^64 o1`. -/
theorem clamp_of_words (o0 o1 : BitVec 64) :
    o0 &&& 1152921487695413247#64 = BitVec.ofNat 64 (polyClamp (o0.toNat + 2 ^ 64 * o1.toNat) % 2 ^ 64) ∧
      o1 &&& 1152921487695413244#64 = BitVec.ofNat 64 (polyClamp (o0.toNat + 2 ^ 64 * o1.toNat) / 2 ^ 64) := by
  have hc : (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) = 2 ^ 64 * 1152921487695413244 + 1152921487695413247 := by
    decide
  have e : polyClamp (o0.toNat + 2 ^ 64 * o1.toNat) =
      2 ^ 64 * (o1.toNat &&& 1152921487695413244) + (o0.toNat &&& 1152921487695413247) := by
    rw [polyClamp, hc, Nat.add_comm o0.toNat, and_two_pow_mul_add _ _ _ _ _ o0.isLt (by decide)]
  have hl : (o0.toNat &&& 1152921487695413247) < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left o0.isLt
  rw [e]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1152921487695413247 < 2 ^ 64 by decide)]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1152921487695413244 < 2 ^ 64 by decide)]
    have : (o1.toNat &&& 1152921487695413244) < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left o1.isLt
    omega

end PanZk.WitnessedCall.RecordBook

#assert_std_axioms
  PanZk.WitnessedCall.RecordBook.hdrWord_eq
  PanZk.WitnessedCall.RecordBook.recordNonce_split
  PanZk.WitnessedCall.RecordBook.nonceHi_eq
  PanZk.WitnessedCall.RecordBook.clamp_of_words
