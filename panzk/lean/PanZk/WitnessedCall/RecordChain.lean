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
  clamped `r`;
* `chachaBlock_bridge`: a satisfying assignment of the hosted ChaCha20 block on the words
  `chacha20Block key ctr nonce` reads (`chachaIns`) holds at output word `j` its input word
  `6 + j` xor word `j` of RFC 8439's block (`ksWord`);
* `ptWord_chunk`: a record's plaintext word `y / 8 + i` is a chunk's ciphertext word xor that
  block word. -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmRefine (maskOf SRec)
open PanZk.Zkvm.WordCompile (ShiftOp)
open PanZk.WitnessedCall.Text (streamByte streamBytes byteOf byteOf_lt)
open PanZk.ZkTls.ChaChaPolyEmit (chachaInitBV chacha20RoundsBV add32Pair)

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

/-! ## 4. Bytes of words -/

/-- Byte `k` of the little-endian value of a byte string is its byte `k`. -/
theorem leNat_byte : ∀ (s : Bytes), ByteRange s → ∀ k, leNat s / 256 ^ k % 256 = s.getD k 0
  | [], _, k => by simp [leNat]
  | x :: s, hs, k => by
    have hx : x < 256 := hs x List.mem_cons_self
    have hl : leNat (x :: s) = x + 256 * leNat s := by simp [leNat]
    rw [hl]
    cases k with
    | zero => simp; omega
    | succ k =>
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, ← Nat.div_div_eq_div_mul,
        show (x + 256 * leNat s) / 256 = leNat s by omega, List.getD_cons_succ]
      exact leNat_byte s (fun b hb => hs b (List.mem_cons_of_mem _ hb)) k

theorem byteOf_ofNat_leNat (s : Bytes) (hs : ByteRange s) (hl : s.length ≤ 8) (k : Nat) :
    byteOf (BitVec.ofNat 64 (leNat s)) k = s.getD k 0 := by
  have hlt : leNat s < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (leNat_lt s hs) (by
      rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide]; exact Nat.pow_le_pow_right (by decide) hl)
  rw [byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl]
  exact leNat_byte s hs k

theorem byteOf_xor (a b : BitVec 64) (k : Nat) : byteOf (a ^^^ b) k = byteOf a k ^^^ byteOf b k := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · rw [testBit_byteOf _ _ _ hj, Nat.testBit_xor, testBit_byteOf _ _ _ hj, testBit_byteOf _ _ _ hj,
      BitVec.getLsbD_xor]
  · have hp : (256 : Nat) ≤ 2 ^ j :=
      (show (256 : Nat) = 2 ^ 8 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (byteOf_lt _ k) hp), Nat.testBit_xor,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (byteOf_lt _ k) hp),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (byteOf_lt _ k) hp)]
    rfl

/-- A word is the little-endian value of its eight bytes. -/
theorem word_of_bytes (w : BitVec 64) (f : Nat → Nat) (h : ∀ k < 8, f k = byteOf w k) :
    BitVec.ofNat 64 (leNat ((List.range 8).map f)) = w := by
  have hr : ∀ b ∈ (List.range 8).map f, b < 256 := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    rw [h k (List.mem_range.mp hk)]
    exact byteOf_lt _ _
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, RecordKdf.testBit_leNat' _ hr,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
    Option.getD_some, h _ (by omega), testBit_byteOf _ _ _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

/-! ## 5. The hosted ChaCha20 block against RFC 8439 -/

/-- The hosted block's input words for a key, a block counter and a nonce, as `chacha20Block`
reads them. -/
def chachaIns (key : Bytes) (ctr : Nat) (nonce : Bytes) : Nat → BitVec 64 :=
  fun i => (leWords 4 key ++ leWords 2 (leBytes 4 ctr ++ nonce)).getD i 0#64

/-- Word `j` of the ChaCha20 block of a key, a block counter and a nonce. -/
def ksWord (key : Bytes) (ctr : Nat) (nonce : Bytes) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (leNat (slice (chacha20Block key ctr nonce) (8 * j) 8))

theorem length_flatMap_range8 (g : Nat → Bytes) : ∀ n, (∀ i < n, (g i).length = 8) →
    ((List.range n).flatMap g).length = 8 * n
  | 0, _ => rfl
  | n + 1, hg => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_range8 g n (fun i hi => hg i (by omega))]
    simp [hg n (by omega)]
    omega

theorem slice_flatMap_range8 (g : Nat → Bytes) : ∀ n, (∀ i < n, (g i).length = 8) → ∀ j < n,
    slice ((List.range n).flatMap g) (8 * j) 8 = g j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, hg, j, hj => by
    have hA := length_flatMap_range8 g n (fun i hi => hg i (by omega))
    rw [List.range_succ, List.flatMap_append, slice]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hjn : j < n
    · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop, hA]; omega)]
      exact slice_flatMap_range8 g n (fun i hi => hg i (by omega)) j hjn
    · have : j = n := by omega
      subst this
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
        List.take_of_length_le (Nat.le_of_eq (hg j (by omega)))]

theorem ksWord_eq (key : Bytes) (ctr : Nat) (nonce : Bytes) (j : Nat) (hj : j < 8) :
    ksWord key ctr nonce j =
      add32Pair (chacha20RoundsBV 10 (chachaInitBV (chachaIns key ctr nonce)) ⟨j, hj⟩)
        (chachaInitBV (chachaIns key ctr nonce) ⟨j, hj⟩) := by
  unfold ksWord chacha20Block
  rw [slice_flatMap_range8 _ 8 (fun i hi => by simp [hi, wordBytes]) j hj]
  simp only [hj, ↓reduceDIte, leNat_wordBytes]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  rfl

/-- **The hosted block computes RFC 8439's.** In a satisfying assignment of the hosted ChaCha20
block whose key, counter and nonce words are those `chacha20Block key ctr nonce` reads, output
word `j` is input word `6 + j` xor word `j` of the RFC 8439 block. -/
theorem chachaBlock_bridge (w : Nat → BitVec 64) (hs : PanZk.Zkvm.SemVmChaCha.chachaBlock.val.Sat w)
    (key nonce : Bytes) (ctr : Nat) (hin : ∀ i < 6, w i = chachaIns key ctr nonce i) (j : Nat) (hj : j < 8) :
    w (174 + j) = w (6 + j) ^^^ ksWord key ctr nonce j := by
  rw [PanZk.Zkvm.SemVmChaCha.chachaBlock_sound w hs ⟨j, hj⟩, PanZk.Zkvm.SemVmChaCha.chachaOut,
    PanZk.Zkvm.SemVmChaCha.chachaInitBV_congr hin, ksWord_eq _ _ _ _ hj]

theorem byteOf_ksWord (key : Bytes) (ctr : Nat) (nonce : Bytes) (j k : Nat) (hk : k < 8) :
    byteOf (ksWord key ctr nonce j) k = (chacha20Block key ctr nonce).getD (8 * j + k) 0 := by
  have hl := chacha20Block_length key ctr nonce
  have hb := chacha20Block_byteRange key ctr nonce
  have hsr : ByteRange (slice (chacha20Block key ctr nonce) (8 * j) 8) :=
    fun x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  unfold ksWord
  rw [byteOf_ofNat_leNat _ hsr (by simp [slice]; omega), slice, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop]

/-- **A plaintext word of a chunk.** Plaintext word `y / 8 + i` of a record (`y` a multiple of
64, `i < 8`) is ciphertext word `i` of the chunk's cells at `hp + 1 + y / 16` xor word `i` of the
ChaCha20 block with counter `1 + y / 64`. -/
theorem ptWord_chunk (mem : Heap) (hp : BitVec 64) (key nonce : Bytes) (y i : Nat) (hy : y % 64 = 0)
    (hi : i < 8) :
    ptWord mem hp key nonce (y / 8 + i) =
      (if i % 2 = 1 then (mem (hp + 1 + BitVec.ofNat 64 (y / 16 + i / 2))).2
        else (mem (hp + 1 + BitVec.ofNat 64 (y / 16 + i / 2))).1) ^^^ ksWord key (1 + y / 64) nonce i := by
  apply word_of_bytes
  intro k hk
  rw [byteOf_xor, byteOf_ksWord _ _ _ _ _ hk, ptByte, ctByte]
  rw [streamByte_word _ _ _ _ hk]
  have h1 : (y / 8 + i) % 2 = i % 2 := by omega
  have h2 : (y / 8 + i) / 2 = y / 16 + i / 2 := by omega
  have h3 : (8 * (y / 8 + i) + k) / 64 = y / 64 := by omega
  have h4 : (8 * (y / 8 + i) + k) % 64 = 8 * i + k := by omega
  rw [h1, h2, h3, h4]

end PanZk.WitnessedCall.RecordBook

#assert_std_axioms
  PanZk.WitnessedCall.RecordBook.hdrWord_eq
  PanZk.WitnessedCall.RecordBook.recordNonce_split
  PanZk.WitnessedCall.RecordBook.nonceHi_eq
  PanZk.WitnessedCall.RecordBook.clamp_of_words
  PanZk.WitnessedCall.RecordBook.chachaBlock_bridge
  PanZk.WitnessedCall.RecordBook.ptWord_chunk
