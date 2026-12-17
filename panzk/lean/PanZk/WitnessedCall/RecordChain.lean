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
  block word.

`start_satisfies`: the emitted `rec_start` region satisfies `startC`. The proof runs
`sop_bvcgen (kernel)` over the region's operations and hands the words it leaves to `start_post`,
which reads the traps, the hosted block (`chachaBlock_bridge`) and the header block's Poly1305 step
(`polyStepW_acc`) and applies `chunk`'s contract to `RecSoFar` at `y = 0` (`start_recSoFar`).

`end_record`: from `RecSoFar` with every ciphertext cell done and the checks `rec_end` makes at the
tag cell, the record `hdr ‖ ct ‖ tag` is laid out at its header cell (`RecordAt`), opens under
RFC 8439 (`aeadOpen_of`, `aeadTag_words`) to a `TLSInnerPlaintext` whose content is the first `L`
plaintext bytes and whose type is the carried one (`innerSplit_of`), its application data is the
stream from the position (the last stream word through `checkWordW_streamByte`), and its chain
digest is the hash `rec_end` computes; `appStream_app`, `appStream_ku`, `appStream_nst` and
`appStream_close` are `appStream`'s step on such a record. -/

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

/-! ## 6. The carried state -/

theorem cw_range (x : Nat → BitVec 64) (n k : Nat) (hk : k < n) : cw ((List.range n).map x) k = x k := by
  simp [cw, List.getD_eq_getElem?_getD, hk]

theorem leWords_length : ∀ (n : Nat) (b : Bytes), (leWords n b).length = n
  | 0, _ => rfl
  | n + 1, b => by simp [leWords, leWords_length n]

theorem hkdfExpandLabel_len (s : Bytes) (hs : s.length = 32) (label : String) (len : Nat) (h1 : 1 ≤ len)
    (h32 : len ≤ 32) (hm : (RecordKdf.labelMsg label len).length ≤ 55) :
    (hkdfExpandLabel s (ascii label) [] len).length = len ∧ ByteRange (hkdfExpandLabel s (ascii label) [] len) := by
  rw [RecordKdf.hkdf_outer s hs label len h1 h32 hm]
  refine ⟨?_, ?_⟩
  · simp [ofU8, PanZk.Passkey.Sha256Words.length_digestBytes]; omega
  · intro b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hb)
    exact UInt8.toNat_lt u

/-- The key, IV and next secret of a 32-byte secret are 32, 12 and 32 bytes. -/
theorem keySched_bytes (s : Bytes) (hs : Secret32 s) :
    (trafficKeyIv realPrimitives s).1.length = 32 ∧ ByteRange (trafficKeyIv realPrimitives s).1 ∧
    (trafficKeyIv realPrimitives s).2.length = 12 ∧ ByteRange (trafficKeyIv realPrimitives s).2 ∧
    Secret32 (nextSecret realPrimitives s) := by
  have hk := hkdfExpandLabel_len s hs.1 "key" 32 (by decide) (by decide) (by decide +kernel)
  have hv := hkdfExpandLabel_len s hs.1 "iv" 12 (by decide) (by decide) (by decide +kernel)
  have hn := hkdfExpandLabel_len s hs.1 "traffic upd" 32 (by decide) (by decide) (by decide +kernel)
  exact ⟨hk.1, hk.2, hv.1, hv.2, hn.1, hn.2⟩

/-- The words `KeyIn` reads. -/
theorem keyIn_words (cs : List (BitVec 64)) (s : Bytes) (h : KeyIn cs s) :
    [cw cs 0, cw cs 1, cw cs 2, cw cs 3] = leWords 4 (trafficKeyIv realPrimitives s).1 ∧
    cw cs 4 = BitVec.ofNat 64 (leNat ((trafficKeyIv realPrimitives s).2.take 4)) ∧
    cw cs 5 = BitVec.ofNat 64 (leNat ((trafficKeyIv realPrimitives s).2.drop 4)) ∧
    [cw cs 7, cw cs 8, cw cs 9, cw cs 10] = leWords 4 (nextSecret realPrimitives s) := by
  unfold KeyIn keyState at h
  simp only [cws, iKey, iNxt, leWords, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true, Nat.add_zero,
    Nat.reduceAdd] at h
  simp only [leWords]
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h8, h9, h10⟩ := h
  exact ⟨by rw [h0, h1, h2, h3], h4, h5, by rw [h7, h8, h9, h10]⟩

theorem keyIn_congr (cs cs' : List (BitVec 64)) (s : Bytes) (h : KeyIn cs s)
    (he : ∀ i < 11, i ≠ 6 → cw cs' i = cw cs i) : KeyIn cs' s := by
  unfold KeyIn at h ⊢
  rw [← h]
  simp only [cws, iKey, iNxt, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil]
  rw [he 0 (by decide) (by decide), he 1 (by decide) (by decide), he 2 (by decide) (by decide),
    he 3 (by decide) (by decide), he 4 (by decide) (by decide), he 5 (by decide) (by decide),
    he 7 (by decide) (by decide), he 8 (by decide) (by decide), he 9 (by decide) (by decide),
    he 10 (by decide) (by decide)]


theorem leWords_two (b : Bytes) :
    leWords 2 b = [BitVec.ofNat 64 (leNat (b.take 8)), BitVec.ofNat 64 (leNat ((b.drop 8).take 8))] := rfl

/-- The hosted block's key words are the key's. -/
theorem chachaIns_key (key : Bytes) (ctr : Nat) (n : Bytes) (i : Nat) (hi : i < 4) :
    chachaIns key ctr n i = (leWords 4 key).getD i 0#64 := by
  unfold chachaIns
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [leWords_length]; exact hi),
    ← List.getD_eq_getElem?_getD]

theorem leNat_replicate_zero (k : Nat) : leNat (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, leNat] at ih ⊢; rw [ih]

theorem leNat_lt_of_len (b : Bytes) (hb : ByteRange b) (k : Nat) (hl : b.length ≤ k) : leNat b < 256 ^ k :=
  Nat.lt_of_lt_of_le (leNat_lt b hb) (Nat.pow_le_pow_right (by decide) hl)

/-- The hosted block's counter-and-nonce words: the counter in the low half of word 4 under
nonce bytes `0 .. 4`, nonce bytes `4 .. 12` in word 5. -/
theorem chachaIns_ctr (key : Bytes) (ctr : Nat) (n : Bytes) (hn : n.length = 12)
    (hc : ctr < 2 ^ 32) :
    chachaIns key ctr n 4 = BitVec.ofNat 64 (ctr + 2 ^ 32 * leNat (n.take 4)) ∧
      chachaIns key ctr n 5 = BitVec.ofNat 64 (leNat (n.drop 4)) := by
  have h4 : (leBytes 4 ctr).length = 4 := leBytes_length 4 ctr
  unfold chachaIns
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [leWords_length]; omega),
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [leWords_length]; omega)]
  simp only [leWords_length, leWords_two]
  refine ⟨?_, ?_⟩
  · show BitVec.ofNat 64 (leNat ((leBytes 4 ctr ++ n).take 8)) = _
    rw [List.take_append, h4, show 8 - 4 = 4 from rfl, List.take_of_length_le (by omega), leNat_append, h4,
      leNat_leBytes, Nat.mod_eq_of_lt (by omega)]
  · show BitVec.ofNat 64 (leNat (((leBytes 4 ctr ++ n).drop 8).take 8)) = _
    rw [List.drop_append, h4, List.drop_of_length_le (by omega), List.nil_append, show 8 - 4 = 4 from rfl,
      List.take_of_length_le (by simp; omega)]

theorem cws_eq4 (cs : List (BitVec 64)) (i : Nat) : cws cs i 4 = [cw cs i, cw cs (i + 1), cw cs (i + 2), cw cs (i + 3)] := rfl
theorem cws_eq2 (cs : List (BitVec 64)) (i : Nat) : cws cs i 2 = [cw cs i, cw cs (i + 1)] := rfl

/-- The carried state `rec_start` passes to `chunk`. -/
def startCarry (x : Nat → BitVec 64) (ct l typ hdr nlo nhi h0 h1 h2 r0 r1 sk0 sk1 : BitVec 64) :
    List (BitVec 64) :=
  (List.range 23).map x ++
    [h0, h1, h2, r0, r1, r1 + (ShiftOp.srl 2).eval r1, sk0, sk1, ct, l, typ, nlo, nhi, 1#64, 0#64, 0#64,
      maskOf ((x 16).getLsbD 0), maskOf (((ShiftOp.srl 1).eval (x 16)).getLsbD 0),
      maskOf (((ShiftOp.srl 2).eval (x 16)).getLsbD 0), (ShiftOp.srl 3).eval (x 16),
      shlVarW (BitVec.allOnes 64) (maskOf ((x 16).getLsbD 0)) (maskOf (((ShiftOp.srl 1).eval (x 16)).getLsbD 0))
        (maskOf (((ShiftOp.srl 2).eval (x 16)).getLsbD 0)),
      isZeroMask64 (typ ^^^ 23#64), 0#64, 0#64, hdr, l + (x 16 &&& 7#64), l + 1#64, x 50]


theorem startCarry_lt (x : Nat → BitVec 64) (ct l typ hdr nlo nhi h0 h1 h2 r0 r1 sk0 sk1 : BitVec 64) (k : Nat)
    (hk : k < 23) : cw (startCarry x ct l typ hdr nlo nhi h0 h1 h2 r0 r1 sk0 sk1) k = x k := by
  unfold cw startCarry
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
  simp [hk]

/-- What `rec_start` establishes for `chunk` at the record's first ciphertext cell: `RecSoFar`
at `y = 0`. -/
theorem start_recSoFar (H : Hash8) (mem : Heap) (a0 : BitVec 64) (x : Nat → BitVec 64) (s : Bytes)
    (hs : Secret32 s) (hkey : KeyIn ((List.range 51).map x) s)
    (hdr ct l typ : BitVec 64) (hm : mem a0 = (hdr, ct)) (hct : ct.toNat < 2 ^ 16 - 16) (hl : l.toNat < ct.toNat)
    (htyp : typ = 21#64 ∨ typ = 22#64 ∨ typ = 23#64)
    (hhdr : hdr = BitVec.ofNat 64 (leNat [23, 3, 3, (ct.toNat + 16) / 256, (ct.toNat + 16) % 256]))
    (w : Nat → BitVec 64) (hsat : PanZk.Zkvm.SemVmChaCha.chachaBlock.val.Sat w)
    (hin : ∀ i < 14, w i = [x 0, x 1, x 2, x 3, (ShiftOp.sll 32).eval (x 4), x 5 ^^^ bswap64W (x 6), 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64].getD i 0#64)
    (h0 h1 h2 : BitVec 64)
    (hpoly : (h0, h1, h2) = polyStepW 0#64 0#64 0#64 (w 174 &&& 1152921487695413247#64)
      (w 175 &&& 1152921487695413244#64)
      ((w 175 &&& 1152921487695413244#64) + (ShiftOp.srl 2).eval (w 175 &&& 1152921487695413244#64)) hdr 0#64) :
    RecSoFar H mem (a0 + 1#64)
      (startCarry x ct l typ hdr ((ShiftOp.sll 32).eval (x 4)) (x 5 ^^^ bswap64W (x 6)) h0 h1 h2
        (w 174 &&& 1152921487695413247#64) (w 175 &&& 1152921487695413244#64) (w 176) (w 177))
      s (cws ((List.range 51).map x) iDg 4) := by
  obtain ⟨hkl, hkb, hivl, hivb, _⟩ := keySched_bytes s hs
  obtain ⟨hK, hIvLo, hIvHi, _⟩ := keyIn_words _ _ hkey
  simp (disch := omega) only [cw_range] at hK hIvLo hIvHi
  generalize hkv : trafficKeyIv realPrimitives s = kv at *
  -- the nonce
  have hsplit := recordNonce_split kv.2 hivl (x 6).toNat (x 6).isLt
  generalize hnon : recordNonce kv.2 (x 6).toNat = nonce at *
  have hnl : nonce.length = 12 := by rw [hsplit]; simp [hivl, beBytes]
  have hn4 : nonce.take 4 = kv.2.take 4 := by rw [hsplit]; simp [hivl]
  have hn8 : nonce.drop 4 = ((kv.2.drop 4).zip (beBytes 8 (x 6).toNat)).map fun p => p.1 ^^^ p.2 := by
    rw [hsplit]; simp [hivl]
  have hivdb : ByteRange (kv.2.take 4) := fun b hb => hivb b (List.mem_of_mem_take hb)
  have hiv4 : leNat (kv.2.take 4) < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (leNat_lt_of_len _ hivdb 4 (by simp; omega)) (by decide)
  have hnlo : (ShiftOp.sll 32).eval (x 4) = BitVec.ofNat 64 (0 + 2 ^ 32 * leNat (nonce.take 4)) := by
    rw [hIvLo, hn4, sll_eval _ _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show (32 : UInt8).toNat = 32 from rfl, Nat.shiftLeft_eq]
    omega
  have hnhi : x 5 ^^^ bswap64W (x 6) = BitVec.ofNat 64 (leNat (nonce.drop 4)) := by
    rw [hn8]
    exact nonceHi_eq (x 5) (x 6) (kv.2.drop 4) (by simp [hivl]) (fun b hb => hivb b (List.mem_of_mem_drop hb)) hIvHi
  -- the one-time key
  have hctr := chachaIns_ctr kv.1 0 nonce hnl (by decide)
  have hinC : ∀ i < 6, w i = chachaIns kv.1 0 nonce i := by
    intro i hi
    rw [hin i (by omega)]
    match i, hi with
    | 0, _ => rw [chachaIns_key _ _ _ 0 (by decide), ← hK]; rfl
    | 1, _ => rw [chachaIns_key _ _ _ 1 (by decide), ← hK]; rfl
    | 2, _ => rw [chachaIns_key _ _ _ 2 (by decide), ← hK]; rfl
    | 3, _ => rw [chachaIns_key _ _ _ 3 (by decide), ← hK]; rfl
    | 4, _ => rw [hctr.1, ← hnlo]; rfl
    | 5, _ => rw [hctr.2, ← hnhi]; rfl
  have hks : ∀ j < 8, w (174 + j) = ksWord kv.1 0 nonce j := by
    intro j hj
    rw [chachaBlock_bridge w hsat kv.1 nonce 0 hinC j hj, hin (6 + j) (by omega)]
    have hz : [x 0, x 1, x 2, x 3, (ShiftOp.sll 32).eval (x 4), x 5 ^^^ bswap64W (x 6), 0#64, 0#64,
        0#64, 0#64, 0#64, 0#64, 0#64, 0#64].getD (6 + j) 0#64 = 0#64 := by
      match j, hj with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
    rw [hz, BitVec.zero_xor]
  have k0 := hks 0 (by decide)
  have k1 := hks 1 (by decide)
  have k2 := hks 2 (by decide)
  have k3 := hks 3 (by decide)
  simp only [Nat.add_zero, Nat.reduceAdd] at k0 k1 k2 k3
  rw [k0, k1] at hpoly
  rw [k0, k1, k2, k3]
  generalize hotk : chacha20Block kv.1 0 nonce = otk at *
  have hol : otk.length = 64 := hotk ▸ chacha20Block_length _ _ _
  have hob : ByteRange otk := hotk ▸ chacha20Block_byteRange _ _ _
  have hw01 : (ksWord kv.1 0 nonce 0).toNat + 2 ^ 64 * (ksWord kv.1 0 nonce 1).toNat = leNat (otk.take 16) := by
    apply leWords2_val _ (by simp [hol]) (fun b hb => hob b (List.mem_of_mem_take hb))
    rw [leWords_two, ksWord, ksWord, hotk, slice, slice, List.take_take, List.drop_take]
    simp [List.take_take]
  obtain ⟨hr0, hr1⟩ := clamp_of_words (ksWord kv.1 0 nonce 0) (ksWord kv.1 0 nonce 1)
  rw [hw01] at hr0 hr1
  generalize hR : polyClamp (leNat (otk.take 16)) = R at *
  have hRlt : R < 2 ^ 124 := hR ▸ polyClamp_lt _
  have hS1 : BitVec.ofNat 64 (R / 2 ^ 64) + (ShiftOp.srl 2).eval (BitVec.ofNat 64 (R / 2 ^ 64)) =
      BitVec.ofNat 64 (R / 2 ^ 64 + R / 2 ^ 64 / 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, srl2_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [hr0, hr1, hS1] at hpoly
  rw [hr0, hr1]
  generalize hCd : startCarry x ct l typ hdr ((ShiftOp.sll 32).eval (x 4)) (x 5 ^^^ bswap64W (x 6)) h0 h1 h2
    (BitVec.ofNat 64 (R % 2 ^ 64)) (BitVec.ofNat 64 (R / 2 ^ 64)) (ksWord kv.1 0 nonce 2) (ksWord kv.1 0 nonce 3) = C
  have eY : cw C iY = 0#64 := by rw [← hCd]; rfl
  have eCt : cw C iCt = ct := by rw [← hCd]; rfl
  have eL : cw C iL = l := by rw [← hCd]; rfl
  have eTyp : cw C iTyp = typ := by rw [← hCd]; rfl
  have ePos : cw C iPos = x 16 := by rw [← hCd]; rfl
  have eSeq : cw C iSeq = x 6 := by rw [← hCd]; rfl
  have eBase : cw C iBase = x 15 := by rw [← hCd]; rfl
  have eHdr : cw C iHdr = hdr := by rw [← hCd]; rfl
  have eNlo : cw C iNlo = (ShiftOp.sll 32).eval (x 4) := by rw [← hCd]; rfl
  have eNhi : cw C iNhi = x 5 ^^^ bswap64W (x 6) := by rw [← hCd]; rfl
  have eCtr : cw C iCtr = 1#64 := by rw [← hCd]; rfl
  have eR0 : cw C iR0 = BitVec.ofNat 64 (R % 2 ^ 64) := by rw [← hCd]; rfl
  have eR1 : cw C iR1 = BitVec.ofNat 64 (R / 2 ^ 64) := by rw [← hCd]; rfl
  have eS1 : cw C iS1 = BitVec.ofNat 64 (R / 2 ^ 64 + R / 2 ^ 64 / 4) := by rw [← hCd, ← hS1]; rfl
  have eSk : cws C iSk 2 = [ksWord kv.1 0 nonce 2, ksWord kv.1 0 nonce 3] := by rw [← hCd]; rfl
  have eH0 : cw C iH = h0 := by rw [← hCd]; rfl
  have eH1 : cw C (iH + 1) = h1 := by rw [← hCd]; rfl
  have eH2 : cw C (iH + 2) = h2 := by rw [← hCd]; rfl
  have eDg : cws C iDg 4 = cws ((List.range 51).map x) iDg 4 := by
    rw [← hCd, cws_eq4, cws_eq4]
    simp (disch := omega) only [cw_range, iDg]
    rfl
  have eTA : cw C iTypAcc = 0#64 := by rw [← hCd]; rfl
  have ePrev : cw C iPrev = 0#64 := by rw [← hCd]; rfl
  have ePt0 : cw C iPt0 = 0#64 := by rw [← hCd]; rfl
  have eSb : ∀ j < 3, cw C (iSb + j) = maskOf ((x 16).toNat.testBit j) := by
    intro j hj
    rw [← hCd]
    match j, hj with
    | 0, _ => rfl
    | 1, _ => show maskOf (((ShiftOp.srl 1).eval (x 16)).getLsbD 0) = _; rw [getLsbD_srl _ _ (by decide)]; rfl
    | 2, _ => show maskOf (((ShiftOp.srl 2).eval (x 16)).getLsbD 0) = _; rw [getLsbD_srl _ _ (by decide)]; rfl
  have eK0 : cw C iK0 = (ShiftOp.srl 3).eval (x 16) := by rw [← hCd]; rfl
  have eLowM : cw C iLowM = shlVarW (BitVec.allOnes 64) (maskOf ((x 16).getLsbD 0))
      (maskOf (((ShiftOp.srl 1).eval (x 16)).getLsbD 0)) (maskOf (((ShiftOp.srl 2).eval (x 16)).getLsbD 0)) := by
    rw [← hCd]; rfl
  have eOn : cw C iOn = isZeroMask64 (typ ^^^ 23#64) := by rw [← hCd]; rfl
  have eLs : cw C iLs = l + (x 16 &&& 7#64) := by rw [← hCd]; rfl
  have eL1 : cw C iL1 = l + 1#64 := by rw [← hCd]; rfl
  unfold RecSoFar
  simp only [eY, eCt, eL, eTyp, ePos, eSeq, eBase, eHdr, eNlo, eNhi, eCtr, eR0, eR1, eS1, eSk, eH0, eH1, eH2, eDg,
    eTA, ePrev, ePt0, eK0, eLowM, eOn, eLs, eL1, hkv, hnon, hotk, hR]
  have hhp : a0 + 1#64 - BitVec.ofNat 64 (1 + (0#64).toNat / 16) = a0 := by
    simp only [BitVec.toNat_zero, Nat.zero_div, Nat.add_zero]
    exact BitVec.add_sub_cancel a0 1#64
  rw [hhp]
  have hp8 : ∀ j < 3, ((x 16).toNat % 8).testBit j = (x 16).toNat.testBit j := by
    intro j hj
    rw [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  have hbm : (maskOf ((x 16).getLsbD 0), maskOf (((ShiftOp.srl 1).eval (x 16)).getLsbD 0),
      maskOf (((ShiftOp.srl 2).eval (x 16)).getLsbD 0)) = bitMasks ((x 16).toNat % 8) := by
    simp only [bitMasks, getLsbD_srl _ _ (show (1 : UInt8).toNat < 64 by decide),
      getLsbD_srl _ _ (show (2 : UInt8).toNat < 64 by decide), hp8 0 (by decide), hp8 1 (by decide),
      hp8 2 (by decide)]
    rfl
  have hl16 : l.toNat < 2 ^ 16 := by omega
  obtain ⟨hh0, hh1, hh2⟩ : h0 = (polyStepW 0#64 0#64 0#64 (BitVec.ofNat 64 (R % 2 ^ 64)) (BitVec.ofNat 64 (R / 2 ^ 64))
      (BitVec.ofNat 64 (R / 2 ^ 64 + R / 2 ^ 64 / 4)) hdr 0#64).1 ∧
      h1 = (polyStepW 0#64 0#64 0#64 (BitVec.ofNat 64 (R % 2 ^ 64)) (BitVec.ofNat 64 (R / 2 ^ 64))
      (BitVec.ofNat 64 (R / 2 ^ 64 + R / 2 ^ 64 / 4)) hdr 0#64).2.1 ∧
      h2 = (polyStepW 0#64 0#64 0#64 (BitVec.ofNat 64 (R % 2 ^ 64)) (BitVec.ofNat 64 (R / 2 ^ 64))
      (BitVec.ofNat 64 (R / 2 ^ 64 + R / 2 ^ 64 / 4)) hdr 0#64).2.2 := by
    rw [← hpoly]; exact ⟨rfl, rfl, rfl⟩
  have hhdrN : hdr.toNat = leNat [23, 3, 3, (ct.toNat + 16) / 256, (ct.toNat + 16) % 256] := by
    rw [hhdr, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    simp only [leNat, List.foldr]
    omega
  have hacc := polyStepW_acc (leNat (otk.take 16)) 0 0 [] ([23, 3, 3, (ct.toNat + 16) / 256, (ct.toNat + 16) % 256] ++
    List.replicate 11 0) 0#64 0#64 0#64 _ _ _ hdr 0#64 (by decide) (by rw [hR]) (by rw [hR]) (by rw [hR])
    (by simp [polyVal, polyAcc]) rfl (Nat.le_refl 0) (by simp)
    (by rw [hhdrN, leNat_append, leNat_replicate_zero]; simp)
  rw [hR, ← hh0, ← hh1, ← hh2] at hacc
  refine ⟨by simp, by simp, hct, hl, ?_, hm, hhdr, ?_, by simp, trivial, trivial, trivial, ?_, ?_, hacc.2, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [BitVec.toNat_add]; simp; omega⟩
  · rcases htyp with h | h | h <;> simp [h]
  · unfold nonceWords
    rw [hnon, hnlo, hnhi, Nat.zero_add, Nat.mul_comm]
  · rw [leWords_two, ksWord, ksWord, hotk]
    simp [slice, List.take_take, List.drop_take, List.drop_drop]
  · rw [hacc.1]
    simp
  · simp [chainChunks]
  · intro _ i _ h; simp at h
  · intro i _ h; simp at h
  · intro i _ h; simp at h
  · simp
  · simp
  · simp
  · intro j hj
    rw [eSb j hj, ← hp8 j hj]
    rfl
  · rw [srl_eval _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  · have e := shlVarW_eq (BitVec.allOnes 64) _ (Nat.mod_lt (x 16).toNat (show 0 < 8 by decide))
    rw [← hbm] at e
    exact e
  · by_cases h : typ = 23#64
    · subst h; rfl
    · have h' : typ.toNat ≠ 23 := fun e => h (BitVec.eq_of_toNat_eq (by simp [e]))
      simp only [isZeroMask64, BitVec.xor_eq_zero_iff, h, decide_false, h', ↓reduceIte]
      rfl
  · rw [BitVec.toNat_add, BitVec.toNat_and]
    simp only [show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- **What a status-0 run of `rec_start` establishes, over its operations' words.** Stated over the
words `sop_bvcgen` leaves (the header cell `(hdr, ct)`, the two trap words, the hosted block's
assignment `w` on the key and nonce words, the Poly1305 step of the header block, and the call to
`chunk` with the carried state `startCarry`): `startC`. A zero header word ends the records (the
trap gives the stream whole, the chain digest final and no `close_notify` required); otherwise
`chunk`'s contract, applied to `RecSoFar` at `y = 0` (`start_recSoFar`), gives the direction's
tail from the header cell. -/
theorem start_post (H : Hash8) (mem : Heap) (a0 a1 ret : BitVec 64) (x : Nat → BitVec 64)
    (hdr ct l typ : BitVec 64) (hm : mem a0 = (hdr, ct))
    (htrapE : (isZeroMask64 hdr &&& ((((((x 50 &&& 1#64) ||| neZeroMask64 (x 16 ^^^ x 17)) |||
      neZeroMask64 (x 11 ^^^ x 18)) ||| neZeroMask64 (x 12 ^^^ x 19)) ||| neZeroMask64 (x 13 ^^^ x 20)) |||
      neZeroMask64 (x 14 ^^^ x 21))).getLsbD 0 = false)
    (htrapL : ((((neZeroMask64 (197399#64 ^^^ (ShiftOp.sll 24).eval ((ShiftOp.srl 8).eval (ct + 16#64)) ^^^
      (ShiftOp.sll 32).eval ((ct + 16#64) &&& 255#64) ^^^ hdr) ||| ~~~ltuMask64 ct 65520#64) |||
      ~~~((isZeroMask64 (typ ^^^ 21#64) ||| isZeroMask64 (typ ^^^ 22#64)) ||| isZeroMask64 (typ ^^^ 23#64))) |||
      ~~~ltuMask64 l ct) &&& ~~~isZeroMask64 hdr).getLsbD 0 = false)
    (w : Nat → BitVec 64) (hsat : PanZk.Zkvm.SemVmChaCha.chachaBlock.val.Sat w)
    (hin : ∀ i < 14, w i = [x 0, x 1, x 2, x 3, (ShiftOp.sll 32).eval (x 4), x 5 ^^^ bswap64W (x 6), 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64].getD i 0#64)
    (h0 h1 h2 : BitVec 64)
    (hpoly : (h0, h1, h2) = polyStepW 0#64 0#64 0#64 (w 174 &&& 1152921487695413247#64)
      (w 175 &&& 1152921487695413244#64)
      ((w 175 &&& 1152921487695413244#64) + (ShiftOp.srl 2).eval (w 175 &&& 1152921487695413244#64)) hdr 0#64)
    (retc : BitVec 64)
    (hcall : (~~~isZeroMask64 hdr).getLsbD 0 = true →
      chunkC H mem (a0 + 1#64) ((ShiftOp.srl 6).eval (ct + 63#64))
        (startCarry x ct l typ hdr ((ShiftOp.sll 32).eval (x 4)) (x 5 ^^^ bswap64W (x 6)) h0 h1 h2
          (w 174 &&& 1152921487695413247#64) (w 175 &&& 1152921487695413244#64) (w 176) (w 177)) retc) :
    startC H mem a0 a1 ((List.range 51).map x) ret := by
  intro s hs hkey
  simp only [isZeroMask64, neZeroMask64, ltuMask64, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    maskOf_bit0, BitVec.xor_eq_zero_iff, decide_true, Bool.true_and, Nat.zero_lt_succ, ne_eq] at htrapE htrapL hcall
  have hx : ∀ k < 51, cw ((List.range 51).map x) k = x k := fun k hk => cw_range x 51 k hk
  by_cases hz : hdr = 0#64
  · -- a zero header word: the records end here
    simp only [hz, decide_true, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      Decidable.not_not] at htrapE
    obtain ⟨⟨⟨⟨⟨hc, hp⟩, h1⟩, h2⟩, h3⟩, h4⟩ := htrapE
    rw [show (1#64 : BitVec 64).getLsbD 0 = true from rfl, Bool.and_true] at hc
    unfold DirTail
    rw [cws_eq4, cws_eq4, hx _ (by decide), hx _ (by decide), hx _ (by decide), hx _ (by decide),
      hx _ (by decide), hx _ (by decide), hx _ (by decide), hx _ (by decide), hx _ (by decide), hx _ (by decide),
      hx _ (by decide), hx _ (by decide), hx _ (by decide)]
    simp only [iClose, iSeq, iPos, iBase, iSlen, iDg, iDx, Nat.reduceAdd]
    refine ⟨by rw [hp]; exact Nat.le_refl _, [], trivial, ?_, ?_⟩
    · simp only [chainDigest, List.foldl_nil, h1, h2, h3, h4]
    · simp only [hc, hp, Nat.sub_self, appStream, Bool.false_eq_true, ↓reduceIte, streamBytes,
        List.range_zero, List.map_nil]
  · simp only [hz, decide_false, Bool.not_false, Bool.and_true, Bool.or_eq_false_iff, Bool.not_eq_false',
      decide_eq_false_iff_not, decide_eq_true_eq, Decidable.not_not] at htrapL
    obtain ⟨⟨⟨hh, hctb⟩, htyp⟩, hlt⟩ := htrapL
    have hct : ct.toNat < 2 ^ 16 - 16 := by simpa using hctb
    have htyp' : typ = 21#64 ∨ typ = 22#64 ∨ typ = 23#64 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at htyp
      rcases htyp with (h | h) | h <;> simp [h]
    have hrec := start_recSoFar H mem a0 x s hs hkey hdr ct l typ hm hct hlt htyp' (hh.symm.trans (hdrWord_eq ct hct))
      w hsat hin h0 h1 h2 hpoly
    generalize hCd : startCarry x ct l typ hdr ((ShiftOp.sll 32).eval (x 4)) (x 5 ^^^ bswap64W (x 6)) h0 h1 h2
      (w 174 &&& 1152921487695413247#64) (w 175 &&& 1152921487695413244#64) (w 176) (w 177) = C at hrec hcall
    have eC : ∀ k < 23, cw C k = x k := fun k hk => hCd ▸ startCarry_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk
    have eY : cw C iY = 0#64 := by rw [← hCd]; rfl
    have eCt : cw C iCt = ct := by rw [← hCd]; rfl
    have eCl : cw C iClose = x 50 := by rw [← hCd]; rfl
    have hcount : ((ShiftOp.srl 6).eval (ct + 63#64)).toNat + (cw C iY).toNat / 64 = ctCells (cw C iCt).toNat / 4 := by
      rw [eY, eCt, srl_eval _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat, show (6 : UInt8).toNat = 6 from rfl, ctCells]
      omega
    have hC := hcall (by simp [hz]) s (cws ((List.range 51).map x) iDg 4) hs
      (keyIn_congr _ _ s hkey (fun i hi _ => by rw [eC i (by omega), hx i (by omega)])) hrec hcount
    have hhc : hdrCell (a0 + 1#64) C = a0 := by
      unfold hdrCell
      rw [eY]
      simp only [BitVec.toNat_zero, Nat.zero_div, Nat.add_zero]
      exact BitVec.add_sub_cancel a0 1#64
    have e2 : ∀ k < 23, cw C k = cw ((List.range 51).map x) k := fun k hk => (eC k hk).trans (hx k (by omega)).symm
    have eDx : cws C iDx 4 = cws ((List.range 51).map x) iDx 4 := by
      simp only [cws_eq4, iDx, Nat.reduceAdd]
      rw [e2 18 (by decide), e2 19 (by decide), e2 20 (by decide), e2 21 (by decide)]
    have eCl' : cw C iClose = cw ((List.range 51).map x) iClose := eCl.trans (hx 50 (by decide)).symm
    unfold StateTail at hC
    rw [hhc, eDx, eCl', e2 iSeq (by decide), e2 iPos (by decide), e2 iBase (by decide), e2 iSlen (by decide)] at hC
    exact hC

/-! ## 7. Opening one record -/

theorem chacha20Stream_length (key nonce : Bytes) : ∀ m c, (chacha20Stream key nonce m c).length = 64 * m
  | 0, _ => rfl
  | m + 1, c => by
    rw [chacha20Stream, List.length_append, chacha20Block_length, chacha20Stream_length key nonce m (c + 1)]
    omega

/-- Byte `i` of the keystream from counter `c` is byte `i mod 64` of block `c + i / 64`. -/
theorem chacha20Stream_getD (key nonce : Bytes) : ∀ m c i, i < 64 * m →
    (chacha20Stream key nonce m c).getD i 0 = (chacha20Block key (c + i / 64) nonce).getD (i % 64) 0
  | 0, _, i, h => absurd h (by omega)
  | m + 1, c, i, h => by
    rw [chacha20Stream, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases hi : i < 64
    · rw [List.getElem?_append_left (by rw [chacha20Block_length]; exact hi), Nat.div_eq_of_lt hi,
        Nat.mod_eq_of_lt hi, Nat.add_zero]
    · rw [List.getElem?_append_right (by rw [chacha20Block_length]; omega), chacha20Block_length,
        ← List.getD_eq_getElem?_getD, chacha20Stream_getD key nonce m (c + 1) (i - 64) (by omega),
        ← List.getD_eq_getElem?_getD]
      have e1 : c + 1 + (i - 64) / 64 = c + i / 64 := by omega
      have e2 : (i - 64) % 64 = i % 64 := by omega
      rw [e1, e2]

/-- RFC 8439 encryption of `n` bytes, byte by byte. -/
theorem chacha20Xor_map (key nonce : Bytes) (n : Nat) (f : Nat → Nat) :
    chacha20Xor key nonce ((List.range n).map f) =
      (List.range n).map fun i => f i ^^^ (chacha20Block key (1 + i / 64) nonce).getD (i % 64) 0 := by
  unfold chacha20Xor
  simp only [List.length_map, List.length_range]
  have hl := chacha20Stream_length key nonce ((n + 63) / 64) 1
  apply List.ext_getElem
  · simp [hl]; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    congr 1
    have hi : i < n := by simpa using h2
    have := chacha20Stream_getD key nonce ((n + 63) / 64) 1 i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; omega)] at this
    simpa using this

theorem dropWhile_replicate_zero (k : Nat) (l : List Nat) :
    (List.replicate k 0 ++ l).dropWhile (· == 0) = l.dropWhile (· == 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- `TLSInnerPlaintext` split: content, a nonzero type byte, zeros. -/
theorem innerSplit_of (C : Bytes) (t k : Nat) (ht : t ≠ 0) :
    innerSplit (C ++ [t] ++ List.replicate k 0) = some (C, t) := by
  unfold innerSplit
  rw [List.reverse_append, List.reverse_append, List.reverse_replicate, dropWhile_replicate_zero]
  have : ([t].reverse ++ C.reverse).dropWhile (· == 0) = t :: C.reverse := by
    simp [ht]
  rw [this]
  simp

/-- RFC 8439 opening of a ciphertext followed by its tag. -/
theorem aeadOpen_of (key nonce aad ct tag : Bytes) (ht : tag = aeadTag key nonce aad ct) (hl : tag.length = 16) :
    aeadOpen key nonce aad (ct ++ tag) = some (chacha20Xor key nonce ct) := by
  subst ht
  unfold aeadOpen
  have h1 : (ct ++ aeadTag key nonce aad ct).length - 16 = ct.length := by simp [hl]
  have h2 : ¬ (ct ++ aeadTag key nonce aad ct).length < 16 := by simp [hl]
  simp only [h2, ↓reduceIte, h1, List.take_left' rfl, List.drop_left' rfl]

theorem leBytes_leNat : ∀ (c : Bytes), ByteRange c → leBytes c.length (leNat c) = c
  | [], _ => rfl
  | x :: c, hc => by
    have hx : x < 256 := hc x List.mem_cons_self
    have e : leNat (x :: c) = x + 256 * leNat c := by simp [leNat]
    rw [List.length_cons, leBytes, e, show (x + 256 * leNat c) % 256 = x by omega,
      show (x + 256 * leNat c) / 256 = leNat c by omega,
      leBytes_leNat c (fun b hb => hc b (List.mem_cons_of_mem _ hb))]

theorem wordBytes_leNat (c : Bytes) (hc : c.length = 8) (hb : ByteRange c) :
    wordBytes (BitVec.ofNat 64 (leNat c)) = c := by
  have hlt : leNat c < 2 ^ 64 := by
    have := leNat_lt c hb; rw [hc] at this; simpa using this
  rw [wordBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, ← hc, leBytes_leNat c hb]

/-- Four little-endian words of 32 bytes give the bytes back. -/
theorem bytesOfWords_leWords4 (b : Bytes) (hl : b.length = 32) (hb : ByteRange b) :
    bytesOfWords (leWords 4 b) = b := by
  have hr : ∀ k, ByteRange ((b.drop (8 * k)).take 8) :=
    fun k x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  simp only [leWords, bytesOfWords, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [wordBytes_leNat _ (by simp [hl]) (by simpa using hr 0), wordBytes_leNat _ (by simp [hl]) (by simpa using hr 1),
    wordBytes_leNat _ (by simp [hl]) (by simpa [List.drop_drop] using hr 2),
    wordBytes_leNat _ (by simp [hl]) (by simpa [List.drop_drop] using hr 3)]
  rw [List.drop_drop, List.drop_drop, List.take_of_length_le (l := b.drop (8 + (8 + 8))) (by simp [hl])]
  simp only [Nat.reduceAdd]
  rw [show List.drop 24 b = List.drop 8 (List.drop 16 b) by rw [List.drop_drop], List.take_append_drop,
    show List.drop 16 b = List.drop 8 (List.drop 8 b) by rw [List.drop_drop], List.take_append_drop,
    List.take_append_drop]

theorem map_range_zeros (f : Nat → Nat) (n m : Nat) (hnm : n ≤ m) (h : ∀ i, n ≤ i → i < m → f i = 0) :
    (List.range m).map f = (List.range n).map f ++ List.replicate (m - n) 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  rw [List.range_add, List.map_append, List.map_map, Nat.add_sub_cancel_left]
  congr 1
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  simp only [List.mem_range] at hj
  exact h (n + j) (by omega) (by omega)

theorem rec_parts (hdrB ct tag : Bytes) (h5 : hdrB.length = 5) (h16 : tag.length = 16) :
    (hdrB ++ ct ++ tag).length = ct.length + 21 ∧ ctLenOf (hdrB ++ ct ++ tag) = ct.length ∧
    (hdrB ++ ct ++ tag).take 5 = hdrB ∧ (hdrB ++ ct ++ tag).drop 5 = ct ++ tag ∧
    slice (hdrB ++ ct ++ tag) 5 ct.length = ct ∧ (hdrB ++ ct ++ tag).drop ((hdrB ++ ct ++ tag).length - 16) = tag := by
  have hl : (hdrB ++ ct ++ tag).length = ct.length + 21 := by simp [h5, h16]; omega
  refine ⟨hl, by rw [ctLenOf, hl]; omega, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' h5]
  · rw [List.append_assoc, List.drop_left' h5]
  · rw [slice, List.append_assoc, List.drop_left' h5, List.take_left' rfl]
  · rw [hl, show ct.length + 21 - 16 = (hdrB ++ ct).length by simp [h5]; omega, List.drop_left' rfl]

theorem leWords_tag (t0 t1 : BitVec 64) : leWords 2 (wordBytes t0 ++ wordBytes t1) = [t0, t1] := by
  have h8 : ∀ t : BitVec 64, (wordBytes t).length = 8 := fun t => by simp [wordBytes]
  have hw : ∀ t : BitVec 64, BitVec.ofNat 64 (leNat (wordBytes t)) = t := fun t => by
    rw [leNat_wordBytes]; exact BitVec.eq_of_toNat_eq (by simp)
  rw [leWords_two, List.take_left' (h8 t0), List.drop_left' (h8 t0), List.take_of_length_le (Nat.le_of_eq (h8 t1)), hw, hw]

theorem getD_byte (b : Bytes) (hb : ByteRange b) (i : Nat) : b.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : b[i]? with
  | none => simp
  | some v => simpa using hb v (List.mem_of_getElem? h)

theorem ptByte_lt (mem : Heap) (hp : BitVec 64) (key nonce : Bytes) (i : Nat) : ptByte mem hp key nonce i < 256 :=
  Nat.xor_lt_two_pow (n := 8) (byteOf_lt _ _) (getD_byte _ (chacha20Block_byteRange _ _ _) _)

theorem byteOf_ptWord (mem : Heap) (hp : BitVec 64) (key nonce : Bytes) (t k : Nat) (hk : k < 8) :
    byteOf (ptWord mem hp key nonce t) k = ptByte mem hp key nonce (8 * t + k) := by
  have hr : ByteRange ((List.range 8).map fun k => ptByte mem hp key nonce (8 * t + k)) := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact ptByte_lt _ _ _ _ _
  unfold ptWord
  rw [byteOf_ofNat_leNat _ hr (by simp), List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

/-- **One record, at its tag cell.** From what the record's cells established (`RecSoFar` with
all ciphertext cells done) and the checks `rec_end` makes at the tag cell `p` (the tag, the type
byte in place, the last stream word, the chain hash), the record `hdr ‖ ct ‖ tag` is laid out at
its header cell, opens under the key and the record nonce to a plaintext whose content is the
first `L` plaintext bytes and whose type is the carried type, its application data (type 23) is
the stream from the position, and its chain digest is the hash `rec_end` computes. -/
theorem end_record (H : Hash8) (mem : Heap) (p : BitVec 64) (cs : List (BitVec 64)) (s : Bytes) (dg0 : List (BitVec 64))
    (hR : RecSoFar H mem p cs s dg0) (hy : (cw cs iY).toNat = 16 * ctCells (cw cs iCt).toNat)
    (t0 t1 : BitVec 64) (hmt : mem p = (t0, t1))
    (htag : polyTagW (polyStepW (cw cs iH) (cw cs (iH + 1)) (cw cs (iH + 2)) (cw cs iR0) (cw cs iR1) (cw cs iS1) 5#64
      (cw cs iCt)).1 (polyStepW (cw cs iH) (cw cs (iH + 1)) (cw cs (iH + 2)) (cw cs iR0) (cw cs iR1) (cw cs iS1) 5#64
      (cw cs iCt)).2.1 (polyStepW (cw cs iH) (cw cs (iH + 1)) (cw cs (iH + 2)) (cw cs iR0) (cw cs iR1) (cw cs iS1) 5#64
      (cw cs iCt)).2.2 (cw cs iSk) (cw cs (iSk + 1)) = (t0, t1))
    (htyp : cw cs iTypAcc = cw cs iTyp <<< (8 * ((cw cs iL).toNat % 8)))
    (hlast : (checkWordW mem 0#64 (cw cs iPrev) (cw cs iY) (cw cs iSb) (cw cs (iSb + 1)) (cw cs (iSb + 2))
      (cw cs iLs) (cw cs iLowM) (cw cs iOn) (cw cs iK0) (cw cs iBase) (cw cs iL1) (cw cs iCt) (cw cs iL)).1 = 0#64) :
    ∃ rec, RecordAt mem (hdrCell p cs) rec ∧ nextRec (hdrCell p cs) rec = p + 1#64 ∧
      recChain H dg0 rec = H (cws cs iDg 4 ++ [cw cs iHdr, cw cs iCt, t0, t1]) ∧
      (rec.take 3 = [23, 3, 3] ∧ 5 + 16 ≤ rec.length) ∧
      (aeadOpen (trafficKeyIv realPrimitives s).1 (recordNonce (trafficKeyIv realPrimitives s).2 (cw cs iSeq).toNat)
          (rec.take 5) (rec.drop 5) >>= innerSplit) =
        some ((List.range (cw cs iL).toNat).map (ptByte mem (hdrCell p cs) (trafficKeyIv realPrimitives s).1
          (recordNonce (trafficKeyIv realPrimitives s).2 (cw cs iSeq).toNat)), (cw cs iTyp).toNat) ∧
      ((cw cs iTyp).toNat = 23 → (List.range (cw cs iL).toNat).map (ptByte mem (hdrCell p cs)
          (trafficKeyIv realPrimitives s).1 (recordNonce (trafficKeyIv realPrimitives s).2 (cw cs iSeq).toNat)) =
        streamBytes mem (cw cs iBase) (cw cs iPos).toNat (cw cs iL).toNat) ∧
      (∀ k < 8, byteOf (cw cs iPt0) k = ptByte mem (hdrCell p cs) (trafficKeyIv realPrimitives s).1
          (recordNonce (trafficKeyIv realPrimitives s).2 (cw cs iSeq).toNat) k) := by
  obtain ⟨hy64, hyle, hn16, hLn, htyps, hmh, hhdr, hnw, hctr, hr0, hr1, hs1, hsk, hacc, hh2, hdg, hstr, hpad, hzero,
    hta, hprev, hpt0, hsb, hk0, hlowM, hon, hls, hl1⟩ := hR
  generalize hyv : (cw cs iY).toNat = y at *
  generalize hnv : (cw cs iCt).toNat = n at *
  generalize hLv : (cw cs iL).toNat = L at *
  have hhp : hdrCell p cs = p - BitVec.ofNat 64 (1 + y / 16) := by rw [hdrCell, hyv]
  rw [hhp]
  generalize hhpv : p - BitVec.ofNat 64 (1 + y / 16) = hp at *
  generalize hkv : trafficKeyIv realPrimitives s = kv at *
  generalize hnon : recordNonce kv.2 (cw cs iSeq).toNat = nonce at *
  have hy0 : y ≠ 0 := by unfold ctCells at hy; omega
  have hcc : y / 16 = ctCells n := by omega
  have hLy : L < y := by unfold ctCells at hy; omega
  have hct16 : 16 * ((n + 15) / 16) ≤ y := by unfold ctCells at hy; omega
  have hpadded : (List.range y).map (ctByte mem hp) =
      (List.range n).map (ctByte mem hp) ++ List.replicate (y - n) 0 :=
    map_range_zeros _ n y (by omega) fun i h1 h2 => hzero i h1 h2
  have hpadded16 : (List.range (16 * ((n + 15) / 16))).map (ctByte mem hp) =
      (List.range n).map (ctByte mem hp) ++ pad16 ((List.range n).map (ctByte mem hp)) := by
    rw [map_range_zeros _ n _ (by omega) fun i h1 h2 => hzero i h1 (by omega), pad16]
    congr 2
    simp only [List.length_map, List.length_range]
    omega
  have hctw : BitVec.ofNat 64 n = cw cs iCt := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← hnv]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
  have hp1 : hp + 1 + BitVec.ofNat 64 (ctCells n) = p := by
    rw [← hhpv, ← hcc, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 = 1 from rfl,
      BitVec.sub_add_cancel]
  have htagl : (wordBytes t0 ++ wordBytes t1).length = 16 := by simp [wordBytes]
  have hctl : ((List.range n).map (ctByte mem hp)).length = n := by simp
  obtain ⟨hrl, hcl, ht5, hd5, hsl, htg⟩ := rec_parts [23, 3, 3, (n + 16) / 256, (n + 16) % 256]
    ((List.range n).map (ctByte mem hp)) (wordBytes t0 ++ wordBytes t1) rfl htagl
  rw [hctl] at hrl hcl hsl
  have hcells : ctPadded ([23, 3, 3, (n + 16) / 256, (n + 16) % 256] ++ (List.range n).map (ctByte mem hp) ++
      (wordBytes t0 ++ wordBytes t1)) = (List.range y).map (ctByte mem hp) := by
    rw [ctPadded]; dsimp only; rw [hcl, hsl, hctl, ← hy, hpadded]
  have hsB : streamBytes mem (hp + 1) 0 y = (List.range y).map (ctByte mem hp) := by
    simp only [streamBytes, Nat.zero_add]; rfl
  -- the tag
  have hsk' : [cw cs iSk, cw cs (iSk + 1)] = leWords 2 (slice (chacha20Block kv.1 0 nonce) 16 16) := by
    rw [← hsk]; rfl
  have hacc' : polyVal (cw cs iH) (cw cs (iH + 1)) (cw cs (iH + 2)) % polyP =
      polyAcc (polyClamp (leNat ((chacha20Block kv.1 0 nonce).take 16))) (1 + y / 16)
        ([23, 3, 3, (n + 16) / 256, (n + 16) % 256] ++ pad16 [23, 3, 3, (n + 16) / 256, (n + 16) % 256] ++
          (List.range n).map (ctByte mem hp) ++ pad16 ((List.range n).map (ctByte mem hp))) 0 % polyP := by
    rw [hacc, show min y (16 * ((n + 15) / 16)) = 16 * ((n + 15) / 16) by omega, hpadded16]
    simp only [List.append_assoc]
    rfl
  have htagEq := aeadTag_words kv.1 nonce [23, 3, 3, (n + 16) / 256, (n + 16) % 256]
    ((List.range n).map (ctByte mem hp)) (1 + y / 16) _ _ _ _ _ _ _ _ hh2 hr0 hr1 hs1 hsk' hacc'
    (by simp [pad16]; omega)
  rw [hctl, show (BitVec.ofNat 64 [23, 3, 3, (n + 16) / 256, (n + 16) % 256].length : BitVec 64) = 5#64 from rfl,
    hctw, htag] at htagEq
  -- the plaintext
  have hpL : ptByte mem hp kv.1 nonce L = (cw cs iTyp).toNat := by
    rw [hta, ite_eq_left_of_eq_true _ _ (eq_true hLy)] at htyp
    have e := congrArg BitVec.toNat htyp
    rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at e
    have hpl := ptByte_lt mem hp kv.1 nonce L
    have ht : (cw cs iTyp).toNat < 256 := by omega
    have hk : 2 ^ (8 * (L % 8)) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : ptByte mem hp kv.1 nonce L * 2 ^ (8 * (L % 8)) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (show ptByte mem hp kv.1 nonce L ≤ 255 by omega) hk) (by decide)
    have h2 : (cw cs iTyp).toNat * 2 ^ (8 * (L % 8)) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (show (cw cs iTyp).toNat ≤ 255 by omega) hk) (by decide)
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) e
  have hP : chacha20Xor kv.1 nonce ((List.range n).map (ctByte mem hp)) =
      (List.range L).map (ptByte mem hp kv.1 nonce) ++ [(cw cs iTyp).toNat] ++ List.replicate (n - (L + 1)) 0 := by
    rw [chacha20Xor_map, ← hpL, show [ptByte mem hp kv.1 nonce L] = [L].map (ptByte mem hp kv.1 nonce) from rfl,
      ← List.map_append,
      ← List.range_succ]
    exact map_range_zeros _ (L + 1) n (by omega) fun i h1 h2 => hpad i (by omega) (by omega)
  have hpt0' : ∀ k < 8, byteOf (cw cs iPt0) k = ptByte mem hp kv.1 nonce k := by
    intro k hk
    rw [hpt0, ite_eq_right_of_eq_false _ _ (eq_false hy0), byteOf_ptWord _ _ _ _ _ _ hk, Nat.mul_zero, Nat.zero_add]
  refine ⟨[23, 3, 3, (n + 16) / 256, (n + 16) % 256] ++ (List.range n).map (ctByte mem hp) ++
    (wordBytes t0 ++ wordBytes t1), ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨rfl, by omega⟩, ?_, ?_, hpt0'⟩
  · intro b hb
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hb
    rcases hb with ((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | hb
    · decide
    · decide
    · decide
    · omega
    · omega
    · exact byteOf_lt _ _
    · rcases hb with hb | hb <;> exact leBytes_byteRange 8 _ b hb
  · rw [hmh, hdrWord, ht5, hcl, hhdr, hctw]
  · rw [hcl, ← hy, hcells, hsB]
  · rw [hcl, hp1, htg, cellBytes16, hmt]
  · rw [nextRec, hcl, ← hp1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
    omega
  · rw [recChain, hcells, hcl, show ctCells n / 4 = y / 64 by unfold ctCells at hy ⊢; omega, ← hdg, hdrWord, ht5,
      ← hhdr, hctw, htg, leWords_tag]
    rfl
  · have htagEq' : wordBytes t0 ++ wordBytes t1 = aeadTag kv.1 nonce [23, 3, 3, (n + 16) / 256, (n + 16) % 256]
        ((List.range n).map (ctByte mem hp)) := htagEq.symm
    rw [ht5, hd5, aeadOpen_of kv.1 nonce _ _ _ htagEq' htagl]
    show innerSplit _ = _
    rw [hP]
    exact innerSplit_of _ _ _ (by omega)
  · intro h23
    apply List.ext_getElem (by simp [streamBytes])
    intro i h1 _
    simp only [List.getElem_map, List.getElem_range, streamBytes]
    have hi : i < L := by simpa using h1
    symm
    generalize hpv : (cw cs iPos).toNat = pos at *
    by_cases hw : (pos % 8 + i) / 8 < y / 8
    · exact hstr h23 i hi hw
    · have hs8 : pos % 8 < 8 := Nat.mod_lt _ (by decide)
      have hon' : cw cs iOn = maskOf true := by rw [hon, ite_eq_left_of_eq_true _ _ (eq_true h23)]; rfl
      have key := checkWordW_streamByte mem 0#64 (cw cs iPrev) (cw cs iY) (cw cs iSb) (cw cs (iSb + 1))
        (cw cs (iSb + 2)) (cw cs iLs) (cw cs iLowM) (cw cs iOn) (cw cs iK0) (cw cs iBase) (cw cs iL1) (cw cs iCt)
        (cw cs iL) (pos % 8) L hs8 (hsb 0 (by decide)) (hsb 1 (by decide)) (hsb 2 (by decide)) hls hlowM hon'
        (by rw [hyv]; unfold ctCells at hy; omega) (by rw [hyv]; omega) (by rw [hk0, hyv]; omega) hlast
        (pos % 8 + i - y) (by omega) (by rw [hyv]; omega) (Or.inl (by rw [hyv]; exact hy0))
      rw [hk0, hyv, show 8 * (pos / 8 + y / 8) + (pos % 8 + i - y) = pos + i by omega,
        ite_eq_right_of_eq_false _ _ (eq_false (show ¬ pos % 8 ≤ pos % 8 + i - y by omega)), hprev,
        ite_eq_right_of_eq_false _ _ (eq_false hy0),
        byteOf_ptWord _ _ _ _ _ _ (by omega)] at key
      rw [key]
      congr 1
      omega

/-! ## 8. One step of `appStream` -/

/-- The record a step of `appStream` opens. -/
def opened (s : Bytes) (seq : Nat) (rec : Bytes) : Option (Bytes × Nat) :=
  aeadOpen (trafficKeyIv realPrimitives s).1 (recordNonce (trafficKeyIv realPrimitives s).2 seq) (rec.take 5)
    (rec.drop 5) >>= innerSplit

theorem appStream_cons (closed : Bool) (s : Bytes) (seq : Nat) (rec : Bytes) (rest : List Bytes)
    (hh : rec.take 3 = [23, 3, 3] ∧ 5 + 16 ≤ rec.length) :
    appStream realPrimitives closed s seq (rec :: rest) =
      match opened s seq rec with
      | some (content, 23) => (appStream realPrimitives closed s (seq + 1) rest).map (content ++ ·)
      | some ([24, 0, 0, 1, x], 22) =>
        if x ≤ 1 then appStream realPrimitives closed (nextSecret realPrimitives s) 0 rest else none
      | some (4 :: l2 :: l1 :: l0 :: body, 22) =>
        if 65536 * l2 + 256 * l1 + l0 = body.length then appStream realPrimitives closed s (seq + 1) rest
        else none
      | some ([1, 0], 21) => if rest = [] then some [] else none
      | _ => none := by
  rw [appStream]
  unfold opened
  generalize trafficKeyIv realPrimitives s = kv
  obtain ⟨key, iv⟩ := kv
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hh)]
  rfl

theorem appStream_app (closed : Bool) (s : Bytes) (seq : Nat) (rec : Bytes) (rest : List Bytes) (C : Bytes)
    (hh : rec.take 3 = [23, 3, 3] ∧ 5 + 16 ≤ rec.length) (ho : opened s seq rec = some (C, 23)) :
    appStream realPrimitives closed s seq (rec :: rest) =
      (appStream realPrimitives closed s (seq + 1) rest).map (C ++ ·) := by
  rw [appStream_cons _ _ _ _ _ hh, ho]
  rfl

theorem appStream_ku (closed : Bool) (s : Bytes) (seq : Nat) (rec : Bytes) (rest : List Bytes) (b : Nat)
    (hh : rec.take 3 = [23, 3, 3] ∧ 5 + 16 ≤ rec.length) (ho : opened s seq rec = some ([24, 0, 0, 1, b], 22))
    (hb : b ≤ 1) :
    appStream realPrimitives closed s seq (rec :: rest) =
      appStream realPrimitives closed (nextSecret realPrimitives s) 0 rest := by
  rw [appStream_cons _ _ _ _ _ hh, ho]
  simp [hb]

theorem appStream_nst (closed : Bool) (s : Bytes) (seq : Nat) (rec : Bytes) (rest : List Bytes)
    (l2 l1 l0 : Nat) (body : Bytes)
    (hh : rec.take 3 = [23, 3, 3] ∧ 5 + 16 ≤ rec.length) (ho : opened s seq rec = some (4 :: l2 :: l1 :: l0 :: body, 22))
    (hl : 65536 * l2 + 256 * l1 + l0 = body.length) :
    appStream realPrimitives closed s seq (rec :: rest) = appStream realPrimitives closed s (seq + 1) rest := by
  rw [appStream_cons _ _ _ _ _ hh, ho]
  simp [hl]

theorem appStream_close (closed : Bool) (s : Bytes) (seq : Nat) (rec : Bytes)
    (hh : rec.take 3 = [23, 3, 3] ∧ 5 + 16 ≤ rec.length) (ho : opened s seq rec = some ([1, 0], 21)) :
    appStream realPrimitives closed s seq [rec] = some [] := by
  rw [appStream_cons _ _ _ _ _ hh, ho]
  simp

set_option maxHeartbeats 4000000 in
/-- **`rec_start` satisfies `startC`.** Every status-0 run of the emitted `rec_start` region, whose
heap, sponge and hosted-circuit replies are the ones `ReplyOk` allows and whose call to `chunk`
satisfied `chunkC`, establishes `startC`: for the secret whose key schedule the state carries, the
records from the header cell open as `Statement.appStream` reads them, their application data is
the stream from the state's position, and their chain digest from the state's is its final one. -/
theorem start_satisfies (H : Hash8) :
    RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H) recStartSrc := by
  unfold recStartSrc
  refine regionSatisfiesContract_regionC _ _ _ _ _ _ _ _ ?_
  refine regionSatisfiesContract_of_carried _ _ _ _ (by decide +kernel) rfl ?_
  intro mem a0 a1 fuelIn x
  sop_bvcgen (kernel)
  change startC H mem a0 a1 ((List.range 51).map x) v247
  exact start_post H mem a0 a1 v247 x v55 v56 v57 v58 rfl htrap24 htrap58 w98 hsat98 hin98 v215 v218 v221 rfl
    v247 (fun h => hcallT181 h rfl)

end PanZk.WitnessedCall.RecordBook

#assert_std_axioms
  PanZk.WitnessedCall.RecordBook.hdrWord_eq
  PanZk.WitnessedCall.RecordBook.recordNonce_split
  PanZk.WitnessedCall.RecordBook.nonceHi_eq
  PanZk.WitnessedCall.RecordBook.clamp_of_words
  PanZk.WitnessedCall.RecordBook.chachaBlock_bridge
  PanZk.WitnessedCall.RecordBook.ptWord_chunk
  PanZk.WitnessedCall.RecordBook.start_satisfies
  PanZk.WitnessedCall.RecordBook.end_record
