import PanZk.WitnessedCall.RecordContracts
import PanZk.Passkey.Sha256Words

/-! # `PanZk.WitnessedCall.RecordKdf` — the `kdf` region satisfies its contract

`kdf` (region 1 of `recordBook`) is given a traffic secret as four little-endian words and a
claimed key, IV and next secret, and traps unless the claims are `HKDF-Expand-Label(secret,
"key" | "iv" | "traffic upd", "", 32 | 12 | 32)` (RFC 8446 §7.3, §7.2) over HMAC-SHA256. It
computes them with eight hosted SHA-256 compressions (`shaBlock`): the inner and outer pad
states of the 32-byte key once, then per label one inner compression of the one-block message
`HkdfLabel ‖ 0x01` and one outer compression of the inner digest; SHA's big-endian words are
byte-swapped to and from the record regions' little-endian words.

`kdf_satisfies` proves `RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H)
kdfSrc`: every status-0 run of the emitted region, with replies the heap, sponge and hosted
circuits allow, carries `cs.drop 4 = keyState (bytesOfWords (cs.take 4))` (`kdfC`).

The proof runs `sop_bvcgen (kernel)` over the region's 723 operations and hands the context to
`kdf_post`, which reads each compression's output through `shaBlock_sound` (`shaStep`), each
byte-swapped word bit by bit (`u_bsw_xor`, `kw_m32`, `bsw_m32`), and the specification through
`hmac_two` (HMAC-SHA256 under a 32-byte key of a message of at most 55 bytes is four
compressions) and `hkdfExpandLabel_one` (a label of at most 32 bytes is the first block). -/

namespace PanZk.WitnessedCall.RecordKdf

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.WordCompile PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.WitnessedCall.RecordBook
open PanZk.Passkey.Sha256Slab (u)
open PanZk.Passkey.Sha256Words (beByte beByte_bit word32_beByte beBytes4 beBytes_length vget
  digestBytes_stream length_digestBytes digestBytes_getD blocks64_append blocks64_nil u8_ext)
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open Dsig.Sha256 (word32 blockWords digestBytes sha256Pad sha256Iter blocks64)
open PanZk.Passkey (hmacSha256 xorBlock64 sha256)

set_option autoImplicit false

/-! ## 1. Splitting bounded quantifiers -/

theorem forall_lt_succ' {P : Nat → Prop} {n : Nat} (h1 : ∀ i < n, P i) (h2 : P n) :
    ∀ i < n + 1, P i := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
  · exact h1 i h
  · exact h ▸ h2

theorem forall_lt_zero' {P : Nat → Prop} : ∀ i < 0, P i := fun _ h => absurd h (Nat.not_lt_zero _)

/-- Split a goal `∀ i < n, P i` (`n` a literal) into `P 0`, …, `P (n - 1)`. -/
macro "unroll_lt" : tactic =>
  `(tactic| (repeat' (first | exact forall_lt_zero' | apply forall_lt_succ')))

/-! ## 2. Bytes and words -/

/-- The region's `bswap32` (`RecordBook.bswap32`): the four bytes of the low half, reversed. -/
def bsw (x : BitVec 64) : BitVec 64 :=
  (((ShiftOp.sll 24).eval (x &&& 255#64) ^^^ (ShiftOp.sll 16).eval ((ShiftOp.srl 8).eval x &&& 255#64)) ^^^
    (ShiftOp.sll 8).eval ((ShiftOp.srl 16).eval x &&& 255#64)) ^^^ ((ShiftOp.srl 24).eval x &&& 255#64)

/-- A word's low 32 bits (`andK x 0xffffffff`). -/
def m32 (x : BitVec 64) : BitVec 64 := x &&& 4294967295#64

/-- Two big-endian 32-bit words as one little-endian 64-bit word (the region's `toLe`). -/
def kw (hi0 hi1 : BitVec 64) : BitVec 64 := bsw hi0 ^^^ (ShiftOp.sll 32).eval (bsw hi1)

/-- Byte `k` of a word, little-endian. -/
def byteAt (x : BitVec 64) (k : Nat) : UInt8 := UInt8.ofNat (x.toNat / 2 ^ (8 * k) % 256)

set_option maxHeartbeats 2000000 in
theorem bsw_bit (x : BitVec 64) : ∀ j < 64, (bsw x).getLsbD j =
    (decide (j < 32) && x.getLsbD (8 * (3 - j / 8) + j % 8)) := by
  unroll_lt <;> simp [bsw, ShiftOp.eval]

theorem getLsbD_u (y : BitVec 64) (j : Nat) :
    (u y).toBitVec.getLsbD j = (decide (j < 32) && y.getLsbD j) := by
  show (y.setWidth 32).getLsbD j = _
  simp [BitVec.getLsbD_setWidth]

theorem getLsbD_m32 (y : BitVec 64) (j : Nat) : (m32 y).getLsbD j = (decide (j < 32) && y.getLsbD j) := by
  rw [m32, BitVec.getLsbD_and, show (4294967295#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : j < 32
  · have h64 : j < 64 := by omega
    simp [h, h64]
  · simp [h]

theorem u_m32 (y : BitVec 64) : u (m32 y) = u y := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  rw [getLsbD_u, getLsbD_u, getLsbD_m32]
  cases decide (j < 32) <;> simp

theorem byteAt_bit (x : BitVec 64) (k i : Nat) (hi : i < 8) :
    (byteAt x k).toBitVec.getLsbD i = x.getLsbD (8 * k + i) := by
  show (BitVec.ofNat 8 (x.toNat / 2 ^ (8 * k) % 256)).getLsbD i = _
  rw [BitVec.getLsbD_ofNat, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, ← BitVec.testBit_toNat]
  simp [hi, Nat.add_comm]

theorem byteAt_srl32 (x : BitVec 64) (k : Nat) :
    byteAt ((ShiftOp.srl 32).eval x) k = byteAt x (4 + k) := by
  apply u8_ext
  intro i hi
  rw [byteAt_bit _ _ _ hi, byteAt_bit _ _ _ hi]
  have e : (ShiftOp.srl 32).eval x = x >>> 32 := by simp [ShiftOp.eval]
  rw [e, BitVec.getLsbD_ushiftRight]
  congr 1
  omega

theorem word32_bit (b0 b1 b2 b3 : UInt8) (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 8) :
    (word32 b0 b1 b2 b3).toBitVec.getLsbD (8 * (3 - k) + i) =
      ([b0, b1, b2, b3].getD k 0).toBitVec.getLsbD i := by
  have hb : beByte (word32 b0 b1 b2 b3) k = [b0, b1, b2, b3].getD k 0 := by
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have h2 := b2.toNat_lt
    have h3 := b3.toNat_lt
    have hw : (word32 b0 b1 b2 b3).toNat = ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat := by
      simp only [word32, UInt32.toNat_ofNat']
      omega
    apply UInt8.toNat_inj.mp
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals (simp only [beByte, hw, UInt8.toNat_ofNat', List.getD_cons_zero, List.getD_cons_succ]; omega)
  rw [← hb, beByte_bit _ k i hk hi]

/-- A 64-bit word whose low 32 bits are those of `word32 b0 b1 b2 b3` (bit by bit). -/
theorem u_eq_word32 (y : BitVec 64) (b0 b1 b2 b3 : UInt8)
    (h : ∀ k < 4, ∀ i < 8, y.getLsbD (8 * (3 - k) + i) = ([b0, b1, b2, b3].getD k 0).toBitVec.getLsbD i) :
    u y = word32 b0 b1 b2 b3 := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨k, i, hk, hi, rfl⟩ : ∃ k i, k < 4 ∧ i < 8 ∧ j = 8 * (3 - k) + i :=
    ⟨3 - j / 8, j % 8, by omega, Nat.mod_lt _ (by decide), by omega⟩
  rw [getLsbD_u, word32_bit _ _ _ _ k hk i hi, ← h k hk i hi]
  simp [show 8 * (3 - k) + i < 32 by omega]

/-- **A key word of the HMAC pad blocks.** `bswap32` of a word's low half xor a pad word is the
big-endian word of the four bytes xor the pad byte. -/
theorem u_bsw_xor (x K : BitVec 64) (p : UInt8)
    (hK : ∀ k < 4, ∀ i < 8, K.getLsbD (8 * (3 - k) + i) = p.toBitVec.getLsbD i) :
    u (bsw x ^^^ K) = word32 (byteAt x 0 ^^^ p) (byteAt x 1 ^^^ p) (byteAt x 2 ^^^ p) (byteAt x 3 ^^^ p) := by
  apply u_eq_word32
  intro k hk i hi
  rw [BitVec.getLsbD_xor, bsw_bit x _ (by omega), hK k hk i hi]
  have e1 : (8 * (3 - k) + i) / 8 = 3 - k := by omega
  have e2 : (8 * (3 - k) + i) % 8 = i := by omega
  have hlt : 8 * (3 - k) + i < 32 := by omega
  rw [e1, e2]
  simp only [hlt, decide_true, Bool.true_and]
  have e3 : 3 - (3 - k) = k := by omega
  rw [e3]
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp [UInt8.toBitVec_xor, byteAt_bit _ _ _ hi]

theorem pad36_bits : ∀ k < 4, ∀ i < 8,
    (909522486#64 : BitVec 64).getLsbD (8 * (3 - k) + i) = (0x36 : UInt8).toBitVec.getLsbD i := by
  decide

theorem pad5c_bits : ∀ k < 4, ∀ i < 8,
    (1549556828#64 : BitVec 64).getLsbD (8 * (3 - k) + i) = (0x5C : UInt8).toBitVec.getLsbD i := by
  decide

/-! ## 3. Little-endian words of big-endian bytes -/

theorem testBit_leNat : ∀ (bs : Bytes), (∀ b ∈ bs, b < 256) → ∀ k i, i < 8 →
    (leNat bs).testBit (8 * k + i) = (bs.getD k 0).testBit i
  | [], _, k, i, _ => by simp [leNat]
  | b :: bs, hb, k, i, hi => by
    have hb0 : b < 2 ^ 8 := hb b List.mem_cons_self
    have hl : leNat (b :: bs) = 2 ^ 8 * leNat bs + b := by
      simp only [leNat, List.foldr_cons]
      omega
    rw [hl, Nat.testBit_two_pow_mul_add _ hb0]
    cases k with
    | zero => simp [hi]
    | succ k =>
      have hn : ¬ (8 * (k + 1) + i < 8) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hn), show 8 * (k + 1) + i - 8 = 8 * k + i by omega,
        testBit_leNat bs (fun b h => hb b (List.mem_cons_of_mem _ h)) k i hi]
      simp

theorem testBit_leNat' (bs : Bytes) (h : ∀ b ∈ bs, b < 256) (j : Nat) :
    (leNat bs).testBit j = (bs.getD (j / 8) 0).testBit (j % 8) := by
  have := testBit_leNat bs h (j / 8) (j % 8) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at this

theorem beByte_testBit (x : UInt32) (k i : Nat) (hk : k < 4) (hi : i < 8) :
    (beByte x k).toNat.testBit i = x.toBitVec.getLsbD (8 * (3 - k) + i) := by
  rw [← beByte_bit x k i hk hi]
  rfl

theorem ofU8_beBytes4_lt (x : UInt32) : ∀ b ∈ ofU8 (Dsig.Sha256.beBytes 4 x.toNat), b < 256 := by
  intro b hb
  simp only [ofU8, beBytes4, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> exact UInt8.toNat_lt _

theorem beBytes4_testBit (p q : UInt32) (j : Nat) (hj : j < 64) :
    ((ofU8 (Dsig.Sha256.beBytes 4 p.toNat ++ Dsig.Sha256.beBytes 4 q.toNat)).getD (j / 8) 0).testBit (j % 8) =
      if j < 32 then p.toBitVec.getLsbD (8 * (3 - j / 8) + j % 8)
      else q.toBitVec.getLsbD (8 * (3 - (j / 8 - 4)) + j % 8) := by
  have hi : j % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [beBytes4, ofU8, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  have hk : j / 8 < 8 := by omega
  generalize hk' : j / 8 = k at hk ⊢
  generalize j % 8 = i at hi ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; exact beByte_testBit p 0 i (by decide) hi
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; exact beByte_testBit p 1 i (by decide) hi
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; exact beByte_testBit p 2 i (by decide) hi
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; exact beByte_testBit p 3 i (by decide) hi
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact beByte_testBit q 0 i (by decide) hi
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact beByte_testBit q 1 i (by decide) hi
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact beByte_testBit q 2 i (by decide) hi
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact beByte_testBit q 3 i (by decide) hi

theorem ofU8_beBytes8_lt (p q : UInt32) :
    ∀ b ∈ ofU8 (Dsig.Sha256.beBytes 4 p.toNat ++ Dsig.Sha256.beBytes 4 q.toNat), b < 256 := by
  intro b hb
  simp only [ofU8, List.map_append, List.mem_append] at hb
  rcases hb with hb | hb
  · exact ofU8_beBytes4_lt _ b hb
  · exact ofU8_beBytes4_lt _ b hb

theorem sll32_eval (z : BitVec 64) : (ShiftOp.sll 32).eval z = z <<< 32 := by simp [ShiftOp.eval]

set_option maxHeartbeats 4000000 in
/-- **The region's `toLe`.** Two masked big-endian words, byte-swapped and joined, are the
little-endian word of their eight big-endian bytes. -/
theorem kw_m32 (y0 y1 : BitVec 64) :
    kw (m32 y0) (m32 y1) = BitVec.ofNat 64 (leNat (ofU8 (Dsig.Sha256.beBytes 4 (u y0).toNat ++
      Dsig.Sha256.beBytes 4 (u y1).toNat))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_ofNat, testBit_leNat' _ (ofU8_beBytes8_lt _ _), beBytes4_testBit _ _ j hj, kw,
    BitVec.getLsbD_xor, sll32_eval, BitVec.getLsbD_shiftLeft, bsw_bit _ j hj, getLsbD_m32, getLsbD_u, getLsbD_u]
  by_cases h : j < 32
  · simp [h, hj]
  · rw [bsw_bit _ (j - 32) (by omega), getLsbD_m32]
    have e1 : (j - 32) / 8 = j / 8 - 4 := by omega
    have e2 : (j - 32) % 8 = j % 8 := by omega
    have h3 : j - 32 < 32 := by omega
    have h4 : 8 * (3 - (j / 8 - 4)) + j % 8 < 32 := by omega
    have h5 : 8 * (3 - j / 8) + j % 8 < 32 := by omega
    simp [h, hj, e1, e2, h3, h4]

set_option maxHeartbeats 4000000 in
theorem bsw_m32 (y : BitVec 64) :
    bsw (m32 y) = BitVec.ofNat 64 (leNat (ofU8 (Dsig.Sha256.beBytes 4 (u y).toNat))) := by
  have e := kw_m32 y 0#64
  have z : bsw (m32 0#64) = 0#64 := by decide
  have hu : (u (0#64 : BitVec 64)).toNat = 0 := by decide
  rw [kw, z, sll32_eval, BitVec.zero_shiftLeft, BitVec.xor_zero, hu] at e
  rw [e]
  congr 1

/-! ## 4. HMAC-SHA256 under a 32-byte key of a one-block message -/

/-- A message of at most 55 bytes after one 64-byte block, padded to its block (FIPS 180-4 §5.1.1). -/
def tail64 (M : List UInt8) : List UInt8 :=
  M ++ [0x80] ++ List.replicate (55 - M.length) 0 ++ Dsig.Sha256.beBytes 8 (8 * (64 + M.length))

theorem length_tail64 (M : List UInt8) (h : M.length ≤ 55) : (tail64 M).length = 64 := by
  simp only [tail64, List.length_append, List.length_singleton, List.length_replicate, beBytes_length]
  omega

theorem length_xorBlock64 (k : List UInt8) (p : UInt8) : (xorBlock64 k p).length = 64 := by
  simp only [xorBlock64, List.length_map, List.length_append, List.length_replicate, List.length_take]
  omega

/-- SHA-256 of a 64-byte block and at most 55 more bytes: two compressions. -/
theorem sha256_two (X M : List UInt8) (hX : X.length = 64) (hM : M.length ≤ 55) :
    sha256 (X ++ M) =
      digestBytes (sha256Compress (sha256Compress shaH0 (blockWords X)) (blockWords (tail64 M))) := by
  have e : (119 - (X ++ M).length % 64) % 64 = 55 - M.length := by
    rw [List.length_append, hX]; omega
  have hpad : sha256Pad (X ++ M) = X ++ tail64 M := by
    rw [sha256Pad, e]
    simp only [tail64, List.length_append, hX, List.append_assoc]
  show digestBytes (sha256Iter shaH0 (sha256Pad (X ++ M))) = _
  rw [hpad, sha256Iter, blocks64_append _ _ hX, ← List.append_nil (tail64 M),
    blocks64_append _ _ (length_tail64 M hM), blocks64_nil]
  simp

/-- **HMAC-SHA256 as four compressions.** Under a 32-byte key, the HMAC of a message of at most 55
bytes is the outer pad's state compressing the padded inner digest, the inner digest being the
inner pad's state compressing the padded message. -/
theorem hmac_two (s M : List UInt8) (hs : s.length = 32) (hM : M.length ≤ 55) :
    hmacSha256 s M = digestBytes (sha256Compress (sha256Compress shaH0 (blockWords (xorBlock64 s 0x5C)))
      (blockWords (tail64 (digestBytes (sha256Compress (sha256Compress shaH0 (blockWords (xorBlock64 s 0x36)))
        (blockWords (tail64 M))))))) := by
  have hk : ¬ (64 < s.length) := by omega
  simp only [hmacSha256, hk, ↓reduceIte]
  rw [sha256_two _ _ (length_xorBlock64 _ _) hM,
    sha256_two _ _ (length_xorBlock64 _ _) (by rw [length_digestBytes]; omega)]

/-- `HKDF-Expand-Label` of at most 32 bytes is the first block `T(1)`. -/
theorem hkdfExpandLabel_one (s label : Bytes) (len : Nat) (h1 : 1 ≤ len) (h32 : len ≤ 32) :
    hkdfExpandLabel s label [] len = (hmac s (hkdfLabel label [] len ++ [1])).take len := by
  have e : (len + 31) / 32 = 1 := by omega
  simp [hkdfExpandLabel, hkdfExpand, e, hkdfBlocks]

/-- The HMAC message of `HKDF-Expand-Label(·, label, "", len)`'s first block. -/
def labelMsg (label : String) (len : Nat) : List UInt8 := toU8 (hkdfLabel (ascii label) [] len ++ [1])

/-- The SHA-256 states after the inner and outer pad blocks of a key. -/
def ipadSt (s : List UInt8) : Vector UInt32 8 := sha256Compress shaH0 (blockWords (xorBlock64 s 0x36))
def opadSt (s : List UInt8) : Vector UInt32 8 := sha256Compress shaH0 (blockWords (xorBlock64 s 0x5C))

/-- The inner and outer hash states of `HMAC(s, labelMsg label len)`. -/
def innerSt (s : List UInt8) (label : String) (len : Nat) : Vector UInt32 8 :=
  sha256Compress (ipadSt s) (blockWords (tail64 (labelMsg label len)))
def outerSt (s : List UInt8) (label : String) (len : Nat) : Vector UInt32 8 :=
  sha256Compress (opadSt s) (blockWords (tail64 (digestBytes (innerSt s label len))))

theorem hkdf_outer (s : Bytes) (hs : s.length = 32) (label : String) (len : Nat) (h1 : 1 ≤ len)
    (h32 : len ≤ 32) (hm : (labelMsg label len).length ≤ 55) :
    hkdfExpandLabel s (ascii label) [] len = (ofU8 (digestBytes (outerSt (toU8 s) label len))).take len := by
  rw [hkdfExpandLabel_one _ _ _ h1 h32, hmac,
    show toU8 (hkdfLabel (ascii label) [] len ++ [1]) = labelMsg label len from rfl,
    hmac_two _ _ (by simp [toU8, hs]) hm]
  rfl

/-! ## 5. The key schedule as words -/

/-- The little-endian word of the big-endian bytes of `p` then `q`, and of `p` alone. -/
def W2 (p q : UInt32) : BitVec 64 :=
  BitVec.ofNat 64 (leNat (ofU8 (Dsig.Sha256.beBytes 4 p.toNat ++ Dsig.Sha256.beBytes 4 q.toNat)))
def W1 (p : UInt32) : BitVec 64 := BitVec.ofNat 64 (leNat (ofU8 (Dsig.Sha256.beBytes 4 p.toNat)))

theorem digestBytes_eq (h : Vector UInt32 8) : digestBytes h =
    Dsig.Sha256.beBytes 4 (vget h 0).toNat ++ Dsig.Sha256.beBytes 4 (vget h 1).toNat ++
    Dsig.Sha256.beBytes 4 (vget h 2).toNat ++ Dsig.Sha256.beBytes 4 (vget h 3).toNat ++
    Dsig.Sha256.beBytes 4 (vget h 4).toNat ++ Dsig.Sha256.beBytes 4 (vget h 5).toNat ++
    Dsig.Sha256.beBytes 4 (vget h 6).toNat ++ Dsig.Sha256.beBytes 4 (vget h 7).toNat := by
  rw [digestBytes_stream]
  simp [PanZk.Passkey.Sha256Words.stream, List.range_succ]

/-- The key, IV and next secret words of a 32-byte secret `s`, from its three HMAC states. -/
def keyChain (s : List UInt8) : List (BitVec 64) :=
  let K := outerSt s "key" 32
  let V := outerSt s "iv" 12
  let N := outerSt s "traffic upd" 32
  [W2 (vget K 0) (vget K 1), W2 (vget K 2) (vget K 3), W2 (vget K 4) (vget K 5), W2 (vget K 6) (vget K 7),
    W1 (vget V 0), W2 (vget V 1) (vget V 2),
    W2 (vget N 0) (vget N 1), W2 (vget N 2) (vget N 3), W2 (vget N 4) (vget N 5), W2 (vget N 6) (vget N 7)]

/-- The secret bytes of four little-endian words, as `UInt8`s. -/
def secretU8 (c0 c1 c2 c3 : BitVec 64) : List UInt8 := toU8 (bytesOfWords [c0, c1, c2, c3])

theorem length_bytesOfWords4 (c0 c1 c2 c3 : BitVec 64) : (bytesOfWords [c0, c1, c2, c3]).length = 32 := by
  simp [bytesOfWords, wordBytes, leBytes]

set_option maxHeartbeats 4000000 in
/-- **`keyState` as compressions.** The key schedule of a secret given as four words is the
little-endian words of the outer HMAC states of its three labels. -/
theorem keyState_eq (c0 c1 c2 c3 : BitVec 64) :
    keyState (bytesOfWords [c0, c1, c2, c3]) = keyChain (secretU8 c0 c1 c2 c3) := by
  have hs := length_bytesOfWords4 c0 c1 c2 c3
  have hk := hkdf_outer _ hs "key" 32 (by decide) (by decide) (by decide +kernel)
  have hv := hkdf_outer _ hs "iv" 12 (by decide) (by decide) (by decide +kernel)
  have hn := hkdf_outer _ hs "traffic upd" 32 (by decide) (by decide) (by decide +kernel)
  simp only [keyState, trafficKeyIv, nextSecret, realPrimitives]
  rw [hk, hv, hn]
  simp only [keyChain, secretU8, digestBytes_eq, beBytes4, ofU8, W1, W2, leWords,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take_nil]

/-! ## 6. The region's compressions -/

/-- **One hosted compression.** When the block's input words are `L` (`hin`, from `sop_bvcgen`),
the low halves of its first sixteen are the big-endian words of `B` and of the next eight the
state `H`, then the low halves of its outputs are SHA-256's compression of `H` and `B`. -/
theorem shaStep (w : Nat → BitVec 64) (hs : shaBlock.val.Sat w) (L : List (BitVec 64))
    (hin : ∀ i < 24, w i = L.getD i 0#64) (H : Vector UInt32 8) (B : List UInt8)
    (hM : ∀ j < 16, u (L.getD j 0#64) =
      word32 (B.getD (4 * j) 0) (B.getD (4 * j + 1) 0) (B.getD (4 * j + 2) 0) (B.getD (4 * j + 3) 0))
    (hH : ∀ i < 8, u (L.getD (16 + i) 0#64) = vget H i) :
    ∀ i < 8, u (w (920 + i)) = vget (sha256Compress H (blockWords B)) i := by
  intro i hi
  rw [show vget (sha256Compress H (blockWords B)) i = (sha256Compress H (blockWords B))[i] by simp [vget, hi]]
  exact shaBlock_sound w hs H (blockWords B)
    (fun k hk => by rw [hin (16 + k) (by omega), hH k hk]; simp [vget, hk])
    (fun j hj => by rw [hin j (by omega), hM j hj]; simp [blockWords]) i hi

/-- The SHA-256 initial value as the region's constants. -/
def ivW : List (BitVec 64) :=
  [1779033703#64, 3144134277#64, 1013904242#64, 2773480762#64, 1359893119#64, 2600822924#64,
    528734635#64, 1541459225#64]

/-- The outer block's padding words after a 32-byte digest (`padBlockWords (replicate 32 0) 64`). -/
def tailW : List (BitVec 64) := [2147483648#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 768#64]

/-- The label blocks (`labelBlock "key" 32`, `"iv" 12`, `"traffic upd" 32`) as the region's constants. -/
def labKeyW : List (BitVec 64) :=
  [2099572#64, 1819488563#64, 543909241#64, 98304#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 624#64]
def labIvW : List (BitVec 64) :=
  [788596#64, 1819488563#64, 543782400#64, 25165824#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 616#64]
def labUpdW : List (BitVec 64) :=
  [2101620#64, 1819488563#64, 544502369#64, 1717987683#64, 544567396#64, 98304#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 688#64]

theorem ivW_eq : ivW = shaIv.map (BitVec.ofNat 64) := by decide +kernel
theorem tailW_eq : tailW = ((padBlockWords (List.replicate 32 0) 64).drop 8).map (BitVec.ofNat 64) := by
  decide +kernel
theorem labKeyW_eq : labKeyW = (labelBlock "key" 32).map (BitVec.ofNat 64) := by decide +kernel
theorem labIvW_eq : labIvW = (labelBlock "iv" 12).map (BitVec.ofNat 64) := by decide +kernel
theorem labUpdW_eq : labUpdW = (labelBlock "traffic upd" 32).map (BitVec.ofNat 64) := by decide +kernel

def srl32 (x : BitVec 64) : BitVec 64 := (ShiftOp.srl 32).eval x

/-- The inner (`K = 0x36363636`) or outer (`0x5c5c5c5c`) pad block of the secret's words, then the
initial value. -/
def padIn (c0 c1 c2 c3 K : BitVec 64) : List (BitVec 64) :=
  [bsw c0 ^^^ K, bsw (srl32 c0) ^^^ K, bsw c1 ^^^ K, bsw (srl32 c1) ^^^ K, bsw c2 ^^^ K,
    bsw (srl32 c2) ^^^ K, bsw c3 ^^^ K, bsw (srl32 c3) ^^^ K, K, K, K, K, K, K, K, K] ++ ivW

/-- A compression's masked output words. -/
def outs (w : Nat → BitVec 64) : List (BitVec 64) := (List.range 8).map fun i => m32 (w (920 + i))

/-- The words the region compares with the carried key, IV and next secret. -/
def got (w4 w6 w8 : Nat → BitVec 64) : List (BitVec 64) :=
  [kw (m32 (w4 920)) (m32 (w4 921)), kw (m32 (w4 922)) (m32 (w4 923)), kw (m32 (w4 924)) (m32 (w4 925)),
    kw (m32 (w4 926)) (m32 (w4 927)), bsw (m32 (w6 920)), kw (m32 (w6 921)) (m32 (w6 922)),
    kw (m32 (w8 920)) (m32 (w8 921)), kw (m32 (w8 922)) (m32 (w8 923)), kw (m32 (w8 924)) (m32 (w8 925)),
    kw (m32 (w8 926)) (m32 (w8 927))]

/-- The region's failure word: the or of the differences, from `acc`. -/
def orDiff : List (BitVec 64) → List (BitVec 64) → BitVec 64 → BitVec 64
  | g :: gs, c :: cs, acc => orDiff gs cs (acc ||| (g ^^^ c))
  | _, _, acc => acc

theorem orDiff_eq_zero : ∀ (gs cs : List (BitVec 64)) (acc : BitVec 64), gs.length = cs.length →
    orDiff gs cs acc = 0#64 → acc = 0#64 ∧ gs = cs
  | [], [], _, _, h => ⟨h, rfl⟩
  | g :: gs, c :: cs, acc, hl, h => by
    obtain ⟨h1, h2⟩ := orDiff_eq_zero gs cs _ (by simpa using hl) h
    obtain ⟨ha, hd⟩ := (or_eq_zero_iff_and _ _).mp h1
    exact ⟨ha, by rw [(xor_eq_zero_iff_eq g c).mp hd, h2]⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

theorem eq_zero_of_neZero_bit (x : BitVec 64) (h : (neZeroMask64 x).getLsbD 0 = false) : x = 0#64 := by
  by_cases hne : x = 0#64
  · exact hne
  · simp [neZeroMask64, maskOf, hne] at h

theorem outs_getD (w : Nat → BitVec 64) (i : Nat) (hi : i < 8) : (outs w).getD i 0#64 = m32 (w (920 + i)) := by
  simp [outs, List.getD_eq_getElem?_getD, hi]

/-- The secret's bytes, word by word. -/
def secretList (c0 c1 c2 c3 : BitVec 64) : List UInt8 :=
  [c0, c1, c2, c3].flatMap fun c => (List.range 8).map (byteAt c)

theorem map_wordBytes (c : BitVec 64) : (wordBytes c).map UInt8.ofNat = (List.range 8).map (byteAt c) := by
  simp only [wordBytes, leBytes, byteAt, List.map_cons, List.map_nil, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append]
  simp [Nat.div_div_eq_div_mul]

theorem secretU8_eq (c0 c1 c2 c3 : BitVec 64) : secretU8 c0 c1 c2 c3 = secretList c0 c1 c2 c3 := by
  simp only [secretU8, secretList, bytesOfWords, toU8, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append, map_wordBytes]

theorem xorBlock64_secret (c0 c1 c2 c3 : BitVec 64) (p : UInt8) :
    xorBlock64 (secretU8 c0 c1 c2 c3) p = (secretList c0 c1 c2 c3 ++ List.replicate 32 0).map (· ^^^ p) := by
  rw [secretU8_eq]
  have hl : (secretList c0 c1 c2 c3).length = 32 := by simp [secretList]
  simp only [xorBlock64, List.take_of_length_le (show (secretList c0 c1 c2 c3).length ≤ 64 by omega), hl]

set_option maxHeartbeats 4000000 in
/-- The pad blocks: the region's sixteen words are the big-endian words of the secret xor the pad,
then the pad. -/
theorem padM (c0 c1 c2 c3 K : BitVec 64) (p : UInt8)
    (hK : ∀ k < 4, ∀ i < 8, K.getLsbD (8 * (3 - k) + i) = p.toBitVec.getLsbD i) :
    ∀ j < 16, u ((padIn c0 c1 c2 c3 K).getD j 0#64) =
      word32 ((xorBlock64 (secretU8 c0 c1 c2 c3) p).getD (4 * j) 0)
        ((xorBlock64 (secretU8 c0 c1 c2 c3) p).getD (4 * j + 1) 0)
        ((xorBlock64 (secretU8 c0 c1 c2 c3) p).getD (4 * j + 2) 0)
        ((xorBlock64 (secretU8 c0 c1 c2 c3) p).getD (4 * j + 3) 0) := by
  have hKw : u K = word32 (0 ^^^ p) (0 ^^^ p) (0 ^^^ p) (0 ^^^ p) := by
    apply u_eq_word32
    intro k hk i hi
    rw [hK k hk i hi]
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals simp
  rw [xorBlock64_secret]
  unroll_lt
  all_goals simp only [padIn, ivW, secretList, List.flatMap_cons, List.flatMap_nil, List.range_succ,
    List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    List.append_nil, List.replicate_succ, List.replicate_zero, List.getD_cons_succ, List.getD_cons_zero,
    Nat.reduceMul, Nat.reduceAdd]
  all_goals first
    | exact hKw
    | (rw [u_bsw_xor _ _ _ hK]; done)
    | (rw [u_bsw_xor _ _ _ hK]; simp only [srl32, byteAt_srl32, Nat.reduceAdd])

theorem getD_app_left {α : Type} (a b : List α) (d : α) (i : Nat) (h : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type} (a b : List α) (d : α) (i : Nat) (h : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem length_outs (w : Nat → BitVec 64) : (outs w).length = 8 := by simp [outs]

/-- The state words of a block whose input ends with a previous compression's masked outputs. -/
theorem chainH (Lw : List (BitVec 64)) (hL : Lw.length = 16) (w : Nat → BitVec 64) (H : Vector UInt32 8)
    (hw : ∀ i < 8, u (w (920 + i)) = vget H i) :
    ∀ i < 8, u ((Lw ++ outs w).getD (16 + i) 0#64) = vget H i := by
  intro i hi
  rw [getD_app_right _ _ _ _ (by omega), hL, show 16 + i - 16 = i by omega, outs_getD _ _ hi, u_m32, hw i hi]

/-- The label blocks: a list of sixteen constants whose words are the padded label message. -/
theorem labM (Lw : List (BitVec 64)) (hL : Lw.length = 16) (B : List UInt8) (R : List (BitVec 64))
    (h : ∀ j < 16, u (Lw.getD j 0#64) =
      word32 (B.getD (4 * j) 0) (B.getD (4 * j + 1) 0) (B.getD (4 * j + 2) 0) (B.getD (4 * j + 3) 0)) :
    ∀ j < 16, u ((Lw ++ R).getD j 0#64) =
      word32 (B.getD (4 * j) 0) (B.getD (4 * j + 1) 0) (B.getD (4 * j + 2) 0) (B.getD (4 * j + 3) 0) := by
  intro j hj
  rw [getD_app_left _ _ _ _ (by omega)]
  exact h j hj

theorem labKey_words : ∀ j < 16, u (labKeyW.getD j 0#64) =
    word32 ((tail64 (labelMsg "key" 32)).getD (4 * j) 0) ((tail64 (labelMsg "key" 32)).getD (4 * j + 1) 0)
      ((tail64 (labelMsg "key" 32)).getD (4 * j + 2) 0) ((tail64 (labelMsg "key" 32)).getD (4 * j + 3) 0) := by
  decide +kernel

theorem labIv_words : ∀ j < 16, u (labIvW.getD j 0#64) =
    word32 ((tail64 (labelMsg "iv" 12)).getD (4 * j) 0) ((tail64 (labelMsg "iv" 12)).getD (4 * j + 1) 0)
      ((tail64 (labelMsg "iv" 12)).getD (4 * j + 2) 0) ((tail64 (labelMsg "iv" 12)).getD (4 * j + 3) 0) := by
  decide +kernel

theorem labUpd_words : ∀ j < 16, u (labUpdW.getD j 0#64) =
    word32 ((tail64 (labelMsg "traffic upd" 32)).getD (4 * j) 0)
      ((tail64 (labelMsg "traffic upd" 32)).getD (4 * j + 1) 0)
      ((tail64 (labelMsg "traffic upd" 32)).getD (4 * j + 2) 0)
      ((tail64 (labelMsg "traffic upd" 32)).getD (4 * j + 3) 0) := by
  decide +kernel

theorem iv_words : ∀ i < 8, u (ivW.getD i 0#64) = vget shaH0 i := by decide +kernel

theorem padH (c0 c1 c2 c3 K : BitVec 64) : ∀ i < 8, u ((padIn c0 c1 c2 c3 K).getD (16 + i) 0#64) = vget shaH0 i := by
  intro i hi
  rw [padIn, getD_app_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, show 16 + i - 16 = i by omega]
  exact iv_words i hi

/-- The padding of the outer block after a 32-byte digest. -/
def T32 : List UInt8 := [0x80] ++ List.replicate 23 0 ++ Dsig.Sha256.beBytes 8 768

theorem tail64_digest (h : Vector UInt32 8) : tail64 (digestBytes h) = digestBytes h ++ T32 := by
  simp [tail64, length_digestBytes, T32, List.append_assoc]

theorem tailW_words : ∀ j < 8, u (tailW.getD j 0#64) =
    word32 (T32.getD (4 * j) 0) (T32.getD (4 * j + 1) 0) (T32.getD (4 * j + 2) 0) (T32.getD (4 * j + 3) 0) := by
  decide +kernel

theorem digest_words (h : Vector UInt32 8) (j : Nat) (hj : j < 8) :
    word32 ((digestBytes h).getD (4 * j) 0) ((digestBytes h).getD (4 * j + 1) 0)
      ((digestBytes h).getD (4 * j + 2) 0) ((digestBytes h).getD (4 * j + 3) 0) = vget h j := by
  rw [digestBytes_getD h _ (by omega), digestBytes_getD h _ (by omega), digestBytes_getD h _ (by omega),
    digestBytes_getD h _ (by omega)]
  rw [show 4 * j / 4 = j by omega, show (4 * j + 1) / 4 = j by omega, show (4 * j + 2) / 4 = j by omega,
    show (4 * j + 3) / 4 = j by omega, show 4 * j % 4 = 0 by omega, show (4 * j + 1) % 4 = 1 by omega,
    show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 3) % 4 = 3 by omega]
  exact word32_beByte _

/-- The outer blocks: the inner digest's words, then the padding. -/
theorem outerM (w3 w2 : Nat → BitVec 64) (I : Vector UInt32 8) (hI : ∀ i < 8, u (w3 (920 + i)) = vget I i) :
    ∀ j < 16, u ((outs w3 ++ tailW ++ outs w2).getD j 0#64) =
      word32 ((tail64 (digestBytes I)).getD (4 * j) 0) ((tail64 (digestBytes I)).getD (4 * j + 1) 0)
        ((tail64 (digestBytes I)).getD (4 * j + 2) 0) ((tail64 (digestBytes I)).getD (4 * j + 3) 0) := by
  intro j hj
  have hD := length_digestBytes I
  rw [tail64_digest]
  have h16 : (outs w3 ++ tailW).length = 16 := by simp [length_outs, tailW]
  rw [getD_app_left _ _ _ _ (by omega)]
  by_cases h8 : j < 8
  · rw [getD_app_left _ _ _ _ (by rw [length_outs]; exact h8), outs_getD _ _ h8, u_m32, hI j h8,
      getD_app_left _ _ _ _ (by omega), getD_app_left _ _ _ _ (by omega), getD_app_left _ _ _ _ (by omega),
      getD_app_left _ _ _ _ (by omega)]
    exact (digest_words I j h8).symm
  · rw [getD_app_right _ _ _ _ (by rw [length_outs]; omega), length_outs,
      getD_app_right _ _ _ _ (by omega), getD_app_right _ _ _ _ (by omega), getD_app_right _ _ _ _ (by omega),
      getD_app_right _ _ _ _ (by omega), hD, tailW_words (j - 8) (by omega)]
    rw [show 4 * j - 32 = 4 * (j - 8) by omega, show 4 * j + 1 - 32 = 4 * (j - 8) + 1 by omega,
      show 4 * j + 2 - 32 = 4 * (j - 8) + 2 by omega, show 4 * j + 3 - 32 = 4 * (j - 8) + 3 by omega]

set_option maxHeartbeats 4000000 in
/-- **What a status-0 run of `kdf` establishes, over its compressions.** Stated over the eight
hosted compressions' assignments and input words as `sop_bvcgen` leaves them (the input lists
`padIn`, `labKeyW ++ outs w1`, …, the failure word `orDiff (got ..) claims`): the carried key, IV
and next secret are `keyState` of the carried secret. -/
theorem kdf_post (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : BitVec 64)
    (w1 w2 w3 w4 w5 w6 w7 w8 : Nat → BitVec 64)
    (hs1 : shaBlock.val.Sat w1) (hi1 : ∀ i < 24, w1 i = (padIn c0 c1 c2 c3 909522486#64).getD i 0#64)
    (hs2 : shaBlock.val.Sat w2) (hi2 : ∀ i < 24, w2 i = (padIn c0 c1 c2 c3 1549556828#64).getD i 0#64)
    (hs3 : shaBlock.val.Sat w3) (hi3 : ∀ i < 24, w3 i = (labKeyW ++ outs w1).getD i 0#64)
    (hs4 : shaBlock.val.Sat w4) (hi4 : ∀ i < 24, w4 i = (outs w3 ++ tailW ++ outs w2).getD i 0#64)
    (hs5 : shaBlock.val.Sat w5) (hi5 : ∀ i < 24, w5 i = (labIvW ++ outs w1).getD i 0#64)
    (hs6 : shaBlock.val.Sat w6) (hi6 : ∀ i < 24, w6 i = (outs w5 ++ tailW ++ outs w2).getD i 0#64)
    (hs7 : shaBlock.val.Sat w7) (hi7 : ∀ i < 24, w7 i = (labUpdW ++ outs w1).getD i 0#64)
    (hs8 : shaBlock.val.Sat w8) (hi8 : ∀ i < 24, w8 i = (outs w7 ++ tailW ++ outs w2).getD i 0#64)
    (htrap : (neZeroMask64 (orDiff (got w4 w6 w8) [c4, c5, c6, c7, c8, c9, c10, c11, c12, c13] 0#64)).getLsbD 0
      = false) :
    [c4, c5, c6, c7, c8, c9, c10, c11, c12, c13] = keyState (bytesOfWords [c0, c1, c2, c3]) := by
  have hg := (orDiff_eq_zero (got w4 w6 w8) [c4, c5, c6, c7, c8, c9, c10, c11, c12, c13] 0#64 rfl
    (eq_zero_of_neZero_bit _ htrap)).2
  rw [keyState_eq]
  refine hg.symm.trans ?_
  let s := secretU8 c0 c1 c2 c3
  have b1 := shaStep w1 hs1 _ hi1 shaH0 _ (padM c0 c1 c2 c3 _ 0x36 pad36_bits) (padH c0 c1 c2 c3 _)
  have b2 := shaStep w2 hs2 _ hi2 shaH0 _ (padM c0 c1 c2 c3 _ 0x5C pad5c_bits) (padH c0 c1 c2 c3 _)
  have b3 := shaStep w3 hs3 _ hi3 _ _ (labM _ rfl _ _ labKey_words) (chainH _ rfl w1 _ b1)
  have hk : ∀ i < 8, u (w4 (920 + i)) = vget (outerSt s "key" 32) i :=
    shaStep w4 hs4 _ hi4 _ _ (outerM w3 w2 _ b3) (chainH _ rfl w2 _ b2)
  have b5 := shaStep w5 hs5 _ hi5 _ _ (labM _ rfl _ _ labIv_words) (chainH _ rfl w1 _ b1)
  have hv : ∀ i < 8, u (w6 (920 + i)) = vget (outerSt s "iv" 12) i :=
    shaStep w6 hs6 _ hi6 _ _ (outerM w5 w2 _ b5) (chainH _ rfl w2 _ b2)
  have b7 := shaStep w7 hs7 _ hi7 _ _ (labM _ rfl _ _ labUpd_words) (chainH _ rfl w1 _ b1)
  have hn : ∀ i < 8, u (w8 (920 + i)) = vget (outerSt s "traffic upd" 32) i :=
    shaStep w8 hs8 _ hi8 _ _ (outerM w7 w2 _ b7) (chainH _ rfl w2 _ b2)
  have k0 : u (w4 920) = vget (outerSt s "key" 32) 0 := hk 0 (by decide)
  have k1 : u (w4 921) = vget (outerSt s "key" 32) 1 := hk 1 (by decide)
  have k2 : u (w4 922) = vget (outerSt s "key" 32) 2 := hk 2 (by decide)
  have k3 : u (w4 923) = vget (outerSt s "key" 32) 3 := hk 3 (by decide)
  have k4 : u (w4 924) = vget (outerSt s "key" 32) 4 := hk 4 (by decide)
  have k5 : u (w4 925) = vget (outerSt s "key" 32) 5 := hk 5 (by decide)
  have k6 : u (w4 926) = vget (outerSt s "key" 32) 6 := hk 6 (by decide)
  have k7 : u (w4 927) = vget (outerSt s "key" 32) 7 := hk 7 (by decide)
  have v0 : u (w6 920) = vget (outerSt s "iv" 12) 0 := hv 0 (by decide)
  have v1 : u (w6 921) = vget (outerSt s "iv" 12) 1 := hv 1 (by decide)
  have v2 : u (w6 922) = vget (outerSt s "iv" 12) 2 := hv 2 (by decide)
  have n0 : u (w8 920) = vget (outerSt s "traffic upd" 32) 0 := hn 0 (by decide)
  have n1 : u (w8 921) = vget (outerSt s "traffic upd" 32) 1 := hn 1 (by decide)
  have n2 : u (w8 922) = vget (outerSt s "traffic upd" 32) 2 := hn 2 (by decide)
  have n3 : u (w8 923) = vget (outerSt s "traffic upd" 32) 3 := hn 3 (by decide)
  have n4 : u (w8 924) = vget (outerSt s "traffic upd" 32) 4 := hn 4 (by decide)
  have n5 : u (w8 925) = vget (outerSt s "traffic upd" 32) 5 := hn 5 (by decide)
  have n6 : u (w8 926) = vget (outerSt s "traffic upd" 32) 6 := hn 6 (by decide)
  have n7 : u (w8 927) = vget (outerSt s "traffic upd" 32) 7 := hn 7 (by decide)
  simp only [got, keyChain, kw_m32, bsw_m32, W1, W2, k0, k1, k2, k3, k4, k5, k6, k7, v0, v1, v2, n0, n1, n2, n3, n4, n5, n6, n7]
  rfl

/-! ## 8. The region -/

theorem kdf_noField : kdfSrc.ops.all SOp.noField = true := by decide +kernel
theorem kdf_ncarry : kdfSrc.ncarry = 14 := by decide +kernel
theorem kdf_regionId : kdfSrc.regionId = ridKdf := by decide +kernel

set_option maxHeartbeats 20000000 in
/-- **`kdf` satisfies `kdfC`.** Every status-0 run of the emitted `kdf` region, whose heap,
sponge and hosted-circuit replies are the ones `ReplyOk` allows, carries words `cs` with
`cs.drop 4 = keyState (bytesOfWords (cs.take 4))`: the key, IV and next secret of the carried
secret. -/
theorem kdf_satisfies (H : Hash8) :
    RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H) kdfSrc := by
  -- applied to the constant `kdfSrc` directly, the bridge's elaboration unfolds the region's `SP`
  -- program; through a variable it does not
  generalize hk : kdfSrc = src
  have hNoF : ∀ op ∈ src.ops, op.noField = true := hk ▸ List.all_eq_true.mp kdf_noField
  have hnc : src.ncarry = 14 := hk ▸ kdf_ncarry
  have hid : src.regionId = ridKdf := hk ▸ kdf_regionId
  apply regionSatisfiesContract_of_opsBWP recordBook (spongeOf H) (recordContracts H) src hNoF
  intro mem a0 a1 fuelIn cs hcs
  rw [hnc] at hcs
  rw [hid]
  subst hk
  match cs, hcs with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13], _ =>
    refine (?_ : OpsBWP mem (spongeOf H) (ContractCallOk (recordContracts H) mem) kdfSrc.ops
      (ValEnv.ofList ([a0, a1] ++ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13])) 16
      (fuelIn - BitVec.ofNat 64 kdfSrc.cost)
      (fun tF _ => recordContracts H ridKdf mem a0 a1
        [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13] (tF.get kdfSrc.ret))) kdf_noField
    sop_bvcgen (kernel)
    show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13].drop 4 =
      keyState (bytesOfWords ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13].take 4))
    exact kdf_post c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
      w166 w183 w224 w241 w274 w291 w324 w341 hsat166 hin166 hsat183 hin183 hsat224 hin224
      hsat241 hin241 hsat274 hin274 hsat291 hin291 hsat324 hin324 hsat341 hin341 htrap721

end PanZk.WitnessedCall.RecordKdf

#assert_std_axioms
  PanZk.WitnessedCall.RecordKdf.hmac_two
  PanZk.WitnessedCall.RecordKdf.keyState_eq
  PanZk.WitnessedCall.RecordKdf.kdf_post
  PanZk.WitnessedCall.RecordKdf.kdf_satisfies
