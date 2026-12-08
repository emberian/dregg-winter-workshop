import PanZk.Passkey.Sha256
import PanZk.Zkvm.Sha256XorAnd

/-! # SHA-256 of a byte string held as big-endian 32-bit words

A circuit holds a padded message as 32-bit words. This file connects that view to
`PanZk.Passkey.sha256`, which is defined on bytes.

* `stream f n`: the `4 n` bytes of the words `f 0 .. f (n - 1)`, each big-endian.
  `stream_getD` reads byte `p` as byte `p % 4` of word `p / 4`.
* `iterW f k h`: the compression function folded over `k` blocks of sixteen words from `h`.
  `sha256Iter_stream` says `sha256Iter` of the stream is `iterW` of the words.
* `padByte L n p`: byte `p ≥ L` of the `n`-block padding of an `L`-byte message.
  `pad_of_pins`: a `64 n`-byte string whose bytes from `L` on are `padByte` is the padding of its
  first `L` bytes.
* `sha256_of_stream` combines them: if the bytes of `16 n` words from position `L` on are the
  padding, the hash of the first `L` bytes is `digestBytes (iterW f n shaH0)`.
-/

namespace PanZk.Passkey.Sha256Words

open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open PanZk.Zkvm.Sha256XorAnd (getD_append_left getD_append_right)

set_option autoImplicit false

/-! ## Bytes of a word -/

/-- Big-endian byte `k < 4` of a 32-bit value. -/
def beByte (x : UInt32) : Nat → UInt8
  | 0 => UInt8.ofNat (x.toNat / 16777216 % 256)
  | 1 => UInt8.ofNat (x.toNat / 65536 % 256)
  | 2 => UInt8.ofNat (x.toNat / 256 % 256)
  | _ => UInt8.ofNat (x.toNat % 256)

theorem beBytes4 (x : UInt32) :
    beBytes 4 x.toNat = [beByte x 0, beByte x 1, beByte x 2, beByte x 3] := by
  simp [beBytes, beByte]

theorem word32_beByte (x : UInt32) : word32 (beByte x 0) (beByte x 1) (beByte x 2) (beByte x 3) = x := by
  have hx := x.toNat_lt
  have e : (((beByte x 0).toNat * 256 + (beByte x 1).toNat) * 256 + (beByte x 2).toNat) * 256 +
      (beByte x 3).toNat = x.toNat := by
    simp only [beByte, UInt8.toNat_ofNat']
    omega
  rw [word32, e, UInt32.ofNat_toNat]

theorem beNat_beBytes4 (x : UInt32) : beNat [beByte x 0, beByte x 1, beByte x 2, beByte x 3] = x.toNat := by
  have hx := x.toNat_lt
  simp only [beNat, List.foldl_cons, List.foldl_nil, beByte, UInt8.toNat_ofNat']
  omega

/-- Bit `i` of byte `k` is bit `8 (3 - k) + i` of the word. -/
theorem beByte_bit (x : UInt32) (k i : Nat) (hk : k < 4) (hi : i < 8) :
    (beByte x k).toBitVec.getLsbD i = x.toBitVec.getLsbD (8 * (3 - k) + i) := by
  have h8 : decide (i < 8) = true := decide_eq_true hi
  have e8 : (256 : Nat) = 2 ^ 8 := rfl
  obtain h | h | h | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · subst h
    have e : (16777216 : Nat) = 2 ^ 24 := rfl
    show (BitVec.ofNat 8 (x.toNat / 16777216 % 256)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat, e, e8, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      ← BitVec.testBit_toNat, h8, Bool.true_and, Bool.true_and, Nat.add_comm]
    rfl
  · subst h
    have e : (65536 : Nat) = 2 ^ 16 := rfl
    show (BitVec.ofNat 8 (x.toNat / 65536 % 256)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat, e, e8, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      ← BitVec.testBit_toNat, h8, Bool.true_and, Bool.true_and, Nat.add_comm]
    rfl
  · subst h
    show (BitVec.ofNat 8 (x.toNat / 256 % 256)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat, e8, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      ← BitVec.testBit_toNat, h8, Bool.true_and, Bool.true_and, Nat.add_comm]
    rfl
  · subst h
    show (BitVec.ofNat 8 (x.toNat % 256)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat, e8, Nat.testBit_mod_two_pow, ← BitVec.testBit_toNat, h8, Bool.true_and,
      Bool.true_and]
    show x.toNat.testBit i = x.toNat.testBit (0 + i)
    rw [Nat.zero_add]

theorem u8_ext {a b : UInt8} (h : ∀ i, i < 8 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b :=
  UInt8.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq h)

/-! ## The byte stream of a word sequence -/

/-- The `4 n` bytes of the words `f 0 .. f (n - 1)`. -/
def stream (f : Nat → UInt32) (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun j => beBytes 4 (f j).toNat

theorem stream_succ (f : Nat → UInt32) (n : Nat) :
    stream f (n + 1) = stream f n ++ beBytes 4 (f n).toNat := by
  simp [stream, List.range_succ, List.flatMap_append]

theorem length_stream (f : Nat → UInt32) : ∀ n, (stream f n).length = 4 * n
  | 0 => rfl
  | n + 1 => by
    rw [stream_succ, List.length_append, length_stream f n, beBytes4]
    simp only [List.length_cons, List.length_nil]
    omega

theorem stream_getD (f : Nat → UInt32) :
    ∀ n p, p < 4 * n → (stream f n).getD p 0 = beByte (f (p / 4)) (p % 4)
  | 0, p, h => by omega
  | n + 1, p, h => by
    rw [stream_succ]
    by_cases hp : p < 4 * n
    · rw [getD_append_left (by rw [length_stream]; exact hp)]
      exact stream_getD f n p hp
    · rw [getD_append_right (by rw [length_stream]; omega), length_stream, beBytes4]
      have h4 : p / 4 = n := by omega
      have hk : p - 4 * n = p % 4 := by omega
      rw [h4, hk]
      have hk4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize p % 4 = k at hk4 ⊢
      obtain h0 | h0 | h0 | h0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      all_goals (subst h0; rfl)

theorem stream_add (f : Nat → UInt32) (a b : Nat) :
    stream f (a + b) = stream f a ++ stream (fun j => f (a + j)) b := by
  simp [stream, List.range_add, List.flatMap_append, List.flatMap_map]

theorem stream_congr {f g : Nat → UInt32} (n : Nat) (h : ∀ j, j < n → f j = g j) :
    stream f n = stream g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stream_succ, stream_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

/-! ## Blocks -/

theorem blockWords_stream (f : Nat → UInt32) :
    blockWords (stream f 16) = Vector.ofFn (fun i : Fin 16 => f i.val) := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  show (Vector.ofFn fun j : Fin 16 =>
    word32 ((stream f 16).getD (4 * j) 0) ((stream f 16).getD (4 * j + 1) 0)
      ((stream f 16).getD (4 * j + 2) 0) ((stream f 16).getD (4 * j + 3) 0))[i] = f i
  rw [Vector.getElem_ofFn]
  show word32 ((stream f 16).getD (4 * i) 0) ((stream f 16).getD (4 * i + 1) 0)
    ((stream f 16).getD (4 * i + 2) 0) ((stream f 16).getD (4 * i + 3) 0) = f i
  rw [stream_getD f 16 (4 * i) (by omega), stream_getD f 16 (4 * i + 1) (by omega),
    stream_getD f 16 (4 * i + 2) (by omega), stream_getD f 16 (4 * i + 3) (by omega)]
  have e0 : 4 * i / 4 = i := by omega
  have e1 : (4 * i + 1) / 4 = i := by omega
  have e2 : (4 * i + 2) / 4 = i := by omega
  have e3 : (4 * i + 3) / 4 = i := by omega
  have m0 : 4 * i % 4 = 0 := by omega
  have m1 : (4 * i + 1) % 4 = 1 := by omega
  have m2 : (4 * i + 2) % 4 = 2 := by omega
  have m3 : (4 * i + 3) % 4 = 3 := by omega
  rw [e0, e1, e2, e3, m0, m1, m2, m3]
  exact word32_beByte (f i)

theorem blocks64_nil : blocks64 [] = [] := by
  rw [blocks64]
  simp

theorem blocks64_append (X Y : List UInt8) (hX : X.length = 64) :
    blocks64 (X ++ Y) = X :: blocks64 Y := by
  rw [blocks64]
  cases Y with
  | nil =>
    have hne : X ≠ [] := by
      intro h
      rw [h] at hX
      simp at hX
    simp [hX, hne, blocks64_nil]
  | cons y ys =>
    have hlen : ¬ (X ++ y :: ys).length ≤ 64 := by
      rw [List.length_append, hX, List.length_cons]
      omega
    simp only [hlen, ↓reduceDIte, List.take_left' hX, List.drop_left' hX]

/-- The compression function folded over `k` blocks of sixteen words of `f`, from `h`. -/
def iterW (f : Nat → UInt32) : Nat → Vector UInt32 8 → Vector UInt32 8
  | 0, h => h
  | k + 1, h =>
    iterW (fun j => f (16 + j)) k (sha256Compress h (Vector.ofFn fun i : Fin 16 => f i.val))

theorem sha256Iter_stream :
    ∀ (k : Nat) (f : Nat → UInt32) (h : Vector UInt32 8),
      sha256Iter h (stream f (16 * k)) = iterW f k h
  | 0, f, h => by
    show List.foldl _ h (blocks64 []) = h
    rw [blocks64_nil]
    rfl
  | k + 1, f, h => by
    have e : 16 * (k + 1) = 16 + 16 * k := by omega
    rw [e, stream_add, sha256Iter, blocks64_append _ _ (length_stream f 16), List.foldl_cons,
      blockWords_stream, iterW]
    exact sha256Iter_stream k (fun j => f (16 + j)) _

/-! ## Padding -/

theorem beBytes_length : ∀ k n, (beBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by rw [beBytes, List.length_cons, beBytes_length k n]

theorem beBytes_getD : ∀ k n i, i < k → (beBytes k n).getD i 0 = UInt8.ofNat (n / 256 ^ (k - 1 - i) % 256)
  | 0, _, _, h => by omega
  | k + 1, n, 0, _ => by
    rw [beBytes, List.getD_cons_zero]
    rfl
  | k + 1, n, i + 1, h => by
    rw [beBytes, List.getD_cons_succ, beBytes_getD k n i (by omega)]
    have e : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
    rw [e]

/-- Byte `p ≥ L` of the padding of an `L`-byte message to `n` blocks: `0x80`, zeros, and the bit
length as eight big-endian bytes. -/
def padByte (L n p : Nat) : UInt8 :=
  if p = L then 0x80
  else if p < 64 * n - 8 then 0
  else UInt8.ofNat (8 * L / 256 ^ (64 * n - 1 - p) % 256)

theorem list_ext_getD {a b : List UInt8} (hl : a.length = b.length)
    (h : ∀ p, p < a.length → a.getD p 0 = b.getD p 0) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

theorem getD_take (s : List UInt8) (L p : Nat) (hp : p < L) : (s.take L).getD p 0 = s.getD p 0 := by
  simp [List.getD_eq_getElem?_getD, hp]

theorem getD_drop (s : List UInt8) (a p : Nat) : (s.drop a).getD p 0 = s.getD (a + p) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_replicate_zero (z i : Nat) : (List.replicate z (0 : UInt8)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- A `64 n`-byte string whose bytes from `L` on are the padding is `sha256Pad` of its first `L`
bytes, where `n` is the number of blocks an `L`-byte message pads to. -/
theorem pad_of_pins (s : List UInt8) (L n : Nat) (hn : n = (L + 8) / 64 + 1) (hlen : s.length = 64 * n)
    (hp : ∀ p, L ≤ p → p < 64 * n → s.getD p 0 = padByte L n p) : sha256Pad (s.take L) = s := by
  have hL : L + 9 ≤ 64 * n := by omega
  have htake : (s.take L).length = L := by
    rw [List.length_take]
    omega
  have hz : (119 - L % 64) % 64 = 64 * n - 9 - L := by omega
  have l1 : (s.take L ++ [0x80]).length = L + 1 := by
    rw [List.length_append, htake]
    rfl
  have l2 : (s.take L ++ [0x80] ++ List.replicate (64 * n - 9 - L) 0).length = 64 * n - 8 := by
    rw [List.length_append, l1, List.length_replicate]
    omega
  have l3 : (sha256Pad (s.take L)).length = 64 * n := by
    rw [sha256Pad, htake, hz, List.length_append, l2, beBytes_length]
    omega
  apply list_ext_getD (by rw [l3, hlen])
  intro p hpl
  rw [l3] at hpl
  rw [sha256Pad, htake, hz]
  by_cases h1 : p < L
  · rw [getD_append_left (by rw [l2]; omega), getD_append_left (by rw [l1]; omega),
      getD_append_left (by rw [htake]; exact h1), getD_take s L p h1]
  · rw [hp p (by omega) hpl]
    by_cases h2 : p = L
    · subst h2
      rw [getD_append_left (by rw [l2]; omega), getD_append_left (by rw [l1]; omega),
        getD_append_right (by rw [htake]; omega), htake]
      simp [padByte]
    · by_cases h3 : p < 64 * n - 8
      · rw [getD_append_left (by rw [l2]; exact h3), getD_append_right (by rw [l1]; omega), l1]
        simp only [padByte, h2, h3, ↓reduceIte]
        exact getD_replicate_zero _ _
      · rw [getD_append_right (by rw [l2]; omega), l2, beBytes_getD 8 _ _ (by omega)]
        simp only [padByte, h2, h3, ↓reduceIte]
        have e : 8 - 1 - (p - (64 * n - 8)) = 64 * n - 1 - p := by omega
        rw [e]

/-- **SHA-256 of a message held as words.** When the bytes of the `16 n` words `f` from position
`L` on are the padding of an `L`-byte message, the hash of the first `L` bytes is the digest of
the compression function folded over the `n` blocks. -/
theorem sha256_of_stream (f : Nat → UInt32) (L n : Nat) (hn : n = (L + 8) / 64 + 1)
    (hp : ∀ p, L ≤ p → p < 64 * n → (stream f (16 * n)).getD p 0 = padByte L n p) :
    sha256 ((stream f (16 * n)).take L) = digestBytes (iterW f n shaH0) := by
  rw [sha256, pad_of_pins _ L n hn (by rw [length_stream]; omega) hp, sha256Iter_stream]

/-! ## The digest as a stream -/

/-- Word `j` of a hash value (`0` past the end). -/
def vget (h : Vector UInt32 8) (j : Nat) : UInt32 := if hj : j < 8 then h[j] else 0

theorem digestBytes_stream (h : Vector UInt32 8) : digestBytes h = stream (vget h) 8 := by
  simp [digestBytes, List.finRange_succ, List.range_succ, stream, vget]
  rfl

theorem length_digestBytes (h : Vector UInt32 8) : (digestBytes h).length = 32 := by
  rw [digestBytes_stream, length_stream]

theorem digestBytes_getD (h : Vector UInt32 8) (p : Nat) (hp : p < 32) :
    (digestBytes h).getD p 0 = beByte (vget h (p / 4)) (p % 4) := by
  rw [digestBytes_stream, stream_getD _ 8 p (by omega)]

end PanZk.Passkey.Sha256Words
