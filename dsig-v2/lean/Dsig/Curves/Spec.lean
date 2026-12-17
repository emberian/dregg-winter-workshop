import Dsig.Curves.Core

/-!
# `Dsig.Curves.Spec` — Ed25519 `verify_strict` on bytes

`VerifyStrict msg key sig` is RFC 8032 section 5.1.7 verification with the small-order
rejections of `verify_strict` (ed25519-dalek), stated on the byte strings alone:

* `key` is 32 bytes and `sig` is 64 bytes, `R = sig[0..32]`, `S = sig[32..64]`;
* `k = SHA-512(R ‖ A ‖ msg)` read as a little-endian integer, modulo `L` (`challenge`);
* `Core.Core` of the little-endian values of `A`, `R`, `k` and `S`: the encodings decode,
  `S < L`, `[S] B + [k] (-A) = R`, and neither `A` nor `R` has small order.

Nothing here mentions a circuit. `accepts_verifyStrict`: the binary circuit's acceptance
(`Ed25519.Accepts`) implies `VerifyStrict`. The prime-field sidecar concludes `Core` of committed
bits, and `Dsig.Sidecar.Link` derives `VerifyStrict` from it together with the binary hash circuit
(`Dsig.Curves.HashCircuit`).
-/

namespace Dsig.Curves.Spec

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Curves Dsig.Curves.Ed25519
open Dsig.Curves.Core

set_option autoImplicit false

/-! ## The statement -/

/-- The little-endian value of a byte string. -/
def leNat (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- The SHA-512 blocks of a padded byte string: sixteen big-endian words each. -/
def blocks (bs : List UInt8) : List (List (BitVec 64)) :=
  (List.range (bs.length / 128)).map fun j => (List.range 16).map fun t => (beWords bs).getD (16 * j + t) 0

/-- `SHA-512(R ‖ A ‖ msg)` as a little-endian integer, modulo `L`. -/
def challenge (msg key sig : List UInt8) : Nat :=
  digestLE (hashBlocks (blocks (hashedBytes msg key sig))) % ModL.ellNat

/-- **Ed25519 `verify_strict` of the 64-byte `sig` on `msg` under the 32-byte `key`.** -/
def VerifyStrict (msg key sig : List UInt8) : Prop :=
  key.length = 32 ∧ sig.length = 64 ∧
    Core (leNat key) (leNat (sig.take 32)) (challenge msg key sig) (leNat (sig.drop 32))

/-- The padding fills whole blocks, so `blocks` hashes every byte of `R ‖ A ‖ msg`. -/
theorem sha512Pad_length (m : List UInt8) : (sha512Pad m).length % 128 = 0 := by
  simp only [sha512Pad, List.length_append, List.length_singleton, List.length_replicate,
    List.length_map, List.length_range]
  omega

/-! ## RFC 8032 section 7.1, TEST 1 -/

def test1Key : List UInt8 :=
  [0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
   0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a]

def test1Sig : List UInt8 :=
  [0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72, 0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82, 0x8a,
   0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74, 0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49, 0x01, 0x55,
   0x5f, 0xb8, 0x82, 0x15, 0x90, 0xa3, 0x3b, 0xac, 0xc6, 0x1e, 0x39, 0x70, 0x1c, 0xf9, 0xb4, 0x6b,
   0xd2, 0x5b, 0xf5, 0xf0, 0x59, 0x5b, 0xbe, 0x24, 0x65, 0x51, 0x41, 0x43, 0x8e, 0x7a, 0x10, 0x0b]

-- `SHA-512(R ‖ A) mod L` for the empty message (one block), and for the bytes `0 .. 99` (two
-- blocks), against Python's `hashlib.sha512`.
#guard challenge [] test1Key test1Sig ==
  0x454522e167e3e8a132cec316125d8f86cdf00c6e70405293d19964c8ebcea86
#guard challenge ((List.range 100).map UInt8.ofNat) test1Key test1Sig ==
  0x7e8b9289533e767b664e22bc57266f8ee00b7e2f3ba1835b35019361512d8d4
#guard leNat test1Key == 0x1a5107f7681a02af2523a6daf372e10e3a0764c9d3fe4bd5b70ab18201985ad7
#guard leNat (test1Sig.drop 32) == 0xb107a8e4341516524be5b59f0f55bd26bb4f91c70391ec6ac3ba3901582b85f

/-! ## Words and bytes -/

/-- The value of a little-endian word list. -/
def wordsVal : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * wordsVal xs

theorem limbVal_eq_wordsVal (w : Nat → BitVec 64) : ∀ xs : List Nat,
    limbVal w (wordsLin xs) = wordsVal (xs.map w)
  | [] => rfl
  | x :: xs => by
    simp only [wordsLin, List.map_cons, limbVal_cons, eval_word, wordsVal]
    rw [← limbVal_eq_wordsVal w xs]; rfl

theorem leNat_append : ∀ a b : List UInt8, leNat (a ++ b) = leNat a + 256 ^ a.length * leNat b
  | [], b => by simp [leNat]
  | x :: a, b => by
    have ih := leNat_append a b
    simp only [leNat, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ]
    grind

theorem leNat_lt : ∀ a : List UInt8, leNat a < 256 ^ a.length
  | [] => by simp [leNat]
  | x :: a => by
    have ih := leNat_lt a
    have hx := x.toNat_lt
    simp only [leNat, List.foldr_cons, List.length_cons] at ih ⊢
    rw [Nat.pow_succ]
    have : 256 * List.foldr (fun b acc => b.toNat + 256 * acc) 0 a + 256 ≤ 256 * 256 ^ a.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    omega

theorem leWord_toNat (bs : List UInt8) (h : bs.length = 8) : (leWord bs).toNat = leNat bs := by
  have hl := leNat_lt bs
  rw [h] at hl
  simp only [leWord, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa [leNat] using hl)

theorem wordsVal_chunks : ∀ (k : Nat) (bs : List UInt8), bs.length = 8 * k →
    wordsVal ((chunks8 k bs).map leWord) = leNat bs
  | 0, bs, h => by
    have : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; rfl
  | k + 1, bs, h => by
    have ht : (bs.take 8).length = 8 := by simp [h]; omega
    have ih := wordsVal_chunks k (bs.drop 8) (by simp [h]; omega)
    conv => rhs; rw [← List.take_append_drop 8 bs]
    simp only [chunks8, List.map_cons, wordsVal, leNat_append, ht, ih, leWord_toNat _ ht]

/-- `leWords` of a byte string of whole words has the string's little-endian value. -/
theorem wordsVal_leWords (bs : List UInt8) (h : bs.length % 8 = 0) : wordsVal (leWords bs) = leNat bs :=
  wordsVal_chunks _ bs (by omega)

theorem chunks8_length : ∀ (k : Nat) (bs : List UInt8), (chunks8 k bs).length = k
  | 0, _ => rfl
  | k + 1, bs => by simp [chunks8, chunks8_length k]

theorem leWords_length (bs : List UInt8) : (leWords bs).length = bs.length / 8 := by
  simp [leWords, chunks8_length]

theorem beWords_length (bs : List UInt8) : (beWords bs).length = bs.length / 8 := by
  simp [beWords, chunks8_length]

/-! ## The binary circuit implies the statement -/

theorem map_range_getD {f : Nat → Nat} {m : Nat} {w : Nat → BitVec 64} {ws : List (BitVec 64)}
    (h : ((List.range m).map f).map w = ws) {i : Nat} (hi : i < m) : ws.getD i 0 = w (f i) := by
  rw [← h]; simp [List.getD_eq_getElem?_getD, hi]

/-- The blocks the circuit hashes are the blocks of the public statement. -/
theorem blocks_of_pub (w : Nat → BitVec 64) (b : Nat) (H : List UInt8)
    (hb : ((List.range (16 * (H.length / 128))).map (b + ·)).map w = beWords H) :
    (List.range (H.length / 128)).map (fun j => (blockRegs b j).map w) = blocks H := by
  simp only [blocks]
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.1 hj
  simp only [blockRegs, List.map_map]
  apply List.map_congr_left
  intro t ht
  have ht := List.mem_range.1 ht
  simp only [Function.comp]
  rw [map_range_getD hb (by omega)]
  congr 1; omega

/-- **The binary circuit's acceptance is `verify_strict`.** A trace satisfying the Ed25519 circuit
with the public statement of `(msg, key, sig)` has, in its public words, the little-endian values
of `S`, `A`, `R` and the big-endian blocks of `R ‖ A ‖ msg`; `Core.core_of_circuit` and
`ed25519Circuit_sound` then give `Core` of those values with `k` the challenge. -/
theorem accepts_verifyStrict {msg key sig : List UInt8} (h : Accepts msg key sig) :
    VerifyStrict msg key sig := by
  obtain ⟨hkl, hsl, w, hw⟩ := h
  refine ⟨hkl, hsl, ?_⟩
  have hpub := Circuits.ofPiece_pub hw
  have hcore := core_of_circuit _ hw
  obtain ⟨_, hk, _, _⟩ := ed25519Circuit_sound _ hw
  generalize hH : hashedBytes msg key sig = H at hpub hk hcore
  simp only [statement, pubWords, List.map_append, hH, List.append_assoc] at hpub
  obtain ⟨hS, hpub⟩ := List.append_inj hpub (by simp [leWords_length, hsl])
  have h8 : (List.range 8).map (· + 8) = [8, 9, 10, 11] ++ [12, 13, 14, 15] := rfl
  rw [h8, List.map_append, List.append_assoc] at hpub
  obtain ⟨hA, hpub⟩ := List.append_inj hpub (by simp [leWords_length, hkl])
  obtain ⟨hR, hb⟩ := List.append_inj hpub (by simp [leWords_length, hsl])
  have eS : limbVal w (wordsLin [0, 1, 2, 3]) = leNat (sig.drop 32) := by
    rw [limbVal_eq_wordsVal, hS, wordsVal_leWords _ (by simp [hsl])]
  have eA : limbVal w (wordsLin [8, 9, 10, 11]) = leNat key := by
    rw [limbVal_eq_wordsVal, hA, wordsVal_leWords _ (by simp [hkl])]
  have eR : limbVal w (wordsLin [12, 13, 14, 15]) = leNat (sig.take 32) := by
    rw [limbVal_eq_wordsVal, hR, wordsVal_leWords _ (by simp [hsl])]
  have ek : limbVal w (wordsLin kWords) = challenge msg key sig := by
    rw [hk, challenge, hH, blocks_of_pub w B0 H hb]
  rw [eS, eA, eR, ek] at hcore
  exact hcore

end Dsig.Curves.Spec
