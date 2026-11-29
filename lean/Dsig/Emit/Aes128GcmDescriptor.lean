import Dsig.Emit.RealCryptoDescriptors

/-! # AES-128-GCM: specification and descriptor

## Statement

A witness satisfying `aes128GcmDescriptor m` for the public columns of `(iv, X, tag)` commits to
a 16-byte key `K` (the round key on row `0` of `aes`, `keyOf` in `Dsig.Emit.Aes128GcmSound`) with
`gcmTagOfInput K iv X = tag`, where `X` is the GHASH input of `m` blocks (`ghashInput aad ct`:
padded AAD, padded ciphertext, the two bit lengths). The key is private. The shape parameter is
the number `m` of GHASH blocks, so any byte lengths of AAD and ciphertext with the same block
count share a descriptor.

## Specification

Bytes are naturals below `256`, blocks are 16-byte lists.
* FIPS 197: `sbox` is inversion in `GF(2^8)` followed by the affine map (§5.1.1), `aesRound` is
  `SubBytes`, `ShiftRows`, `MixColumns`, `AddRoundKey` (§5.1), `nextKey` is four words of the key
  expansion (§5.2), `aesEncrypt` is the cipher.
* SP 800-38D: `gfState` is the pair `(Z_i, V_i)` of Algorithm 1 on bit lists in GCM order (bit 0
  is the most significant bit of byte 0), `ghashY` is `Y_i` of §6.4, `gctr` is §6.5 and
  `aes128GcmTag`, `aes128GcmSeal`, `aes128GcmOpen` are §7 for a 96-bit IV.

## Tables

`sbox` (256 rows): the index `x`, the values `s = sbox x`, and one multiplicity column per pull.

`aes` (16 rows). Row `r ≤ 10` holds round `r` of the key schedule and of the two encryptions
`E_K(0^128)` (prefix `h`) and `E_K(J0)` (prefix `j`); row `11` checks the tag. Bit `8 i + t` of a
family is bit `t` (weight `2^t`) of byte `i`.
* `k`: bits of round key `r`; `kp`: bits of round key `r - 1`; `g`: bits of the four S-box outputs
  of the key schedule.
* per block: `s` (16 byte values, the state entering the round), `t` (bits of the S-box outputs),
  `d` (bits of `a_0 ⊕ a_1` for each MixColumns output byte), `o` (bits of the state leaving).
* public: `iv0 .. iv95` on row `0`, `tag0 .. tag15` (bytes) on row `11`.

`gh` (`2^(ghLog m)` rows). Row `128 i + j` is step `j` of Algorithm 1 for block `i`. Bit `k` of a
family is GCM bit `k`.
* `zp`: bits of `Z_j`; `v`: bits of `V_j`; `w`: bits of `Y_i` rotated left by `j`, so `w0` is bit
  `j` of `Y_i`; `z`, `vn`: the bytes of `Z_(j+1)` and `V_(j+1)`.
* public: `xb`, bit `j` of GHASH block `i` on row `128 i + j`.

## Constraints

Every committed bit column has a booleanity gate. An XOR of bits `x_1 .. x_n` with a committed
result bit `o` is the gate `(1 - 2 o) - Π (1 - 2 x_i) = 0` (`xorEq`): on bits each factor is `±1`
and the product is `1 - 2 (x_1 ⊕ .. ⊕ x_n)`. Each input occurs once and the degree is `n ≤ 6`.
Where the XOR of two bits is needed as a value inside a packed byte it is `x + y - 2 x y`
(`xor2E`).
* key schedule (rows `1..10`): `k = kp ⊕ g ⊕ rcon` on word 0, `k_c = kp_c ⊕ k_(c-1)` on the others;
  `g` is `sbox` of the rotated last word of `kp` by four pulls into `sbox`.
* rounds (rows `1..10`): 16 pulls `(s_i, [t]_i) ∈ sbox` per block, `d = a_0 ⊕ a_1`, and
  `o = xtime(d) ⊕ a_1 ⊕ a_2 ⊕ a_3 ⊕ k` (rows `1..9`) or `o = a_0 ⊕ k` (row `10`), where `a_q` are
  the bits of `t` at the ShiftRows position.
* row `0`: `ho = k`, `jo = J0 ⊕ k` with `J0 = iv ‖ 0^31 ‖ 1`.
* `aes_chain`: row `r` in `1..10` pulls `(r - 1, [kp], hs, js)` from `(idx, [k], [ho], [jo])`.
* `gh`: `z = Z ⊕ x · V` with `x = w0 ⊕ xb`, `vn = V · x` (shift with the reduction bits
  `0, 1, 2, 7`); `gh_chain` moves `(z, vn, w rotated)` to the next row inside a block; at a block
  start `zp = 0`, `v = H` by a pull of row `10` of `aes`, and `w` is the previous `z` (`gh_next`)
  or `0` for block `0`.
* row `11` of `aes`: `ht` holds the bits of `Y_m` (pull from the last `gh` row), `jt` the bits of
  `E_K(J0)` (pull from row `10`), and `tag_i = [ht ⊕ jt]_i`.

Every packed value is below `2^8`, every row index below `2^(ghLog m)` (`2^27` for `m ≤ 2^20`;
`validateDescriptor` admits `logRows ≤ 24`, so emitted shapes have `m ≤ 2^17`), and every XOR
polynomial takes the values `0, 1` or `±1`, so each field equation is an equation between small
integers.

## Not done: a byte-sliced GHASH

`gh` spends `128` rows of `384` committed bits on each block (one step of Algorithm 1 per row),
which is most of the committed area. A byte-sliced variant (Shoup's 8-bit tables) would replace
it, and is not implemented:
* a committed table `mt` of `16 · 256` rows, row `(p, a)` holding the bytes of
  `(a · x^(8 p)) · H` in `GF(2^128)`. Its rows are checked once per proof, not per block: row
  `(p, 2^t)` follows from row `(p, 2^(t-1))` (or from `(p - 1, 2^7)`) by one `gfShift`, and row
  `(p, a)` is the XOR of the rows of the bits of `a`, both as bit gates;
* one row per GHASH block: the 16 bytes `a_p` of `Y_(i-1) ⊕ X_i`, 16 pulls `(p, a_p, M_p) ∈ mt`,
  and `Y_i = ⊕_p M_p` as parities `Σ_p m_(p,k) = y_k + 2 q_k` with `q_k ≤ 8` in 4 bits;
* `H` tied to row `10` of `aes` as now, and the tag row unchanged.
Per block this is one row of about `2800` committed bits (`a` 128, `M` 2048, `y` 128, `q` 512)
instead of `128 · 384`, and the work becomes 16 table gathers per block (LogUp over a 4096-row
table) rather than bit-serial steps.
Its soundness proof needs the linearity of `· H` over the table rows (the `gfShift` chain and
the XOR decomposition) in place of the Algorithm 1 induction of `Aes128GcmSound`.
-/
namespace Dsig.Emit.Aes128Gcm

open Dsig.Ir
open Dsig.Emit.RealCrypto

set_option autoImplicit false

/-! ## FIPS 197 -/

/-- Multiplication by `x` in `GF(2^8) = GF(2)[x]/(x^8 + x^4 + x^3 + x + 1)`. -/
def xtime (a : Nat) : Nat := (2 * a) % 256 ^^^ (if a.testBit 7 then 0x1b else 0)

/-- Product in `GF(2^8)`. -/
def gmul (a b : Nat) : Nat :=
  ((List.range 8).foldl (fun (acc : Nat × Nat) i =>
    (if b.testBit i then acc.1 ^^^ acc.2 else acc.1, xtime acc.2)) (0, a)).1

/-- `a^254`, the inverse of `a ≠ 0` (and `0` at `0`). -/
def ginv (a : Nat) : Nat := (List.replicate 254 a).foldl gmul 1

def rotl8 (a k : Nat) : Nat := ((a <<< k) ||| (a >>> (8 - k))) % 256

/-- §5.1.1 `SubBytes` on one byte. -/
def sbox (a : Nat) : Nat :=
  let b := ginv a
  b ^^^ rotl8 b 1 ^^^ rotl8 b 2 ^^^ rotl8 b 3 ^^^ rotl8 b 4 ^^^ 0x63

def sboxTable : List Nat := (List.range 256).map sbox

-- Figure 7.
#guard sboxTable == [
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

/-- The block with byte `f i` at position `i`. -/
def mkBlock (f : Nat → Nat) : List Nat := (List.range 16).map f

def xorBlock (a b : List Nat) : List Nat := mkBlock fun i => a.getD i 0 ^^^ b.getD i 0

def zeroBlock : List Nat := mkBlock fun _ => 0

def subBytes (s : List Nat) : List Nat := mkBlock fun i => sbox (s.getD i 0)

/-- Position read by `ShiftRows` for byte `i = r + 4 c`: row `r`, column `c + r`. -/
def srIdx (i : Nat) : Nat := (i + 4 * (i % 4)) % 16

def shiftRows (s : List Nat) : List Nat := mkBlock fun i => s.getD (srIdx i) 0

/-- Position of the byte `q` rows below byte `i` in the same column. -/
def colPos (i q : Nat) : Nat := i / 4 * 4 + (i % 4 + q) % 4

def mixColumns (s : List Nat) : List Nat := mkBlock fun i =>
  xtime (s.getD (colPos i 0) 0) ^^^ (xtime (s.getD (colPos i 1) 0) ^^^ s.getD (colPos i 1) 0) ^^^
    s.getD (colPos i 2) 0 ^^^ s.getD (colPos i 3) 0

/-- §5.1 one round; the last round has no `MixColumns`. -/
def aesRound (last : Bool) (s k : List Nat) : List Nat :=
  xorBlock (if last then shiftRows (subBytes s) else mixColumns (shiftRows (subBytes s))) k

/-- §5.2 `Rcon[r + 1]`. -/
def rcon : Nat → Nat
  | 0 => 1
  | r + 1 => xtime (rcon r)

/-- Byte `i` of the next round key given the bytes `w` already computed (§5.2: word 0 is
`k_0 ⊕ SubWord(RotWord(k_3)) ⊕ Rcon`, word `c` is `k_c ⊕ w_(c-1)`). -/
def nextKeyByte (k : List Nat) (rc : Nat) (w : List Nat) (i : Nat) : Nat :=
  if i < 4 then k.getD i 0 ^^^ sbox (k.getD (12 + (i + 1) % 4) 0) ^^^ (if i = 0 then rc else 0)
  else k.getD i 0 ^^^ w.getD (i - 4) 0

def nextKey (k : List Nat) (rc : Nat) : List Nat :=
  (List.range 16).foldl (fun w i => w ++ [nextKeyByte k rc w i]) []

def roundKey (key : List Nat) : Nat → List Nat
  | 0 => key
  | r + 1 => nextKey (roundKey key r) (rcon r)

/-- The state after round `r` (`r = 0`: after the initial `AddRoundKey`). -/
def aesState (key input : List Nat) : Nat → List Nat
  | 0 => xorBlock input key
  | r + 1 => aesRound (r + 1 == 10) (aesState key input r) (roundKey key (r + 1))

/-- §5.1 `Cipher` for AES-128. -/
def aesEncrypt (key input : List Nat) : List Nat := aesState key input 10

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else 0

def hexPairs : List Char → List Nat
  | a :: b :: rest => (16 * hexDigit a + hexDigit b) :: hexPairs rest
  | _ => []

/-- Bytes of a lower-case hex string. -/
def hx (s : String) : List Nat := hexPairs s.toList

-- Appendix A.1, last round key.
#guard roundKey (hx "2b7e151628aed2a6abf7158809cf4f3c") 10 == hx "d014f9a8c9ee2589e13f0cc8b6630ca6"
-- Appendix B.
#guard aesEncrypt (hx "2b7e151628aed2a6abf7158809cf4f3c") (hx "3243f6a8885a308d313198a2e0370734") ==
  hx "3925841d02dc09fbdc118597196a0b32"
-- Appendix C.1.
#guard aesEncrypt (hx "000102030405060708090a0b0c0d0e0f") (hx "00112233445566778899aabbccddeeff") ==
  hx "69c4e0d86a7b0430d8cdb78070b4c55a"

/-! ## SP 800-38D -/

/-- The 128 bits of a block in GCM order. -/
def blockBits (b : List Nat) : List Bool :=
  (List.range 128).map fun k => (b.getD (k / 8) 0).testBit (7 - k % 8)

/-- The byte with bit `t` (weight `2^t`) equal to `f t`. -/
def byteVal (f : Nat → Bool) : Nat := ((List.range 8).map fun t => 2 ^ t * (f t).toNat).sum

/-- The block of 128 bits in GCM order. -/
def bitsBlock (v : List Bool) : List Nat :=
  mkBlock fun i => byteVal fun t => v.getD (8 * i + (7 - t)) false

/-- `V ↦ V · x`: Algorithm 1's `V >> 1`, xored with `R = 11100001 ‖ 0^120` when the last bit of
`V` is set. -/
def gfShift (v : List Bool) : List Bool :=
  (List.range 128).map fun k =>
    ((k != 0) && v.getD (k - 1) false) ^^
      (v.getD 127 false && (k == 0 || k == 1 || k == 2 || k == 7))

/-- `Z ↦ Z ⊕ V` when `x` is set. -/
def gfAdd (x : Bool) (z v : List Bool) : List Bool :=
  (List.range 128).map fun k => z.getD k false ^^ (x && v.getD k false)

/-- Algorithm 1: `(Z_i, V_i)` for the product `X · Y`. -/
def gfState (x y : List Bool) : Nat → List Bool × List Bool
  | 0 => (List.replicate 128 false, y)
  | i + 1 =>
    let zv := gfState x y i
    (gfAdd (x.getD i false) zv.1 zv.2, gfShift zv.2)

/-- Algorithm 1: `X · Y = Z_128`. -/
def gfMul (x y : List Bool) : List Bool := (gfState x y 128).1

/-- Block `i` of a byte string. -/
def blockAt (xs : List Nat) (i : Nat) : List Nat := mkBlock fun b => xs.getD (16 * i + b) 0

/-- §6.4: `Y_0 = 0`, `Y_(i+1) = (Y_i ⊕ X_(i+1)) · H`. -/
def ghashY (h xs : List Nat) : Nat → List Nat
  | 0 => zeroBlock
  | i + 1 => bitsBlock (gfMul (blockBits (xorBlock (ghashY h xs i) (blockAt xs i))) (blockBits h))

def pad16 (l : List Nat) : List Nat := l ++ List.replicate ((16 - l.length % 16) % 16) 0

def be64 (n : Nat) : List Nat := (List.range 8).map fun i => (n >>> (8 * (7 - i))) % 256

/-- §7.1 step 5: `A ‖ 0* ‖ C ‖ 0* ‖ [len A]_64 ‖ [len C]_64`. -/
def ghashInput (aad ct : List Nat) : List Nat :=
  pad16 aad ++ pad16 ct ++ be64 (8 * aad.length) ++ be64 (8 * ct.length)

/-- The counter block `IV ‖ [n]_32`; `J0 = ctrBlock iv 1`. -/
def ctrBlock (iv : List Nat) (n : Nat) : List Nat :=
  mkBlock fun i => if i < 12 then iv.getD i 0 else (n >>> (8 * (15 - i))) % 256

def j0 (iv : List Nat) : List Nat := ctrBlock iv 1

/-- The tag for the GHASH input `xs`: `GHASH_H(xs) ⊕ E_K(J0)` with `H = E_K(0^128)`. -/
def gcmTagOfInput (key iv xs : List Nat) : List Nat :=
  xorBlock (ghashY (aesEncrypt key zeroBlock) xs (xs.length / 16)) (aesEncrypt key (j0 iv))

/-- §7: the 128-bit tag of `(iv, aad, ct)` under `key`. -/
def aes128GcmTag (key iv aad ct : List Nat) : List Nat := gcmTagOfInput key iv (ghashInput aad ct)

/-- §6.5 `GCTR` from counter `2` (`inc32(J0)`). -/
def gctr (key iv data : List Nat) : List Nat :=
  (List.range data.length).map fun n =>
    data.getD n 0 ^^^ (aesEncrypt key (ctrBlock iv (n / 16 + 2))).getD (n % 16) 0

/-- §7.1 authenticated encryption: `(C, T)`. -/
def aes128GcmSeal (key iv aad pt : List Nat) : List Nat × List Nat :=
  let ct := gctr key iv pt
  (ct, aes128GcmTag key iv aad ct)

/-- §7.2 authenticated decryption. -/
def aes128GcmOpen (key iv aad ct tag : List Nat) : Option (List Nat) :=
  if aes128GcmTag key iv aad ct = tag then some (gctr key iv ct) else none

-- Test case 1 of the GCM specification (empty plaintext).
#guard aes128GcmSeal (hx "00000000000000000000000000000000") (hx "000000000000000000000000") [] [] ==
  ([], hx "58e2fccefa7e3061367f1d57a4e7455a")
-- Test case 2.
#guard aes128GcmSeal (hx "00000000000000000000000000000000") (hx "000000000000000000000000") []
    (hx "00000000000000000000000000000000") ==
  (hx "0388dace60b6a392f328c2b971b2fe78", hx "ab6e47d42cec13bdf53a67b21257bddf")
-- Test case 4: 20 bytes of AAD, 60 bytes of plaintext.
#guard aes128GcmSeal (hx "feffe9928665731c6d6a8f9467308308") (hx "cafebabefacedbaddecaf888")
    (hx "feedfacedeadbeeffeedfacedeadbeefabaddad2")
    (hx ("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
      "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39")) ==
  (hx ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
      "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091"),
    hx "5bc94fbc3221a5db94fae95ae7121a47")
#guard aes128GcmOpen (hx "feffe9928665731c6d6a8f9467308308") (hx "cafebabefacedbaddecaf888")
    (hx "feedfacedeadbeeffeedfacedeadbeefabaddad2")
    (hx ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
      "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091"))
    (hx "5bc94fbc3221a5db94fae95ae7121a47") ==
  some (hx ("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
      "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39"))

/-! ## Expression helpers -/

/-- `Σ_{t < 8} 2^t f(t)`. -/
def byteLE (f : Nat → EmitExpr) : EmitExpr := .add ((List.range 8).map fun t => scaled t (f t))

/-- Byte `i` of a bit family, bit `8 i + t` having weight `2^t`. -/
def packLE (w : String) (i : Nat) : EmitExpr := byteLE fun t => bitE w (8 * i + t)

/-- Byte `i` of a bit family in GCM order, bit `8 i + t` having weight `2^(7 - t)`. -/
def packBE (w : String) (i : Nat) : EmitExpr := byteLE fun t => bitE w (8 * i + (7 - t))

/-- `1 - 2 e`: `1` at `e = 0`, `-1` at `e = 1`. -/
def sgnE (e : EmitExpr) : EmitExpr := .sub (.const 1) (.mul [.const 2, e])

def prodE : List EmitExpr → EmitExpr
  | [x] => x
  | xs => .mul xs

/-- `(1 - 2 out) - Π (1 - 2 x)`: zero on bits exactly when `out` is the XOR of `ins`. -/
def xorEq (out : EmitExpr) (ins : List EmitExpr) : EmitExpr :=
  .sub (sgnE out) (prodE (ins.map sgnE))

def aesT : String := "aes"
def sbT : String := "sbox"
def ghT : String := "gh"

/-! ## The `aes` table -/

/-- Bit `t` of the S-box output at the ShiftRows position `q` rows below byte `i`. -/
def colBit (p : String) (i q t : Nat) : EmitExpr := bitE (p ++ "t") (8 * srIdx (colPos i q) + t)

def aesBitFams : List String := ["k", "kp", "ho", "ht", "hd", "jo", "jt", "jd"]

def aesBitCols : List String :=
  aesBitFams.flatMap (fun w => (List.range 128).map (bitCol w)) ++ (List.range 32).map (bitCol "g")

def aesMults : List String := ["mch", "mfe", "mhk"]

/-- Bit `t` of `Rcon[r]` on rows `1..10`. -/
def rcVals (t : Nat) : List Nat :=
  (List.range 16).map fun r => if 1 ≤ r ∧ r ≤ 10 then ((rcon (r - 1)).testBit t).toNat else 0

def aesColumns : List EmitColumn :=
  [.preprocessedIndex "idx",
   .preprocessedValues "rnd" (mask 16 fun r => 1 ≤ r && r ≤ 10),
   .preprocessedValues "mc" (mask 16 fun r => 1 ≤ r && r ≤ 9),
   .preprocessedValues "fr" (mask 16 (· == 10)),
   .preprocessedValues "r0" (mask 16 (· == 0)),
   .preprocessedValues "fin" (mask 16 (· == 11))] ++
  (List.range 8).map (fun t => .preprocessedValues (bitCol "rc" t) (rcVals t)) ++
  (List.range 96).map (fun n => .pubCol (bitCol "iv" n)) ++
  (List.range 16).map (fun i => .pubCol (bitCol "tag" i)) ++
  aesBitCols.map .committed ++
  (List.range 16).map (fun i => .committed (bitCol "hs" i)) ++
  (List.range 16).map (fun i => .committed (bitCol "js" i)) ++
  aesMults.map .committed

def aesTable : EmitTable := { name := aesT, logRows := 4, columns := aesColumns }

def aesBoolGates : List EmitPolyGate := aesBitCols.map fun c => mkBoolGate s!"ab_{c}" aesT c

def keyIns (n : Nat) : List EmitExpr :=
  if n < 8 then [bitE "kp" n, bitE "g" n, bitE "rc" n]
  else if n < 32 then [bitE "kp" n, bitE "g" n]
  else [bitE "kp" n, bitE "k" (n - 32)]

def keyGate (n : Nat) : EmitPolyGate :=
  { name := s!"key{n}", table := aesT, expr := sel "rnd" (xorEq (bitE "k" n) (keyIns n)) }

def hInitGate (n : Nat) : EmitPolyGate :=
  { name := s!"h_in{n}", table := aesT, expr := sel "r0" (xorEq (bitE "ho" n) [bitE "k" n]) }

/-- `J0 = iv ‖ 0^31 ‖ 1`: the set bit is bit `0` of byte `15`. -/
def jInitIns (n : Nat) : List EmitExpr :=
  if n < 96 then [bitE "iv" n, bitE "k" n]
  else if n = 120 then [.const 1, bitE "k" n]
  else [bitE "k" n]

def jInitGate (n : Nat) : EmitPolyGate :=
  { name := s!"j_in{n}", table := aesT, expr := sel "r0" (xorEq (bitE "jo" n) (jInitIns n)) }

def dGate (p : String) (n : Nat) : EmitPolyGate :=
  { name := s!"{p}_d{n}", table := aesT,
    expr := xorEq (bitE (p ++ "d") n) [colBit p (n / 8) 0 (n % 8), colBit p (n / 8) 1 (n % 8)] }

/-- Inputs of bit `n` of `xtime(d) ⊕ a_1 ⊕ a_2 ⊕ a_3 ⊕ k`. -/
def mixIns (p : String) (n : Nat) : List EmitExpr :=
  [colBit p (n / 8) 1 (n % 8), colBit p (n / 8) 2 (n % 8), colBit p (n / 8) 3 (n % 8), bitE "k" n] ++
  (if n % 8 = 0 then [] else [bitE (p ++ "d") (n - 1)]) ++
  (if n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 4 then [bitE (p ++ "d") (8 * (n / 8) + 7)] else [])

def mcGate (p : String) (n : Nat) : EmitPolyGate :=
  { name := s!"{p}_mc{n}", table := aesT, expr := sel "mc" (xorEq (bitE (p ++ "o") n) (mixIns p n)) }

def frGate (p : String) (n : Nat) : EmitPolyGate :=
  { name := s!"{p}_fr{n}", table := aesT,
    expr := sel "fr" (xorEq (bitE (p ++ "o") n) [colBit p (n / 8) 0 (n % 8), bitE "k" n]) }

def tagGate (i : Nat) : EmitPolyGate :=
  { name := s!"tag{i}", table := aesT,
    expr := sel "fin" (.sub (.col (bitCol "tag" i))
      (byteLE fun t => xor2E (bitE "ht" (8 * i + t)) (bitE "jt" (8 * i + t)))) }

def blockGates (p : String) : List EmitPolyGate :=
  (List.range 128).map (dGate p) ++ (List.range 128).map (mcGate p) ++ (List.range 128).map (frGate p)

def aesGates : List EmitPolyGate :=
  aesBoolGates ++ (List.range 128).map keyGate ++ (List.range 128).map hInitGate ++
  (List.range 128).map jInitGate ++ blockGates "h" ++ blockGates "j" ++ (List.range 16).map tagGate

def sbPull (name mult : String) (x y : EmitExpr) : EmitLogUpPull :=
  { name := name, source := aesT, target := sbT, selector := .col "rnd", multiplicity := mult,
    sourceTuple := [x, y], targetTuple := [.col "x", .col "s"] }

/-- `g_j = sbox(kp_(12 + (j + 1) mod 4))`. -/
def keySbPull (j : Nat) : EmitLogUpPull :=
  sbPull s!"sb_k{j}" s!"mk{j}" (packLE "kp" (12 + (j + 1) % 4)) (packLE "g" j)

def stSbPull (p : String) (i : Nat) : EmitLogUpPull :=
  sbPull s!"sb_{p}{i}" s!"m{p}{i}" (.col (bitCol (p ++ "s") i)) (packLE (p ++ "t") i)

def bytesOf (f : Nat → EmitExpr) : List EmitExpr := (List.range 16).map f

def byteE (w : String) (i : Nat) : EmitExpr := .col (bitCol w i)

def prevIdx : EmitExpr := .sub (.col "idx") (.const 1)

def aesChain : EmitLogUpPull :=
  { name := "aes_chain", source := aesT, target := aesT, selector := .col "rnd", multiplicity := "mch",
    sourceTuple := prevIdx :: (bytesOf (packLE "kp") ++ bytesOf (byteE "hs") ++ bytesOf (byteE "js")),
    targetTuple := .col "idx" :: (bytesOf (packLE "k") ++ bytesOf (packLE "ho") ++ bytesOf (packLE "jo")) }

def finE : EmitLogUpPull :=
  { name := "aes_fin_e", source := aesT, target := aesT, selector := .col "fin", multiplicity := "mfe",
    sourceTuple := .const 10 :: bytesOf (packLE "jt"),
    targetTuple := .col "idx" :: bytesOf (packLE "jo") }

def finS (m : Nat) : EmitLogUpPull :=
  { name := "aes_fin_s", source := aesT, target := ghT, selector := .col "fin", multiplicity := "mfs",
    sourceTuple := .const (128 * m - 1) :: bytesOf (packLE "ht"),
    targetTuple := .col "idx" :: bytesOf (byteE "z") }

def aesPulls (m : Nat) : List EmitLogUpPull :=
  [aesChain, finE, finS m] ++ (List.range 4).map keySbPull ++ (List.range 16).map (stSbPull "h") ++
  (List.range 16).map (stSbPull "j")

/-! ## The `sbox` table -/

def sbMults : List String :=
  (List.range 4).map (fun j => s!"mk{j}") ++ (List.range 16).map (fun i => s!"mh{i}") ++
  (List.range 16).map (fun i => s!"mj{i}")

def sbTable : EmitTable :=
  { name := sbT, logRows := 8,
    columns := [.preprocessedIndex "x", .preprocessedValues "s" sboxTable] ++ sbMults.map .committed }

/-! ## The `gh` table -/

/-- The least `L ≥ 1` with `128 m ≤ 2^L`. -/
def ghLog (m : Nat) : Nat := Nat.log2 (128 * m - 1) + 1

def ghBitCols : List String := ["zp", "v", "w"].flatMap fun w => (List.range 128).map (bitCol w)

def ghMults : List String := ["mch", "mnb", "mfs"]

def ghColumns (m : Nat) : List EmitColumn :=
  let T := 1 <<< ghLog m
  [.preprocessedIndex "idx",
   .preprocessedValues "mid" (mask T fun r => r < 128 * m && r % 128 != 0),
   .preprocessedValues "first" (mask T fun r => r < 128 * m && r % 128 == 0),
   .preprocessedValues "nb" (mask T fun r => 128 ≤ r && r < 128 * m && r % 128 == 0),
   .preprocessedValues "f0" (mask T (· == 0)),
   .pubCol "xb"] ++
  ghBitCols.map .committed ++
  (List.range 16).map (fun i => .committed (bitCol "z" i)) ++
  (List.range 16).map (fun i => .committed (bitCol "vn" i)) ++
  ghMults.map .committed

def ghTable (m : Nat) : EmitTable := { name := ghT, logRows := ghLog m, columns := ghColumns m }

def ghBoolGates : List EmitPolyGate := ghBitCols.map fun c => mkBoolGate s!"gb_{c}" ghT c

/-- The multiplier bit of the row: bit `j` of `Y_i ⊕ X_(i+1)`. -/
def xE : EmitExpr := xor2E (bitE "w" 0) (.col "xb")

/-- Bit `k` of `Z ⊕ x · V`. -/
def zBitE (k : Nat) : EmitExpr := xor2E (bitE "zp" k) (.mul [xE, bitE "v" k])

/-- Bit `k` of `V · x`. -/
def shiftE (k : Nat) : EmitExpr :=
  if k = 0 then bitE "v" 127
  else if k = 1 ∨ k = 2 ∨ k = 7 then xor2E (bitE "v" (k - 1)) (bitE "v" 127)
  else bitE "v" (k - 1)

def zGate (b : Nat) : EmitPolyGate :=
  { name := s!"gh_z{b}", table := ghT,
    expr := .sub (byteE "z" b) (byteLE fun t => zBitE (8 * b + (7 - t))) }

def vnGate (b : Nat) : EmitPolyGate :=
  { name := s!"gh_vn{b}", table := ghT,
    expr := .sub (byteE "vn" b) (byteLE fun t => shiftE (8 * b + (7 - t))) }

def zpZeroGate (k : Nat) : EmitPolyGate :=
  { name := s!"gh_zp0_{k}", table := ghT, expr := sel "first" (bitE "zp" k) }

def wZeroGate (k : Nat) : EmitPolyGate :=
  { name := s!"gh_w0_{k}", table := ghT, expr := sel "f0" (bitE "w" k) }

def ghGates : List EmitPolyGate :=
  ghBoolGates ++ (List.range 16).map zGate ++ (List.range 16).map vnGate ++
  (List.range 128).map zpZeroGate ++ (List.range 128).map wZeroGate

/-- Byte `b` of `w` rotated left by one bit. -/
def rotPack (b : Nat) : EmitExpr := byteLE fun t => bitE "w" ((8 * b + (7 - t) + 1) % 128)

def ghChain : EmitLogUpPull :=
  { name := "gh_chain", source := ghT, target := ghT, selector := .col "mid", multiplicity := "mch",
    sourceTuple := prevIdx :: (bytesOf (packBE "zp") ++ bytesOf (packBE "v") ++ bytesOf (packBE "w")),
    targetTuple := .col "idx" :: (bytesOf (byteE "z") ++ bytesOf (byteE "vn") ++ bytesOf rotPack) }

def ghNext : EmitLogUpPull :=
  { name := "gh_next", source := ghT, target := ghT, selector := .col "nb", multiplicity := "mnb",
    sourceTuple := prevIdx :: bytesOf (packBE "w"),
    targetTuple := .col "idx" :: bytesOf (byteE "z") }

def ghH : EmitLogUpPull :=
  { name := "gh_h", source := ghT, target := aesT, selector := .col "first", multiplicity := "mhk",
    sourceTuple := .const 10 :: bytesOf (packBE "v"),
    targetTuple := .col "idx" :: bytesOf (packLE "ho") }

def ghPulls : List EmitLogUpPull := [ghChain, ghNext, ghH]

/-! ## The descriptor -/

/-- AES-128-GCM tag check for a GHASH input of `m` blocks. -/
def aes128GcmDescriptor (m : Nat) : CanonicalDescriptor :=
  { tables := [aesTable, sbTable, ghTable m]
    polyGates := aesGates ++ ghGates
    logupPulls := aesPulls m ++ ghPulls
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

/-- The pinned shapes: `m = 2` (no AAD, one ciphertext block), `m = 4`, and `m = 7` (GCM test
case 4: two AAD blocks, four ciphertext blocks). -/
def aes128GcmEmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("aes128_gcm_m2", aes128GcmDescriptor 2),
  ("aes128_gcm_m4", aes128GcmDescriptor 4),
  ("aes128_gcm_m7", aes128GcmDescriptor 7)
]

#guard aes128GcmEmittedDescriptors.all (fun (_, d) => (validateDescriptor d).isOk)

end Dsig.Emit.Aes128Gcm
